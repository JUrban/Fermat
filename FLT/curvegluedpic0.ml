(* ========================================================================= *)
(* The glued Pic0 of a curve with pairs of glued places: the gluing group    *)
(* (divisor pairs with a unit at each pair of places), admissible and glued  *)
(* principal triples, the glued Pic0, its map to pairs of Pic0 classes and   *)
(* the node units.                                                           *)
(*                                                                           *)
(* The set of pairs of places is gs with FINITE gs and the place hypothesis. *)
(*                                                                           *)
(* New constants: curve_gluing_group, curve_glued_admissible,                *)
(* curve_glued_principal, curve_glued_pic0,                                  *)
(* curve_glued_to_pic0_pair, curve_glued_node_unit. The file needs           *)
(* FLT/curvepic0.ml and FLT/curvelspace.ml.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 18 theorems of this file are kept.  *)

needs "FLT/curvepic0.ml";;
needs "FLT/curvelspace.ml";;

(* ------------------------------------------------------------------------- *)
(* Gluing data, admissible and glued principal triples, the glued Pic0       *)
(* ------------------------------------------------------------------------- *)

let curve_gluing_group = new_definition
 `curve_gluing_group (k:A ring,l:B ring) (h:A->B)
                     (gs:(B->bool)#(B->bool)->bool) =
    prod_group (free_abelian_group {w | curve_place (k,l) h w})
     (prod_group (free_abelian_group {w | curve_place (k,l) h w})
                 (product_group gs (\s:(B->bool)#(B->bool). unit_group k)))`;;

let curve_glued_admissible = new_definition
 `curve_glued_admissible (k:A ring,l:B ring) (h:A->B)
                         (gs:(B->bool)#(B->bool)->bool) =
    {x | x IN group_carrier (curve_gluing_group (k,l) h gs) /\
         curve_divisor_degree (k,l) h (FST x) = &0 /\
         curve_divisor_degree (k,l) h (FST(SND x)) = &0 /\
         !s. s IN gs
             ==> dest_frag (FST x) (FST s) = &0 /\
                 dest_frag (FST(SND x)) (SND s) = &0}`;;

let curve_glued_principal = new_definition
 `curve_glued_principal (k:A ring,l:B ring) (h:A->B)
                        (gs:(B->bool)#(B->bool)->bool) =
    {x | x IN group_carrier (curve_gluing_group (k,l) h gs) /\
         ?g1 g2 a b.
           g1 IN ring_carrier l /\ ~(g1 = ring_0 l) /\
           g2 IN ring_carrier l /\ ~(g2 = ring_0 l) /\
           (!w. curve_place (k,l) h w
                ==> dest_frag (FST x) w = curve_ord l w g1 /\
                    dest_frag (FST(SND x)) w = curve_ord l w g2) /\
           (!s. s IN gs
                ==> ring_unit k (a s) /\ ring_unit k (b s) /\
                    g1 IN FST s /\
                    (h(a s) = g1 \/
                     ~(ring_inv l (ring_sub l (h(a s)) g1) IN FST s)) /\
                    g2 IN SND s /\
                    (h(b s) = g2 \/
                     ~(ring_inv l (ring_sub l (h(b s)) g2) IN SND s)) /\
                    SND(SND x) s = ring_div k (a s) (b s))}`;;

let curve_glued_pic0 = new_definition
 `curve_glued_pic0 (k:A ring,l:B ring) (h:A->B)
                   (gs:(B->bool)#(B->bool)->bool) =
    quotient_group
     (subgroup_generated (curve_gluing_group (k,l) h gs)
                         (curve_glued_admissible (k,l) h gs))
     (curve_glued_principal (k,l) h gs INTER
      curve_glued_admissible (k,l) h gs)`;;

let curve_glued_to_pic0_pair = new_definition
 `curve_glued_to_pic0_pair (k:A ring,l:B ring) (h:A->B)
    (gs:(B->bool)#(B->bool)->bool)
    (c:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)->bool) =
    (right_coset (free_abelian_group {w | curve_place (k,l) h w})
       (curve_principal_divisors (k,l) h INTER
        {e | curve_divisor_degree (k,l) h e = &0})
       (FST(@x. x IN c)),
     right_coset (free_abelian_group {w | curve_place (k,l) h w})
       (curve_principal_divisors (k,l) h INTER
        {e | curve_divisor_degree (k,l) h e = &0})
       (FST(SND(@x. x IN c))))`;;

let curve_glued_node_unit = new_definition
 `curve_glued_node_unit (k:A ring,l:B ring) (h:A->B)
    (gs:(B->bool)#(B->bool)->bool) (u:(B->bool)#(B->bool)->A) =
    right_coset (curve_gluing_group (k,l) h gs)
      (curve_glued_principal (k,l) h gs INTER
       curve_glued_admissible (k,l) h gs)
      (frag_0,frag_0,u)`;;

(* ------------------------------------------------------------------------- *)
(* Subgroups of the gluing group and the map to pairs of classes             *)
(* ------------------------------------------------------------------------- *)

let cgp_near_one = prove
 (`!k l (h:A->B) w g c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        g IN ring_carrier l /\ c IN ring_carrier k
        ==> (g IN w /\
             (h c = g \/ ~(ring_inv l (ring_sub l (h c) g) IN w)) <=>
             ring_sub l (h c) g = ring_0 l \/
             &1 <= curve_ord l w (ring_sub l (h c) g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(h:A->B) c IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
  ASM_CASES_TAC `(h:A->B) c = g` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_sub l ((h:A->B) c) g`] CURVE_APPROX_NEAR_IDEAL) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; IN_SUBRING_SUB; RING_SUB_EQ_0];
    DISCH_TAC] THEN
  SUBGOAL_THEN `ring_sub l ((h:A->B) c) g IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_sub l ((h:A->B) c) g`] CURVE_PLACE_MEM_ORD) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `g = ring_sub l ((h:A->B) c) (ring_sub l (h c) g)`
     SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[IN_SUBRING_SUB]];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_sub l ((h:A->B) c) g`] CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_INT_ARITH_TAC]);;

let cgp_gluing_ops = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (gs:(B->bool)#(B->bool)->bool)
    (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))
    (y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)).
        group_id (curve_gluing_group (k,l) h gs) =
          (frag_0,frag_0,RESTRICTION gs (\s. ring_1 k)) /\
        group_inv (curve_gluing_group (k,l) h gs) x =
          (frag_neg (FST x),frag_neg (FST(SND x)),
           RESTRICTION gs (\s. ring_inv k (SND(SND x) s))) /\
        group_mul (curve_gluing_group (k,l) h gs) x y =
          (frag_add (FST x) (FST y),frag_add (FST(SND x)) (FST(SND y)),
           RESTRICTION gs (\s. ring_mul k (SND(SND x) s) (SND(SND y) s)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[curve_gluing_group; PROD_GROUP; PRODUCT_GROUP;
              FREE_ABELIAN_GROUP] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[UNIT_GROUP; FST; SND]);;

let cgp_field_units = prove
 (`!(k:A ring) (c:A).
        field k /\ ring_unit k c ==> c IN ring_carrier k /\ ~(c = ring_0 k)`,
  MESON_TAC[FIELD_UNIT]);;

let cgp_principal_subgroup = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> curve_glued_principal (k,l) h gs subgroup_of
            curve_gluing_group (k,l) h gs`,
  let principal_id = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
          field_extension (k,l) h /\
          (!s. s IN gs
               ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
          ==> group_id (curve_gluing_group (k,l) h gs) IN
              curve_glued_principal (k,l) h gs`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `!s:(B->bool)#(B->bool).
                    s IN gs ==> ring_1 l IN FST s /\ ring_1 l IN SND s`
    ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
    REWRITE_TAC[curve_glued_principal; IN_ELIM_THM; GROUP_ID] THEN
    REWRITE_TAC[cgp_gluing_ops; FST; SND; DEST_FRAG_0] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 l:B`; `ring_1 l:B`;
      `\s:(B->bool)#(B->bool). ring_1 k:A`;
      `\s:(B->bool)#(B->bool). ring_1 k:A`] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_UNIT_1; RESTRICTION;
      RING_DIV_1; MATCH_MP RING_HOMOMORPHISM_1
                   (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MATCH_MP CURVE_ORD_1
      (ASSUME `curve_place (k:A ring,l:B ring) (h:A->B) w`)]) in
  let principal_inv = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool)
      (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)).
          field_extension (k,l) h /\
          (!s. s IN gs
               ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
                 /\
          x IN curve_glued_principal (k,l) h gs
          ==> group_inv (curve_gluing_group (k,l) h gs) x IN
              curve_glued_principal (k,l) h gs`,
    let field_div_inv = prove
     (`!(f:A ring) (a:A) (b:A).
            field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
            ~(a = ring_0 f) /\ ~(b = ring_0 f)
            ==> ring_inv f (ring_div f a b) =
                ring_div f (ring_inv f a) (ring_inv f b)`,
      FIELD_TAC) in
    let value_inv = prove
     (`!k l (h:A->B) (w:B->bool) (g:B) (c:A).
            field_extension (k,l) h /\ curve_place (k,l) h w /\
            g IN ring_carrier l /\ ~(g = ring_0 l) /\ ring_unit k c /\
            g IN w /\ (h c = g \/ ~(ring_inv l (ring_sub l (h c) g) IN w))
            ==> ring_inv l g IN w /\
                (h(ring_inv k c) = ring_inv l g \/
                 ~(ring_inv l (ring_sub l (h(ring_inv k c)) (ring_inv l g))
                   IN w))`,
      let near_inv = prove
       (`!k l (h:A->B) w g c.
              field_extension (k,l) h /\ curve_place (k,l) h w /\
              g IN ring_carrier l /\ ~(g = ring_0 l) /\ ring_unit k c /\
              (ring_sub l (h c) g = ring_0 l \/
               &1 <= curve_ord l w (ring_sub l (h c) g))
              ==> ring_sub l (h(ring_inv k c)) (ring_inv l g) = ring_0 l \/
                  &1 <= curve_ord l w
                         (ring_sub l (h(ring_inv k c)) (ring_inv l g))`,
        REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
          THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension])
          THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
          THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
          [MATCH_MP FIELD_UNIT (ASSUME `field(k:A ring)`)]) THEN
        SUBGOAL_THEN `(h:A->B) c IN w` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `~((h:A->B) c = ring_0 l)` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `~((c:A) = ring_0 k)` THEN
          REWRITE_TAC[TAUT `(~p ==> F) <=> p`] THEN
          FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
                      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
          ASM_SIMP_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0
                        (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_unit l ((h:A->B) c) /\ ring_unit l (g:B)`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_inv l ((h:A->B) c) IN ring_carrier l /\
                      ring_inv l (g:B) IN ring_carrier l`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV
                      (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
        SUBGOAL_THEN
         `ring_sub l (ring_inv l ((h:A->B) c)) (ring_inv l g) =
          ring_mul l (ring_mul l (ring_inv l (h c)) (ring_inv l g))
                     (ring_neg l (ring_sub l (h c) g))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC EQ_TRANS THEN
          EXISTS_TAC
           `ring_sub l (ring_mul l (ring_inv l ((h:A->B) c))
                                   (ring_mul l g (ring_inv l g)))
                       (ring_mul l (ring_mul l (h c) (ring_inv l (h c)))
                                   (ring_inv l g))` THEN
          CONJ_TAC THENL
           [ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID; RING_MUL_LID]; RING_TAC];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_add l ((h:A->B) c) (ring_neg l (ring_sub l (h c) g)) = g`
        ASSUME_TAC THENL [RING_TAC; ALL_TAC] THEN
        ASM_CASES_TAC `ring_sub l ((h:A->B) c) g = ring_0 l` THENL
         [DISJ1_TAC THEN ASM_SIMP_TAC[RING_NEG_0; RING_MUL_RZERO; RING_MUL];
          ALL_TAC] THEN
        SUBGOAL_THEN `&1 <= curve_ord l w (ring_sub l ((h:A->B) c) g)`
          ASSUME_TAC
        THENL
         [UNDISCH_TAC `ring_sub l ((h:A->B) c) g = ring_0 l \/
                       &1 <= curve_ord l w (ring_sub l ((h:A->B) c) g)` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `&0 < curve_ord l w (ring_sub l ((h:A->B) c) g)` ASSUME_TAC
        THENL
         [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP (INT_ARITH `!a:int. &1 <= a ==> &0 <
           a`));
          ALL_TAC] THEN
        SUBGOAL_THEN `curve_ord l w ((h:A->B) c) = &0` ASSUME_TAC THENL
         [MATCH_MP_TAC CURVE_ORD_CONST THEN EXISTS_TAC `k:A ring` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `curve_ord l w (g:B) = &0` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                         `(h:A->B) c`; `ring_neg l (ring_sub l ((h:A->B) c) g)`]
                        CURVE_ORD_ADD_STRICT) THEN
          ASM_SIMP_TAC[RING_NEG; RING_SUB; RING_NEG_EQ_0;
                       ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
                              CURVE_ORD_NEG] THEN
          SUBGOAL_THEN
           `curve_ord l w (ring_neg l (ring_sub l ((h:A->B) c) g)) =
            curve_ord l w (ring_sub l (h c) g)`
          SUBST1_TAC THENL
           [MATCH_MP_TAC CURVE_ORD_NEG THEN
            MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
              ASM_SIMP_TAC[RING_SUB];
            ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `curve_ord l w (ring_neg l (ring_sub l ((h:A->B) c) g)) =
          curve_ord l w (ring_sub l (h c) g)`
        ASSUME_TAC THENL
         [MATCH_MP_TAC CURVE_ORD_NEG THEN
          MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
            ASM_SIMP_TAC[RING_SUB];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_inv l ((h:A->B) c) IN w /\ ring_inv l (g:B) IN w`
          STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                           `(h:A->B) c`] CURVE_PLACE_UNIT_ORD);
            MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                           `g:B`] CURVE_PLACE_UNIT_ORD)] THEN
          ASM_REWRITE_TAC[] THEN MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `&0 <= curve_ord l w (ring_mul l (ring_inv l ((h:A->B) c)) (ring_inv l
           g))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
          MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
          ASM_SIMP_TAC[IN_SUBRING_MUL];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `&0:int`; `&1:int`;
                       `ring_mul l (ring_inv l ((h:A->B) c)) (ring_inv l g)`;
                       `ring_neg l (ring_sub l ((h:A->B) c) g)`]
                      CURVE_APPROX_NEAR_MUL) THEN
        ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_SUB; INT_ADD_LID]) in
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `g:B`; `c:A`] cgp_near_one) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `g:B`; `c:A`] near_inv) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_inv l g:B`; `ring_inv k c:A`] cgp_near_one) THEN
      ASM_SIMP_TAC[RING_INV] THEN ASM_MESON_TAC[]) in
    REPEAT GEN_TAC THEN REWRITE_TAC[curve_glued_principal; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    REWRITE_TAC[cgp_gluing_ops; FST; SND; DEST_FRAG_NEG; LEFT_IMP_EXISTS_THM]
      THEN
    MAP_EVERY X_GEN_TAC [`g1:B`; `g2:B`; `a:(B->bool)#(B->bool)->A`;
                         `b:(B->bool)#(B->bool)->A`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
                         LABEL_TAC "sx" (last(CONJUNCTS th))) THEN
    MAP_EVERY EXISTS_TAC [`ring_inv l g1:B`; `ring_inv l g2:B`;
      `\s:(B->bool)#(B->bool). ring_inv k ((a:(B->bool)#(B->bool)->A) s)`;
      `\s:(B->bool)#(B->bool). ring_inv k ((b:(B->bool)#(B->bool)->A) s)`] THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MATCH_MP CURVE_ORD_INV (CONJ
        (ASSUME `curve_place (k:A ring,l:B ring) (h:A->B) w`)
        (ASSUME `(g1:B) IN ring_carrier l`));
                   MATCH_MP CURVE_ORD_INV (CONJ
        (ASSUME `curve_place (k:A ring,l:B ring) (h:A->B) w`)
        (ASSUME `(g2:B) IN ring_carrier l`))];
      ALL_TAC] THEN
    X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
    USE_THEN "sx" (MP_TAC o C MATCH_MP
      (ASSUME `(s:(B->bool)#(B->bool)) IN gs`)) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `FST(s:(B->bool)#(B->bool))`; `g1:B`;
      `(a:(B->bool)#(B->bool)->A) s`] value_inv) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `SND(s:(B->bool)#(B->bool))`; `g2:B`;
      `(b:(B->bool)#(B->bool)->A) s`] value_inv) THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RESTRICTION; cgp_field_units; field_div_inv]) in
  let principal_mul = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool)
      (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))
      (y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)).
          field_extension (k,l) h /\
          (!s. s IN gs
               ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
                 /\
          x IN curve_glued_principal (k,l) h gs /\
          y IN curve_glued_principal (k,l) h gs
          ==> group_mul (curve_gluing_group (k,l) h gs) x y IN
              curve_glued_principal (k,l) h gs`,
    let field_div_mul = prove
     (`!(f:A ring) (a:A) (b:A) (c:A) (d:A).
            field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
            c IN ring_carrier f /\ d IN ring_carrier f /\
            ~(b = ring_0 f) /\ ~(d = ring_0 f)
            ==> ring_mul f (ring_div f a b) (ring_div f c d) =
                ring_div f (ring_mul f a c) (ring_mul f b d)`,
      FIELD_TAC) in
    let value_mul = prove
     (`!k l (h:A->B) (w:B->bool) (g1:B) (g2:B) (c1:A) (c2:A).
            field_extension (k,l) h /\ curve_place (k,l) h w /\
            g1 IN ring_carrier l /\ g2 IN ring_carrier l /\
            c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
            g1 IN w /\ (h c1 = g1 \/ ~(ring_inv l (ring_sub l (h c1) g1) IN w))
              /\
            g2 IN w /\ (h c2 = g2 \/ ~(ring_inv l (ring_sub l (h c2) g2) IN w))
            ==> ring_mul l g1 g2 IN w /\
                (h(ring_mul k c1 c2) = ring_mul l g1 g2 \/
                 ~(ring_inv l (ring_sub l (h(ring_mul k c1 c2)) (ring_mul l g1
                   g2))
                   IN w))`,
      let near_mul = prove
       (`!k l (h:A->B) w g1 g2 c1 c2.
              field_extension (k,l) h /\ curve_place (k,l) h w /\
              g1 IN ring_carrier l /\ g2 IN ring_carrier l /\
              c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
              (ring_sub l (h c1) g1 = ring_0 l \/
               &1 <= curve_ord l w (ring_sub l (h c1) g1)) /\
              (ring_sub l (h c2) g2 = ring_0 l \/
               &1 <= curve_ord l w (ring_sub l (h c2) g2))
              ==> ring_sub l (h(ring_mul k c1 c2)) (ring_mul l g1 g2) = ring_0 l
                \/
                  &1 <= curve_ord l w
                         (ring_sub l (h(ring_mul k c1 c2)) (ring_mul l g1 g2))`,
        REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
          THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
        SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
         [ASM_SMT_TAC[field_extension;
                         RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
        SUBGOAL_THEN `(h:A->B) c1 IN ring_carrier l /\ (h:A->B) c2 IN
          ring_carrier l`
          STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                      (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
        SUBGOAL_THEN
         `ring_sub l (ring_mul l ((h:A->B) c1) (h c2)) (ring_mul l g1 g2) =
          ring_add l (ring_mul l (ring_sub l (h c1) g1) (h c2))
                     (ring_mul l g1 (ring_sub l (h c2) g2))`
        SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `curve_ord l w ((h:A->B) c2) = &0 /\ &0 <= curve_ord l w
          (g1:B)`
          STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [ASM_SMT_TAC[CURVE_ORD_CONST];
            MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
            MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
            MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                           `g1:B`; `c1:A`] cgp_near_one) THEN
            ASM_REWRITE_TAC[] THEN MESON_TAC[]];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mul l (ring_sub l ((h:A->B) c1) g1) (h c2) = ring_0 l \/
          &1 <= curve_ord l w (ring_mul l (ring_sub l ((h:A->B) c1) g1) (h c2))`
        ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                         `&1:int`; `&0:int`; `ring_sub l ((h:A->B) c1) g1`;
                         `(h:A->B) c2`] CURVE_APPROX_NEAR_MUL) THEN
          ASM_SIMP_TAC[RING_SUB; INT_ADD_RID; INT_LE_REFL];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mul l (g1:B) (ring_sub l ((h:A->B) c2) g2) = ring_0 l \/
          &1 <= curve_ord l w (ring_mul l (g1:B) (ring_sub l ((h:A->B) c2) g2))`
        ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                         `&0:int`; `&1:int`; `g1:B`;
                         `ring_sub l ((h:A->B) c2) g2`] CURVE_APPROX_NEAR_MUL)
                           THEN
          ASM_SIMP_TAC[RING_SUB; INT_ADD_LID; INT_LE_REFL];
          ALL_TAC] THEN
        MATCH_MP_TAC CURVE_APPROX_NEAR_ADD THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
        ASM_SIMP_TAC[RING_MUL; RING_SUB]) in
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `g1:B`; `c1:A`] cgp_near_one) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `g2:B`; `c2:A`] cgp_near_one) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `g1:B`; `g2:B`; `c1:A`; `c2:A`] near_mul) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_mul l g1 g2:B`; `ring_mul k c1 c2:A`] cgp_near_one)
                       THEN
      ASM_SIMP_TAC[RING_MUL] THEN ASM_MESON_TAC[]) in
    REPEAT GEN_TAC THEN REWRITE_TAC[curve_glued_principal; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
                       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    ASSUME_TAC(MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN
      (ASSUME `field(l:B ring)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    REWRITE_TAC[cgp_gluing_ops; FST; SND; DEST_FRAG_ADD; LEFT_IMP_EXISTS_THM]
      THEN
    MAP_EVERY X_GEN_TAC [`g1':B`; `g2':B`; `a':(B->bool)#(B->bool)->A`;
                         `b':(B->bool)#(B->bool)->A`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
                         LABEL_TAC "sy" (last(CONJUNCTS th))) THEN
    MAP_EVERY X_GEN_TAC [`g1:B`; `g2:B`; `a:(B->bool)#(B->bool)->A`;
                         `b:(B->bool)#(B->bool)->A`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
                         LABEL_TAC "sx" (last(CONJUNCTS th))) THEN
    MAP_EVERY EXISTS_TAC [`ring_mul l g1 g1':B`; `ring_mul l g2 g2':B`;
      `\s:(B->bool)#(B->bool). ring_mul k ((a:(B->bool)#(B->bool)->A) s)
                                           ((a':(B->bool)#(B->bool)->A) s)`;
      `\s:(B->bool)#(B->bool). ring_mul k ((b:(B->bool)#(B->bool)->A) s)
                                           ((b':(B->bool)#(B->bool)->A) s)`]
                                             THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `g1:B`; `g1':B`] CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `g2:B`; `g2':B`] CURVE_ORD_MUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
    USE_THEN "sx" (MP_TAC o C MATCH_MP
      (ASSUME `(s:(B->bool)#(B->bool)) IN gs`)) THEN
    USE_THEN "sy" (MP_TAC o C MATCH_MP
      (ASSUME `(s:(B->bool)#(B->bool)) IN gs`)) THEN
    REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `FST(s:(B->bool)#(B->bool))`; `g1:B`; `g1':B`;
      `(a:(B->bool)#(B->bool)->A) s`; `(a':(B->bool)#(B->bool)->A) s`]
      value_mul) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `SND(s:(B->bool)#(B->bool))`; `g2:B`; `g2':B`;
      `(b:(B->bool)#(B->bool)->A) s`; `(b':(B->bool)#(B->bool)->A) s`]
      value_mul) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RESTRICTION; cgp_field_units; field_div_mul]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[subgroup_of] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[curve_glued_principal; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC principal_id THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC principal_inv THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC principal_mul THEN ASM_REWRITE_TAC[]]);;

let cgp_admissible_subgroup = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        curve_glued_admissible (k,l) h gs subgroup_of
        curve_gluing_group (k,l) h gs`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; curve_glued_admissible; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[cgp_gluing_ops; FST; SND; DEST_FRAG_0; DEST_FRAG_NEG;
    DEST_FRAG_ADD; CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_NEG;
    CURVE_DIVISOR_DEGREE_ADD] THEN
  SIMP_TAC[INT_NEG_0; INT_ADD_LID]);;

let cgp_principal_admissible_subgroup = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> (curve_glued_principal (k,l) h gs INTER
             curve_glued_admissible (k,l) h gs) normal_subgroup_of
            subgroup_generated (curve_gluing_group (k,l) h gs)
                               (curve_glued_admissible (k,l) h gs)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group (curve_gluing_group (k:A ring,l:B ring) (h:A->B) gs)`
  ASSUME_TAC THENL
   [SIMP_TAC[curve_gluing_group; ABELIAN_PROD_GROUP; ABELIAN_PRODUCT_GROUP;
             ABELIAN_FREE_ABELIAN_GROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; cgp_admissible_subgroup;
    INTER_SUBSET] THEN
  MATCH_MP_TAC SUBGROUP_OF_INTER THEN REWRITE_TAC[cgp_admissible_subgroup] THEN
  MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[]);;

let cgp_pic0_carrier = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> group_carrier (curve_glued_pic0 (k,l) h gs) =
            {right_coset (curve_gluing_group (k,l) h gs)
               (curve_glued_principal (k,l) h gs INTER
                curve_glued_admissible (k,l) h gs) x |x|
             x IN curve_glued_admissible (k,l) h gs}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
                   cgp_principal_admissible_subgroup) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[curve_glued_pic0; QUOTIENT_GROUP;
    RIGHT_COSET_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
    cgp_admissible_subgroup]);;

let cgp_to_pair_mk = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (gs:(B->bool)#(B->bool)->bool)
    (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)).
     field_extension (k,l) h /\
     (!s. s IN gs
          ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
     x IN curve_glued_admissible (k,l) h gs
     ==> curve_glued_to_pic0_pair (k,l) h gs
          (right_coset (curve_gluing_group (k,l) h gs)
            (curve_glued_principal (k,l) h gs INTER
             curve_glued_admissible (k,l) h gs) x) =
         (right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0})
           (FST x),
          right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0})
           (FST(SND x)))`,
  let frag_coset = prove
   (`!(s:(B->bool)->bool) (q:(B->bool)frag->bool) (a:(B->bool)frag)
      (b:(B->bool)frag).
       q subgroup_of free_abelian_group s /\ a IN q /\
       b IN group_carrier(free_abelian_group s)
       ==> right_coset (free_abelian_group s) q (frag_add a b) =
           right_coset (free_abelian_group s) q b`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a:(B->bool)frag) IN group_carrier(free_abelian_group s)`
    ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_add (a:(B->bool)frag) b = group_mul (free_abelian_group s) a b`
    SUBST1_TAC THENL [REWRITE_TAC[FREE_ABELIAN_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[curve_glued_to_pic0_pair] THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A).
      z IN group_carrier(curve_gluing_group (k:A ring,l:B ring) (h:A->B) gs)
      ==> FST z IN
          group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
          FST(SND z) IN
          group_carrier(free_abelian_group {w | curve_place (k,l) h w})`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; curve_gluing_group; PROD_GROUP; IN_CROSS;
                FST; SND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(curve_principal_divisors (k:A ring,l:B ring) (h:A->B) INTER
     {e | curve_divisor_degree (k,l) h e = &0}) subgroup_of
    free_abelian_group {w | curve_place (k,l) h w}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `curve_principal_divisors (k:A ring,l:B ring) (h:A->B) INTER
      {e | curve_divisor_degree (k,l) h e = &0} =
      curve_principal_divisors (k,l) h INTER
      {d | d IN group_carrier
                 (free_abelian_group {w | curve_place (k,l) h w}) /\
           curve_divisor_degree (k,l) h d = &0}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
                  IN_CURVE_PRINCIPAL_DIVISORS] THEN SMT_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN
      ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_ZERO_SUBGROUP;
                   CURVE_PRINCIPAL_DIVISORS_SUBGROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(curve_glued_principal (k,l) h gs INTER curve_glued_admissible (k,l) h gs)
    subgroup_of curve_gluing_group (k:A ring,l:B ring) (h:A->B) gs`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN REWRITE_TAC[cgp_admissible_subgroup]
     THEN
    MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN group_carrier(curve_gluing_group (k:A ring,l:B ring) (h:A->B) gs)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `x IN curve_glued_admissible (k:A ring,l:B ring) (h:A->B) gs` THEN
    SIMP_TAC[curve_glued_admissible; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = right_coset (curve_gluing_group (k:A ring,l:B ring) (h:A->B) gs)
         (curve_glued_principal (k,l) h gs INTER
          curve_glued_admissible (k,l) h gs) x` THEN
  SUBGOAL_THEN `(x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN c`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = @y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A). y IN c` THEN
  SUBGOAL_THEN `(y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN c`
  MP_TAC THENL
   [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "c" THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [right_coset] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `n:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`
   (X_CHOOSE_THEN `z:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `FST(n:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN
      curve_principal_divisors (k:A ring,l:B ring) (h:A->B) INTER
      {e | curve_divisor_degree (k,l) h e = &0} /\
    FST(SND n) IN
      curve_principal_divisors (k,l) h INTER
      {e | curve_divisor_degree (k,l) h e = &0}`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(n:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN
      curve_glued_principal (k:A ring,l:B ring) (h:A->B) gs INTER
      curve_glued_admissible (k,l) h gs` THEN
    REWRITE_TAC[IN_INTER; curve_glued_principal; curve_glued_admissible;
                IN_ELIM_THM; IN_CURVE_PRINCIPAL_DIVISORS] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `g1:B`; EXISTS_TAC `g2:B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cgp_gluing_ops; PAIR_EQ] THEN
  CONJ_TAC THEN MATCH_MP_TAC frag_coset THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Surjectivity of the map to pairs of Pic0 classes                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_TO_PIC0_PAIR_SURJECTIVE = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
      field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
      FINITE gs /\
      (!s. s IN gs
           ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
      ==> IMAGE (curve_glued_to_pic0_pair (k,l) h gs)
                (group_carrier (curve_glued_pic0 (k,l) h gs)) =
          group_carrier
           (prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h))`,
  let admissible_mk = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (gs:(B->bool)#(B->bool)->bool)
      (d1:(B->bool)frag) (d2:(B->bool)frag).
       d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       d2 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h d1 = &0 /\
       curve_divisor_degree (k,l) h d2 = &0 /\
       (!v. v IN frag_support d1 ==> ~(v IN IMAGE FST gs UNION IMAGE SND gs)) /\
       (!v. v IN frag_support d2 ==> ~(v IN IMAGE FST gs UNION IMAGE SND gs))
       ==> (d1,d2,RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)) IN
           curve_glued_admissible (k,l) h gs`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
      PROD_GROUP; IN_CROSS; PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
      UNIT_GROUP; RING_UNIT_1; BETA_THM] THEN
    ASM_MESON_TAC[]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL cgp_pic0_carrier) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; IN_IMAGE;
              IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`p1:(B->bool)frag->bool`; `p2:(B->bool)frag->bool`] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`c:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)->bool`;
      `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `gs:(B->bool)#(B->bool)->bool`;
      `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`] cgp_to_pair_mk)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC
       `FST(x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))`;
      EXISTS_TAC
       `FST(SND(x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)))`] THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN
      curve_glued_admissible (k:A ring,l:B ring) (h:A->B) gs` THEN
    SPEC_TAC(`x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`,
             `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; curve_glued_admissible; IN_ELIM_THM;
                curve_gluing_group; PROD_GROUP; IN_CROSS; FST; SND] THEN
    SIMP_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p1:(B->bool)frag->bool`;
      `IMAGE FST (gs:(B->bool)#(B->bool)->bool) UNION IMAGE SND gs`]
      CURVE_PIC0_AVOID_SUPPORT) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p2:(B->bool)frag->bool`;
      `IMAGE FST (gs:(B->bool)#(B->bool)->bool) UNION IMAGE SND gs`]
      CURVE_PIC0_AVOID_SUPPORT) THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `((d1:(B->bool)frag),(d2:(B->bool)frag),
       RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring))) IN
      curve_glued_admissible (k,l:B ring) (h:A->B) gs`
    ASSUME_TAC THENL [MATCH_MP_TAC admissible_mk THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `right_coset (curve_gluing_group (k:A ring,l:B ring) (h:A->B) gs)
       (curve_glued_principal (k,l) h gs INTER
        curve_glued_admissible (k,l) h gs)
       ((d1:(B->bool)frag),(d2:(B->bool)frag),
        RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring)))` THEN
    ASM_SIMP_TAC[cgp_to_pair_mk; PAIR_EQ] THEN
    EXISTS_TAC
     `((d1:(B->bool)frag),(d2:(B->bool)frag),
       RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring)))` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Node units                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_NODE_UNIT_EQ_ID = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) (u:(B->bool)#(B->bool)->A).
      field_extension (k,l) h /\
      curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
      FINITE gs /\
      (!s. s IN gs
           ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
      u IN group_carrier
            (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
      ==> (curve_glued_node_unit (k,l) h gs u =
           group_id (curve_glued_pic0 (k,l) h gs) <=>
           ?c. ring_unit k c /\
               u = RESTRICTION gs (\s:(B->bool)#(B->bool). c))`,
  let node_unit_id = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) (u:(B->bool)#(B->bool)->A).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
        u IN group_carrier
              (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
        ==> (curve_glued_node_unit (k,l) h gs u =
             group_id (curve_glued_pic0 (k,l) h gs) <=>
             ((frag_0:(B->bool)frag),(frag_0:(B->bool)frag),u) IN
             curve_glued_principal (k,l) h gs)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `((frag_0:(B->bool)frag),(frag_0:(B->bool)frag),u) IN
      group_carrier(curve_gluing_group (k:A ring,l:B ring) (h:A->B) gs)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS;
                      FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                      EMPTY_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((frag_0:(B->bool)frag),(frag_0:(B->bool)frag),u) IN
      curve_glued_admissible (k:A ring,l:B ring) (h:A->B) gs`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; FST; SND;
                      CURVE_DIVISOR_DEGREE_0; DEST_FRAG_0];
      ALL_TAC] THEN
    REWRITE_TAC[curve_glued_node_unit; curve_glued_pic0] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; cgp_principal_admissible_subgroup] THEN
    SUBGOAL_THEN
     `(curve_glued_principal (k:A ring,l:B ring) (h:A->B) gs INTER
       curve_glued_admissible (k,l) h gs) subgroup_of
      curve_gluing_group (k,l) h gs`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN REWRITE_TAC[cgp_admissible_subgroup]
       THEN
      MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; IN_INTER]) in
  let const_principal = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) (u:(B->bool)#(B->bool)->A).
       field_extension (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       u IN group_carrier
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
       ==> ((frag_0,frag_0,u) IN curve_glued_principal (k,l) h gs <=>
            ?c. ring_unit k c /\
                u = RESTRICTION gs (\s:(B->bool)#(B->bool). c))`,
    let const_principal3 = prove
     (`!k l (h:A->B) c.
         field_extension (k,l) h /\ ring_unit k c
         ==> c IN ring_carrier k /\ h c IN ring_carrier l /\ ~(h c = ring_0 l)`,
      REPEAT GEN_TAC THEN REWRITE_TAC[field_extension; ring_monomorphism] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ~(c = ring_0 k)`
        STRIP_ASSUME_TAC THENL
      [UNDISCH_TAC `ring_unit k (c:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
       ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
         [ring_homomorphism]) THEN
       REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
       FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
       FIRST_X_ASSUM(MP_TAC o SPECL [`c:A`; `ring_0 k:A`]) THEN
       ASM_REWRITE_TAC[RING_0]]) in
    let const_principal2 = prove
     (`!k l (h:A->B) w a c.
         field_extension (k,l) h /\ curve_place (k,l) h w /\
         a IN ring_carrier k /\ c IN ring_carrier k /\
         (h a = h c \/ ~(ring_inv l (ring_sub l (h a) (h c)) IN w))
         ==> a = c`,
      REPEAT GEN_TAC THEN
      REWRITE_TAC[field_extension; ring_monomorphism; curve_place] THEN
      ASM_CASES_TAC `a:A = c` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
      [FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `c:A`]) THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
      SUBGOAL_THEN `ring_unit k (ring_sub k (a:A) c)` ASSUME_TAC THENL
      [ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
      UNDISCH_TAC `~(ring_inv l (ring_sub l ((h:A->B) a) (h c)) IN w)` THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC
       [GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th);
        GSYM(MATCH_MP RING_HOMOMORPHISM_INV th);
        RING_UNIT_IN_CARRIER; RING_UNIT_INV])) in
    let const_principal1 = prove
     (`!k l (h:A->B) y.
         field_extension (k,l) h /\
         curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
         y IN ring_carrier l /\
         (!w. curve_place (k,l) h w ==> curve_ord l w y = (&0:int))
         ==> ?c. c IN ring_carrier k /\ y = h c`,
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
      DISCH_THEN(MP_TAC o SPEC `y:B` o GEN_REWRITE_RULE I [EXTENSION]) THEN
      ASM_SIMP_TAC[curve_lspace; IN_ELIM_THM; IN_IMAGE; DEST_FRAG_0;
                   INT_ADD_RID; INT_LE_REFL] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `c:A` THEN
      STRIP_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[curve_glued_principal; IN_ELIM_THM; FST; SND; DEST_FRAG_0;
                ISPEC `&0:int` EQ_SYM_EQ] THEN EQ_TAC THENL
    [DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
     MAP_EVERY X_GEN_TAC [`g1:B`; `g2:B`; `a:(B->bool)#(B->bool)->A`;
                          `b:(B->bool)#(B->bool)->A`] THEN STRIP_TAC THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g1:B`] const_principal1)
       THEN
     ASM_SIMP_TAC[] THEN
     REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `c1:A` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g2:B`] const_principal1)
       THEN
     ASM_SIMP_TAC[] THEN
     REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `c2:A` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
     SUBGOAL_THEN `ring_unit k (c1:A) /\ ring_unit k (c2:A)`
       STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((h:A->B) (ring_0 k) = ring_0 l)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
     SUBGOAL_THEN `!s:(B->bool)#(B->bool).
         s IN gs ==> (u:(B->bool)#(B->bool)->A) s = ring_div k c1 c2`
       ASSUME_TAC THENL
     [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MATCH_MP
        (ASSUME `(s:(B->bool)#(B->bool)) IN gs`)) THEN
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(s:(B->bool)#(B->bool)) IN gs`)) THEN
      SUBGOAL_THEN `(a:(B->bool)#(B->bool)->A) s = c1 /\
                    (b:(B->bool)#(B->bool)->A) s = c2`
        (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
      [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
          `FST(s:(B->bool)#(B->bool))`; `(a:(B->bool)#(B->bool)->A) s`; `c1:A`]
          const_principal2) THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
          `SND(s:(B->bool)#(B->bool))`; `(b:(B->bool)#(B->bool)->A) s`; `c2:A`]
          const_principal2) THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
       ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
     EXISTS_TAC `ring_div k (c1:A) c2` THEN ASM_SIMP_TAC[RING_UNIT_DIV] THEN
     REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(u:(B->bool)#(B->bool)->A) IN group_carrier
        (product_group gs (\s:(B->bool)#(B->bool). unit_group k))` THEN
      SIMP_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT];
      FIRST_ASSUM ACCEPT_TAC];
     DISCH_THEN(X_CHOOSE_THEN `c:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`] const_principal3)
       THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_1 k:A`]
       const_principal3) THEN
     ASM_REWRITE_TAC[RING_UNIT_1] THEN STRIP_TAC THEN STRIP_TAC THEN
     CONJ_TAC THENL
     [REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP;
        IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
     MAP_EVERY EXISTS_TAC [`(h:A->B) c`; `(h:A->B) (ring_1 k)`;
       `\s:(B->bool)#(B->bool). (c:A)`;
       `\s:(B->bool)#(B->bool). ring_1 (k:A ring)`] THEN
     ASM_SIMP_TAC[CURVE_ORD_CONST; RING_1] THEN
     X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o C MATCH_MP
       (ASSUME `(s:(B->bool)#(B->bool)) IN gs`)) THEN
     REWRITE_TAC[curve_place] THEN STRIP_TAC THEN
     ASM_SIMP_TAC[RING_1; RESTRICTION; RING_UNIT_1; RING_DIV_1]]) in
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[node_unit_id; const_principal]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the map to pairs of Pic0 classes                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_TO_PIC0_PAIR_KERNEL = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
      field_extension (k,l) h /\ FINITE gs /\
      (!s. s IN gs
           ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
      (!s. s IN gs
           ==> curve_place_degree (k,l) h (FST s) = 1 /\
               curve_place_degree (k,l) h (SND s) = 1)
      ==> group_kernel
           (curve_glued_pic0 (k,l) h gs,
            prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h))
           (curve_glued_to_pic0_pair (k,l) h gs) =
          group_image
           (product_group gs (\s:(B->bool)#(B->bool). unit_group k),
            curve_glued_pic0 (k,l) h gs)
           (curve_glued_node_unit (k,l) h gs)`,
  let kernel_image = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) (u:(B->bool)#(B->bool)->A).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
        u IN group_carrier
              (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
        ==> curve_glued_node_unit (k,l) h gs u IN
            group_carrier (curve_glued_pic0 (k,l) h gs) /\
            curve_glued_to_pic0_pair (k,l) h gs
             (curve_glued_node_unit (k,l) h gs u) =
            group_id (prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `((frag_0:(B->bool)frag),(frag_0:(B->bool)frag),u) IN
      curve_glued_admissible (k,l) (h:A->B) gs` ASSUME_TAC THENL
     [REWRITE_TAC[curve_glued_admissible; curve_gluing_group; IN_ELIM_THM;
        PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FRAG_SUPPORT_0;
        EMPTY_SUBSET; CURVE_DIVISOR_DEGREE_0] THEN ASM_SIMP_TAC[DEST_FRAG_0];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[cgp_pic0_carrier] THEN
      REWRITE_TAC[IN_ELIM_THM; curve_glued_node_unit] THEN
      EXISTS_TAC `((frag_0:(B->bool)frag),(frag_0:(B->bool)frag),
                   (u:(B->bool)#(B->bool)->A))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[curve_glued_node_unit] THEN ASM_SIMP_TAC[cgp_to_pair_mk] THEN
    REWRITE_TAC[PROD_GROUP; PAIR_EQ] THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
      SIMP_TAC[field_extension];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CURVE_PIC0_ID] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; CURVE_PIC0_SUBGROUP;
      FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; FREE_ABELIAN_GROUP] THEN SIMP_TAC[]) in
  let kernel_preimage = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (gs:(B->bool)#(B->bool)->bool)
      (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)).
      field_extension (k,l) h /\
      (!s:(B->bool)#(B->bool). s IN gs ==>
         curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
      (!s:(B->bool)#(B->bool). s IN gs ==>
         curve_place_degree (k,l) h (FST s) = 1 /\
         curve_place_degree (k,l) h (SND s) = 1) /\
      x IN curve_glued_admissible (k,l) h gs /\
      curve_glued_to_pic0_pair (k,l) h gs
        (right_coset (curve_gluing_group (k,l) h gs)
          (curve_glued_principal (k,l) h gs INTER
           curve_glued_admissible (k,l) h gs) x) =
      group_id (prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h))
      ==> ?u:(B->bool)#(B->bool)->A.
            u IN group_carrier
              (product_group gs (\s:(B->bool)#(B->bool). unit_group k)) /\
            right_coset (curve_gluing_group (k,l) h gs)
              (curve_glued_principal (k,l) h gs INTER
               curve_glued_admissible (k,l) h gs) x =
            curve_glued_node_unit (k,l) h gs u`,
    let kernel_restriction = prove
     (`!k l (h:A->B) (w:B->bool) (g:B).
          field_extension (k,l) h /\ curve_place (k,l) h w /\
          curve_place_degree (k,l) h w = 1 /\
          g IN ring_carrier l /\ ~(g = ring_0 l) /\ curve_ord l w g = &0
          ==> ?a. ring_unit k a /\ g IN w /\
                  (h a = g \/ ~(ring_inv l (ring_sub l (h a) g) IN w))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(g:B) IN w /\ ring_inv l g IN w` STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`]
          CURVE_PLACE_UNIT_ORD) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `field (k:A ring) /\
        (h:A->B)(curve_eval (k,l) h w g) IN ring_carrier l` STRIP_ASSUME_TAC
          THENL
       [UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
        REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    SUBSET; FORALL_IN_IMAGE] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER];
        ALL_TAC] THEN
      EXISTS_TAC `curve_eval (k,l) (h:A->B) w g` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT; CURVE_EVAL_IN_CARRIER; CURVE_EVAL_NONZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
        CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
        `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`; `g:B`]
        CURVE_EVAL_IN_IDEAL) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB_EQ_0]
    ) in
    let field_inv_div = prove
     (`!(k:A ring) (v:A) (a:A) (b:A).
         field k /\ ring_unit k v /\ ring_unit k a /\ ring_unit k b
         ==> ring_mul k v (ring_inv k (ring_mul k v (ring_div k b a))) =
             ring_div k a b`,
      REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN REPEAT STRIP_TAC THEN FIELD_TAC) in
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN
    (SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
    [UNDISCH_TAC `field_extension (k:A ring,l:B ring) (h:A->B)` THEN
     SIMP_TAC[field_extension];
     ALL_TAC]) THEN
    (SUBGOAL_THEN
    `FST (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN
       group_carrier (free_abelian_group {w:B->bool | curve_place
         (k:A ring,l:B ring) (h:A->B) w}) /\
     FST (SND x) IN
       group_carrier (free_abelian_group {w:B->bool | curve_place (k,l) h w}) /\
     SND (SND x) IN group_carrier
       (product_group (gs:(B->bool)#(B->bool)->bool)
         (\s:(B->bool)#(B->bool). unit_group k)) /\
     curve_divisor_degree (k,l) h (FST x) = (&0:int) /\
     curve_divisor_degree (k,l) h (FST (SND x)) = (&0:int) /\
     (!s:(B->bool)#(B->bool). s IN gs ==>
        dest_frag (FST x) (FST s) = (&0:int) /\
        dest_frag (FST (SND x)) (SND s) = (&0:int))`
    STRIP_ASSUME_TAC THENL
    [UNDISCH_TAC
      `(x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN
       curve_glued_admissible (k:A ring,l:B ring) (h:A->B)
         (gs:(B->bool)#(B->bool)->bool)` THEN
     SPEC_TAC(`x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`,
              `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`) THEN
     REWRITE_TAC[FORALL_PAIR_THM; curve_glued_admissible; curve_gluing_group;
       IN_ELIM_THM; PROD_GROUP; IN_CROSS] THEN
     REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
    (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `gs:(B->bool)#(B->bool)->bool`;
      `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`] cgp_to_pair_mk)
        THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; PROD_GROUP; PAIR_EQ])))
      THEN
    (SUBGOAL_THEN
    `FST (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN
       curve_principal_divisors (k:A ring,l:B ring) (h:A->B) /\
     FST (SND x) IN curve_principal_divisors (k,l) h`
    MP_TAC THENL
    [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
       `FST (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))`]
       CURVE_PIC0_EQ_ID) THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
       `FST (SND (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)))`]
       CURVE_PIC0_EQ_ID) THEN
     ASM_REWRITE_TAC[] THEN SIMP_TAC[];
     ALL_TAC]) THEN
    (REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `g1:B` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o GSYM))) o CONJUNCT2)
      (X_CHOOSE_THEN `g2:B` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o GSYM))) o CONJUNCT2))) THEN
    (SUBGOAL_THEN
    `!s:(B->bool)#(B->bool). s IN (gs:(B->bool)#(B->bool)->bool) ==>
       ?a:A. ring_unit (k:A ring) a /\ (g1:B) IN FST s /\
             ((h:A->B) a = g1 \/
              ~(ring_inv (l:B ring) (ring_sub l (h a) g1) IN FST s))`
    MP_TAC THENL
    [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
     MATCH_MP_TAC kernel_restriction THEN ASM_SIMP_TAC[];
     DISCH_THEN(X_CHOOSE_TAC
       `a:(B->bool)#(B->bool)->A` o
       REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])]) THEN
    (SUBGOAL_THEN
    `!s:(B->bool)#(B->bool). s IN (gs:(B->bool)#(B->bool)->bool) ==>
       ?b:A. ring_unit (k:A ring) b /\ (g2:B) IN SND s /\
             ((h:A->B) b = g2 \/
              ~(ring_inv (l:B ring) (ring_sub l (h b) g2) IN SND s))`
    MP_TAC THENL
    [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
     MATCH_MP_TAC kernel_restriction THEN ASM_SIMP_TAC[];
     DISCH_THEN(X_CHOOSE_TAC
       `b:(B->bool)#(B->bool)->A` o
       REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])]) THEN
    (SUBGOAL_THEN
    `!s:(B->bool)#(B->bool). s IN (gs:(B->bool)#(B->bool)->bool) ==>
       ring_unit (k:A ring)
         (SND (SND (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))) s)`
    ASSUME_TAC THENL
    [UNDISCH_TAC
      `SND (SND (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))) IN
       group_carrier (product_group (gs:(B->bool)#(B->bool)->bool)
         (\s:(B->bool)#(B->bool). unit_group (k:A ring)))` THEN
     REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; UNIT_GROUP;
       IN_ELIM_THM] THEN
     SIMP_TAC[];
     ALL_TAC]) THEN
    (EXISTS_TAC
    `RESTRICTION (gs:(B->bool)#(B->bool)->bool)
       (\s:(B->bool)#(B->bool). ring_mul (k:A ring)
         (SND (SND (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))) s)
         (ring_div k ((b:(B->bool)#(B->bool)->A) s)
                     ((a:(B->bool)#(B->bool)->A) s)))`) THEN
    (MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
    [REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; UNIT_GROUP;
       IN_ELIM_THM] THEN
     ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_DIV];
     DISCH_TAC]) THEN
    (REWRITE_TAC[curve_glued_node_unit] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o snd) THEN
    ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN REWRITE_TAC[cgp_admissible_subgroup]
       THEN
      MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `(x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN
        curve_glued_admissible (k:A ring,l:B ring) (h:A->B)
          (gs:(B->bool)#(B->bool)->bool)` THEN
      SIMP_TAC[curve_glued_admissible; IN_ELIM_THM];
      REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP;
        IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
      ASM_REWRITE_TAC[]];
     DISCH_THEN SUBST1_TAC]) THEN
    (REWRITE_TAC[group_div; cgp_gluing_ops;
    FRAG_MODULE `frag_add (d:(B->bool)frag) (frag_neg frag_0) = d`]) THEN
    (SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
    [UNDISCH_TAC `field_extension (k:A ring,l:B ring) (h:A->B)` THEN
     SIMP_TAC[field_extension];
     ALL_TAC]) THEN
    (REWRITE_TAC[IN_INTER; curve_glued_principal; curve_glued_admissible;
      IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `c /\ p /\ q ==> (c /\ p) /\ (c /\ q)`) THEN
    CONJ_TAC THENL
    [REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS] THEN
     ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; UNIT_GROUP;
       IN_ELIM_THM] THEN
     ASM_SIMP_TAC[RESTRICTION; field_inv_div; RING_UNIT_DIV];
     ALL_TAC]) THEN
    (CONJ_TAC THENL
    [MAP_EVERY EXISTS_TAC
       [`g1:B`; `g2:B`; `a:(B->bool)#(B->bool)->A`;
        `b:(B->bool)#(B->bool)->A`] THEN
     ASM_SIMP_TAC[RESTRICTION; field_inv_div];
     ASM_REWRITE_TAC[]])) in
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
  [REWRITE_TAC[SUBSET; group_kernel; group_image; IN_ELIM_THM; IN_IMAGE] THEN
   X_GEN_TAC
    `c:((B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))->bool` THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                  `gs:(B->bool)#(B->bool)->bool`] cgp_pic0_carrier) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   REWRITE_TAC[IN_ELIM_THM; LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
   X_GEN_TAC `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)` THEN
   REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
   DISCH_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                  `gs:(B->bool)#(B->bool)->bool`;
                  `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`]
                 kernel_preimage) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `u:(B->bool)#(B->bool)->A` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `u:(B->bool)#(B->bool)->A` THEN ASM_REWRITE_TAC[];
   REWRITE_TAC[SUBSET; group_image; group_kernel; FORALL_IN_IMAGE;
               IN_ELIM_THM] THEN
   GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[kernel_image]]);;

(* ------------------------------------------------------------------------- *)
(* Torsion in the kernel and divisibility of the glued Pic0                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_KERNEL_TORSION_CARD = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) m.
     algebraically_closed_field k /\ field_extension (k,l) h /\
     curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
     FINITE gs /\
     (!s. s IN gs
          ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
     (!s. s IN gs
          ==> curve_place_degree (k,l) h (FST s) = 1 /\
              curve_place_degree (k,l) h (SND s) = 1) /\
     ~(ring_of_num k m = ring_0 k)
     ==> {x | x IN group_kernel
                    (curve_glued_pic0 (k,l) h gs,
                     prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h))
                    (curve_glued_to_pic0_pair (k,l) h gs) /\
              group_pow (curve_glued_pic0 (k,l) h gs) x m =
              group_id (curve_glued_pic0 (k,l) h gs)}
         HAS_SIZE m EXP (CARD gs - 1)`,
  let units_carrier = prove
   (`!(k:A ring) (gs:C->bool) u.
        u IN group_carrier (product_group gs (\s. unit_group k)) <=>
        (!s. s IN gs ==> ring_unit k (u s)) /\ (!s. ~(s IN gs) ==> u s = ARB)`,
    REWRITE_TAC[PRODUCT_GROUP; cartesian_product; EXTENSIONAL; UNIT_GROUP;
                IN_ELIM_THM] THEN MESON_TAC[]) in
  let node_unit_hom = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> group_homomorphism
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k),
              curve_glued_pic0 (k,l) h gs)
             (curve_glued_node_unit (k,l) h gs)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_glued_node_unit (k,l) (h:A->B) gs =
      right_coset
       (subgroup_generated (curve_gluing_group (k,l) h gs)
                           (curve_glued_admissible (k,l) h gs))
       (curve_glued_principal (k,l) h gs INTER
        curve_glued_admissible (k,l) h gs) o
      (\u. (frag_0:(B->bool)frag,frag_0:(B->bool)frag,u))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; curve_glued_node_unit;
                  RIGHT_COSET_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[curve_glued_pic0] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `subgroup_generated (curve_gluing_group (k,l) (h:A->B) gs)
                         (curve_glued_admissible (k,l) h gs)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ; cgp_admissible_subgroup]
       THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; cgp_gluing_ops;
                  FRAG_MODULE `!x:C frag. frag_add frag_0 x = x`;
                  curve_glued_admissible; IN_ELIM_THM;
                  DEST_FRAG_0; CURVE_DIVISOR_DEGREE_0; FST; SND] THEN
      REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP;
                  IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
      SIMP_TAC[PRODUCT_GROUP; UNIT_GROUP; IN_ELIM_THM];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN
      MATCH_MP_TAC cgp_principal_admissible_subgroup THEN
      ASM_REWRITE_TAC[]]) in
  let mu_norm_count = prove
   (`!(k:A ring) (gs:C->bool) s0 m.
        field k /\ FINITE gs /\ s0 IN gs /\ ~(m = 0) /\
        {x | x IN ring_carrier k /\ ring_pow k x m = ring_1 k} HAS_SIZE m
        ==> {u | u IN group_carrier (product_group gs (\s. unit_group k)) /\
                 (!s. s IN gs ==> ring_pow k (u s) m = ring_1 k) /\
                 u s0 = ring_1 k} HAS_SIZE m EXP (CARD gs - 1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier k /\ ring_pow k x m = ring_1 k ==> ring_unit k x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `ring_pow k (x:A) (m - 1)` THEN ASM_SIMP_TAC[RING_POW] THEN
      UNDISCH_TAC `ring_pow k (x:A) m = ring_1 k` THEN
      SUBGOAL_THEN `m = SUC(m - 1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
      THENL [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]];
      ALL_TAC] THEN
    MATCH_MP_TAC (INST_TYPE [`:C->A`,`:A`; `:C->A`,`:B`] BIJECTIONS_HAS_SIZE)
      THEN
    MAP_EVERY EXISTS_TAC
     [`{f | (!x. x IN gs DELETE (s0:C)
                 ==> f x IN {x | x IN ring_carrier k /\
                                 ring_pow k x m = ring_1 (k:A ring)}) /\
            (!x. ~(x IN gs DELETE s0) ==> f x = (ARB:A))}`;
      `\v:C->A. RESTRICTION gs (\s. if s = s0 then ring_1 k else v s)`;
      `RESTRICTION (gs DELETE (s0:C)):(C->A)->C->A`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; PRODUCT_GROUP; UNIT_GROUP; cartesian_product;
                  EXTENSIONAL; RESTRICTION; IN_DELETE; FUN_EQ_THM] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_SMT_TAC[RING_UNIT_1; RING_POW_ONE; RING_1];
      REWRITE_TAC[IN_ELIM_THM; PRODUCT_GROUP; UNIT_GROUP; cartesian_product;
                  EXTENSIONAL; RESTRICTION; IN_DELETE; FUN_EQ_THM] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_SMT_TAC[RING_UNIT_1; RING_POW_ONE; RING_1; ring_unit];
      MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE]]) in
  let torsion_image_count = prove
   (`!(k:A ring) (gs:C->bool) (G:D group) f s0 m.
        field k /\ FINITE gs /\ s0 IN gs /\ ~(m = 0) /\
        {x | x IN ring_carrier k /\ ring_pow k x m = ring_1 k} HAS_SIZE m /\
        group_homomorphism (product_group gs (\s. unit_group k),G) f /\
        (!u. u IN group_carrier (product_group gs (\s. unit_group k))
             ==> (f u = group_id G <=>
                  ?c. ring_unit k c /\ u = RESTRICTION gs (\s. c)))
        ==> {x | x IN IMAGE f (group_carrier
                                (product_group gs (\s. unit_group k))) /\
                 group_pow G x m = group_id G}
            HAS_SIZE m EXP (CARD gs - 1)`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(LABEL_TAC "EQ") THEN
    SUBGOAL_THEN
     `!(u:C->A) n s. s IN gs
         ==> group_pow (product_group gs (\s. unit_group k)) u n s =
             ring_pow k (u s) n`
    (LABEL_TAC "U2") THENL
     [SIMP_TAC[GROUP_POW_PRODUCT_GROUP; UNIT_GROUP_POW; RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(u:C->A) v s. s IN gs
         ==> group_div (product_group gs (\s. unit_group k)) u v s =
             ring_mul k (u s) (ring_inv k (v s))`
    (LABEL_TAC "U3") THENL
     [SIMP_TAC[group_div; PRODUCT_GROUP; UNIT_GROUP; RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:A. ring_unit k c
            ==> RESTRICTION gs (\s:C. c) IN
                group_carrier (product_group gs (\s. unit_group k)) /\
                (f:(C->A)->D) (RESTRICTION gs (\s:C. c)) = group_id (G:D
                  group)`
    (LABEL_TAC "D1") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[units_carrier; RESTRICTION];
        DISCH_TAC THEN ASM_SIMP_TAC[] THEN EXISTS_TAC `c:A` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC
     `M0 = {u:C->A | u IN group_carrier (product_group gs (\s. unit_group k))
       /\
                     (!s. s IN gs ==> ring_pow k (u s) m = ring_1 k) /\
                     u s0 = ring_1 k}` THEN
    SUBGOAL_THEN
     `!x:A. ring_unit k x ==> x IN ring_carrier k` (LABEL_TAC "UC") THENL
     [SIMP_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:C->A. u IN group_carrier (product_group gs (\s:C. unit_group (k:A
       ring))) ==> f u IN group_carrier (G:D group)`
    (LABEL_TAC "FC") THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE])
       THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN IMAGE f (group_carrier (product_group gs (\s:C. unit_group (k:A
       ring)))) /\
           group_pow G x m = group_id (G:D group)} = IMAGE f M0`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `x:D` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `u:C->A` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
        SUBGOAL_THEN `f(group_pow (product_group gs (\s:C. unit_group (k:A
          ring))) u m):D = group_id G` MP_TAC THENL
         [MP_TAC(ISPECL [`product_group gs (\s:C. unit_group (k:A ring))`; `G:D
           group`;
                          `f:(C->A)->D`] GROUP_HOMOMORPHISM_POW) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o SPECL [`u:C->A`; `m:num`]) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `?c:A. ring_unit k c /\ group_pow (product_group gs (\s:C.
          unit_group (k:A ring))) (u:C->A) m = RESTRICTION gs (\s:C. c)`
        (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THENL
         [USE_THEN "EQ" (MP_TAC o SPEC `group_pow (product_group gs (\s:C.
           unit_group (k:A ring))) (u:C->A) m`) THEN
          ANTS_TAC THENL [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM
            ACCEPT_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `!s:C. s IN gs ==> ring_pow k ((u:C->A) s) m = c`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN REMOVE_THEN "U2" (fun th ->
            ASM_SIMP_TAC[GSYM th]) THEN ASM_REWRITE_TAC[RESTRICTION];
          ALL_TAC] THEN
        SUBGOAL_THEN `!s:C. s IN gs ==> ring_unit k ((u:C->A) s) /\
                                        u s IN ring_carrier k`
        ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `gs:C->bool`; `u:C->A`]
            units_carrier) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_unit k ((u:C->A) s0)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        USE_THEN "D1" (MP_TAC o SPEC `(u:C->A) s0`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
        EXISTS_TAC `group_div (product_group gs (\s:C. unit_group (k:A ring)))
          u (RESTRICTION gs (\s:C. (u:C->A) s0))` THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`product_group gs (\s:C. unit_group (k:A ring))`; `G:D
           group`; `f:(C->A)->D`]
          GROUP_HOMOMORPHISM_DIV) THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o SPECL [`u:C->A`; `RESTRICTION gs (\s:C. (u:C->A)
            s0)`]) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          ASM_SIMP_TAC[group_div; GROUP_INV_ID; GROUP_MUL_RID];
          ALL_TAC] THEN
        EXPAND_TAC "M0" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[GROUP_DIV; RESTRICTION] THEN
        ASM_SIMP_TAC[RING_MUL_RINV_EQ; RING_MUL_POW; RING_INV; RING_POW_INV;
                     RING_POW] THEN
        SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL_RINV_EQ; RING_MUL_POW; RING_INV; RING_POW_INV];
        DISCH_THEN(X_CHOOSE_THEN `w:C->A` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM SUBST1_TAC THEN
        SUBGOAL_THEN `(w:C->A) IN group_carrier (product_group gs (\s:C.
          unit_group (k:A ring))) /\
                      (!s. s IN gs ==> ring_pow k (w s) m = ring_1 k)`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `(w:C->A) IN M0` THEN EXPAND_TAC "M0" THEN
          SIMP_TAC[IN_ELIM_THM];
          ALL_TAC] THEN
        CONJ_TAC THENL [EXISTS_TAC `w:C->A` THEN ASM_REWRITE_TAC[]; ALL_TAC]
          THEN
        SUBGOAL_THEN `group_pow (product_group gs (\s:C. unit_group (k:A
          ring))) w m = RESTRICTION gs (\s:C. ring_1 k:A)`
        ASSUME_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `s:C` THEN
          COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
          SUBGOAL_THEN `group_pow (product_group gs (\s:C. unit_group (k:A
            ring))) (w:C->A) m IN group_carrier (product_group gs (\s:C.
              unit_group (k:A ring)))`
          MP_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
          REWRITE_TAC[units_carrier] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`product_group gs (\s:C. unit_group (k:A ring))`; `G:D
          group`; `f:(C->A)->D`]
          GROUP_HOMOMORPHISM_POW) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`w:C->A`; `m:num`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "D1" (MP_TAC o SPEC `ring_1 k:A`) THEN
        ANTS_TAC THENL [REWRITE_TAC[RING_UNIT_1]; SIMP_TAC[]]];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "M0" THEN MATCH_MP_TAC mu_norm_count THEN
      ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "M0" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`w1:C->A`; `w2:C->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `f(group_div (product_group gs (\s:C. unit_group (k:A ring)))
      w1 w2):D = group_id G` MP_TAC THENL
     [MP_TAC(ISPECL [`product_group gs (\s:C. unit_group (k:A ring))`; `G:D
       group`; `f:(C->A)->D`]
          GROUP_HOMOMORPHISM_DIV) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`w1:C->A`; `w2:C->A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
        SUBGOAL_THEN `?c:A. ring_unit k c /\ group_div (product_group gs (\s:C.
          unit_group (k:A ring))) (w1:C->A) w2 = RESTRICTION gs (\s:C. c)`
        (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THENL
         [USE_THEN "EQ" (MP_TAC o SPEC `group_div (product_group gs (\s:C.
           unit_group (k:A ring))) (w1:C->A) w2`) THEN
          ANTS_TAC THENL [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM
            ACCEPT_TAC;
          ALL_TAC] THEN
    SUBGOAL_THEN `c = ring_1 (k:A ring)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o C AP_THM `s0:C`) THEN
      ASM_SIMP_TAC[RESTRICTION; RING_INV_1; RING_MUL_LID; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_div (product_group gs (\s:C. unit_group (k:A ring)))
      (w1:C->A) w2 = group_id (product_group gs (\s:C. unit_group (k:A ring)))`
        MP_TAC THENL
     [ASM_REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
                CURVE_GLUED_TO_PIC0_PAIR_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[group_image] THEN
  SUBGOAL_THEN `~(m:num = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k m = ring_0 (k:A ring))` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier k /\ ring_pow k x m = ring_1 (k:A ring)}
    HAS_SIZE m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `gs:(B->bool)#(B->bool)->bool = {}` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[CARD_CLAUSES; SUB_0; EXP] THEN
    SUBGOAL_THEN
     `IMAGE (curve_glued_node_unit (k,l) (h:A->B) {})
        (group_carrier
          (product_group {} (\s:(B->bool)#(B->bool). unit_group k))) =
      {group_id (curve_glued_pic0 (k,l) h {})}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(!x:C. x IN s ==> (f:C->D) x = a) /\ (?x. x IN s)
        ==> IMAGE f s = {a}`) THEN
      CONJ_TAC THENL [ALL_TAC; MESON_TAC[GROUP_ID]] THEN
      X_GEN_TAC `u:(B->bool)#(B->bool)->A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CURVE_GLUED_NODE_UNIT_EQ_ID; FINITE_EMPTY; NOT_IN_EMPTY]
        THEN
      EXISTS_TAC `ring_1 k:A` THEN REWRITE_TAC[RING_UNIT_1] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [units_carrier]) THEN
      REWRITE_TAC[NOT_IN_EMPTY; FUN_EQ_THM; RESTRICTION];
      CONV_TAC HAS_SIZE_CONV THEN
      EXISTS_TAC `group_id (curve_glued_pic0 (k,l) (h:A->B) {})` THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
      GEN_TAC THEN EQ_TAC THEN SIMP_TAC[GROUP_POW_ID]];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP
     (SET_RULE `~(s:C->bool = {}) ==> ?x. x IN s`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `s0:(B->bool)#(B->bool)`) THEN
    MATCH_MP_TAC torsion_image_count THEN
    EXISTS_TAC `s0:(B->bool)#(B->bool)` THEN
    ASM_SIMP_TAC[node_unit_hom; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 CURVE_GLUED_NODE_UNIT_EQ_ID]]);;

let CURVE_GLUED_PIC0_DIVISIBLE = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) n.
     algebraically_closed_field k /\ field_extension (k,l) h /\
     curve_has_principal_divisors (k,l) h /\ FINITE gs /\
     (!s. s IN gs
          ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
     (!s. s IN gs
          ==> curve_place_degree (k,l) h (FST s) = 1 /\
              curve_place_degree (k,l) h (SND s) = 1) /\
     ~(n = 0) /\
     (!c. c IN group_carrier (curve_pic0 (k,l) h)
          ==> ?c'. c' IN group_carrier (curve_pic0 (k,l) h) /\
                   group_pow (curve_pic0 (k,l) h) c' n = c)
     ==> !g. g IN group_carrier (curve_glued_pic0 (k,l) h gs)
             ==> ?g'. g' IN group_carrier (curve_glued_pic0 (k,l) h gs) /\
                      group_pow (curve_glued_pic0 (k,l) h gs) g' n = g`,
  let units_carrier = prove
   (`!(k:A ring) (gs:C->bool) u.
        u IN group_carrier (product_group gs (\s. unit_group k)) <=>
        (!s. s IN gs ==> ring_unit k (u s)) /\ (!s. ~(s IN gs) ==> u s = ARB)`,
    REWRITE_TAC[PRODUCT_GROUP; cartesian_product; EXTENSIONAL; UNIT_GROUP;
                IN_ELIM_THM] THEN MESON_TAC[]) in
  let node_unit_hom = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> group_homomorphism
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k),
              curve_glued_pic0 (k,l) h gs)
             (curve_glued_node_unit (k,l) h gs)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_glued_node_unit (k,l) (h:A->B) gs =
      right_coset
       (subgroup_generated (curve_gluing_group (k,l) h gs)
                           (curve_glued_admissible (k,l) h gs))
       (curve_glued_principal (k,l) h gs INTER
        curve_glued_admissible (k,l) h gs) o
      (\u. (frag_0:(B->bool)frag,frag_0:(B->bool)frag,u))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; curve_glued_node_unit;
                  RIGHT_COSET_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[curve_glued_pic0] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `subgroup_generated (curve_gluing_group (k,l) (h:A->B) gs)
                         (curve_glued_admissible (k,l) h gs)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ; cgp_admissible_subgroup]
       THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; cgp_gluing_ops;
                  FRAG_MODULE `!x:C frag. frag_add frag_0 x = x`;
                  curve_glued_admissible; IN_ELIM_THM;
                  DEST_FRAG_0; CURVE_DIVISOR_DEGREE_0; FST; SND] THEN
      REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP;
                  IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
      SIMP_TAC[PRODUCT_GROUP; UNIT_GROUP; IN_ELIM_THM];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN
      MATCH_MP_TAC cgp_principal_admissible_subgroup THEN
      ASM_REWRITE_TAC[]]) in
  let to_pair_hom = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        FINITE gs /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> group_homomorphism
             (curve_glued_pic0 (k,l) h gs,
              prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h))
             (curve_glued_to_pic0_pair (k,l) h gs)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`]
                    CURVE_GLUED_TO_PIC0_PAIR_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`] cgp_pic0_carrier) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)` THEN
    DISCH_TAC THEN
    X_GEN_TAC `y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`]
                  cgp_principal_admissible_subgroup) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`]
                  cgp_admissible_subgroup) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul (curve_gluing_group (k,l) (h:A->B) gs) x y IN
      curve_glued_admissible (k,l) h gs`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `curve_glued_admissible (k,l) (h:A->B) gs subgroup_of
        curve_gluing_group (k,l) h gs` THEN
      REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (curve_glued_pic0 (k,l) (h:A->B) gs)
        (right_coset (curve_gluing_group (k,l) h gs)
          (curve_glued_principal (k,l) h gs INTER
           curve_glued_admissible (k,l) h gs) x)
        (right_coset (curve_gluing_group (k,l) h gs)
          (curve_glued_principal (k,l) h gs INTER
           curve_glued_admissible (k,l) h gs) y) =
      right_coset (curve_gluing_group (k,l) h gs)
          (curve_glued_principal (k,l) h gs INTER
           curve_glued_admissible (k,l) h gs)
          (group_mul (curve_gluing_group (k,l) h gs) x y)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated (curve_gluing_group (k,l) (h:A->B) gs)
                            (curve_glued_admissible (k,l) h gs)`;
        `curve_glued_principal (k,l) (h:A->B) gs INTER
         curve_glued_admissible (k,l) h gs`;
        `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`;
        `y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`]
       QUOTIENT_GROUP_MUL) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   RIGHT_COSET_SUBGROUP_GENERATED; curve_glued_pic0] THEN
      REWRITE_TAC[SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN curve_glued_admissible (k,l) (h:A->B) gs
          ==> FST z IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
              FST(SND z) IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
              curve_divisor_degree (k,l) h (FST z) = &0 /\
              curve_divisor_degree (k,l) h (FST(SND z)) = &0`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; curve_glued_admissible; IN_ELIM_THM;
                  curve_gluing_group; PROD_GROUP; IN_CROSS; FST; SND] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[cgp_to_pair_mk] THEN
    REWRITE_TAC[PROD_GROUP] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[cgp_gluing_ops; FST; SND; PAIR_EQ] THEN
    ASM_SIMP_TAC[CURVE_PIC0_MUL]) in
  let units_nth_root = prove
   (`!(k:A ring) (gs:C->bool) u n.
        algebraically_closed_field k /\ ~(n = 0) /\
        u IN group_carrier (product_group gs (\s. unit_group k))
        ==> ?v. v IN group_carrier (product_group gs (\s. unit_group k)) /\
                group_pow (product_group gs (\s. unit_group k)) v n = u`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!s. s IN gs ==> ?d. ring_unit k d /\ ring_pow k d n = (u:C->A) s`
    MP_TAC THENL
     [X_GEN_TAC `s:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit k ((u:C->A) s)` ASSUME_TAC THENL
       [UNDISCH_TAC
         `(u:C->A) IN group_carrier (product_group gs (\s. unit_group k))` THEN
        REWRITE_TAC[units_carrier] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `(u:C->A) s`; `n:num`]
                    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `d:A`; `n:num`] RING_UNIT_POW_EQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `w:C->A`) THEN
    EXISTS_TAC `RESTRICTION gs (w:C->A)` THEN CONJ_TAC THENL
     [REWRITE_TAC[units_carrier; RESTRICTION] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_POW_PRODUCT_GROUP; FUN_EQ_THM; RESTRICTION;
                UNIT_GROUP_POW] THEN
    X_GEN_TAC `s:C` THEN ASM_CASES_TAC `(s:C) IN gs` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[units_carrier]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (curve_glued_pic0 (k,l) h gs,
      prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) (h:A->B)))
     (curve_glued_to_pic0_pair (k,l) h gs)` (LABEL_TAC "TP") THENL
   [MATCH_MP_TAC to_pair_hom THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (product_group gs (\s:(B->bool)#(B->bool). unit_group k),
      curve_glued_pic0 (k,l) (h:A->B) gs)
     (curve_glued_node_unit (k,l) h gs)` (LABEL_TAC "NU") THENL
   [MATCH_MP_TAC node_unit_hom THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (curve_glued_pic0 (k,l) (h:A->B) gs)
        ==> curve_glued_to_pic0_pair (k,l) h gs x IN
            group_carrier
             (prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h))`
  ASSUME_TAC THENL
   [USE_THEN "TP" (MP_TAC o
      REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier
              (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
        ==> curve_glued_node_unit (k,l) (h:A->B) gs u IN
            group_carrier (curve_glued_pic0 (k,l) h gs)`
  ASSUME_TAC THENL
   [USE_THEN "NU" (MP_TAC o
      REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (curve_glued_pic0 (k,l) (h:A->B) gs)`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_glued_pic0] THEN MATCH_MP_TAC ABELIAN_QUOTIENT_GROUP THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
      SIMP_TAC[curve_gluing_group; ABELIAN_PROD_GROUP; ABELIAN_PRODUCT_GROUP;
               ABELIAN_FREE_ABELIAN_GROUP; ABELIAN_UNIT_GROUP];
      MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
      MATCH_MP_TAC cgp_principal_admissible_subgroup THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN group_carrier
              (prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) (h:A->B)))
        ==> ?q. q IN group_carrier
                      (prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h)) /\
                group_pow
                 (prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h)) q n =
                p`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`a:(B->bool)frag->bool`; `b:(B->bool)frag->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `?a'. a' IN group_carrier (curve_pic0 (k,l) (h:A->B)) /\
           group_pow (curve_pic0 (k,l) h) a' n = a`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?b'. b' IN group_carrier (curve_pic0 (k,l) (h:A->B)) /\
           group_pow (curve_pic0 (k,l) h) b' n = b`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`a':(B->bool)frag->bool`; `b':(B->bool)frag->bool`] THEN
    ASM_SIMP_TAC[GROUP_POW_PROD_GROUP; PAIR_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `curve_glued_to_pic0_pair (k,l) (h:A->B) gs g`) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B->bool)frag->bool)#((B->bool)frag->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
                CURVE_GLUED_TO_PIC0_PAIR_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC
    `q:((B->bool)frag->bool)#((B->bool)frag->bool)`) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g1:((B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))->bool`
   STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `group_div (curve_glued_pic0 (k,l) h gs) g
      (group_pow (curve_glued_pic0 (k,l) h gs) g1 n) IN
    group_kernel
     (curve_glued_pic0 (k,l) h gs,
      prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) (h:A->B)))
     (curve_glued_to_pic0_pair (k,l) h gs)`
  MP_TAC THENL
   [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_POW] THEN
    USE_THEN "TP" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th;
                   MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_POW;
                   GROUP_DIV_REFL]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
                CURVE_GLUED_TO_PIC0_PAIR_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(B->bool)#(B->bool)->A`
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `gs:(B->bool)#(B->bool)->bool`;
                 `u:(B->bool)#(B->bool)->A`; `n:num`]
                units_nth_root) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(B->bool)#(B->bool)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `group_mul (curve_glued_pic0 (k,l) (h:A->B) gs)
      (curve_glued_node_unit (k,l) h gs v) g1` THEN
  ASM_SIMP_TAC[GROUP_MUL; ABELIAN_GROUP_MUL_POW] THEN
  USE_THEN "NU" (fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
  ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
               GROUP_MUL_RID; GROUP_INV; GROUP_POW]);;

let CURVE_GLUED_NODE_UNIT_CHAR_POW_EQ_ID = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) p n z.
     algebraically_closed_field k /\ field_extension (k,l) h /\
     prime p /\ ring_char k = p /\
     curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
     FINITE gs /\
     (!s. s IN gs
          ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
     z IN group_image
           (product_group gs (\s:(B->bool)#(B->bool). unit_group k),
            curve_glued_pic0 (k,l) h gs)
           (curve_glued_node_unit (k,l) h gs) /\
     group_pow (curve_glued_pic0 (k,l) h gs) z (p EXP n) =
     group_id (curve_glued_pic0 (k,l) h gs)
     ==> z = group_id (curve_glued_pic0 (k,l) h gs)`,
  let units_carrier = prove
   (`!(k:A ring) (gs:C->bool) u.
        u IN group_carrier (product_group gs (\s. unit_group k)) <=>
        (!s. s IN gs ==> ring_unit k (u s)) /\ (!s. ~(s IN gs) ==> u s = ARB)`,
    REWRITE_TAC[PRODUCT_GROUP; cartesian_product; EXTENSIONAL; UNIT_GROUP;
                IN_ELIM_THM] THEN MESON_TAC[]) in
  let node_unit_hom = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> group_homomorphism
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k),
              curve_glued_pic0 (k,l) h gs)
             (curve_glued_node_unit (k,l) h gs)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_glued_node_unit (k,l) (h:A->B) gs =
      right_coset
       (subgroup_generated (curve_gluing_group (k,l) h gs)
                           (curve_glued_admissible (k,l) h gs))
       (curve_glued_principal (k,l) h gs INTER
        curve_glued_admissible (k,l) h gs) o
      (\u. (frag_0:(B->bool)frag,frag_0:(B->bool)frag,u))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; curve_glued_node_unit;
                  RIGHT_COSET_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[curve_glued_pic0] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `subgroup_generated (curve_gluing_group (k,l) (h:A->B) gs)
                         (curve_glued_admissible (k,l) h gs)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ; cgp_admissible_subgroup]
       THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; cgp_gluing_ops;
                  FRAG_MODULE `!x:C frag. frag_add frag_0 x = x`;
                  curve_glued_admissible; IN_ELIM_THM;
                  DEST_FRAG_0; CURVE_DIVISOR_DEGREE_0; FST; SND] THEN
      REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP;
                  IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
      SIMP_TAC[PRODUCT_GROUP; UNIT_GROUP; IN_ELIM_THM];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN
      MATCH_MP_TAC cgp_principal_admissible_subgroup THEN
      ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[group_image; IN_IMAGE] THEN
  REWRITE_TAC[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]
    THEN
  X_GEN_TAC `u:(B->bool)#(B->bool)->A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraically_closed_field]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`] node_unit_hom) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `!s. s IN gs ==> ring_unit k ((u:(B->bool)#(B->bool)->A) s)`
  ASSUME_TAC THENL [ASM_SMT_TAC[units_carrier]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`;
                 `group_pow (product_group gs
                     (\s:(B->bool)#(B->bool). unit_group k))
                    (u:(B->bool)#(B->bool)->A) (ring_char k EXP n)`]
                CURVE_GLUED_NODE_UNIT_EQ_ID) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!s. s IN gs
        ==> ring_pow k ((u:(B->bool)#(B->bool)->A) s) (ring_char k EXP n) = c`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `s:(B->bool)#(B->bool)`) THEN
    ASM_REWRITE_TAC[GROUP_POW_PRODUCT_GROUP; RESTRICTION; UNIT_GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `ring_char (k:A ring) EXP n`]
                ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; EXP_EQ_0; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit k (d:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `d:A`; `ring_char (k:A ring) EXP n`]
                  RING_UNIT_POW_EQ) THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN gs ==> (u:(B->bool)#(B->bool)->A) s = d`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`] RING_MONOMORPHISM_FROBENIUS_ITERATE)
      THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `u = RESTRICTION gs (\s:(B->bool)#(B->bool). d:A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `s:(B->bool)#(B->bool)` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[units_carrier];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`;
                 `RESTRICTION gs (\s:(B->bool)#(B->bool). d:A)`]
                CURVE_GLUED_NODE_UNIT_EQ_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[units_carrier; RESTRICTION] THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[]);;

let CURVE_GLUED_KERNEL_CHAR_POW_EQ_ID = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) p n x.
     algebraically_closed_field k /\ field_extension (k,l) h /\
     curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
     FINITE gs /\
     (!s. s IN gs
          ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
     (!s. s IN gs
          ==> curve_place_degree (k,l) h (FST s) = 1 /\
              curve_place_degree (k,l) h (SND s) = 1) /\
     prime p /\ ring_char k = p /\
     x IN group_carrier (curve_glued_pic0 (k,l) h gs) /\
     group_pow (curve_glued_pic0 (k,l) h gs) x (p EXP n) =
     group_id (curve_glued_pic0 (k,l) h gs) /\
     curve_glued_to_pic0_pair (k,l) h gs x =
     group_id (prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h))
     ==> x = group_id (curve_glued_pic0 (k,l) h gs)`,

  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CURVE_GLUED_NODE_UNIT_CHAR_POW_EQ_ID THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
                CURVE_GLUED_TO_PIC0_PAIR_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM]);;

let CURVE_GLUED_PIC0_GENERATED_BY_PLACE_DIFFERENCES = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) t0 t1.
     field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
     FINITE gs /\
     (!s. s IN gs
          ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
     (!s s'. s IN gs /\ s' IN gs /\ SND s = SND s' ==> s = s') /\
     (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
     (!ps c. FINITE ps /\
             (!w. w IN ps ==> curve_place (k,l) h w /\ ring_unit k (c w))
             ==> ?g. g IN ring_carrier l /\
                     !w. w IN ps
                         ==> g IN w /\
                             (h(c w) = g \/
                              ~(ring_inv l (ring_sub l (h(c w)) g) IN w))) /\
     FINITE t0 /\ FINITE t1
     ==> group_carrier
          (subgroup_generated (curve_glued_pic0 (k,l) h gs)
            (IMAGE (right_coset (curve_gluing_group (k,l) h gs)
                     (curve_glued_principal (k,l) h gs INTER
                      curve_glued_admissible (k,l) h gs))
              {x | x IN curve_glued_admissible (k,l) h gs /\
                   ?p q. curve_place (k,l) h p /\ curve_place (k,l) h q /\
                         (~(p IN t0) /\ ~(q IN t0) /\
                          FST x = frag_sub (frag_of p) (frag_of q) /\
                          FST(SND x) = frag_0 \/
                          ~(p IN t1) /\ ~(q IN t1) /\
                          FST x = frag_0 /\
                          FST(SND x) = frag_sub (frag_of p) (frag_of q)) /\
                         SND(SND x) =
                         group_id(product_group gs
                                   (\s:(B->bool)#(B->bool). unit_group k))})) =
         group_carrier (curve_glued_pic0 (k,l) h gs)`,
  let glued_mk_hom = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
       field_extension (k,l) h /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
       ==> group_homomorphism
            (subgroup_generated (curve_gluing_group (k,l) h gs)
                                (curve_glued_admissible (k,l) h gs),
             curve_glued_pic0 (k,l) h gs)
            (right_coset (curve_gluing_group (k,l) h gs)
              (curve_glued_principal (k,l) h gs INTER
               curve_glued_admissible (k,l) h gs))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[curve_glued_pic0] THEN
    SUBGOAL_THEN
     `right_coset (curve_gluing_group (k,l) (h:A->B) gs)
        (curve_glued_principal (k,l) h gs INTER
         curve_glued_admissible (k,l) h gs) =
      right_coset (subgroup_generated (curve_gluing_group (k,l) h gs)
                                      (curve_glued_admissible (k,l) h gs))
        (curve_glued_principal (k,l) h gs INTER
         curve_glued_admissible (k,l) h gs)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RIGHT_COSET_SUBGROUP_GENERATED]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN
    MATCH_MP_TAC cgp_principal_admissible_subgroup THEN ASM_REWRITE_TAC[]) in
  let glued_fst_adm = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) d q0 c.
       (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
       curve_place (k,l) h q0 /\
       frag_support d SUBSET {w | curve_place (k,l) h w} /\
       (!s. s IN gs ==> ~(FST s IN frag_support d)) /\
       q0 IN frag_support d /\ frag_support c SUBSET frag_support d
       ==> (frag_sub c (frag_cmul (curve_divisor_degree (k,l) h c)
                                  (frag_of q0)),
            frag_0:(B->bool)frag,
            RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)) IN
           curve_glued_admissible (k,l) h gs`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST; SND;
                DEST_FRAG_0; CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_SUB;
                CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF;
                FRAG_SUPPORT_0; EMPTY_SUBSET; PRODUCT_GROUP; UNIT_GROUP;
                RESTRICTION_IN_CARTESIAN_PRODUCT; RING_UNIT_1] THEN
    ASM_SIMP_TAC[INT_MUL_RID; INT_SUB_REFL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:(B->bool)frag`;
        `frag_cmul (curve_divisor_degree (k,l) (h:A->B) c)
                   (frag_of (q0:B->bool))`] FRAG_SUPPORT_SUB) THEN
      MP_TAC(ISPECL [`curve_divisor_degree (k,l) (h:A->B) c`;
                     `frag_of (q0:B->bool)`] FRAG_SUPPORT_CMUL) THEN
      REWRITE_TAC[FRAG_SUPPORT_OF] THEN ASM SET_TAC[];
      X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(FST(s:(B->bool)#(B->bool)) IN frag_support d)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(FST(s:(B->bool)#(B->bool)) IN frag_support c) /\
                    ~(FST s = q0) /\ ~(q0 = FST s)` MP_TAC THENL
       [REPEAT CONJ_TAC THENL
         [UNDISCH_TAC `frag_support c SUBSET frag_support (d:(B->bool)frag)`
           THEN
          UNDISCH_TAC `~(FST(s:(B->bool)#(B->bool)) IN frag_support d)` THEN
          SET_TAC[];
          DISCH_TAC THEN
          UNDISCH_TAC `~(FST(s:(B->bool)#(B->bool)) IN frag_support d)` THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN(ASSUME_TAC o SYM) THEN
          UNDISCH_TAC `~(FST(s:(B->bool)#(B->bool)) IN frag_support d)` THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM; DEST_FRAG_SUB; DEST_FRAG_CMUL;
                  DEST_FRAG_OF] THEN
      SIMP_TAC[] THEN INT_ARITH_TAC]) in
  let glued_fst = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) t0 hs d.
       field_extension (k,l) h /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
       hs subgroup_of curve_glued_pic0 (k,l) h gs /\
       (!p q. curve_place (k,l) h p /\ curve_place (k,l) h q /\
              ~(p IN t0) /\ ~(q IN t0) /\
              ~(p IN IMAGE FST gs) /\ ~(q IN IMAGE FST gs)
              ==> right_coset (curve_gluing_group (k,l) h gs)
                   (curve_glued_principal (k,l) h gs INTER
                    curve_glued_admissible (k,l) h gs)
                   (frag_sub (frag_of p) (frag_of q),frag_0,
                    RESTRICTION gs (\s. ring_1 k)) IN hs) /\
       d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h d = &0 /\
       (!v. v IN frag_support d ==> ~(v IN t0) /\ ~(v IN IMAGE FST gs))
       ==> right_coset (curve_gluing_group (k,l) h gs)
            (curve_glued_principal (k,l) h gs INTER
             curve_glued_admissible (k,l) h gs)
            (d,frag_0,RESTRICTION gs (\s. ring_1 k)) IN hs`,
    REPEAT GEN_TAC THEN INTRO_TAC "fe gsp deg1 sub gen dc dd supp0" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_binary "subgroup_of" (concl th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`] glued_mk_hom) THEN
    ASM_REWRITE_TAC[group_homomorphism] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; cgp_admissible_subgroup] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `d:(B->bool)frag = frag_0` THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(frag_0:(B->bool)frag,frag_0:(B->bool)frag,
                     RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring)))
                       =
                    group_id (curve_gluing_group (k,l) (h:A->B) gs)`
        SUBST1_TAC THENL [REWRITE_TAC[cgp_gluing_ops]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `frag_support d SUBSET {w | curve_place (k,l) (h:A->B) w}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `d IN group_carrier(free_abelian_group
                     {w | curve_place (k,l) (h:A->B) w})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `?q0:B->bool. q0 IN frag_support d` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FRAG_SUPPORT_EQ_EMPTY; MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) q0` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!v. v IN frag_support d
                      ==> curve_place (k,l) (h:A->B) v /\ ~(v IN t0) /\
                          ~(v IN IMAGE FST (gs:(B->bool)#(B->bool)->bool))`
    (LABEL_TAC "supp") THENL
     [USE_THEN "dc" MP_TAC THEN USE_THEN "supp0" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. frag_support c SUBSET frag_support d
          ==> (frag_sub c (frag_cmul (curve_divisor_degree (k,l) (h:A->B) c)
                                     (frag_of q0)),
               frag_0:(B->bool)frag,
               RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)) IN
              curve_glued_admissible (k,l) h gs`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:(B->bool)frag` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`; `d:(B->bool)frag`;
                     `q0:B->bool`; `c:(B->bool)frag`] glued_fst_adm) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      USE_THEN "supp" (MP_TAC o SPEC `FST(s:(B->bool)#(B->bool))`) THEN
      UNDISCH_TAC `(s:(B->bool)#(B->bool)) IN gs` THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN curve_glued_admissible (k,l) (h:A->B) gs
                      ==> group_inv (curve_gluing_group (k,l) h gs) x IN
                          curve_glued_admissible (k,l) h gs`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`] cgp_admissible_subgroup)
                       THEN
      SIMP_TAC[subgroup_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\c. frag_support c SUBSET frag_support d /\
           right_coset (curve_gluing_group (k,l) (h:A->B) gs)
            (curve_glued_principal (k,l) h gs INTER
             curve_glued_admissible (k,l) h gs)
            (frag_sub c (frag_cmul (curve_divisor_degree (k,l) h c)
                                   (frag_of q0)),
             frag_0:(B->bool)frag,
             RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)) IN hs`;
      `frag_support (d:(B->bool)frag)`] FRAG_INDUCTION) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET; CURVE_DIVISOR_DEGREE_0] THEN
        REWRITE_TAC[FRAG_MODULE
          `!x:(B->bool)frag. frag_sub frag_0 (frag_cmul (&0) x) = frag_0`] THEN
        SUBGOAL_THEN `(frag_0:(B->bool)frag,frag_0:(B->bool)frag,
                       RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A
                         ring))) =
                      group_id (curve_gluing_group (k,l) (h:A->B) gs)`
          SUBST1_TAC THENL [REWRITE_TAC[cgp_gluing_ops]; ALL_TAC] THEN
        ASM_REWRITE_TAC[];
        CONJ_TAC THENL [ALL_TAC; ALL_TAC] THENL
       [X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
        USE_THEN "supp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(a:B->bool) IN frag_support d`))) THEN
        USE_THEN "supp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(q0:B->bool) IN frag_support d`))) THEN
        SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) a = 1` ASSUME_TAC THENL
         [USE_THEN "deg1" (fun th -> ACCEPT_TAC(MATCH_MP th
            (ASSUME `curve_place (k,l) (h:A->B) a`)));
          ALL_TAC] THEN
        ASM_REWRITE_TAC[FRAG_SUPPORT_OF; CURVE_DIVISOR_DEGREE_OF; SING_SUBSET;
          FRAG_MODULE `!x:(B->bool)frag. frag_cmul (&1) x = x`] THEN
        USE_THEN "gen" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`c1:(B->bool)frag`; `c2:(B->bool)frag`] THEN
        STRIP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`c1:(B->bool)frag`; `c2:(B->bool)frag`]
            FRAG_SUPPORT_SUB) THEN
          UNDISCH_TAC `frag_support c1 SUBSET frag_support (d:(B->bool)frag)`
            THEN
          UNDISCH_TAC `frag_support c2 SUBSET frag_support (d:(B->bool)frag)`
            THEN
          SET_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(frag_sub (frag_sub c1 c2)
            (frag_cmul (curve_divisor_degree (k,l) (h:A->B) (frag_sub c1 c2))
                       (frag_of q0)),
           frag_0:(B->bool)frag,
           RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)) =
          group_mul (curve_gluing_group (k,l) h gs)
           (frag_sub c1 (frag_cmul (curve_divisor_degree (k,l) h c1)
                                   (frag_of q0)),
            frag_0,RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k))
           (group_inv (curve_gluing_group (k,l) h gs)
             (frag_sub c2 (frag_cmul (curve_divisor_degree (k,l) h c2)
                                     (frag_of q0)),
              frag_0,RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)))`
        SUBST1_TAC THENL
         [REWRITE_TAC[cgp_gluing_ops; FST; SND; PAIR_EQ;
                      CURVE_DIVISOR_DEGREE_SUB] THEN
          REPEAT CONJ_TAC THEN
          TRY(REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_SUB; DEST_FRAG_ADD;
                          DEST_FRAG_NEG; DEST_FRAG_CMUL; DEST_FRAG_0] THEN
              GEN_TAC THEN INT_ARITH_TAC) THEN
          TRY(REWRITE_TAC[FRAG_MODULE
                `frag_add frag_0 (frag_neg frag_0:(B->bool)frag) = frag_0`])
                  THEN
          TRY(REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN
              COND_CASES_TAC THEN ASM_SIMP_TAC[RING_INV_1; RING_MUL_LID;
                RING_1]);
          ALL_TAC] THEN
        ASM_SIMP_TAC[]]];
      DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
      ASM_REWRITE_TAC[SUBSET_REFL] THEN
      REWRITE_TAC[FRAG_MODULE
        `!x y:(B->bool)frag. frag_sub x (frag_cmul (&0) y) = x`]]) in
  let glued_snd_adm = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) d q0 c.
       (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
       curve_place (k,l) h q0 /\
       frag_support d SUBSET {w | curve_place (k,l) h w} /\
       (!s. s IN gs ==> ~(SND s IN frag_support d)) /\
       q0 IN frag_support d /\ frag_support c SUBSET frag_support d
       ==> (frag_0:(B->bool)frag,
            frag_sub c (frag_cmul (curve_divisor_degree (k,l) h c)
                                  (frag_of q0)),
            RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)) IN
           curve_glued_admissible (k,l) h gs`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST; SND;
                DEST_FRAG_0; CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_SUB;
                CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF;
                FRAG_SUPPORT_0; EMPTY_SUBSET; PRODUCT_GROUP; UNIT_GROUP;
                RESTRICTION_IN_CARTESIAN_PRODUCT; RING_UNIT_1] THEN
    ASM_SIMP_TAC[INT_MUL_RID; INT_SUB_REFL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:(B->bool)frag`;
        `frag_cmul (curve_divisor_degree (k,l) (h:A->B) c)
                   (frag_of (q0:B->bool))`] FRAG_SUPPORT_SUB) THEN
      MP_TAC(ISPECL [`curve_divisor_degree (k,l) (h:A->B) c`;
                     `frag_of (q0:B->bool)`] FRAG_SUPPORT_CMUL) THEN
      REWRITE_TAC[FRAG_SUPPORT_OF] THEN ASM SET_TAC[];
      X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(SND(s:(B->bool)#(B->bool)) IN frag_support d)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(SND(s:(B->bool)#(B->bool)) IN frag_support c) /\
                    ~(SND s = q0) /\ ~(q0 = SND s)` MP_TAC THENL
       [REPEAT CONJ_TAC THENL
         [UNDISCH_TAC `frag_support c SUBSET frag_support (d:(B->bool)frag)`
           THEN
          UNDISCH_TAC `~(SND(s:(B->bool)#(B->bool)) IN frag_support d)` THEN
          SET_TAC[];
          DISCH_TAC THEN
          UNDISCH_TAC `~(SND(s:(B->bool)#(B->bool)) IN frag_support d)` THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN(ASSUME_TAC o SYM) THEN
          UNDISCH_TAC `~(SND(s:(B->bool)#(B->bool)) IN frag_support d)` THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM; DEST_FRAG_SUB; DEST_FRAG_CMUL;
                  DEST_FRAG_OF] THEN
      SIMP_TAC[] THEN INT_ARITH_TAC]) in
  let glued_snd = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) t1 hs d.
       field_extension (k,l) h /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
       hs subgroup_of curve_glued_pic0 (k,l) h gs /\
       (!p q. curve_place (k,l) h p /\ curve_place (k,l) h q /\
              ~(p IN t1) /\ ~(q IN t1) /\
              ~(p IN IMAGE SND gs) /\ ~(q IN IMAGE SND gs)
              ==> right_coset (curve_gluing_group (k,l) h gs)
                   (curve_glued_principal (k,l) h gs INTER
                    curve_glued_admissible (k,l) h gs)
                   (frag_0,frag_sub (frag_of p) (frag_of q),
                    RESTRICTION gs (\s. ring_1 k)) IN hs) /\
       d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h d = &0 /\
       (!v. v IN frag_support d ==> ~(v IN t1) /\ ~(v IN IMAGE SND gs))
       ==> right_coset (curve_gluing_group (k,l) h gs)
            (curve_glued_principal (k,l) h gs INTER
             curve_glued_admissible (k,l) h gs)
            (frag_0,d,RESTRICTION gs (\s. ring_1 k)) IN hs`,
    REPEAT GEN_TAC THEN INTRO_TAC "fe gsp deg1 sub gen dc dd supp0" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_binary "subgroup_of" (concl th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`] glued_mk_hom) THEN
    ASM_REWRITE_TAC[group_homomorphism] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; cgp_admissible_subgroup] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `d:(B->bool)frag = frag_0` THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(frag_0:(B->bool)frag,frag_0:(B->bool)frag,
                     RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring)))
                       =
                    group_id (curve_gluing_group (k,l) (h:A->B) gs)`
        SUBST1_TAC THENL [REWRITE_TAC[cgp_gluing_ops]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `frag_support d SUBSET {w | curve_place (k,l) (h:A->B) w}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `d IN group_carrier(free_abelian_group
                     {w | curve_place (k,l) (h:A->B) w})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `?q0:B->bool. q0 IN frag_support d` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FRAG_SUPPORT_EQ_EMPTY; MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) q0` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!v. v IN frag_support d
                      ==> curve_place (k,l) (h:A->B) v /\ ~(v IN t1) /\
                          ~(v IN IMAGE SND (gs:(B->bool)#(B->bool)->bool))`
    (LABEL_TAC "supp") THENL
     [USE_THEN "dc" MP_TAC THEN USE_THEN "supp0" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. frag_support c SUBSET frag_support d
          ==> (frag_0:(B->bool)frag,
               frag_sub c (frag_cmul (curve_divisor_degree (k,l) (h:A->B) c)
                                     (frag_of q0)),
               RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)) IN
              curve_glued_admissible (k,l) h gs`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:(B->bool)frag` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`; `d:(B->bool)frag`;
                     `q0:B->bool`; `c:(B->bool)frag`] glued_snd_adm) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      USE_THEN "supp" (MP_TAC o SPEC `SND(s:(B->bool)#(B->bool))`) THEN
      UNDISCH_TAC `(s:(B->bool)#(B->bool)) IN gs` THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN curve_glued_admissible (k,l) (h:A->B) gs
                      ==> group_inv (curve_gluing_group (k,l) h gs) x IN
                          curve_glued_admissible (k,l) h gs`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`] cgp_admissible_subgroup)
                       THEN
      SIMP_TAC[subgroup_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\c. frag_support c SUBSET frag_support d /\
           right_coset (curve_gluing_group (k,l) (h:A->B) gs)
            (curve_glued_principal (k,l) h gs INTER
             curve_glued_admissible (k,l) h gs)
            (frag_0:(B->bool)frag,
             frag_sub c (frag_cmul (curve_divisor_degree (k,l) h c)
                                   (frag_of q0)),
             RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)) IN hs`;
      `frag_support (d:(B->bool)frag)`] FRAG_INDUCTION) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET; CURVE_DIVISOR_DEGREE_0] THEN
        REWRITE_TAC[FRAG_MODULE
          `!x:(B->bool)frag. frag_sub frag_0 (frag_cmul (&0) x) = frag_0`] THEN
        SUBGOAL_THEN `(frag_0:(B->bool)frag,frag_0:(B->bool)frag,
                       RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A
                         ring))) =
                      group_id (curve_gluing_group (k,l) (h:A->B) gs)`
          SUBST1_TAC THENL [REWRITE_TAC[cgp_gluing_ops]; ALL_TAC] THEN
        ASM_REWRITE_TAC[];
        CONJ_TAC THENL [ALL_TAC; ALL_TAC] THENL
       [X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
        USE_THEN "supp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(a:B->bool) IN frag_support d`))) THEN
        USE_THEN "supp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(q0:B->bool) IN frag_support d`))) THEN
        SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) a = 1` ASSUME_TAC THENL
         [USE_THEN "deg1" (fun th -> ACCEPT_TAC(MATCH_MP th
            (ASSUME `curve_place (k,l) (h:A->B) a`)));
          ALL_TAC] THEN
        ASM_REWRITE_TAC[FRAG_SUPPORT_OF; CURVE_DIVISOR_DEGREE_OF; SING_SUBSET;
          FRAG_MODULE `!x:(B->bool)frag. frag_cmul (&1) x = x`] THEN
        USE_THEN "gen" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`c1:(B->bool)frag`; `c2:(B->bool)frag`] THEN
        STRIP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`c1:(B->bool)frag`; `c2:(B->bool)frag`]
            FRAG_SUPPORT_SUB) THEN
          UNDISCH_TAC `frag_support c1 SUBSET frag_support (d:(B->bool)frag)`
            THEN
          UNDISCH_TAC `frag_support c2 SUBSET frag_support (d:(B->bool)frag)`
            THEN
          SET_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(frag_0:(B->bool)frag,
           frag_sub (frag_sub c1 c2)
            (frag_cmul (curve_divisor_degree (k,l) (h:A->B) (frag_sub c1 c2))
                       (frag_of q0)),
           RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)) =
          group_mul (curve_gluing_group (k,l) h gs)
           (frag_0,
            frag_sub c1 (frag_cmul (curve_divisor_degree (k,l) h c1)
                                   (frag_of q0)),
            RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k))
           (group_inv (curve_gluing_group (k,l) h gs)
             (frag_0,
              frag_sub c2 (frag_cmul (curve_divisor_degree (k,l) h c2)
                                     (frag_of q0)),
              RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 k)))`
        SUBST1_TAC THENL
         [REWRITE_TAC[cgp_gluing_ops; FST; SND; PAIR_EQ;
                      CURVE_DIVISOR_DEGREE_SUB] THEN
          REPEAT CONJ_TAC THEN
          TRY(REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_SUB; DEST_FRAG_ADD;
                          DEST_FRAG_NEG; DEST_FRAG_CMUL; DEST_FRAG_0] THEN
              GEN_TAC THEN INT_ARITH_TAC) THEN
          TRY(REWRITE_TAC[FRAG_MODULE
                `frag_add frag_0 (frag_neg frag_0:(B->bool)frag) = frag_0`])
                  THEN
          TRY(REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN
              COND_CASES_TAC THEN ASM_SIMP_TAC[RING_INV_1; RING_MUL_LID;
                RING_1]);
          ALL_TAC] THEN
        ASM_SIMP_TAC[]]];
      DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
      ASM_REWRITE_TAC[SUBSET_REFL] THEN
      REWRITE_TAC[FRAG_MODULE
        `!x y:(B->bool)frag. frag_sub x (frag_cmul (&0) y) = x`]]) in
  let glued_hv_ord0 = prove
   (`!k l (h:A->B) w g c.
       field_extension (k,l) h /\ curve_place (k,l) h w /\
       g IN ring_carrier l /\ ring_unit k c /\
       g IN w /\ (h c = g \/ ~(ring_inv l (ring_sub l (h c) g) IN w))
       ==> ~(g = ring_0 l) /\ curve_ord l w g = &0`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [MATCH_MP FIELD_UNIT (ASSUME `field(k:A ring)`)]) THEN
    SUBGOAL_THEN `(h:A->B) c IN w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) c = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((c:A) = ring_0 k)` THEN
      REWRITE_TAC[TAUT `(~p ==> F) <=> p`] THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
                  GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_SIMP_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0
                    (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l w ((h:A->B) c) = &0` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPEC `k:A ring` CURVE_ORD_CONST) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `ring_sub l ((h:A->B) c) g = ring_0 l` THENL
     [SUBGOAL_THEN `g = (h:A->B) c` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[RING_SUB_EQ_0]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= curve_ord l w (ring_sub l ((h:A->B) c) g)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`;
                     `c:A`] cgp_near_one) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((g:B) = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `&1 <= curve_ord l w (ring_sub l ((h:A->B) c) g)` THEN
      ASM_SIMP_TAC[RING_SUB_RZERO] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `g = ring_add l ((h:A->B) c) (ring_neg l (ring_sub l (h c) g))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE
       `ring_add r x (ring_neg r (ring_sub r x y)) = (y:B)`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `(h:A->B) c`; `ring_neg l (ring_sub l ((h:A->B) c) g)`]
                  CURVE_ORD_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_NEG; RING_SUB; RING_NEG_EQ_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_sub l ((h:A->B) c) g`] CURVE_ORD_NEG) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    UNDISCH_TAC `&1 <= curve_ord l w (ring_sub l ((h:A->B) c) g)` THEN
    INT_ARITH_TAC) in
  let glued_mk_id = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) x.
       field_extension (k,l) h /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       x IN curve_glued_principal (k,l) h gs /\
       x IN curve_glued_admissible (k,l) h gs
       ==> right_coset (curve_gluing_group (k,l) h gs)
            (curve_glued_principal (k,l) h gs INTER
             curve_glued_admissible (k,l) h gs) x =
           group_id (curve_glued_pic0 (k,l) h gs)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[curve_glued_pic0] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; cgp_principal_admissible_subgroup] THEN
    SUBGOAL_THEN
     `(curve_glued_principal (k:A ring,l:B ring) (h:A->B) gs INTER
       curve_glued_admissible (k,l) h gs) subgroup_of
      curve_gluing_group (k,l) h gs`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN REWRITE_TAC[cgp_admissible_subgroup]
       THEN
      MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `x IN group_carrier (curve_gluing_group (k:A ring,l:B ring) (h:A->B) gs)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `x IN curve_glued_admissible (k:A ring,l:B ring) (h:A->B) gs`
        THEN
      SIMP_TAC[curve_glued_admissible; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; IN_INTER]) in
  let glued_node_princ = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) g dg u.
       field_extension (k,l) h /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       g IN ring_carrier l /\ ~(g = ring_0 l) /\
       dg IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       (!w. curve_place (k,l) h w ==> dest_frag dg w = curve_ord l w g) /\
       curve_divisor_degree (k,l) h dg = &0 /\
       u IN group_carrier
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k)) /\
       (!s. s IN gs
            ==> g IN SND s /\
                (h(ring_inv k (u s)) = g \/
                 ~(ring_inv l (ring_sub l (h(ring_inv k (u s))) g) IN SND s)))
       ==> (frag_0,dg,u) IN curve_glued_principal (k,l) h gs /\
           (frag_0,dg,u) IN curve_glued_admissible (k,l) h gs`,
    REPEAT GEN_TAC THEN INTRO_TAC "fe gsp gc g0 dgc dgo dgd uc hv" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `!s. s IN gs ==> ring_unit k ((u:(B->bool)#(B->bool)->A) s)`
    (LABEL_TAC "uu") THENL
     [USE_THEN "uc" MP_TAC THEN
      REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP; cartesian_product; IN_ELIM_THM]
        THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(frag_0:(B->bool)frag,dg,u) IN
      group_carrier(curve_gluing_group (k:A ring,l:B ring) (h:A->B) gs)`
    ASSUME_TAC THENL
     [REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS] THEN
      ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                      EMPTY_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN gs ==> dest_frag dg (SND(s:(B->bool)#(B->bool))) = &0`
    (LABEL_TAC "d0") THENL
     [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
        USE_THEN "gsp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
      USE_THEN "dgo" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `curve_place (k,l) (h:A->B) (SND(s:(B->bool)#(B->bool)))`)])
          THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `SND(s:(B->bool)#(B->bool))`; `g:B`;
                     `ring_inv k ((u:(B->bool)#(B->bool)->A) s)`]
                    glued_hv_ord0) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        USE_THEN "uu" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
        USE_THEN "hv" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
      ASM_SIMP_TAC[RING_UNIT_INV];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; FST; SND;
                      CURVE_DIVISOR_DEGREE_0; DEST_FRAG_0] THEN
      ASM_SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[curve_glued_principal; IN_ELIM_THM; FST; SND] THEN
    MAP_EVERY EXISTS_TAC
     [`(h:A->B) (ring_1 k)`; `g:B`; `\s:(B->bool)#(B->bool). ring_1 (k:A ring)`;
      `\s:(B->bool)#(B->bool). ring_inv k ((u:(B->bool)#(B->bool)->A) s)`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) (ring_1 k) = ring_1 l` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; DEST_FRAG_0; RING_UNIT_1] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_1 k:A`] CURVE_ORD_CONST) THEN
      ASM_SIMP_TAC[RING_1] THEN
      SUBGOAL_THEN `(h:A->B) (ring_1 k) = ring_1 l` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; SIMP_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
        USE_THEN "gsp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
        USE_THEN "hv" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
        USE_THEN "uu" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
    ASM_SIMP_TAC[ring_div; RING_INV; RING_MUL_LID; RING_INV_INV; RING_UNIT_INV;
                 RING_UNIT_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `FST(s:(B->bool)#
      (B->bool))`]
                  CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[]) in
  let glued_node_split = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) dg u.
       u IN group_carrier
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
       ==> (frag_0:(B->bool)frag,frag_0:(B->bool)frag,u) =
           group_mul (curve_gluing_group (k,l) h gs) (frag_0,dg,u)
            (frag_0,frag_neg dg,RESTRICTION gs (\s. ring_1 k))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP; cartesian_product; IN_ELIM_THM;
                EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[cgp_gluing_ops; FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[FRAG_MODULE `frag_add frag_0 frag_0:(B->bool)frag = frag_0`;
                FRAG_MODULE `frag_add d (frag_neg d):(B->bool)frag = frag_0`]
                  THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `s:(B->bool)#(B->bool)` THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER];
      ASM_SIMP_TAC[]]) in
  let glued_node_g = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) t1 u.
       field_extension (k,l) h /\ FINITE gs /\ ~(gs = {}) /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       (!s s'. s IN gs /\ s' IN gs /\ SND s = SND s' ==> s = s') /\
       (!ps c. FINITE ps /\
               (!w. w IN ps ==> curve_place (k,l) h w /\ ring_unit k (c w))
               ==> ?g. g IN ring_carrier l /\
                       !w. w IN ps
                           ==> g IN w /\
                               (h(c w) = g \/
                                ~(ring_inv l (ring_sub l (h(c w)) g) IN w))) /\
       FINITE t1 /\
       u IN group_carrier
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
       ==> ?g. g IN ring_carrier l /\ ~(g = ring_0 l) /\
               (!v. v IN t1 /\ curve_place (k,l) h v ==> curve_ord l v g = &0)
                 /\
               (!s. s IN gs ==> curve_ord l (SND s) g = &0) /\
               (!s. s IN gs
                    ==> g IN SND s /\
                        (h(ring_inv k (u s)) = g \/
                         ~(ring_inv l (ring_sub l (h(ring_inv k (u s))) g)
                           IN SND s)))`,
    REPEAT GEN_TAC THEN INTRO_TAC "fe fin ne gsp inj hval ft1 uc" THEN
    SUBGOAL_THEN `!s. s IN gs ==> ring_unit k ((u:(B->bool)#(B->bool)->A) s)`
    (LABEL_TAC "uu") THENL
     [USE_THEN "uc" MP_TAC THEN
      REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP; cartesian_product; IN_ELIM_THM]
        THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `c = \P:B->bool. if ?s. s IN gs /\ SND s = P
                      then ring_inv k ((u:(B->bool)#(B->bool)->A)
                                       (@s. s IN gs /\ SND s = P))
                      else ring_1 k` THEN
    SUBGOAL_THEN `!v:B->bool. ring_unit k ((c:(B->bool)->A) v)` (LABEL_TAC "cu")
    THENL
     [X_GEN_TAC `v:B->bool` THEN EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_UNIT_1] THEN
      MATCH_MP_TAC RING_UNIT_INV THEN USE_THEN "uu" MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN gs
          ==> (c:(B->bool)->A) (SND s) =
              ring_inv k ((u:(B->bool)#(B->bool)->A) s)`
    (LABEL_TAC "hc") THENL
     [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `?s':(B->bool)#(B->bool). s' IN gs /\ SND s' =
        SND(s:(B->bool)#(B->bool))`
        (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
      X_GEN_TAC `y:(B->bool)#(B->bool)` THEN BETA_TAC THEN EQ_TAC THENL
       [STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "hval" (MP_TAC o SPECL
     [`{v | v IN t1 /\ curve_place (k,l) (h:A->B) v} UNION
       IMAGE SND (gs:(B->bool)#(B->bool)->bool)`; `c:(B->bool)->A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; FINITE_RESTRICT; FINITE_IMAGE] THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "hg")))
      THEN
    SUBGOAL_THEN
     `!v. v IN {v | v IN t1 /\ curve_place (k,l) (h:A->B) v} UNION
               IMAGE SND (gs:(B->bool)#(B->bool)->bool)
          ==> ~(g = ring_0 l) /\ curve_ord l v g = &0`
    (LABEL_TAC "go") THENL
     [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC glued_hv_ord0 THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `(c:(B->bool)->A) v`] THEN
      USE_THEN "hg" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `v IN {v | v IN t1 /\ curve_place (k,l) (h:A->B) v} UNION
                 IMAGE SND (gs:(B->bool)#(B->bool)->bool)`)]) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `v IN {v | v IN t1 /\ curve_place (k,l) (h:A->B) v} UNION
                   IMAGE SND (gs:(B->bool)#(B->bool)->bool)` THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `g:B` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ne" (X_CHOOSE_TAC `s0:(B->bool)#(B->bool)` o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "go" (MP_TAC o SPEC `SND(s0:(B->bool)#(B->bool))`) THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN ANTS_TAC THENL
       [DISJ2_TAC THEN EXISTS_TAC `s0:(B->bool)#(B->bool)` THEN
         ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
      USE_THEN "go" (MP_TAC o SPEC `v:B->bool`) THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      USE_THEN "go" (MP_TAC o SPEC `SND(s:(B->bool)#(B->bool))`) THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN ANTS_TAC THENL
       [DISJ2_TAC THEN EXISTS_TAC `s:(B->bool)#(B->bool)` THEN
         ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      USE_THEN "hc" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))]) THEN
      USE_THEN "hg" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
      EXISTS_TAC `s:(B->bool)#(B->bool)` THEN ASM_REWRITE_TAC[]]) in
  let glued_node = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) t1 hs u.
       field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
       FINITE gs /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       (!s s'. s IN gs /\ s' IN gs /\ SND s = SND s' ==> s = s') /\
       (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
       (!ps c. FINITE ps /\
               (!w. w IN ps ==> curve_place (k,l) h w /\ ring_unit k (c w))
               ==> ?g. g IN ring_carrier l /\
                       !w. w IN ps
                           ==> g IN w /\
                               (h(c w) = g \/
                                ~(ring_inv l (ring_sub l (h(c w)) g) IN w))) /\
       FINITE t1 /\
       hs subgroup_of curve_glued_pic0 (k,l) h gs /\
       (!p q. curve_place (k,l) h p /\ curve_place (k,l) h q /\
              ~(p IN t1) /\ ~(q IN t1) /\
              ~(p IN IMAGE SND gs) /\ ~(q IN IMAGE SND gs)
              ==> right_coset (curve_gluing_group (k,l) h gs)
                   (curve_glued_principal (k,l) h gs INTER
                    curve_glued_admissible (k,l) h gs)
                   (frag_0,frag_sub (frag_of p) (frag_of q),
                    RESTRICTION gs (\s. ring_1 k)) IN hs) /\
       u IN group_carrier
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
       ==> right_coset (curve_gluing_group (k,l) h gs)
            (curve_glued_principal (k,l) h gs INTER
             curve_glued_admissible (k,l) h gs)
            (frag_0,frag_0,u) IN hs`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe pd fin gsp inj deg1 hval ft1 sub gen uc" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_binary "subgroup_of" (concl th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`] glued_mk_hom) THEN
    ASM_REWRITE_TAC[group_homomorphism] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; cgp_admissible_subgroup] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `gs:(B->bool)#(B->bool)->bool = {}` THENL
     [SUBGOAL_THEN
       `(frag_0:(B->bool)frag,frag_0:(B->bool)frag,u) =
        group_id (curve_gluing_group (k,l) (h:A->B) gs)`
        SUBST1_TAC THENL
       [REWRITE_TAC[cgp_gluing_ops; PAIR_EQ] THEN
        UNDISCH_TAC `u IN group_carrier
          (product_group gs (\s:(B->bool)#(B->bool). unit_group (k:A ring)))`
            THEN
        ASM_REWRITE_TAC[PRODUCT_GROUP; cartesian_product; EXTENSIONAL;
                        IN_ELIM_THM; NOT_IN_EMPTY; FUN_EQ_THM; RESTRICTION] THEN
        SIMP_TAC[];
        UNDISCH_THEN `gs:(B->bool)#(B->bool)->bool = {}` (K ALL_TAC) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `t1:(B->bool)->bool`;
                   `u:(B->bool)#(B->bool)->A`] glued_node_g) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THEN
    USE_THEN "pd" (MP_TAC o SPEC `g:B` o
      GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `dg:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `frag_support dg SUBSET {w | curve_place (k,l) (h:A->B) w}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `dg IN group_carrier(free_abelian_group
                     {w | curve_place (k,l) (h:A->B) w})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN gs ==> dest_frag dg (SND(s:(B->bool)#(B->bool))) = &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      USE_THEN "gsp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `g:B`; `dg:(B->bool)frag`;
                   `u:(B->bool)#(B->bool)->A`] glued_node_princ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(frag_0:(B->bool)frag,frag_neg dg,
       RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring))) IN
      curve_glued_admissible (k,l) (h:A->B) gs`
    ASSUME_TAC THENL
     [REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                  PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST; SND;
                  FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_NEG; PRODUCT_GROUP;
                  UNIT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; RING_UNIT_1;
                  CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_NEG; DEST_FRAG_0;
                  DEST_FRAG_NEG; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[INT_NEG_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `t1:(B->bool)->bool`;
                   `hs:((B->bool)frag#(B->bool)frag#((B->bool)#
                     (B->bool)->A)->bool)
                      ->bool`; `frag_neg dg:(B->bool)frag`] glued_snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_NEG;
                      CURVE_DIVISOR_DEGREE_NEG; INT_NEG_0] THEN
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) v /\ ~(dest_frag dg v = &0)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `v IN frag_support (dg:(B->bool)frag)` THEN
        UNDISCH_TAC `frag_support dg SUBSET {w | curve_place (k,l) (h:A->B) w}`
          THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN MESON_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(dest_frag dg (v:B->bool) = &0)` THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)#(B->bool)` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `~(dest_frag dg (v:B->bool) = &0)` THEN
        ASM_SIMP_TAC[]];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `dg:(B->bool)frag`;
                   `u:(B->bool)#(B->bool)->A`] glued_node_split) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`;
                   `(frag_0:(B->bool)frag,dg:(B->bool)frag,u:(B->bool)#
                     (B->bool)->A)`]
                  glued_mk_id) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[]) in
  let glued_res = prove
   (`!k l (h:A->B) (w:B->bool) (g:B).
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        g IN ring_carrier l /\ ~(g = ring_0 l) /\ curve_ord l w g = &0
        ==> ?a. ring_unit k a /\ g IN w /\
                (h a = g \/ ~(ring_inv l (ring_sub l (h a) g) IN w))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:B) IN w /\ ring_inv l g IN w` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`]
        CURVE_PLACE_UNIT_ORD) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field (k:A ring) /\
      (h:A->B)(curve_eval (k,l) h w g) IN ring_carrier l` STRIP_ASSUME_TAC
        THENL
     [UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
      REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                  SUBSET; FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER];
      ALL_TAC] THEN
    EXISTS_TAC `curve_eval (k,l) (h:A->B) w g` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; CURVE_EVAL_IN_CARRIER; CURVE_EVAL_NONZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`; `g:B`]
      CURVE_EVAL_IN_IDEAL) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB_EQ_0]
  ) in
  let glued_fst_split = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) d df a.
       a IN group_carrier
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
       ==> (d,frag_0:(B->bool)frag,RESTRICTION gs (\s. ring_1 k)) =
           group_mul (curve_gluing_group (k,l) h gs)
            (group_mul (curve_gluing_group (k,l) h gs)
              (frag_sub d df,frag_0,RESTRICTION gs (\s. ring_1 k))
              (df,frag_0,a))
            (frag_0,frag_0,RESTRICTION gs (\s. ring_inv k (a s)))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP; cartesian_product; IN_ELIM_THM;
                EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[cgp_gluing_ops; FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_add (frag_add (frag_sub d df) df) frag_0:(B->bool)frag = d`;
                FRAG_MODULE
     `frag_add (frag_add frag_0 frag_0) frag_0:(B->bool)frag = frag_0`] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `s:(B->bool)#(B->bool)` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RINV; RING_UNIT_IN_CARRIER]) in
  let glued_fst_princ = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) f df a.
       field_extension (k,l) h /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       f IN ring_carrier l /\ ~(f = ring_0 l) /\
       df IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       (!w. curve_place (k,l) h w ==> dest_frag df w = curve_ord l w f) /\
       curve_divisor_degree (k,l) h df = &0 /\
       a IN group_carrier
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k)) /\
       (!s. s IN gs
            ==> f IN FST s /\
                (h(a s) = f \/
                 ~(ring_inv l (ring_sub l (h(a s)) f) IN FST s)))
       ==> (df,frag_0,a) IN curve_glued_principal (k,l) h gs /\
           (df,frag_0,a) IN curve_glued_admissible (k,l) h gs`,
    REPEAT GEN_TAC THEN INTRO_TAC "fe gsp gc g0 dgc dgo dgd uc hv" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `!s. s IN gs ==> ring_unit k ((a:(B->bool)#(B->bool)->A) s)`
    (LABEL_TAC "uu") THENL
     [USE_THEN "uc" MP_TAC THEN
      REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP; cartesian_product; IN_ELIM_THM]
        THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(df,frag_0:(B->bool)frag,a) IN
      group_carrier(curve_gluing_group (k:A ring,l:B ring) (h:A->B) gs)`
    ASSUME_TAC THENL
     [REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS] THEN
      ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                      EMPTY_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN gs ==> dest_frag df (FST(s:(B->bool)#(B->bool))) = &0`
    (LABEL_TAC "d0") THENL
     [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
        USE_THEN "gsp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
      USE_THEN "dgo" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `curve_place (k,l) (h:A->B) (FST(s:(B->bool)#(B->bool)))`)])
          THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `FST(s:(B->bool)#(B->bool))`; `f:B`;
                     `(a:(B->bool)#(B->bool)->A) s`]
                    glued_hv_ord0) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        USE_THEN "uu" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
        USE_THEN "hv" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; FST; SND;
                      CURVE_DIVISOR_DEGREE_0; DEST_FRAG_0] THEN
      ASM_SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[curve_glued_principal; IN_ELIM_THM; FST; SND] THEN
    MAP_EVERY EXISTS_TAC
     [`f:B`; `(h:A->B) (ring_1 k)`; `a:(B->bool)#(B->bool)->A`;
      `\s:(B->bool)#(B->bool). ring_1 (k:A ring)`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) (ring_1 k) = ring_1 l` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; DEST_FRAG_0; RING_UNIT_1] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_1 k:A`] CURVE_ORD_CONST) THEN
      ASM_SIMP_TAC[RING_1] THEN
      SUBGOAL_THEN `(h:A->B) (ring_1 k) = ring_1 l` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; SIMP_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
        USE_THEN "gsp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
        USE_THEN "uu" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
    ASM_SIMP_TAC[RING_DIV_1; RING_UNIT_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `SND(s:(B->bool)#
      (B->bool))`]
                  CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[]) in
  let glued_fst_of_adm = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) t0 t1 hs d.
       field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
       FINITE gs /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       (!s s'. s IN gs /\ s' IN gs /\ SND s = SND s' ==> s = s') /\
       (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
       (!ps c. FINITE ps /\
               (!w. w IN ps ==> curve_place (k,l) h w /\ ring_unit k (c w))
               ==> ?g. g IN ring_carrier l /\
                       !w. w IN ps
                           ==> g IN w /\
                               (h(c w) = g \/
                                ~(ring_inv l (ring_sub l (h(c w)) g) IN w))) /\
       FINITE t0 /\ FINITE t1 /\
       hs subgroup_of curve_glued_pic0 (k,l) h gs /\
       (!p q. curve_place (k,l) h p /\ curve_place (k,l) h q /\
              ~(p IN t0) /\ ~(q IN t0) /\
              ~(p IN IMAGE FST gs) /\ ~(q IN IMAGE FST gs)
              ==> right_coset (curve_gluing_group (k,l) h gs)
                   (curve_glued_principal (k,l) h gs INTER
                    curve_glued_admissible (k,l) h gs)
                   (frag_sub (frag_of p) (frag_of q),frag_0,
                    RESTRICTION gs (\s. ring_1 k)) IN hs) /\
       (!p q. curve_place (k,l) h p /\ curve_place (k,l) h q /\
              ~(p IN t1) /\ ~(q IN t1) /\
              ~(p IN IMAGE SND gs) /\ ~(q IN IMAGE SND gs)
              ==> right_coset (curve_gluing_group (k,l) h gs)
                   (curve_glued_principal (k,l) h gs INTER
                    curve_glued_admissible (k,l) h gs)
                   (frag_0,frag_sub (frag_of p) (frag_of q),
                    RESTRICTION gs (\s. ring_1 k)) IN hs) /\
       d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h d = &0 /\
       (!s. s IN gs ==> dest_frag d (FST s) = &0)
       ==> right_coset (curve_gluing_group (k,l) h gs)
            (curve_glued_principal (k,l) h gs INTER
             curve_glued_admissible (k,l) h gs)
            (d,frag_0,RESTRICTION gs (\s. ring_1 k)) IN hs`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe pd fin gsp inj deg1 hval ft0 ft1 sub gen0 gen1 dc dd ds" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `{v | v IN t0 /\ curve_place (k,l) (h:A->B) v} UNION
                    IMAGE FST (gs:(B->bool)#(B->bool)->bool)`;
                   `dest_frag (d:(B->bool)frag)`] CURVE_PLACES_APPROX_ORD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_RESTRICT] THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
      USE_THEN "gsp" MP_TAC THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ford")))) THEN
    USE_THEN "pd" (MP_TAC o SPEC `f:B` o
      REWRITE_RULE[curve_has_principal_divisors]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `df:(B->bool)frag` (CONJUNCTS_THEN2
      (LABEL_TAC "dfc") (CONJUNCTS_THEN2 (LABEL_TAC "dfo") (LABEL_TAC "dfd"))))
    THEN
    SUBGOAL_THEN
     `!s. s IN gs ==> curve_ord l (FST(s:(B->bool)#(B->bool))) f = &0`
    (LABEL_TAC "f0") THENL
     [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      USE_THEN "ford" (MP_TAC o SPEC `FST(s:(B->bool)#(B->bool))`) THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      ANTS_TAC THENL
       [DISJ2_TAC THEN EXISTS_TAC `s:(B->bool)#(B->bool)` THEN
         ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?a. a IN group_carrier
            (product_group gs (\s:(B->bool)#(B->bool). unit_group k)) /\
          !s. s IN gs
              ==> f IN FST s /\
                  ((h:A->B)(a s) = f \/
                   ~(ring_inv l (ring_sub l (h(a s)) f) IN FST s))`
    (X_CHOOSE_THEN `a:(B->bool)#(B->bool)->A`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hv"))) THENL
     [SUBGOAL_THEN
       `!s. ?c. s IN gs
                ==> ring_unit k c /\ f IN FST(s:(B->bool)#(B->bool)) /\
                    ((h:A->B) c = f \/
                     ~(ring_inv l (ring_sub l (h c) f) IN FST s))`
      MP_TAC THENL
       [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN
        REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
        MATCH_MP_TAC glued_res THEN
        USE_THEN "gsp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `c:(B->bool)#(B->bool)->A`) THEN
      EXISTS_TAC `RESTRICTION gs (c:(B->bool)#(B->bool)->A)` THEN
      REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                  IN_ELIM_THM] THEN
      SIMP_TAC[RESTRICTION] THEN POP_ASSUM MP_TAC THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN gs ==> dest_frag df (FST(s:(B->bool)#(B->bool))) = &0`
    (LABEL_TAC "df0") THENL
     [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      USE_THEN "gsp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
      USE_THEN "dfo" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `curve_place (k,l) (h:A->B) (FST(s:(B->bool)#(B->bool)))`)])
          THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_support (frag_sub d df) SUBSET {w | curve_place (k,l) (h:A->B) w}`
    (LABEL_TAC "sc") THENL
     [MP_TAC(ISPECL [`d:(B->bool)frag`; `df:(B->bool)frag`] FRAG_SUPPORT_SUB)
        THEN
      USE_THEN "dc" MP_TAC THEN USE_THEN "dfc" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `f:B`; `df:(B->bool)frag`;
                   `a:(B->bool)#(B->bool)->A`] glued_fst_princ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `t0:(B->bool)->bool`;
                   `hs:((B->bool)frag#(B->bool)frag#((B->bool)#
                     (B->bool)->A)->bool)
                      ->bool`; `frag_sub d df:(B->bool)frag`] glued_fst) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; CURVE_DIVISOR_DEGREE_SUB;
                      INT_SUB_REFL] THEN
      X_GEN_TAC `v:B->bool` THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM; DEST_FRAG_SUB] THEN
      ASM_CASES_TAC `curve_place (k,l) (h:A->B) v` THENL
       [USE_THEN "dfo" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `curve_place (k,l) (h:A->B) v`)]) THEN
        USE_THEN "ford" (MP_TAC o SPEC `v:B->bool`) THEN
        REWRITE_TAC[IN_UNION; IN_ELIM_THM;
                    ASSUME `curve_place (k,l) (h:A->B) v`] THEN
        MESON_TAC[INT_SUB_REFL];
        SUBGOAL_THEN `dest_frag d (v:B->bool) = &0 /\ dest_frag df v = &0`
          (fun th -> REWRITE_TAC[th; INT_SUB_REFL]) THEN
        USE_THEN "dc" MP_TAC THEN USE_THEN "dfc" MP_TAC THEN
        REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
        ASM_SMT_TAC[]];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION gs (\s:(B->bool)#(B->bool).
                        ring_inv k ((a:(B->bool)#(B->bool)->A) s)) IN
      group_carrier (product_group gs (\s:(B->bool)#(B->bool). unit_group k))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(a:(B->bool)#(B->bool)->A) IN group_carrier
          (product_group gs (\s:(B->bool)#(B->bool). unit_group k))` THEN
      REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT]
        THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN SIMP_TAC[RING_UNIT_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `t1:(B->bool)->bool`;
                   `hs:((B->bool)frag#(B->bool)frag#((B->bool)#
                     (B->bool)->A)->bool)
                      ->bool`;
                   `RESTRICTION gs (\s:(B->bool)#(B->bool).
                        ring_inv k ((a:(B->bool)#(B->bool)->A) s))`] glued_node)
      THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `(frag_0:(B->bool)frag,frag_0:(B->bool)frag,
       RESTRICTION gs (\s:(B->bool)#(B->bool).
                        ring_inv k ((a:(B->bool)#(B->bool)->A) s))) IN
      curve_glued_admissible (k,l) (h:A->B) gs`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `RESTRICTION gs (\s:(B->bool)#(B->bool).
                        ring_inv k ((a:(B->bool)#(B->bool)->A) s)) IN
        group_carrier (product_group gs (\s:(B->bool)#(B->bool). unit_group k))`
        THEN
      REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                  PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST; SND;
                  FRAG_SUPPORT_0; EMPTY_SUBSET; CURVE_DIVISOR_DEGREE_0;
                  DEST_FRAG_0] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(frag_sub d df:(B->bool)frag,frag_0:(B->bool)frag,
       RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring))) IN
      curve_glued_admissible (k,l) (h:A->B) gs`
    ASSUME_TAC THENL
     [REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                  PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST; SND;
                  FRAG_SUPPORT_0; EMPTY_SUBSET; PRODUCT_GROUP;
                  UNIT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; RING_UNIT_1;
                  CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_SUB; DEST_FRAG_0;
                  DEST_FRAG_SUB; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[INT_SUB_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `d:(B->bool)frag`;
                   `df:(B->bool)frag`; `a:(B->bool)#(B->bool)->A`]
                  glued_fst_split) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`;
                   `(df:(B->bool)frag,frag_0:(B->bool)frag,
                     a:(B->bool)#(B->bool)->A)`] glued_mk_id) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul (curve_gluing_group (k,l) (h:A->B) gs)
       (frag_sub d df:(B->bool)frag,frag_0:(B->bool)frag,
        RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring)))
       (df,frag_0,a) IN curve_glued_admissible (k,l) h gs`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`] cgp_admissible_subgroup)
        THEN
      REWRITE_TAC[subgroup_of] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_binary "subgroup_of" (concl th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`] glued_mk_hom) THEN
    ASM_REWRITE_TAC[group_homomorphism] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; cgp_admissible_subgroup] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]) in
  let glued_snd_split = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) d df a.
       a IN group_carrier
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
       ==> (frag_0:(B->bool)frag,d,RESTRICTION gs (\s. ring_1 k)) =
           group_mul (curve_gluing_group (k,l) h gs)
            (group_mul (curve_gluing_group (k,l) h gs)
              (frag_0,frag_sub d df,RESTRICTION gs (\s. ring_1 k))
              (frag_0,df,a))
            (frag_0,frag_0,RESTRICTION gs (\s. ring_inv k (a s)))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP; cartesian_product; IN_ELIM_THM;
                EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[cgp_gluing_ops; FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_add (frag_add (frag_sub d df) df) frag_0:(B->bool)frag = d`;
                FRAG_MODULE
     `frag_add (frag_add frag_0 frag_0) frag_0:(B->bool)frag = frag_0`] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `s:(B->bool)#(B->bool)` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RINV; RING_UNIT_IN_CARRIER]) in
  let glued_snd_of_adm = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) t0 t1 hs d.
       field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
       FINITE gs /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       (!s s'. s IN gs /\ s' IN gs /\ SND s = SND s' ==> s = s') /\
       (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
       (!ps c. FINITE ps /\
               (!w. w IN ps ==> curve_place (k,l) h w /\ ring_unit k (c w))
               ==> ?g. g IN ring_carrier l /\
                       !w. w IN ps
                           ==> g IN w /\
                               (h(c w) = g \/
                                ~(ring_inv l (ring_sub l (h(c w)) g) IN w))) /\
       FINITE t0 /\ FINITE t1 /\
       hs subgroup_of curve_glued_pic0 (k,l) h gs /\
       (!p q. curve_place (k,l) h p /\ curve_place (k,l) h q /\
              ~(p IN t0) /\ ~(q IN t0) /\
              ~(p IN IMAGE FST gs) /\ ~(q IN IMAGE FST gs)
              ==> right_coset (curve_gluing_group (k,l) h gs)
                   (curve_glued_principal (k,l) h gs INTER
                    curve_glued_admissible (k,l) h gs)
                   (frag_sub (frag_of p) (frag_of q),frag_0,
                    RESTRICTION gs (\s. ring_1 k)) IN hs) /\
       (!p q. curve_place (k,l) h p /\ curve_place (k,l) h q /\
              ~(p IN t1) /\ ~(q IN t1) /\
              ~(p IN IMAGE SND gs) /\ ~(q IN IMAGE SND gs)
              ==> right_coset (curve_gluing_group (k,l) h gs)
                   (curve_glued_principal (k,l) h gs INTER
                    curve_glued_admissible (k,l) h gs)
                   (frag_0,frag_sub (frag_of p) (frag_of q),
                    RESTRICTION gs (\s. ring_1 k)) IN hs) /\
       d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h d = &0 /\
       (!s. s IN gs ==> dest_frag d (SND s) = &0)
       ==> right_coset (curve_gluing_group (k,l) h gs)
            (curve_glued_principal (k,l) h gs INTER
             curve_glued_admissible (k,l) h gs)
            (frag_0,d,RESTRICTION gs (\s. ring_1 k)) IN hs`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe pd fin gsp inj deg1 hval ft0 ft1 sub gen0 gen1 dc dd ds" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `{v | v IN t1 /\ curve_place (k,l) (h:A->B) v} UNION
                    IMAGE SND (gs:(B->bool)#(B->bool)->bool)`;
                   `dest_frag (d:(B->bool)frag)`] CURVE_PLACES_APPROX_ORD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_RESTRICT] THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
      USE_THEN "gsp" MP_TAC THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ford")))) THEN
    USE_THEN "pd" (MP_TAC o SPEC `f:B` o
      REWRITE_RULE[curve_has_principal_divisors]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `df:(B->bool)frag` (CONJUNCTS_THEN2
      (LABEL_TAC "dfc") (CONJUNCTS_THEN2 (LABEL_TAC "dfo") (LABEL_TAC "dfd"))))
    THEN
    SUBGOAL_THEN
     `!s. s IN gs ==> curve_ord l (SND(s:(B->bool)#(B->bool))) f = &0`
    (LABEL_TAC "f0") THENL
     [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      USE_THEN "ford" (MP_TAC o SPEC `SND(s:(B->bool)#(B->bool))`) THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      ANTS_TAC THENL
       [DISJ2_TAC THEN EXISTS_TAC `s:(B->bool)#(B->bool)` THEN
         ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?a. a IN group_carrier
            (product_group gs (\s:(B->bool)#(B->bool). unit_group k)) /\
          !s. s IN gs
              ==> f IN SND s /\
                  ((h:A->B)(ring_inv k (a s)) = f \/
                   ~(ring_inv l (ring_sub l (h(ring_inv k (a s))) f) IN SND s))`
    (X_CHOOSE_THEN `a:(B->bool)#(B->bool)->A`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hv"))) THENL
     [SUBGOAL_THEN
       `!s. ?c. s IN gs
                ==> ring_unit k c /\ f IN SND(s:(B->bool)#(B->bool)) /\
                    ((h:A->B) c = f \/
                     ~(ring_inv l (ring_sub l (h c) f) IN SND s))`
      MP_TAC THENL
       [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN
        REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
        MATCH_MP_TAC glued_res THEN
        USE_THEN "gsp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `c:(B->bool)#(B->bool)->A`) THEN
      EXISTS_TAC `RESTRICTION gs (\s:(B->bool)#(B->bool).
                    ring_inv k ((c:(B->bool)#(B->bool)->A) s))` THEN
      REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                  IN_ELIM_THM] THEN
      SIMP_TAC[RESTRICTION] THEN POP_ASSUM MP_TAC THEN
      SMT_TAC[RING_UNIT_INV; RING_INV_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN gs ==> dest_frag df (SND(s:(B->bool)#(B->bool))) = &0`
    (LABEL_TAC "df0") THENL
     [X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
      USE_THEN "gsp" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(s:(B->bool)#(B->bool)) IN gs`))) THEN
      USE_THEN "dfo" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `curve_place (k,l) (h:A->B) (SND(s:(B->bool)#(B->bool)))`)])
          THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_support (frag_sub d df) SUBSET {w | curve_place (k,l) (h:A->B) w}`
    (LABEL_TAC "sc") THENL
     [MP_TAC(ISPECL [`d:(B->bool)frag`; `df:(B->bool)frag`] FRAG_SUPPORT_SUB)
        THEN
      USE_THEN "dc" MP_TAC THEN USE_THEN "dfc" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `f:B`; `df:(B->bool)frag`;
                   `a:(B->bool)#(B->bool)->A`] glued_node_princ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `t1:(B->bool)->bool`;
                   `hs:((B->bool)frag#(B->bool)frag#((B->bool)#
                     (B->bool)->A)->bool)
                      ->bool`; `frag_sub d df:(B->bool)frag`] glued_snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; CURVE_DIVISOR_DEGREE_SUB;
                      INT_SUB_REFL] THEN
      X_GEN_TAC `v:B->bool` THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM; DEST_FRAG_SUB] THEN
      ASM_CASES_TAC `curve_place (k,l) (h:A->B) v` THENL
       [USE_THEN "dfo" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `curve_place (k,l) (h:A->B) v`)]) THEN
        USE_THEN "ford" (MP_TAC o SPEC `v:B->bool`) THEN
        REWRITE_TAC[IN_UNION; IN_ELIM_THM;
                    ASSUME `curve_place (k,l) (h:A->B) v`] THEN
        MESON_TAC[INT_SUB_REFL];
        SUBGOAL_THEN `dest_frag d (v:B->bool) = &0 /\ dest_frag df v = &0`
          (fun th -> REWRITE_TAC[th; INT_SUB_REFL]) THEN
        USE_THEN "dc" MP_TAC THEN USE_THEN "dfc" MP_TAC THEN
        REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
        ASM_SMT_TAC[]];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION gs (\s:(B->bool)#(B->bool).
                        ring_inv k ((a:(B->bool)#(B->bool)->A) s)) IN
      group_carrier (product_group gs (\s:(B->bool)#(B->bool). unit_group k))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(a:(B->bool)#(B->bool)->A) IN group_carrier
          (product_group gs (\s:(B->bool)#(B->bool). unit_group k))` THEN
      REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT]
        THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN SIMP_TAC[RING_UNIT_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `t1:(B->bool)->bool`;
                   `hs:((B->bool)frag#(B->bool)frag#((B->bool)#
                     (B->bool)->A)->bool)
                      ->bool`;
                   `RESTRICTION gs (\s:(B->bool)#(B->bool).
                        ring_inv k ((a:(B->bool)#(B->bool)->A) s))`] glued_node)
      THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `(frag_0:(B->bool)frag,frag_0:(B->bool)frag,
       RESTRICTION gs (\s:(B->bool)#(B->bool).
                        ring_inv k ((a:(B->bool)#(B->bool)->A) s))) IN
      curve_glued_admissible (k,l) (h:A->B) gs`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `RESTRICTION gs (\s:(B->bool)#(B->bool).
                        ring_inv k ((a:(B->bool)#(B->bool)->A) s)) IN
        group_carrier (product_group gs (\s:(B->bool)#(B->bool). unit_group k))`
        THEN
      REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                  PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST; SND;
                  FRAG_SUPPORT_0; EMPTY_SUBSET; CURVE_DIVISOR_DEGREE_0;
                  DEST_FRAG_0] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(frag_0:(B->bool)frag,frag_sub d df:(B->bool)frag,
       RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring))) IN
      curve_glued_admissible (k,l) (h:A->B) gs`
    ASSUME_TAC THENL
     [REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                  PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST; SND;
                  FRAG_SUPPORT_0; EMPTY_SUBSET; PRODUCT_GROUP;
                  UNIT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; RING_UNIT_1;
                  CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_SUB; DEST_FRAG_0;
                  DEST_FRAG_SUB; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[INT_SUB_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `d:(B->bool)frag`;
                   `df:(B->bool)frag`; `a:(B->bool)#(B->bool)->A`]
                  glued_snd_split) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`;
                   `(frag_0:(B->bool)frag,df:(B->bool)frag,
                     a:(B->bool)#(B->bool)->A)`] glued_mk_id) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul (curve_gluing_group (k,l) (h:A->B) gs)
       (frag_0:(B->bool)frag,frag_sub d df:(B->bool)frag,
        RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring)))
       (frag_0,df,a) IN curve_glued_admissible (k,l) h gs`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`] cgp_admissible_subgroup)
        THEN
      REWRITE_TAC[subgroup_of] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_binary "subgroup_of" (concl th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`] glued_mk_hom) THEN
    ASM_REWRITE_TAC[group_homomorphism] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; cgp_admissible_subgroup] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]) in
  let glued_adm_split = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool)
      (x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)).
       x IN group_carrier (curve_gluing_group (k,l) h gs)
       ==> x = group_mul (curve_gluing_group (k,l) h gs)
                (group_mul (curve_gluing_group (k,l) h gs)
                  (FST x,frag_0,RESTRICTION gs (\s. ring_1 k))
                  (frag_0,FST(SND x),RESTRICTION gs (\s. ring_1 k)))
                (frag_0,frag_0,SND(SND x))`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `gs:(B->bool)#(B->bool)->bool`;
      `d1:(B->bool)frag`; `d2:(B->bool)frag`; `w:(B->bool)#(B->bool)->A`] THEN
    REWRITE_TAC[cgp_gluing_ops; FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_add (frag_add d1 frag_0) frag_0:(B->bool)frag = d1`;
                FRAG_MODULE
     `frag_add (frag_add frag_0 d2) frag_0:(B->bool)frag = d2`] THEN
    REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS; PRODUCT_GROUP;
                UNIT_GROUP; cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
    STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `s:(B->bool)#(B->bool)` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1; RING_UNIT_IN_CARRIER]) in
  let glued_gen_adm = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) p q.
       (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
       curve_place (k,l) h p /\ curve_place (k,l) h q
       ==> (~(p IN IMAGE FST gs) /\ ~(q IN IMAGE FST gs)
            ==> (frag_sub (frag_of p) (frag_of q),frag_0,
                 RESTRICTION gs (\s. ring_1 k)) IN
                curve_glued_admissible (k,l) h gs) /\
           (~(p IN IMAGE SND gs) /\ ~(q IN IMAGE SND gs)
            ==> (frag_0,frag_sub (frag_of p) (frag_of q),
                 RESTRICTION gs (\s. ring_1 k)) IN
                curve_glued_admissible (k,l) h gs)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `frag_support (frag_sub (frag_of p) (frag_of q)) SUBSET
      {w | curve_place (k,l) (h:A->B) w}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`frag_of p:(B->bool)frag`; `frag_of q:(B->bool)frag`]
        FRAG_SUPPORT_SUB) THEN
      REWRITE_TAC[FRAG_SUPPORT_OF] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_divisor_degree (k,l) (h:A->B) (frag_sub (frag_of p) (frag_of q)) =
      &0`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
                   INT_SUB_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
    CONJ_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST; SND;
                FRAG_SUPPORT_0; EMPTY_SUBSET; PRODUCT_GROUP; UNIT_GROUP;
                RESTRICTION_IN_CARTESIAN_PRODUCT; RING_UNIT_1;
                CURVE_DIVISOR_DEGREE_0; DEST_FRAG_0; DEST_FRAG_SUB;
                DEST_FRAG_OF; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_SUB_REFL] THEN
    ASM_SMT_TAC[]) in
  let glued_all = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) t0 t1 hs.
       field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
       FINITE gs /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       (!s s'. s IN gs /\ s' IN gs /\ SND s = SND s' ==> s = s') /\
       (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
       (!ps c. FINITE ps /\
               (!w. w IN ps ==> curve_place (k,l) h w /\ ring_unit k (c w))
               ==> ?g. g IN ring_carrier l /\
                       !w. w IN ps
                           ==> g IN w /\
                               (h(c w) = g \/
                                ~(ring_inv l (ring_sub l (h(c w)) g) IN w))) /\
       FINITE t0 /\ FINITE t1 /\
       hs subgroup_of curve_glued_pic0 (k,l) h gs /\
       (!p q. curve_place (k,l) h p /\ curve_place (k,l) h q /\
              ~(p IN t0) /\ ~(q IN t0) /\
              ~(p IN IMAGE FST gs) /\ ~(q IN IMAGE FST gs)
              ==> right_coset (curve_gluing_group (k,l) h gs)
                   (curve_glued_principal (k,l) h gs INTER
                    curve_glued_admissible (k,l) h gs)
                   (frag_sub (frag_of p) (frag_of q),frag_0,
                    RESTRICTION gs (\s. ring_1 k)) IN hs) /\
       (!p q. curve_place (k,l) h p /\ curve_place (k,l) h q /\
              ~(p IN t1) /\ ~(q IN t1) /\
              ~(p IN IMAGE SND gs) /\ ~(q IN IMAGE SND gs)
              ==> right_coset (curve_gluing_group (k,l) h gs)
                   (curve_glued_principal (k,l) h gs INTER
                    curve_glued_admissible (k,l) h gs)
                   (frag_0,frag_sub (frag_of p) (frag_of q),
                    RESTRICTION gs (\s. ring_1 k)) IN hs)
       ==> group_carrier (curve_glued_pic0 (k,l) h gs) SUBSET hs`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe pd fin gsp inj deg1 hval ft0 ft1 sub gen0 gen1" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`] cgp_pic0_carrier) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)` THEN
      DISCH_TAC THEN
    SUBGOAL_THEN
     `frag_support (FST(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)))
       SUBSET {w | curve_place (k,l) (h:A->B) w} /\
      frag_support
        (FST(SND(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))))
          SUBSET {w | curve_place (k,l) h w} /\
      SND(SND(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))) IN
        group_carrier
        (product_group gs (\s:(B->bool)#(B->bool). unit_group k)) /\
      curve_divisor_degree (k,l) h
        (FST(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))) = &0 /\
      curve_divisor_degree (k,l) h
        (FST(SND(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)))) = &0
          /\
      (!s:(B->bool)#(B->bool). s IN gs
         ==> dest_frag
           (FST(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))) (FST s)
             = &0 /\
             dest_frag
(FST(SND(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)))) (SND s) =
  &0)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN
       curve_glued_admissible (k:A ring,l:B ring) (h:A->B) gs`
        THEN
      SPEC_TAC(`X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`,
        `X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; curve_glued_admissible; curve_gluing_group;
                  IN_ELIM_THM; PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST;
                  SND] THEN
      REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `t0:(B->bool)->bool`;
                   `t1:(B->bool)->bool`; `hs:((B->bool)frag#(B->bool)frag#
                     ((B->bool)#(B->bool)->A)->bool)->bool`;
                   `FST(X:(B->bool)frag#(B->bool)frag#((B->bool)#
                     (B->bool)->A)):(B->bool)frag`] glued_fst_of_adm) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `t0:(B->bool)->bool`;
                   `t1:(B->bool)->bool`; `hs:((B->bool)frag#(B->bool)frag#
                     ((B->bool)#(B->bool)->A)->bool)->bool`;
                   `FST(SND(X:(B->bool)frag#(B->bool)frag#((B->bool)#
                     (B->bool)->A))):(B->bool)frag`] glued_snd_of_adm) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `t1:(B->bool)->bool`;
                   `hs:((B->bool)frag#(B->bool)frag#((B->bool)#
                     (B->bool)->A)->bool)->bool`;
                   `SND(SND(X:(B->bool)frag#(B->bool)frag#((B->bool)#
                     (B->bool)->A))):(B->bool)#(B->bool)->A`] glued_node) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `(frag_0:(B->bool)frag,frag_0:(B->bool)frag,SND(SND(X:(B->bool)frag#
       (B->bool)frag#((B->bool)#(B->bool)->A)))) IN
      curve_glued_admissible (k,l) (h:A->B) gs`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `SND(SND(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))) IN
         group_carrier
          (product_group gs (\s:(B->bool)#(B->bool). unit_group (k:A ring)))`
        THEN
      REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                  PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST; SND;
                  FRAG_SUPPORT_0; EMPTY_SUBSET; CURVE_DIVISOR_DEGREE_0;
                  DEST_FRAG_0] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(FST(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)),
       frag_0:(B->bool)frag,
       RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring))) IN
      curve_glued_admissible (k,l) (h:A->B) gs /\
      (frag_0:(B->bool)frag,
        FST(SND(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))),
       RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring))) IN
      curve_glued_admissible (k,l) (h:A->B) gs`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                  PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FST; SND;
                  FRAG_SUPPORT_0; EMPTY_SUBSET; PRODUCT_GROUP;
                  UNIT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; RING_UNIT_1;
                  CURVE_DIVISOR_DEGREE_0; DEST_FRAG_0; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (curve_gluing_group (k,l) (h:A->B) gs)
       (FST(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)),
         frag_0:(B->bool)frag,
        RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring)))
       (frag_0,FST(SND(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A))),
         RESTRICTION gs (\s. ring_1 k)) IN
      curve_glued_admissible (k,l) h gs`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`] cgp_admissible_subgroup)
        THEN
      REWRITE_TAC[subgroup_of] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`; `X:(B->bool)frag#
                     (B->bool)frag#((B->bool)#(B->bool)->A)`] glued_adm_split)
                       THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(X:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)) IN
       curve_glued_admissible (k:A ring,l:B ring) (h:A->B) gs`
        THEN
      SIMP_TAC[curve_glued_admissible; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_binary "subgroup_of" (concl th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`] glued_mk_hom) THEN
    ASM_REWRITE_TAC[group_homomorphism] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; cgp_admissible_subgroup] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  MATCH_MP_TAC glued_all THEN
  MAP_EVERY EXISTS_TAC [`t0:(B->bool)->bool`; `t1:(B->bool)->bool`] THEN
  ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`] cgp_pic0_carrier) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `(frag_sub (frag_of p) (frag_of q):(B->bool)frag,frag_0:(B->bool)frag,
         RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring)))` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`; `p:B->bool`; `q:B->bool`]
                    glued_gen_adm) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`p:B->bool`; `q:B->bool`] THEN
      ASM_REWRITE_TAC[FST; SND; PRODUCT_GROUP; UNIT_GROUP]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`] cgp_pic0_carrier) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `(frag_0:(B->bool)frag,frag_sub (frag_of p) (frag_of q):(B->bool)frag,
         RESTRICTION gs (\s:(B->bool)#(B->bool). ring_1 (k:A ring)))` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`; `p:B->bool`; `q:B->bool`]
                    glued_gen_adm) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`p:B->bool`; `q:B->bool`] THEN
      ASM_REWRITE_TAC[FST; SND; PRODUCT_GROUP; UNIT_GROUP]]]);;
