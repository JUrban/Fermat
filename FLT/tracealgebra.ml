(* ========================================================================= *)
(* The trace algebra descends, at n = 2. Let hb: l -> b make b a finite      *)
(* l-module, pb a residue map of the local ring b onto k, of characteristic  *)
(* other than 2, rho: G -> GL2(b) with absolutely irreducible reduction, c   *)
(* an involution of G with det(rhobar c) = -1, and T a subring of b that     *)
(* contains hb(l) and every trace of rho. Then some gam in GL2(b) conjugates *)
(* every rho(g) into 2 x 2 matrices over T (TRACE_ALGEBRA_DESCENDS_2).       *)
(*                                                                           *)
(* Route, the plan: b is integral over T, so a unit of b lying in T is a     *)
(* unit of T (SUBRING_FINITE_ALGEBRA_RING_INV), and 2 is a unit              *)
(* (RESIDUE_MAP_RING_OF_NUM_2_UNIT). An absolutely irreducible rbar moves    *)
(* every nonzero vector of k^2 off its line                                  *)
(* (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_NO_LINE_DET_2, from the definition  *)
(* with the endomorphism E21 or E12), so det[v | rho(g) v] is a unit of b    *)
(* for some g whenever v is not 0 modulo the maximal ideal                   *)
(* (RESIDUE_ABSOLUTELY_IRREDUCIBLE_NO_LINE_UNIT_2). M = rho(c) has trace 0   *)
(* and determinant -1 (GENERAL_LINEAR_INVOLUTION_TRACE_DET_2), and the basis *)
(* v+ = (1 + M)u (not 0 mod m), v- = (1 - M) rho(h0) v+, with h0 as above,   *)
(* has determinant 2 det[v+ | rho(h0) v+], a unit; in it rho(c) is           *)
(* diag(1,-1), 2 c(h0) = 1, and some b(h1) is a unit                         *)
(* (GENERAL_LINEAR_INVOLUTION_ADAPTED_BASIS_2). There the diagonal entries   *)
(* are (tr rho(g) +/- tr rho(cg))/2, b(g) c(h) = a(gh) - a(g) a(h), b(g) = 2 *)
(* b(g) c(h0) and c(g) = b(h1)^-1 (b(h1) c(g)), so every entry lies in T     *)
(* (GENERAL_LINEAR_INVOLUTION_ENTRIES_SUBRING_2). Choosing v- this way makes *)
(* c(h0) = 1/2, so the final diagonal rescaling is not needed. The           *)
(* hypothesis residue_map (l,k) pl of the text is not used.                  *)
(*                                                                           *)
(* Uses: FLT/matrixdeformations.ml (matrix_action), FLT/artinlocal.ml        *)
(* (residue_map), Library/representations.ml                                 *)
(* (absolutely_irreducible_group_module) and Algebra/integral.ml             *)
(* (FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION, INTEGRAL_EXTENSION_UNIT), loaded  *)
(* in that order.                                                            *)
(* ========================================================================= *)

needs "FLT/matrixdeformations.ml";;
needs "FLT/artinlocal.ml";;
needs "Library/representations.ml";;
needs "Algebra/integral.ml";;

(* ------------------------------------------------------------------------- *)
(* Units of a finite algebra that lie in a subring; the unit 2.              *)
(* ------------------------------------------------------------------------- *)

(* If b is finite over l along hb and t is a subring of b containing hb(l),  *)
(* then b is integral over t (FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION,         *)
(* INTEGRAL_ELEMENT_OVER_SUBRING), so an element of t that is a unit of b    *)
(* has its inverse in t (INTEGRAL_EXTENSION_UNIT).                           *)

let SUBRING_FINITE_ALGEBRA_RING_INV = prove
 (`!(l:L ring) (b:B ring) (hb:L->B) (t:B->bool) (w:B).
        ring_homomorphism(l,b) hb /\
        finitely_generated_module l (algebra_module (l,b) hb) /\
        t subring_of b /\ IMAGE hb (ring_carrier l) SUBSET t /\
        w IN t /\ ring_unit b w
        ==> ring_inv b w IN t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated b (t:B->bool)`; `b:B ring`; `I:B->B`;
                 `w:B`] INTEGRAL_EXTENSION_UNIT) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_UNIT_SUBRING_GENERATED;
               I_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[integral_extension] THEN CONJ_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `hb:L->B`; `t:B->bool`; `x:B`]
      INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `hb:L->B`]
      FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
    ASM_REWRITE_TAC[finite_algebra; integral_extension] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION]]);;

(* 2 is a unit of a ring with a residue map onto a field of characteristic   *)
(* other than 2.                                                             *)

let RESIDUE_MAP_RING_OF_NUM_2_UNIT = prove
 (`!(b:B ring) (k:K ring) (pb:B->K).
        residue_map (b,k) pb /\ ~(ring_char k = 2)
        ==> ring_unit b (ring_of_num b 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`; `ring_of_num b 2:B`]
    RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
    th]) THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
  MP_TAC PRIME_2 THEN REWRITE_TAC[prime] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_char(k:K ring)` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_CHAR_EQ_1] THEN
  ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* Lines moved by an absolutely irreducible representation on k^2.           *)
(* ------------------------------------------------------------------------- *)

(* Over a field k, an absolutely irreducible r: G -> GL2(k) moves every      *)
(* nonzero (x,y) off its line: x (r(g)(x,y))_2 <> y (r(g)(x,y))_1 for some g *)
(* in G. From the definition: the endomorphism E12 (if x = 0) or E21         *)
(* (otherwise) maps (x,y) off its line, yet it is a combination of the r(g). *)

let ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_NO_LINE_DET_2 = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) x y.
        field k /\
        group_homomorphism (G,general_linear_group k) r /\
        absolutely_irreducible_group_module k G
         (free_module k {i | i < dimindex(:2)}) (matrix_action k r) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ~(x = ring_0 k /\ y = ring_0 k)
        ==> ?g. g IN group_carrier G /\
                ~(ring_mul k x
                   (ring_add k (ring_mul k ((r g)$2$1) x)
                               (ring_mul k ((r g)$2$2) y)) =
                  ring_mul k y
                   (ring_add k (ring_mul k ((r g)$1$1) x)
                               (ring_mul k ((r g)$1$2) y)))`,
  let derive_tac carr tm =
    W(fun (asl,w) ->
       let eq = if is_neg w then rand w else lhand w in
       MP_TAC(RING_RULE(mk_imp(carr,mk_imp(eq,tm)))) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
       DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`; GSYM NOT_FORALL_THM] THEN
  DISCH_TAC THEN
  ABBREV_TAC `v:K^2 = lambda i. if i = 1 then x else y` THEN
  SUBGOAL_THEN `(v:K^2)$1 = x /\ (v:K^2)$2 = y` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector k (v:K^2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:K^2^2. ring_matrix k m
              ==> (ring_matrix_vector_mul k m v)$1 =
                  ring_add k (ring_mul k (m$1$1) x) (ring_mul k (m$1$2) y) /\
                  (ring_matrix_vector_mul k m v)$2 =
                  ring_add k (ring_mul k (m$2$1) x) (ring_mul k (m$2$2) y)`
  (LABEL_TAC "comp") THENL
   [REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
    REPEAT STRIP_TAC THEN
    SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_mul k x ((ring_matrix_vector_mul k ((r:H->K^2^2) g) v)$2) =
            ring_mul k y ((ring_matrix_vector_mul k (r g) v)$1)`
  (LABEL_TAC "line") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix k ((r:H->K^2^2) g)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    USE_THEN "comp" (MP_TAC o SPEC `(r:H->K^2^2) g`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `X:K^2^2 = if x = ring_0 k
              then ring_mat2 (ring_0 k) (ring_1 k) (ring_0 k) (ring_0 k)
              else ring_mat2 (ring_0 k) (ring_0 k) (ring_1 k) (ring_0 k)` THEN
  SUBGOAL_THEN `ring_matrix k (X:K^2^2)` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `unshift_vector o ring_matrix_vector_mul k (X:K^2^2) o shift_vector` o
    CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [absolutely_irreducible_group_module]) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_MATRIX_SHIFT] THEN
  REWRITE_TAC[NOT_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:H->bool`; `c:H->K`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `unshift_vector(v:K^2)`) THEN
  ASM_SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE; o_THM;
               SHIFT_VECTOR_UNSHIFT_VECTOR; matrix_action;
               FREE_MODULE_OPERATIONS] THEN
  DISCH_THEN(fun th -> MP_TAC(AP_THM th `1`) THEN MP_TAC(AP_THM th `0`)) THEN
  REWRITE_TAC[DIMINDEX_2] THEN
  SUBGOAL_THEN
   `!i. i < 2
        ==> group_sum (FST(free_module k {i | i < 2})) s
             (\g. RESTRICTION {i | i < 2}
                   (\j. ring_mul k ((c:H->K) g)
                        (unshift_vector
                          (ring_matrix_vector_mul k ((r:H->K^2^2) g) v) j))) i =
            ring_sum k s
             (\g. ring_mul k (c g)
                    ((ring_matrix_vector_mul k (r g) v)$(i + 1)))`
  (fun th -> SIMP_TAC[th; ARITH]) THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FREE_MODULE_GROUP_SUM_APPLY o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[unshift_vector; RESTRICTION; IN_ELIM_THM; DIMINDEX_2] THEN
      MP_TAC(ISPECL [`k:K ring`; `(r:H->K^2^2) g`; `v:K^2`]
        RING_VECTOR_MATRIX_VECTOR_MUL) THEN
      REWRITE_TAC[ring_vector; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; unshift_vector; DIMINDEX_2];
    ALL_TAC] THEN
  REWRITE_TAC[unshift_vector; RESTRICTION; IN_ELIM_THM; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(LABEL_TAC "e1") THEN DISCH_THEN(LABEL_TAC "e2") THEN
  SUBGOAL_THEN
   `!g. g IN s
        ==> (c:H->K) g IN ring_carrier k /\
            (ring_matrix_vector_mul k ((r:H->K^2^2) g) v)$1 IN
            ring_carrier k /\
            (ring_matrix_vector_mul k (r g) v)$2 IN ring_carrier k`
  (LABEL_TAC "carr") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `(r:H->K^2^2) g`; `v:K^2`]
      RING_VECTOR_MATRIX_VECTOR_MUL) THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN ARITH_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k x ((ring_matrix_vector_mul k (X:K^2^2) v)$2) =
    ring_mul k y ((ring_matrix_vector_mul k X v)$1)`
  MP_TAC THENL
   [REMOVE_THEN "e1" SUBST1_TAC THEN REMOVE_THEN "e2" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`;
      `\g. ring_mul k ((c:H->K) g)
             ((ring_matrix_vector_mul k ((r:H->K^2^2) g) v)$2)`;
      `x:K`; `s:H->bool`] RING_SUM_LMUL) THEN
    MP_TAC(ISPECL
     [`k:K ring`;
      `\g. ring_mul k ((c:H->K) g)
             ((ring_matrix_vector_mul k ((r:H->K^2^2) g) v)$1)`;
      `y:K`; `s:H->bool`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "carr" (MP_TAC o SPEC `g:H`) THEN
    REMOVE_THEN "line" (MP_TAC o SPEC `g:H`) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(x:K) IN ring_carrier k` THEN
    UNDISCH_TAC `(y:K) IN ring_carrier k` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  REMOVE_THEN "comp" (MP_TAC o SPEC `X:K^2^2`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  EXPAND_TAC "X" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THENL
   [derive_tac `(x:K) IN ring_carrier k /\ (y:K) IN ring_carrier k`
               `ring_mul k (y:K) y = ring_0 k` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN ASM_SMT_TAC[];
    derive_tac `(x:K) IN ring_carrier k /\ (y:K) IN ring_carrier k`
               `ring_mul k (x:K) x = ring_0 k` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]]);;

(* The local form: if rho: G -> GL2(b) reduces along a residue map pb to an  *)
(* absolutely irreducible representation and (x,y) is not 0 modulo the       *)
(* maximal ideal, then det[(x,y) | rho(g)(x,y)] is a unit of b for some g.   *)

let RESIDUE_ABSOLUTELY_IRREDUCIBLE_NO_LINE_UNIT_2 = prove
 (`!(G:H group) (b:B ring) (k:K ring) (pb:B->K) (rho:H->B^2^2) x y.
        residue_map (b,k) pb /\
        group_homomorphism (G,general_linear_group b) rho /\
        absolutely_irreducible_group_module k G
         (free_module k {i | i < dimindex(:2)})
         (matrix_action k (\g. ring_matrix_map pb (rho g))) /\
        x IN ring_carrier b /\ y IN ring_carrier b /\
        ~(pb x = ring_0 k /\ pb y = ring_0 k)
        ==> ?g. g IN group_carrier G /\
                ring_unit b
                 (ring_sub b
                   (ring_mul b x
                     (ring_add b (ring_mul b ((rho g)$2$1) x)
                                 (ring_mul b ((rho g)$2$2) y)))
                   (ring_mul b y
                     (ring_add b (ring_mul b ((rho g)$1$1) x)
                                 (ring_mul b ((rho g)$1$2) y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(b,k) (pb:B->K)` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `G:H group`;
    `\g. ring_matrix_map (pb:B->K) ((rho:H->B^2^2) g)`;
    `(pb:B->K) x`; `(pb:B->K) y`]
   ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_NO_LINE_DET_2) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`G:H group`; `b:B ring`; `k:K ring`; `pb:B->K`;
                   `rho:H->B^2^2`] GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:H` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix b ((rho:H->B^2^2) g)` MP_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
    ALL_TAC] THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  DISCH_TAC THEN
  ABBREV_TAC `z1 = ring_add b (ring_mul b (((rho:H->B^2^2) g)$1$1) x)
                              (ring_mul b ((rho g)$1$2) (y:B))` THEN
  ABBREV_TAC `z2 = ring_add b (ring_mul b (((rho:H->B^2^2) g)$2$1) x)
                              (ring_mul b ((rho g)$2$2) (y:B))` THEN
  SUBGOAL_THEN `(z1:B) IN ring_carrier b /\ (z2:B) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["z1"; "z2"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pb:B->K) z1 =
    ring_add k (ring_mul k (pb (((rho:H->B^2^2) g)$1$1)) (pb x))
               (ring_mul k (pb ((rho g)$1$2)) (pb y)) /\
    pb z2 =
    ring_add k (ring_mul k (pb (((rho:H->B^2^2) g)$2$1)) (pb x))
               (ring_mul k (pb ((rho g)$2$2)) (pb y))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["z1"; "z2"] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `k:K ring`; `pb:B->K`;
    `ring_sub b (ring_mul b x z2) (ring_mul b y (z1:B))`]
   RESIDUE_MAP_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]) THEN
  MAP_EVERY (fun t ->
    SUBGOAL_THEN (mk_comb(mk_comb(`(IN):K->(K->bool)->bool`,
                                  mk_comb(`pb:B->K`,t)),
                          `ring_carrier(k:K ring)`)) ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC])
   [`x:B`; `y:B`; `((rho:H->B^2^2) g)$1$1`; `((rho:H->B^2^2) g)$1$2`;
    `((rho:H->B^2^2) g)$2$1`; `((rho:H->B^2^2) g)$2$2`] THEN
  MATCH_MP_TAC(MESON[RING_SUB_EQ_0]
   `(u:K) IN ring_carrier k /\ (v:K) IN ring_carrier k /\ ~(u = v)
    ==> ~(ring_sub k u v = ring_0 k)`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The involution rho(c) and the adapted basis.                              *)
(* ------------------------------------------------------------------------- *)

(* An involution m of b^2 (b local, residue field of characteristic other    *)
(* than 2) whose determinant is -1 modulo the maximal ideal has trace 0 and  *)
(* determinant -1: its reduction is not scalar, so one of m12, m21 and m11 - *)
(* m22 is a unit u, and m^2 = 1 gives (m11 + m22) u = 0.                     *)

let GENERAL_LINEAR_INVOLUTION_TRACE_DET_2 = prove
 (`!(b:B ring) (k:K ring) (pb:B->K) (m:B^2^2).
        residue_map (b,k) pb /\ ~(ring_char k = 2) /\
        ring_matrix b m /\ ring_matrix_mul b m m = ring_matrix_1 b /\
        pb(ring_matrix_det b m) = ring_neg k (ring_1 k)
        ==> ring_add b (m$1$1) (m$2$2) = ring_0 b /\
            ring_matrix_det b m = ring_neg b (ring_1 b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(b,k) (pb:B->K)` ASSUME_TAC THENL
   [ASM_MESON_TAC[residue_map; RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:K ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`]
      RESIDUE_MAP_RING_OF_NUM_2_UNIT) THEN
    MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`; `ring_of_num b 2:B`]
      RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_matrix b (m:B^2^2)` THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`p = (m:B^2^2)$1$1`; `q = (m:B^2^2)$1$2`;
    `r = (m:B^2^2)$2$1`; `s = (m:B^2^2)$2$2`] THEN
  SUBGOAL_THEN `m:B^2^2 = ring_mat2 p q r s` SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MAT2_COMPONENT]) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_det"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_mul"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
  STRIP_TAC THEN
  (* the images in k *)
  MAP_EVERY (fun t ->
    SUBGOAL_THEN (mk_comb(mk_comb(`(IN):K->(K->bool)->bool`,
                                  mk_comb(`pb:B->K`,t)),
                          `ring_carrier(k:K ring)`)) ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC])
   [`p:B`; `q:B`; `r:B`; `s:B`] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k ((pb:B->K) p) (pb p)) (ring_mul k (pb q) (pb r)) =
    ring_1 k /\
    ring_sub k (ring_mul k (pb p) (pb s)) (ring_mul k (pb q) (pb r)) =
    ring_neg k (ring_1 (k:K ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM `pb:B->K` o check (fun th ->
        concl th = `ring_add b (ring_mul b p p) (ring_mul b q r) =
                    ring_1 (b:B ring)`));
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        lhs(concl th) = `(pb:B->K)(ring_sub b (ring_mul b p s)
                                              (ring_mul b q r))`))] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_1 th;
                   RING_SUB; RING_MUL; RING_ADD]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u. ring_unit b u /\ ring_mul b (ring_add b p s) u = ring_0 (b:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(pb:B->K) q = ring_0 k` THENL
     [ALL_TAC;
      EXISTS_TAC `q:B` THEN
      ASM_SIMP_TAC[RESIDUE_MAP_UNIT |> ISPECL [`b:B ring`; `k:K ring`;
                                              `pb:B->K`]] THEN
      UNDISCH_TAC `ring_add b (ring_mul b p q) (ring_mul b q s) =
                   ring_0 (b:B ring)` THEN
      MAP_EVERY UNDISCH_TAC [`(p:B) IN ring_carrier b`; `(q:B) IN ring_carrier
        b`;
                             `(s:B) IN ring_carrier b`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE] THEN
    ASM_CASES_TAC `(pb:B->K) r = ring_0 k` THENL
     [ALL_TAC;
      EXISTS_TAC `r:B` THEN
      ASM_SIMP_TAC[RESIDUE_MAP_UNIT |> ISPECL [`b:B ring`; `k:K ring`;
                                              `pb:B->K`]] THEN
      UNDISCH_TAC `ring_add b (ring_mul b r p) (ring_mul b s r) =
                   ring_0 (b:B ring)` THEN
      MAP_EVERY UNDISCH_TAC [`(p:B) IN ring_carrier b`; `(r:B) IN ring_carrier
        b`;
                             `(s:B) IN ring_carrier b`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE] THEN
    EXISTS_TAC `ring_sub b p s:B` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`; `ring_sub b p s:B`]
        RESIDUE_MAP_UNIT) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
        th]) THEN
      DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k 2 = ring_0 (k:K ring))` THEN
      REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`ring_sub k ((pb:B->K) p) (pb s) = ring_0 k`;
        `ring_add k (ring_mul k ((pb:B->K) p) (pb p)) (ring_mul k (pb q) (pb
          r)) =
         ring_1 k`;
        `ring_sub k (ring_mul k ((pb:B->K) p) (pb s)) (ring_mul k (pb q) (pb
          r)) =
         ring_neg k (ring_1 k)`;
        `(pb:B->K) q = ring_0 k`; `(pb:B->K) r = ring_0 k`;
        `(pb:B->K) p IN ring_carrier k`; `(pb:B->K) s IN ring_carrier k`;
        `(pb:B->K) q IN ring_carrier k`; `(pb:B->K) r IN ring_carrier k`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      UNDISCH_TAC `ring_add b (ring_mul b p p) (ring_mul b q r) =
                   ring_1 (b:B ring)` THEN
      UNDISCH_TAC `ring_add b (ring_mul b r q) (ring_mul b s s) =
                   ring_1 (b:B ring)` THEN
      MAP_EVERY UNDISCH_TAC [`(p:B) IN ring_carrier b`; `(q:B) IN ring_carrier
        b`;
                             `(r:B) IN ring_carrier b`; `(s:B) IN ring_carrier
                               b`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add b p s = ring_0 (b:B ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b:B ring`; `u:B`] RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv b u IN ring_carrier (b:B ring) /\
                  (u:B) IN ring_carrier b`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul b (ring_add b p s) u = ring_0 (b:B ring)` THEN
    MAP_EVERY UNDISCH_TAC [`(p:B) IN ring_carrier b`; `(s:B) IN ring_carrier b`;
                           `ring_inv b u IN ring_carrier (b:B ring)`;
                           `(u:B) IN ring_carrier b`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `ring_add b p s = ring_0 (b:B ring)` THEN
  UNDISCH_TAC `ring_add b (ring_mul b p p) (ring_mul b q r) =
               ring_1 (b:B ring)` THEN
  MAP_EVERY UNDISCH_TAC [`(p:B) IN ring_carrier b`; `(q:B) IN ring_carrier b`;
                         `(r:B) IN ring_carrier b`; `(s:B) IN ring_carrier
                           b`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE);;

(* The adapted basis. With M = rho(c), v+ = (1 + M)u not 0 modulo the        *)
(* maximal ideal (u = e1 or e2), h0 with det[v+ | rho(h0) v+] a unit         *)
(* (RESIDUE_ABSOLUTELY_IRREDUCIBLE_NO_LINE_UNIT_2) and v- = (1 - M) rho(h0)  *)
(* v+, the matrix Gamma = [v+ | v-] has determinant 2 det[v+ | rho(h0) v+],  *)
(* a unit. Then gam = Gamma^-1 conjugates rho(c) to diag(1,-1) and makes 2   *)
(* (gam rho(h0) gam^-1)_21 = 1, and the same lemma at v- gives h1 with (gam  *)
(* rho(h1) gam^-1)_12 a unit.                                                *)

let GENERAL_LINEAR_INVOLUTION_ADAPTED_BASIS_2 = prove
 (`!(G:H group) (b:B ring) (k:K ring) (pb:B->K) (rho:H->B^2^2) (c:H).
        residue_map (b,k) pb /\ ~(ring_char k = 2) /\
        group_homomorphism (G,general_linear_group b) rho /\
        absolutely_irreducible_group_module k G
         (free_module k {i | i < dimindex(:2)})
         (matrix_action k (\g. ring_matrix_map pb (rho g))) /\
        c IN group_carrier G /\ group_mul G c c = group_id G /\
        ring_matrix_det k (ring_matrix_map pb (rho c)) = ring_neg k (ring_1 k)
        ==> ?gam h0 h1.
              gam IN group_carrier(general_linear_group b) /\
              h0 IN group_carrier G /\ h1 IN group_carrier G /\
              group_conjugation (general_linear_group b) gam (rho c) =
              ring_mat2 (ring_1 b) (ring_0 b) (ring_0 b)
                        (ring_neg b (ring_1 b)) /\
              ring_mul b (ring_of_num b 2)
               ((group_conjugation (general_linear_group b) gam
                  (rho h0))$2$1) =
              ring_1 b /\
              ring_unit b
               ((group_conjugation (general_linear_group b) gam
                  (rho h1))$1$2)`,
  let carrier_mem th =
    let c = concl th in
    try let l,r = dest_binary "IN" c in
        is_var l && r = `ring_carrier(b:B ring)`
    with Failure _ -> false in
  let RR_TAC ls =
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ls THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check carrier_mem)) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE in
  let ENTRIES_TAC m names =
    SUBGOAL_THEN (mk_comb(`ring_matrix(b:B ring):B^2^2->bool`,m)) MP_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
    MAP_EVERY (fun (v,t) ->
      ABBREV_TAC(mk_eq(mk_var(v,`:B`),vsubst [m,`m:B^2^2`] t)))
     (zip names [`(m:B^2^2)$1$1`; `(m:B^2^2)$1$2`;
                 `(m:B^2^2)$2$1`; `(m:B^2^2)$2$2`]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(b,k) (pb:B->K)` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`]
    RESIDUE_MAP_RING_OF_NUM_2_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:K ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`; `ring_of_num b 2:B`]
      RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  (* the involution M = rho c *)
  SUBGOAL_THEN
   `ring_matrix_mul b ((rho:H->B^2^2) c) (rho c) = ring_matrix_1 b`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:H group`; `general_linear_group b:(B^2^2)group`;
                   `rho:H->B^2^2`] GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`c:H`; `c:H`]) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (G,general_linear_group b) (rho:H->B^2^2)`)) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix b ((rho:H->B^2^2) c)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`; `(rho:H->B^2^2) c`]
    GENERAL_LINEAR_INVOLUTION_TRACE_DET_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`; `(rho:H->B^2^2) c`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    STRIP_TAC] THEN
  ENTRIES_TAC `(rho:H->B^2^2) c` ["p"; "q"; "r"; "s"] THEN
  SUBGOAL_THEN `(rho:H->B^2^2) c = ring_mat2 p q r s` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
    `ring_matrix_det b (ring_mat2 p q r s) = ring_neg b (ring_1 (b:B
      ring))`)) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN DISCH_THEN(LABEL_TAC "det") THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
    `ring_matrix_mul b (ring_mat2 p q r s) (ring_mat2 p q r s) =
     ring_matrix_1 (b:B ring)`)) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m11") (CONJUNCTS_THEN2
    (LABEL_TAC "m12") (CONJUNCTS_THEN2 (LABEL_TAC "m21")
    (LABEL_TAC "m22")))) THEN
  FIRST_X_ASSUM(LABEL_TAC "tr" o check (fun th ->
    concl th = `ring_add b p s = ring_0 (b:B ring)`)) THEN
  (* a vector v+ = (1 + M)u that is not 0 mod m *)
  SUBGOAL_THEN
   `?u1 u2. u1 IN ring_carrier b /\ u2 IN ring_carrier b /\
            ~((pb:B->K)(ring_add b (ring_mul b (ring_add b (ring_1 b) p) u1)
                                   (ring_mul b q u2)) = ring_0 k /\
              pb(ring_add b (ring_mul b r u1)
                            (ring_mul b (ring_add b (ring_1 b) s) u2)) =
              ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC
     `(pb:B->K)(ring_add b (ring_1 b) p) = ring_0 k /\ pb r = ring_0 k` THENL
     [MAP_EVERY EXISTS_TAC [`ring_0 b:B`; `ring_1 b:B`] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_RID;
                   RING_ADD_LZERO; RING_ADD; RING_MUL] THEN
      STRIP_TAC THEN UNDISCH_TAC `~(ring_of_num k 2 = ring_0 (k:K ring))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_of_num b 2 =
        ring_add b (ring_add b (ring_1 b) p) (ring_add b (ring_1 b) (s:B))`
      MP_TAC THENL [RR_TAC ["tr"]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `pb:B->K`) THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th -> W(fun (asl,w) ->
        MP_TAC(PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_ADD th)
                          (lhand w)))) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_1]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_ADD_LZERO; RING_0];
      MAP_EVERY EXISTS_TAC [`ring_1 b:B`; `ring_0 b:B`] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_RID;
                   RING_ADD_RZERO; RING_ADD; RING_MUL]];
    ALL_TAC] THEN
  ABBREV_TAC `x1 = ring_add b (ring_mul b (ring_add b (ring_1 b) p) u1)
                              (ring_mul b q (u2:B))` THEN
  POP_ASSUM(LABEL_TAC "x1") THEN
  ABBREV_TAC `x2 = ring_add b (ring_mul b r u1)
                              (ring_mul b (ring_add b (ring_1 b) s)
                                (u2:B))` THEN
  POP_ASSUM(LABEL_TAC "x2") THEN
  SUBGOAL_THEN `(x1:B) IN ring_carrier b /\ (x2:B) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x1"; "x2"] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add b (ring_mul b p x1) (ring_mul b q x2) = (x1:B) /\
    ring_add b (ring_mul b r x1) (ring_mul b s x2) = (x2:B)`
  (CONJUNCTS_THEN2 (LABEL_TAC "F1") (LABEL_TAC "F2")) THENL
   [CONJ_TAC THEN RR_TAC ["x1"; "x2"; "m11"; "m12"; "m21"; "m22"];
    ALL_TAC] THEN
  (* h0 from the residual irreducibility at v+ *)
  MP_TAC(ISPECL [`G:H group`; `b:B ring`; `k:K ring`; `pb:B->K`;
                 `rho:H->B^2^2`; `x1:B`; `x2:B`]
    RESIDUE_ABSOLUTELY_IRREDUCIBLE_NO_LINE_UNIT_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:H` STRIP_ASSUME_TAC) THEN
  ENTRIES_TAC `(rho:H->B^2^2) h0` ["e11"; "e12"; "e21"; "e22"] THEN
  SUBGOAL_THEN `(rho:H->B^2^2) h0 = ring_mat2 e11 e12 e21 e22`
  (LABEL_TAC "Mh0") THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `z1 = ring_add b (ring_mul b e11 x1) (ring_mul b e12 (x2:B))` THEN
  POP_ASSUM(LABEL_TAC "z1") THEN
  ABBREV_TAC `z2 = ring_add b (ring_mul b e21 x1) (ring_mul b e22 (x2:B))` THEN
  POP_ASSUM(LABEL_TAC "z2") THEN
  SUBGOAL_THEN `(z1:B) IN ring_carrier b /\ (z2:B) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["z1"; "z2"] THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `y1 = ring_sub b (ring_mul b (ring_sub b (ring_1 b) p) z1)
                              (ring_mul b q (z2:B))` THEN
  POP_ASSUM(LABEL_TAC "y1") THEN
  ABBREV_TAC `y2 = ring_sub b (ring_mul b (ring_sub b (ring_1 b) s) z2)
                              (ring_mul b r (z1:B))` THEN
  POP_ASSUM(LABEL_TAC "y2") THEN
  SUBGOAL_THEN `(y1:B) IN ring_carrier b /\ (y2:B) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["y1"; "y2"] THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add b (ring_mul b p y1) (ring_mul b q y2) = ring_neg b (y1:B) /\
    ring_add b (ring_mul b r y1) (ring_mul b s y2) = ring_neg b (y2:B)`
  (CONJUNCTS_THEN2 (LABEL_TAC "F3") (LABEL_TAC "F4")) THENL
   [CONJ_TAC THEN RR_TAC ["y1"; "y2"; "m11"; "m12"; "m21"; "m22"];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul b (ring_of_num b 2)
     (ring_sub b (ring_mul b x1 z2) (ring_mul b x2 (z1:B))) =
    ring_sub b (ring_mul b x1 y2) (ring_mul b y1 x2)`
  (LABEL_TAC "F5") THENL
   [RR_TAC ["x1"; "x2"; "y1"; "y2"; "tr"; "det"]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit b (ring_sub b (ring_mul b x1 y2) (ring_mul b y1 (x2:B)))`
  ASSUME_TAC THENL
   [USE_THEN "F5" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_UNIT_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* h1 from the residual irreducibility at v- *)
  MP_TAC(ISPECL [`G:H group`; `b:B ring`; `k:K ring`; `pb:B->K`;
                 `rho:H->B^2^2`; `y1:B`; `y2:B`]
    RESIDUE_ABSOLUTELY_IRREDUCIBLE_NO_LINE_UNIT_2) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`;
                   `ring_sub b (ring_mul b x1 y2) (ring_mul b y1 (x2:B))`]
      RESIDUE_MAP_UNIT) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]) THEN
    MAP_EVERY (fun t ->
      SUBGOAL_THEN (mk_comb(mk_comb(`(IN):K->(K->bool)->bool`,
                                    mk_comb(`pb:B->K`,t)),
                            `ring_carrier(k:K ring)`)) ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC])
     [`x1:B`; `x2:B`] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_SUB_REFL; RING_0];
    DISCH_THEN(X_CHOOSE_THEN `h1:H` STRIP_ASSUME_TAC)] THEN
  ENTRIES_TAC `(rho:H->B^2^2) h1` ["f11"; "f12"; "f21"; "f22"] THEN
  SUBGOAL_THEN `(rho:H->B^2^2) h1 = ring_mat2 f11 f12 f21 f22`
  (LABEL_TAC "Mh1") THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the conjugating matrix *)
  SUBGOAL_THEN
   `ring_mat2 x1 y1 x2 y2 IN group_carrier(general_linear_group (b:B ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2]; ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_inv b (ring_mat2 x1 y1 x2 y2):B^2^2` THEN
  MAP_EVERY EXISTS_TAC [`h0:H`; `h1:H`] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group b:(B^2^2)group`;
                   `ring_mat2 x1 y1 x2 y2:B^2^2`] GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[group_conjugation; GENERAL_LINEAR_GROUP] THEN
  MP_TAC(ISPECL [`general_linear_group b:(B^2^2)group`;
                 `ring_mat2 x1 y1 x2 y2:B^2^2`] GROUP_INV_INV) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY (fun l -> USE_THEN l SUBST1_TAC) ["Mh0"; "Mh1"] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2] THEN
  ABBREV_TAC
   `di = ring_inv b (ring_sub b (ring_mul b x1 y2) (ring_mul b y1 (x2:B)))` THEN
  SUBGOAL_THEN `(di:B) IN ring_carrier b` ASSUME_TAC THENL
   [EXPAND_TAC "di" THEN ASM_SIMP_TAC[RING_INV; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul b (ring_sub b (ring_mul b x1 y2) (ring_mul b y1 x2)) di =
    ring_1 (b:B ring)`
  (LABEL_TAC "F6") THENL
   [EXPAND_TAC "di" THEN MATCH_MP_TAC RING_MUL_RINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MUL; RING_ADD; RING_NEG] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THENL
   [RR_TAC ["F1"; "F2"; "F6"];
    RR_TAC ["F3"; "F4"];
    RR_TAC ["F1"; "F2"];
    RR_TAC ["F3"; "F4"; "F6"];
    RR_TAC ["z1"; "z2"; "F5"; "F6"];
    ALL_TAC] THEN
  ABBREV_TAC `w1 = ring_add b (ring_mul b f11 y1) (ring_mul b f12 (y2:B))` THEN
  POP_ASSUM(LABEL_TAC "w1") THEN
  ABBREV_TAC `w2 = ring_add b (ring_mul b f21 y1) (ring_mul b f22 (y2:B))` THEN
  POP_ASSUM(LABEL_TAC "w2") THEN
  SUBGOAL_THEN `(w1:B) IN ring_carrier b /\ (w2:B) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w1"; "w2"] THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    SUBGOAL_THEN
     (mk_eq(rand w,
       `ring_mul b (ring_neg b di)
          (ring_sub b (ring_mul b y1 w2) (ring_mul b y2 (w1:B)))`))
     SUBST1_TAC) THENL
   [RR_TAC ["w1"; "w2"]; ALL_TAC] THEN
  MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_NEG THEN EXPAND_TAC "di" THEN
    MATCH_MP_TAC RING_UNIT_INV THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Entries in the subring generated by the traces.                           *)
(* ------------------------------------------------------------------------- *)

(* If r: G -> GL2(b) has r(c) = diag(1,-1) and every trace in a subring t of *)
(* b that contains the inverses in b of its units of b, 2 is a unit, 2       *)
(* r(h0)_21 = 1 and r(h1)_12 is a unit, then every entry of every r(g) lies  *)
(* in t: the diagonal entries are (tr r(g) +/- tr r(cg))/2, b(g) c(h) =      *)
(* a(gh) - a(g) a(h), b(g) = 2 b(g) c(h0) and c(g) = b(h1)^-1 (b(h1) c(g)).  *)

let GENERAL_LINEAR_INVOLUTION_ENTRIES_SUBRING_2 = prove
 (`!(G:H group) (b:B ring) (t:B->bool) (r:H->B^2^2) (c:H) h0 h1.
        group_homomorphism (G,general_linear_group b) r /\
        t subring_of b /\
        (!w. w IN t /\ ring_unit b w ==> ring_inv b w IN t) /\
        ring_unit b (ring_of_num b 2) /\
        (!g. g IN group_carrier G ==> ring_matrix_trace b (r g) IN t) /\
        c IN group_carrier G /\
        r c = ring_mat2 (ring_1 b) (ring_0 b) (ring_0 b)
                        (ring_neg b (ring_1 b)) /\
        h0 IN group_carrier G /\
        ring_mul b (ring_of_num b 2) ((r h0)$2$1) = ring_1 b /\
        h1 IN group_carrier G /\ ring_unit b ((r h1)$1$2)
        ==> !g i j. g IN group_carrier G /\
                    1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                    ==> (r g)$i$j IN t`,
  let rr_tac carrs =
    MAP_EVERY (fun t -> UNDISCH_TAC t) carrs THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tr") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN `!n. ring_of_num b n IN (t:B->bool)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_of_num]; ALL_TAC] THEN
  ABBREV_TAC `i2 = ring_inv b (ring_of_num b 2):B` THEN
  SUBGOAL_THEN
   `(i2:B) IN t /\ ring_mul b (ring_of_num b 2) i2 = ring_1 b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "i2" THEN CONJ_TAC THENL
     [USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MUL_RINV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(i2:B) IN ring_carrier b` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix b ((r:H->B^2^2) g) /\
            (r g)$1$1 IN ring_carrier b /\ (r g)$1$2 IN ring_carrier b /\
            (r g)$2$1 IN ring_carrier b /\ (r g)$2$2 IN ring_carrier b`
  (LABEL_TAC "carr") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix b ((r:H->B^2^2) g)` MP_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h. g IN group_carrier G /\ h IN group_carrier G
          ==> (r:H->B^2^2)(group_mul G g h) = ring_matrix_mul b (r g) (r h)`
  (LABEL_TAC "mul") THENL
   [MP_TAC(ISPECL [`G:H group`; `general_linear_group b:(B^2^2)group`;
                   `r:H->B^2^2`] GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  (* the trace as a sum of entries *)
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_add b (((r:H->B^2^2) g)$1$1) ((r g)$2$2) IN t`
  (LABEL_TAC "trT") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b:B ring`; `(r:H->B^2^2) g`] RING_MATRIX_TRACE_DET_2) THEN
    ANTS_TAC THENL
     [USE_THEN "carr" (MP_TAC o SPEC `g:H`) THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
    USE_THEN "tr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* left multiplication by r(c) *)
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ((r:H->B^2^2)(group_mul G c g))$1$1 = (r g)$1$1 /\
            (r (group_mul G c g))$2$2 = ring_neg b ((r g)$2$2)`
  (LABEL_TAC "rc") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    USE_THEN "carr" (MP_TAC o SPEC `g:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`c:H`; `g:H`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(r:H->B^2^2) c =
                        ring_mat2 (ring_1 b) (ring_0 b) (ring_0 b)
                                  (ring_neg b (ring_1 b))`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`b:B ring`;
      `ring_mat2 (ring_1 b) (ring_0 b) (ring_0 b)
                 (ring_neg b (ring_1 b)):B^2^2`;
      `(r:H->B^2^2) g`] RING_MATRIX_MUL_2) THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
    ANTS_TAC THENL [SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    MAP_EVERY ABBREV_TAC
     [`a11 = ((r:H->B^2^2) g)$1$1`; `a12 = ((r:H->B^2^2) g)$1$2`;
      `a21 = ((r:H->B^2^2) g)$2$1`; `a22 = ((r:H->B^2^2) g)$2$2`] THEN
    CONJ_TAC THEN
    rr_tac [`(a11:B) IN ring_carrier b`; `(a12:B) IN ring_carrier b`;
            `(a21:B) IN ring_carrier b`; `(a22:B) IN ring_carrier b`];
    ALL_TAC] THEN
  (* the diagonal entries *)
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ((r:H->B^2^2) g)$1$1 IN t /\ (r g)$2$2 IN t`
  (LABEL_TAC "diag") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    USE_THEN "trT" (MP_TAC o SPEC `group_mul G c (g:H)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "rc" (MP_TAC o SPEC `g:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    USE_THEN "trT" (MP_TAC o SPEC `g:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "carr" (MP_TAC o SPEC `g:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MAP_EVERY ABBREV_TAC
     [`a11 = ((r:H->B^2^2) g)$1$1`; `a22 = ((r:H->B^2^2) g)$2$2`] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `a11 = ring_mul b i2 (ring_add b (ring_add b a11 a22)
                                       (ring_add b a11 (ring_neg b (a22:B))))`
      (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
       [UNDISCH_TAC `ring_mul b (ring_of_num b 2) i2 = ring_1 (b:B ring)` THEN
        rr_tac [`(a11:B) IN ring_carrier b`; `(a22:B) IN ring_carrier b`;
                `(i2:B) IN ring_carrier b`];
        ASM_SIMP_TAC[]];
      SUBGOAL_THEN
       `a22 = ring_mul b i2 (ring_add b (ring_add b a11 a22)
                              (ring_neg b (ring_add b a11
                                             (ring_neg b (a22:B)))))`
      (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
       [UNDISCH_TAC `ring_mul b (ring_of_num b 2) i2 = ring_1 (b:B ring)` THEN
        rr_tac [`(a11:B) IN ring_carrier b`; `(a22:B) IN ring_carrier b`;
                `(i2:B) IN ring_carrier b`];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  (* products of off-diagonal entries *)
  SUBGOAL_THEN
   `!g h. g IN group_carrier G /\ h IN group_carrier G
          ==> ring_mul b (((r:H->B^2^2) g)$1$2) ((r h)$2$1) IN t`
  (LABEL_TAC "off") THENL
   [MAP_EVERY X_GEN_TAC [`g:H`; `h:H`] THEN STRIP_TAC THEN
    USE_THEN "diag" (MP_TAC o SPEC `group_mul G g h:H`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    USE_THEN "mul" (MP_TAC o SPECL [`g:H`; `h:H`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`b:B ring`; `(r:H->B^2^2) g`; `(r:H->B^2^2) h`]
      RING_MATRIX_MUL_2) THEN
    ANTS_TAC THENL
     [USE_THEN "carr" (MP_TAC o SPEC `g:H`) THEN
      USE_THEN "carr" (MP_TAC o SPEC `h:H`) THEN ASM_SIMP_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    DISCH_TAC THEN
    USE_THEN "diag" (MP_TAC o SPEC `g:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "diag" (MP_TAC o SPEC `h:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "carr" (MP_TAC o SPEC `g:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "carr" (MP_TAC o SPEC `h:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MAP_EVERY ABBREV_TAC
     [`a11 = ((r:H->B^2^2) g)$1$1`; `a12 = ((r:H->B^2^2) g)$1$2`;
      `b11 = ((r:H->B^2^2) h)$1$1`; `b21 = ((r:H->B^2^2) h)$2$1`] THEN
    SUBGOAL_THEN
     `ring_mul b a12 b21 =
      ring_add b (ring_add b (ring_mul b a11 b11) (ring_mul b a12 b21))
                 (ring_neg b (ring_mul b a11 (b11:B)))`
    SUBST1_TAC THENL
     [rr_tac [`(a11:B) IN ring_carrier b`; `(a12:B) IN ring_carrier b`;
              `(b11:B) IN ring_carrier b`; `(b21:B) IN ring_carrier b`];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the upper right entries *)
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ((r:H->B^2^2) g)$1$2 IN t`
  (LABEL_TAC "up") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    USE_THEN "off" (MP_TAC o SPECL [`g:H`; `h0:H`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "carr" (MP_TAC o SPEC `g:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "carr" (MP_TAC o SPEC `h0:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MAP_EVERY ABBREV_TAC
     [`a12 = ((r:H->B^2^2) g)$1$2`; `b21 = ((r:H->B^2^2) h0)$2$1`] THEN
    SUBGOAL_THEN
     `a12 = ring_mul b (ring_of_num b 2) (ring_mul b a12 (b21:B))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul b (ring_of_num b 2) b21 = ring_1 (b:B ring)` THEN
      rr_tac [`(a12:B) IN ring_carrier b`; `(b21:B) IN ring_carrier b`];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the lower left entries *)
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ((r:H->B^2^2) g)$2$1 IN t`
  (LABEL_TAC "low") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    USE_THEN "off" (MP_TAC o SPECL [`h1:H`; `g:H`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "up" (MP_TAC o SPEC `h1:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "carr" (MP_TAC o SPEC `g:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "carr" (MP_TAC o SPEC `h1:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MAP_EVERY ABBREV_TAC
     [`a12 = ((r:H->B^2^2) h1)$1$2`; `b21 = ((r:H->B^2^2) g)$2$1`] THEN
    SUBGOAL_THEN `ring_inv b a12 IN (t:B->bool)` ASSUME_TAC THENL
     [USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv b a12 IN ring_carrier (b:B ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `b21 = ring_mul b (ring_inv b a12) (ring_mul b a12 (b21:B))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`b:B ring`; `a12:B`] RING_MUL_LINV) THEN
      ASM_REWRITE_TAC[] THEN
      rr_tac [`(a12:B) IN ring_carrier b`; `(b21:B) IN ring_carrier b`;
              `ring_inv b a12 IN ring_carrier (b:B ring)`];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> p ==> q ==> r`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `g:H` THEN DISCH_TAC THEN REWRITE_TAC[FORALL_1_2_2] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "diag" (MP_TAC o SPEC `g:H`) THEN ASM_SIMP_TAC[];
    USE_THEN "up" (MP_TAC o SPEC `g:H`) THEN ASM_SIMP_TAC[];
    USE_THEN "low" (MP_TAC o SPEC `g:H`) THEN ASM_SIMP_TAC[];
    USE_THEN "diag" (MP_TAC o SPEC `g:H`) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The trace algebra descends.                                               *)
(* ------------------------------------------------------------------------- *)

(* TRACE_ALGEBRA_DESCENDS_2: gam from the adapted basis and the entries      *)
(* lemma for gam rho gam^-1, a homomorphism with the traces of rho           *)
(* (GROUP_HOMOMORPHISM_CONJUGATION, RING_MATRIX_TRACE_CONJUGATE). Its        *)
(* hypothesis residue_map (l,k) pl is not used.                              *)

let TRACE_ALGEBRA_DESCENDS_2 = prove
 (`!(G:H group) (l:L ring) (k:K ring) (pl:L->K) (b:B ring) (hb:L->B)
    (pb:B->K) (rho:H->B^2^2) (T:B->bool) (c:H).
     residue_map (l,k) pl /\ ~(ring_char k = 2) /\
     residue_map (b,k) pb /\ ring_homomorphism(l,b) hb /\
     finitely_generated_module l (algebra_module (l,b) hb) /\
     group_homomorphism(G,general_linear_group b) rho /\
     absolutely_irreducible_group_module k G
       (free_module k {i | i < dimindex(:2)})
       (matrix_action k (\g. ring_matrix_map pb (rho g))) /\
     c IN group_carrier G /\ group_mul G c c = group_id G /\
     ring_matrix_det k (ring_matrix_map pb (rho c)) = ring_neg k (ring_1 k) /\
     T subring_of b /\ IMAGE hb (ring_carrier l) SUBSET T /\
     (!g. g IN group_carrier G ==> ring_matrix_trace b (rho g) IN T)
     ==> ?gam. gam IN group_carrier(general_linear_group b) /\
               !g i j. g IN group_carrier G /\
                       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                       ==> (ring_matrix_mul b
                              (ring_matrix_mul b gam (rho g))
                              (ring_matrix_inv b gam))$i$j IN T`,
  MAP_EVERY X_GEN_TAC
   [`G:H group`; `l:L ring`; `k:K ring`; `pl:L->K`; `b:B ring`; `hb:L->B`;
    `pb:B->K`; `rho:H->B^2^2`; `t:B->bool`; `c:H`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`]
    RESIDUE_MAP_RING_OF_NUM_2_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN t /\ ring_unit b w ==> ring_inv b w IN (t:B->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `hb:L->B`; `t:B->bool`; `w:B`]
      SUBRING_FINITE_ALGEBRA_RING_INV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `b:B ring`; `k:K ring`; `pb:B->K`;
                 `rho:H->B^2^2`; `c:H`]
    GENERAL_LINEAR_INVOLUTION_ADAPTED_BASIS_2) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`gam:B^2^2`; `h0:H`; `h1:H`] THEN STRIP_TAC THEN
  EXISTS_TAC `gam:B^2^2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix b (gam:B^2^2) /\ ring_unit b (ring_matrix_det b gam)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(gam:B^2^2) IN group_carrier(general_linear_group b)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> group_conjugation (general_linear_group b) gam
              ((rho:H->B^2^2) g) =
            ring_matrix_mul b (ring_matrix_mul b gam (rho g))
              (ring_matrix_inv b gam)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_conjugation;
     GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_REWRITE_TAC[RING_MATRIX_INV] THEN
    ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `b:B ring`; `t:B->bool`;
                 `group_conjugation (general_linear_group b) (gam:B^2^2) o
                  (rho:H->B^2^2)`;
                 `c:H`; `h0:H`; `h1:H`]
    GENERAL_LINEAR_INVOLUTION_ENTRIES_SUBRING_2) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group b:(B^2^2)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
      X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      REWRITE_TAC[group_conjugation; GENERAL_LINEAR_GROUP] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_TRACE_CONJUGATE o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[]]);;
