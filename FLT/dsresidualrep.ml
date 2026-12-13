(* ========================================================================= *)
(* Residual Deligne-Serre: Brauer-Nesbitt for absolutely irreducible         *)
(* representations, the descent of a representation over a finite field      *)
(* to a subfield containing its characteristic polynomials, and a basis      *)
(* over a subfield for a 2-dimensional representation. All helpers are       *)
(* local lets.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

needs "Library/finite_fields.ml";;
needs "Library/representations.ml";;

(* ------------------------------------------------------------------------- *)
(* Brauer-Nesbitt for an absolutely irreducible representation: over a field *)
(* k, if the operators of a nontrivial finite-dimensional G-module V span    *)
(* End_k(V), those of a finite-dimensional W span End_k(W), and the two      *)
(* characters agree on G, then V and W are G-isomorphic. The spanning        *)
(* hypothesis on V is absolute irreducibility; the proof transfers matrix    *)
(* units from V to W and uses the absolute irreducibility of W, as in        *)
(* CARAYOL_THEOREM. The spanning hypothesis is the operator-span form of     *)
(* BURNSIDE_THEOREM.                                                         *)
(* ------------------------------------------------------------------------- *)
let BRAUER_NESBITT_ABSOLUTELY_IRREDUCIBLE = prove
 (`!k G V (e:A->B->B) (act:K->B->B) W (e':A->C->C) act'.
        field k /\
        absolutely_irreducible_group_module k G (V,e) act /\
        finitely_generated_module k (V,e) /\
        group_module k G (W,e') act' /\
        finitely_generated_module k (W,e') /\
        (!f. module_homomorphism k ((W,e'),(W,e')) f
             ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                       (!g. g IN s ==> c g IN ring_carrier k) /\
                       !x. x IN group_carrier W
                           ==> f x = group_sum W s
                                      (\g. e' (c g) (act' g x))) /\
        (!g. g IN group_carrier G
             ==> group_character k G (V,e) act g =
                 group_character k G (W,e') act' g)
        ==> ?f. group_module_homomorphism k G ((V,e),(W,e')) (act,act') f /\
                module_isomorphism k ((V,e),(W,e')) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[absolutely_irreducible_group_module; FST; SND] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module k (V:B group,e:A->B->B) /\ module k (W:C group,e':A->C->C)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `W:C group`; `e':A->C->C`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b':C->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier V /\
                (b':C->bool) SUBSET group_carrier W`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[module_basis; module_independent]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `W:C group`; `e':A->C->C`; `act':K->C->C`; `b:B->bool`; `b':C->bool`]
   GROUP_MODULE_MATRIX_UNITS_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:B->B->B->B`
   (X_CHOOSE_THEN `E':B->B->C->C`
     (CONJUNCTS_THEN2 (LABEL_TAC "E")
       (CONJUNCTS_THEN2 (LABEL_TAC "EE") (LABEL_TAC "act"))))) THEN
  SUBGOAL_THEN `?y0:B. y0 IN b` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `b:B->bool`]
      MODULE_BASIS_EMPTY) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "E" (MP_TAC o SPECL [`y0:B`; `y0:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The trace of E' y0 y0 is that of E y0 y0, namely 1 *)
  SUBGOAL_THEN
   `module_trace (k:A ring) (W,e') ((E':B->B->C->C) y0 y0) = ring_1 k`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `module_trace (k:A ring) (V,e:A->B->B)
        ((\x:B. x) o (E:B->B->B->B) y0 y0)` THEN
    CONJ_TAC THENL [REWRITE_TAC[o_DEF; ETA_AX]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `V:B group`; `e:A->B->B`; `b:B->bool`;
      `\x:B. x`; `(E:B->B->B->B) y0 y0`;
      `\w:B. if w = y0 then ring_1 k else ring_0(k:A ring)`;
      `y0:B`; `y0:B`] MODULE_TRACE_COMPOSE_MATRIX_UNIT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_GROUP_SUM_SMUL_DELTA THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Coordinates of E' y0 y0 over b' and a nonzero diagonal entry *)
  SUBGOAL_THEN
   `!x. x IN group_carrier W
        ==> (E':B->B->C->C) y0 y0 x IN group_carrier W`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism k ((W:C group,e':A->C->C),(W,e'))
        ((E':B->B->C->C) y0 y0)` THEN
    SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
             FORALL_IN_IMAGE; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:C->C->A.
      !u. u IN b'
          ==> (!z. z IN b' ==> a u z IN ring_carrier k) /\
              (E':B->B->C->C) y0 y0 u = group_sum W b' (\z. e' (a u z) z)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `u:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(W:C group,e':A->C->C)`; `b':C->bool`;
                   `(E':B->B->C->C) y0 y0 u`] MODULE_BASIS_COORDINATES) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    REWRITE_TAC[FORALL_AND_THM; TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`;
                IMP_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:C->C->A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `(W:C group,e':A->C->C)`;
                 `(E':B->B->C->C) y0 y0`; `b':C->bool`; `a:C->C->A`]
    MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `?u:C. u IN b' /\ ~((a:C->C->A) u u = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`; GSYM NOT_FORALL_THM] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_sum k b' (\u:C. (a:C->C->A) u u) = ring_0 k`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:C->C->A) u u IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~trivial_group(W:C group)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `W:C group`; `e':A->C->C`; `b':C->bool`]
      MODULE_BASIS_EMPTY) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:C->C. group_module_homomorphism (k:A ring) (G:K group)
          ((W,e'),(W,e')) (act',act':K->C->C) h
        ==> ?c. c IN ring_carrier k /\
                !x. x IN group_carrier W ==> h x = e' c x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `G:K group`; `W:C group`; `e':A->C->C`;
                   `act':K->C->C`] ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE) THEN
    ASM_REWRITE_TAC[absolutely_irreducible_group_module; FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* The coordinate functional at u, scaled so that it is 1 at E' y0 y0 u *)
  MP_TAC(ISPECL [`k:A ring`; `W:C group`; `e':A->C->C`; `b':C->bool`; `u:C`]
    MODULE_BASIS_COORDINATE_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:C->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier W ==> (lam:C->A) x IN ring_carrier k) /\
    (!x x'. x IN group_carrier W /\ x' IN group_carrier W
            ==> lam(group_mul W x x') = ring_add k (lam x) (lam x')) /\
    (!c x. c IN ring_carrier k /\ x IN group_carrier W
           ==> lam(e' c x) = ring_mul k c (lam x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism k ((W:C group,e':A->C->C),ring_module k)
        (lam:C->A)` THEN
    REWRITE_TAC[ring_module] THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; RING_ADDITIVE_GROUP;
                SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(lam:C->A)((E':B->B->C->C) y0 y0 u) = (a:C->C->A) u u`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `W:C group`; `e':A->C->C`; `act':K->C->C`; `b:B->bool`;
    `E:B->B->B->B`; `E':B->B->C->C`; `y0:B`; `u:C`;
    `\x:C. ring_mul k (ring_inv k ((a:C->C->A) u u)) ((lam:C->A) x)`]
   GROUP_MODULE_MATRIX_UNITS_ISOMORPHISM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "E" (fun th -> SIMP_TAC[th]);
    ASM SET_TAC[];
    ASM_SIMP_TAC[RING_MUL; RING_INV];
    ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_INV];
    ASM_SIMP_TAC[RING_MUL_AC; RING_INV; RING_MUL];
    ASM_SIMP_TAC[FIELD_MUL_LINV]]);;

(* ------------------------------------------------------------------------- *)
(* Descent of an absolutely irreducible representation over a finite field:  *)
(* if h : k -> l is a field extension with l finite, rho : G -> GL_N(l) is a *)
(* representation whose matrices span all N x N matrices over l, and every   *)
(* coefficient of every characteristic polynomial of rho lies in the image   *)
(* of k, then rho is conjugate in GL_N(l) to the image under h of a          *)
(* representation psi : G -> GL_N(k). The proof compares rho with its        *)
(* Frobenius twist by Brauer-Nesbitt (BRAUER_NESBITT_ABSOLUTELY_IRREDUCIBLE) *)
(* and descends by Hilbert 90 for GL_N over a finite field.                  *)
(* ------------------------------------------------------------------------- *)
let GROUP_REP_DESCENT_FINITE_FIELD_CHARPOLY =
  let IN_GENERAL_LINEAR_GROUP = prove
   (`!(r:A ring) (m:A^N^N).
          m IN group_carrier(general_linear_group r) <=>
          ring_matrix r m /\ ring_unit r (ring_matrix_det r m)`,
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) in

  let RING_VECTOR_MODULE_BASIS_STANDARD = prove
   (`!r:A ring.
          ~(ring_1 r = ring_0 r)
          ==> module_basis r (ring_vector_module r:(A^N)group#(A->A^N->A^N))
                (IMAGE (ring_vector_basis r) (1..dimindex(:N)))`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC `r:A ring` MODULE_SPAN_RING_VECTOR_BASIS) THEN
    REWRITE_TAC[ring_vector_module; module_basis] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[module_independent] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM;
                  RING_VECTOR_RING_VECTOR_BASIS];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:(A^N)->bool`; `c:(A^N)->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:A^N` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?j. 1 <= j /\ j <= dimindex(:N) /\ x = ring_vector_basis r j:A^N`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(t:(A^N)->bool) SUBSET
                   IMAGE (ring_vector_basis r) (1..dimindex(:N))` THEN
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_NUMSEG] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:A^N. v$j` o
      check (is_comb o lhs o concl)) THEN
    REWRITE_TAC[RING_VECTOR_GROUP] THEN
    SUBGOAL_THEN `FINITE(t:(A^N)->bool)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_VECTOR_GROUP_SUM_COMPONENT o
      lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A^N` THEN DISCH_TAC THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `ring_vector r (y:A^N)` MP_TAC THENL
       [UNDISCH_TAC `(t:(A^N)->bool) SUBSET
                     IMAGE (ring_vector_basis r) (1..dimindex(:N))` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[SUBSET; IN_IMAGE; RING_VECTOR_RING_VECTOR_BASIS];
        ASM_SIMP_TAC[ring_vector]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[LAMBDA_BETA] THEN
    SUBGOAL_THEN
     `ring_sum r t (\i:A^N. ring_mul r (c i) (i$j)) =
      ring_sum r t (\i. if i = x then c x else ring_0 r)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:A^N` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `?i. 1 <= i /\ i <= dimindex(:N) /\ y = ring_vector_basis r i:A^N`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(t:(A^N)->bool) SUBSET
                     IMAGE (ring_vector_basis r) (1..dimindex(:N))` THEN
        REWRITE_TAC[SUBSET; IN_IMAGE; IN_NUMSEG] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(c:(A^N)->A) y IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(y:A^N)$j = if y = x then ring_1 r else ring_0 r`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA] THEN
        ASM_CASES_TAC `j:num = i` THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:A^N. v$i`) THEN
        ASM_SIMP_TAC[LAMBDA_BETA] THEN ASM_MESON_TAC[];
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
        ASM_MESON_TAC[]];
      REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SIMP_TAC[] THEN MESON_TAC[]]) in

  let RING_VECTOR_MODULE_TRACE =
    let inj = prove
     (`!r i j. ~(ring_1 r = ring_0 r) /\
               1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
               ring_vector_basis r i:A^N = ring_vector_basis r j
               ==> i = j`,
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:A^N. v$i`) THEN
      ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA] THEN ASM_MESON_TAC[]) in
    let comp = prove
     (`!r j k. 1 <= k /\ k <= dimindex(:N)
               ==> (ring_vector_basis r j:A^N)$k =
                   if k = j then ring_1 r else ring_0 r`,
      SIMP_TAC[ring_vector_basis; LAMBDA_BETA]) in
    prove
   (`!r (m:A^N^N).
          ~(ring_1 r = ring_0 r) /\ ring_matrix r m
          ==> module_trace r (ring_vector_module r)
                (ring_matrix_vector_mul r m) =
              ring_matrix_trace r m`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `f = ring_matrix_vector_mul r (m:A^N^N)` THEN
    SUBGOAL_THEN `!v:A^N. ring_vector r ((f:A^N->A^N) v)` ASSUME_TAC THENL
     [EXPAND_TAC "f" THEN
      SIMP_TAC[ring_vector; RING_MATRIX_VECTOR_MUL_COMPONENT; RING_SUM];
      ALL_TAC] THEN
    FIRST_ASSUM(LABEL_TAC "fcar" o REWRITE_RULE[ring_vector]) THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> ((f:A^N->A^N) (ring_vector_basis r i))$i = (m:A^N^N)$i$i`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "f" THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum r (1..dimindex(:N))
          (\j. if j = i then (m:A^N^N)$i$i else ring_0 r)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA] THEN
        SUBGOAL_THEN `(m:A^N^N)$i$j IN ring_carrier r` ASSUME_TAC THENL
         [ASM_SMT_TAC[ring_matrix]; ALL_TAC] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
        REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG] THEN
        ASM_SMT_TAC[ring_matrix]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
      `f:A^N->A^N`;
      `IMAGE (ring_vector_basis r) (1..dimindex(:N)):(A^N)->bool`;
      `\y z:A^N. ring_sum r (1..dimindex(:N))
                   (\k. ring_mul r (z$k) (((f:A^N->A^N) y)$k))`]
     MODULE_TRACE_BASIS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE; RING_VECTOR_MODULE_BASIS_STANDARD;
                   FINITE_IMAGE; FINITE_NUMSEG; RING_SUM] THEN
      CONJ_TAC THENL
       [EXPAND_TAC "f" THEN
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL];
        ALL_TAC] THEN
      REWRITE_TAC[FORALL_IN_IMAGE; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[ring_vector_module; FST; SND; CART_EQ] THEN
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_VECTOR_GROUP_SUM_COMPONENT o
        rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE] THEN
        REWRITE_TAC[ring_vector; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[LAMBDA_BETA] THEN MATCH_MP_TAC RING_MUL THEN
        REWRITE_TAC[RING_SUM] THEN
        ASM_SIMP_TAC[REWRITE_RULE[ring_vector] RING_VECTOR_RING_VECTOR_BASIS];
        DISCH_THEN SUBST1_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_NUMSEG] THEN ASM_MESON_TAC[inj];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum r (1..dimindex(:N))
          (\j. if j = k then ((f:A^N->A^N)(ring_vector_basis r i))$k
               else ring_0 r)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG] THEN
        USE_THEN "fcar" (fun fcar -> ASM_SIMP_TAC[fcar]);
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[LAMBDA_BETA; RING_VECTOR_BASIS_DOT] THEN
        ASM_SIMP_TAC[comp] THEN
        ASM_CASES_TAC `k:num = j` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "fcar" (fun fcar ->
            ASM_SIMP_TAC[RING_MUL_RID; fcar]);
          SUBGOAL_THEN `~(j:num = k)` ASSUME_TAC THENL
           [ASM_ARITH_TAC; USE_THEN "fcar" (fun fcar ->
             ASM_SIMP_TAC[RING_MUL_RZERO; fcar])]]];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
       [REWRITE_TAC[IN_NUMSEG] THEN ASM_MESON_TAC[inj];
        DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ring_matrix_trace; o_DEF] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_VECTOR_BASIS_DOT]) in

  let RING_SUM_MUL_SWAP_LEMMA = prove
   (`!r s t (a:K->A) (m:K->num->A) (x:num->A).
          FINITE s /\ FINITE t /\
          (!g. g IN s ==> a g IN ring_carrier r) /\
          (!g j. g IN s /\ j IN t ==> m g j IN ring_carrier r) /\
          (!j. j IN t ==> x j IN ring_carrier r)
          ==> ring_sum r t
                (\j. ring_mul r (ring_sum r s (\g. ring_mul r (a g) (m g j)))
                                (x j)) =
              ring_sum r s
                (\g. ring_mul r (a g)
                       (ring_sum r t (\j. ring_mul r (m g j) (x j))))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r t
        (\j. ring_sum r s
               (\g. ring_mul r ((a:K->A) g)
                      (ring_mul r ((m:K->num->A) g j) ((x:num->A) j))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_MUL] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUM_LMUL; RING_MUL]) in

  let RING_VECTOR_MODULE_GROUP_MODULE = prove
   (`!(l:B ring) (G:K group) (rho:K->B^N^N).
          group_homomorphism(G,general_linear_group l) rho
          ==> group_module l G (ring_vector_module l)
                (\g. ring_matrix_vector_mul l (rho g))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G ==> ring_matrix l ((rho:K->B^N^N) g)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `IMAGE (rho:K->B^N^N) (group_carrier G) SUBSET
        group_carrier(general_linear_group l)` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM]
        THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_module; MODULE_RING_VECTOR_MODULE] THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP] THEN
      REWRITE_TAC[group_action; IN_ELIM_THM; RING_VECTOR_MATRIX_VECTOR_MUL] THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_VECTOR_MUL_1;
                   RING_MATRIX_VECTOR_MUL_ASSOC];
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL]]) in

  let RING_VECTOR_MODULE_ABSOLUTELY_IRREDUCIBLE = prove
   (`!(l:B ring) (G:K group) (rho:K->B^N^N).
          field l /\ group_homomorphism(G,general_linear_group l) rho /\
          (!m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                                           (\g. ring_mul l (c g) ((rho
                                        g)$u$v))))
          ==> absolutely_irreducible_group_module l G (ring_vector_module l)
                (\g. ring_matrix_vector_mul l (rho g))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G ==> ring_matrix l ((rho:K->B^N^N) g)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
       THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM]
        THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[absolutely_irreducible_group_module;
                 RING_VECTOR_MODULE_GROUP_MODULE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_vector_module; trivial_group; RING_VECTOR_GROUP] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_FORALL_THM] THEN
      EXISTS_TAC `ring_vector_basis l 1:B^N` THEN
      REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\v:B^N. v$1`) THEN
      SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_GE_1; LE_REFL] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    X_GEN_TAC `f:B^N->B^N` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_of l (f:B^N->B^N)`) THEN
    ASM_SIMP_TAC[RING_MATRIX_RING_MATRIX_OF] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:K->bool`
     (X_CHOOSE_THEN `c:K->B` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`s:K->bool`; `c:K->B`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP; IN_ELIM_THM; FST; SND]
      THEN
    X_GEN_TAC `x:B^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `f:B^N->B^N`]
      RING_MATRIX_VECTOR_MUL_MATRIX_OF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:B^N`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_VECTOR_GROUP_SUM_COMPONENT o
      rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ring_vector; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; RING_SUM];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l s
        (\g. ring_mul l ((c:K->B) g)
               (ring_sum l (1..dimindex(:N))
                 (\j. ring_mul l (((rho:K->B^N^N) g)$i$j) ((x:B^N)$j))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT]] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l (1..dimindex(:N))
        (\j. ring_mul l
               (ring_sum l s (\g. ring_mul l ((c:K->B) g)
                                    (((rho:K->B^N^N) g)$i$j)))
               ((x:B^N)$j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `s:K->bool`; `1..dimindex(:N)`; `c:K->B`;
                   `\(g:K) (j:num). ((rho:K->B^N^N) g)$i$j`;
                   `\j:num. (x:B^N)$j`] RING_SUM_MUL_SWAP_LEMMA) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    ASM_SMT_TAC[ring_matrix; ring_vector; SUBSET]) in

  let RING_MATRIX_BRAUER_NESBITT =
    let glmat = prove
     (`!(G:K group) (l:B ring) (r:K->B^N^N) g.
          group_homomorphism (G,general_linear_group l) r /\
          g IN group_carrier G
          ==> ring_matrix l (r g)`,
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[]) in
    prove
   (`!(l:B ring) (G:K group) (rho:K->B^N^N) (psi:K->B^N^N).
          field l /\
          group_homomorphism(G,general_linear_group l) rho /\
          group_homomorphism(G,general_linear_group l) psi /\
          (!m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                                           (\g. ring_mul l (c g) ((rho
                                        g)$u$v)))) /\
          (!m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                                           (\g. ring_mul l (c g) ((psi
                                        g)$u$v)))) /\
          (!g. g IN group_carrier G
               ==> ring_matrix_trace l (rho g) = ring_matrix_trace l (psi g))
          ==> ?C. C IN group_carrier(general_linear_group l) /\
                  !g. g IN group_carrier G
                      ==> ring_matrix_mul l C (rho g) =
                          ring_matrix_mul l (psi g) C`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> ring_matrix l ((rho:K->B^N^N) g) /\ ring_matrix l ((psi:K->B^N^N)
            g)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC glmat THEN EXISTS_TAC `G:K group` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:B^N->B^N.
          module_homomorphism l (ring_vector_module l,ring_vector_module l) f
          ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                    (!g:K. g IN s ==> c g IN ring_carrier l) /\
                    !x. x IN group_carrier(FST(ring_vector_module l))
                        ==> f x = group_sum (FST(ring_vector_module l)) s
                                   (\g. SND(ring_vector_module l) ((c:K->B) g)
                                      (ring_matrix_vector_mul l
                                        ((psi:K->B^N^N) g) x))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `G:K group`; `psi:K->B^N^N`]
        RING_VECTOR_MODULE_ABSOLUTELY_IRREDUCIBLE) THEN
      ASM_REWRITE_TAC[absolutely_irreducible_group_module] THEN
      DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `G:K group`;
      `FST(ring_vector_module l:(B^N)group#(B->B^N->B^N))`;
      `SND(ring_vector_module l:(B^N)group#(B->B^N->B^N))`;
      `\g. ring_matrix_vector_mul l ((rho:K->B^N^N) g)`;
      `FST(ring_vector_module l:(B^N)group#(B->B^N->B^N))`;
      `SND(ring_vector_module l:(B^N)group#(B->B^N->B^N))`;
      `\g. ring_matrix_vector_mul l ((psi:K->B^N^N) g)`]
     BRAUER_NESBITT_ABSOLUTELY_IRREDUCIBLE) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_VECTOR_MODULE_ABSOLUTELY_IRREDUCIBLE;
                   FINITELY_GENERATED_RING_VECTOR_MODULE;
                   RING_VECTOR_MODULE_GROUP_MODULE; group_character;
                   RING_VECTOR_MODULE_TRACE; FIELD_NONTRIVIAL];
      DISCH_THEN(X_CHOOSE_THEN `f:B^N->B^N` STRIP_ASSUME_TAC)] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [group_module_homomorphism]) THEN
    EXISTS_TAC `ring_matrix_of l (f:B^N->B^N)` THEN
    ASM_SIMP_TAC[RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`;
      `ring_matrix_mul l (ring_matrix_of l (f:B^N->B^N)) ((rho:K->B^N^N) g)`]
      RING_MATRIX_OF_MATRIX_VECTOR_MUL) THEN
    MP_TAC(ISPECL [`l:B ring`;
      `ring_matrix_mul l ((psi:K->B^N^N) g) (ring_matrix_of l (f:B^N->B^N))`]
      RING_MATRIX_OF_MATRIX_VECTOR_MUL) THEN
    REWRITE_TAC[RING_MATRIX_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC BINOP_CONV [ring_matrix_of] THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_RING_MATRIX_OF;
                 RING_VECTOR_RING_VECTOR_BASIS;
                   RING_MATRIX_VECTOR_MUL_MATRIX_OF;
                 RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:K`; `ring_vector_basis l j:B^N`]) THEN
    ASM_REWRITE_TAC[ring_vector_module; FST; SND; RING_VECTOR_GROUP;
                    IN_ELIM_THM; RING_VECTOR_RING_VECTOR_BASIS]) in

  let glmat = prove
     (`!(G:K group) (l:B ring) (r:K->B^N^N) g.
          group_homomorphism (G,general_linear_group l) r /\
          g IN group_carrier G
          ==> ring_matrix l (r g)`,
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[]) in

  let RING_MATRIX_COMMUTE_REP_IMP_SCALAR = prove
   (`!(l:B ring) (G:K group) (rho:K->B^N^N) (M:B^N^N).
          field l /\ group_homomorphism(G,general_linear_group l) rho /\
          (!m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                                           (\g. ring_mul l (c g) ((rho
                                        g)$u$v)))) /\
          ring_matrix l M /\
          (!g. g IN group_carrier G
               ==> ring_matrix_mul l M (rho g) = ring_matrix_mul l (rho g) M)
          ==> ?a. a IN ring_carrier l /\ M = ring_matrix_scalar l a`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G ==> ring_matrix l ((rho:K->B^N^N) g)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC glmat THEN EXISTS_TAC `G:K group` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `G:K group`;
      `FST(ring_vector_module l:(B^N)group#(B->B^N->B^N))`;
      `SND(ring_vector_module l:(B^N)group#(B->B^N->B^N))`;
      `\g. ring_matrix_vector_mul l ((rho:K->B^N^N) g)`]
     ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE) THEN
    REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_RING_VECTOR_MODULE;
                 RING_VECTOR_MODULE_ABSOLUTELY_IRREDUCIBLE] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_matrix_vector_mul l (M:B^N^N)` o CONJUNCT2)
      THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[group_module_homomorphism;
                   MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
      REWRITE_TAC[ring_vector_module; FST; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC];
      DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `M:B^N^N`] RING_MATRIX_OF_MATRIX_VECTOR_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_of; ring_matrix_scalar] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_vector_basis l j:B^N`) THEN
    REWRITE_TAC[ring_vector_module; FST; SND; RING_VECTOR_GROUP; IN_ELIM_THM;
                RING_VECTOR_RING_VECTOR_BASIS] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA; ring_vector_basis] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]) in

  let FINITE_FIELD_FROBENIUS_FIXED_IMAGE = prove
   (`!(h:A->B) k l x.
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          x IN ring_carrier l
          ==> (ring_pow l x (CARD(ring_carrier k)) = x <=>
               x IN IMAGE h (ring_carrier k))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[field_extension; ring_monomorphism] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(ring_carrier(k:A ring))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `ring_carrier(k:A ring)`] FINITE_IMAGE_INJ_EQ)
       THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier(l:B ring)` THEN
      ASM_SMT_TAC[ring_homomorphism];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      FINITE_FIELD_HOMOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]) in

  let RING_MATRIX_MAP_SPAN_LEMMA = prove
   (`!(l:B ring) (G:K group) (rho:K->B^N^N) (f:B->B).
          ring_homomorphism(l,l) f /\ IMAGE f (ring_carrier l) = ring_carrier l
            /\
          group_homomorphism(G,general_linear_group l) rho /\
          (!m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                                           (\g. ring_mul l (c g) ((rho
                                        g)$u$v))))
          ==> (!m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                               (\g. ring_mul l (c g)
                                      ((ring_matrix_map f (rho g))$u$v))))`,
    let glmat = prove
     (`!(G:K group) (l:B ring) (r:K->B^N^N) g.
          group_homomorphism (G,general_linear_group l) r /\
          g IN group_carrier G
          ==> ring_matrix l (r g)`,
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[]) in
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    REPEAT DISCH_TAC THEN X_GEN_TAC `m:B^N^N` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier l ==> (f:B->B) x IN ring_carrier l) /\
      ?finv. !x. x IN ring_carrier l
                 ==> finv x IN ring_carrier l /\ (f:B->B)(finv x) = x`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      UNDISCH_TAC `IMAGE (f:B->B) (ring_carrier l) = ring_carrier l` THEN
      SET_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_map (finv:B->B) (m:B^N^N)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
      EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:K->bool`
     (X_CHOOSE_THEN `c:K->B` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`s:K->bool`; `\g:K. (f:B->B)(c g)`] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `m = ring_matrix_map (f:B->B) (ring_matrix_map finv (m:B^N^N))`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`; `s:K->bool`; `c:K->B`;
                   `\g:K. ((rho:K->B^N^N) g)$i$j`] RING_HOMOMORPHISM_SUM_MUL)
                     THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_matrix l ((rho:K->B^N^N) g)` MP_TAC THENL
     [MATCH_MP_TAC glmat THEN EXISTS_TAC `G:K group` THEN ASM SET_TAC[];
      ASM_SIMP_TAC[ring_matrix]]) in

  let GALOIS_TWIST_REP_LEMMA = prove
   (`!(h:A->B) k l (G:K group) (rho:K->B^N^N) f.
          field_extension(k,l) h /\ f IN group_carrier(galois_group(k,l) h) /\
          group_homomorphism(G,general_linear_group l) rho /\
          (!m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                                           (\g. ring_mul l (c g) ((rho
                                        g)$u$v)))) /\
          (!g j. g IN group_carrier G
                 ==> coeff j (ring_matrix_charpoly l (rho g)) IN
                     IMAGE h (ring_carrier k))
          ==> group_homomorphism(G,general_linear_group l)
                (\g. ring_matrix_map f (rho g)) /\
              (!m:B^N^N.
                ring_matrix l m
                ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                          (!g. g IN s ==> c g IN ring_carrier l) /\
                          m = (lambda u v. ring_sum l s
                                 (\g. ring_mul l (c g)
                                        ((ring_matrix_map f (rho g))$u$v)))) /\
              (!g. g IN group_carrier G
                   ==> ring_matrix_trace l (ring_matrix_map f (rho g)) =
                       ring_matrix_trace l (rho g))`,
    let glmat = prove
     (`!(G:K group) (l:B ring) (r:K->B^N^N) g.
          group_homomorphism (G,general_linear_group l) r /\
          g IN group_carrier G
          ==> ring_matrix l (r g)`,
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(l,l) (f:B->B) /\ IMAGE f (ring_carrier l) = ring_carrier
       l`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM;
        MATCH_MP_TAC PERMUTES_IMAGE THEN MATCH_MP_TAC GALOIS_GROUP_PERMUTES]
          THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group l:(B^N^N)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_SPAN_LEMMA THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix l ((rho:K->B^N^N) g)` ASSUME_TAC THENL
     [MATCH_MP_TAC glmat THEN EXISTS_TAC `G:K group` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`; `(rho:K->B^N^N) g`]
      RING_MATRIX_TRACE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_CHARPOLY] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:K`; `dimindex(:N) - 1`]) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_NEG) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`] THEN
    ASM_SIMP_TAC[RING_NEG]) in

  let ITER_RING_POW_MAP = prove
   (`!(l:B ring) q j x.
          x IN ring_carrier l
          ==> ITER j (\x. if x IN ring_carrier l then ring_pow l x q else x) x =
              ring_pow l x (q EXP j)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[ITER; EXP; RING_POW_1; RING_POW] THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
    REWRITE_TAC[MULT_SYM]) in

  let ITER_RING_MATRIX_MAP = prove
   (`!(f:B->B) j (X:B^N^M).
          ITER j (ring_matrix_map f) X = ring_matrix_map (ITER j f) X`,
    GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[ITER] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; ITER]) in

  let GROUP_ITER_NORM_INTERTWINE = prove
   (`!(H:A group) s C r j.
          group_homomorphism(H,H) s /\ C IN group_carrier H /\
          r IN group_carrier H /\ group_mul H C r = group_mul H (s r) C
          ==> ITER j (\X. group_mul H (s X) C) (group_id H) IN group_carrier H
            /\
              group_mul H (ITER j (\X. group_mul H (s X) C) (group_id H)) r =
              group_mul H (ITER j s r)
                          (ITER j (\X. group_mul H (s X) C) (group_id H))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier H ==> (s:A->A) x IN group_carrier H) /\
      (!x y. x IN group_carrier H /\ y IN group_carrier H
             ==> s(group_mul H x y) = group_mul H (s x) (s y))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(H,H) (s:A->A)` THEN
      REWRITE_TAC[group_homomorphism] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. ITER j (s:A->A) r IN group_carrier H` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[ITER; GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID] THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN
    ABBREV_TAC `b = ITER j (\X. group_mul H ((s:A->A) X) C) (group_id H)` THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    SUBGOAL_THEN
     `(s:A->A)(group_mul H b r) = s(group_mul H (ITER j s r) b)`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]] THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]) in

  let GROUP_ITER_NORM_SUC = prove
   (`!(H:A group) s C j.
          group_homomorphism(H,H) s /\ C IN group_carrier H
          ==> ITER (SUC j) (\X. group_mul H (s X) C) (group_id H) =
              group_mul H (ITER j s C)
                          (ITER j (\X. group_mul H (s X) C) (group_id H))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier H ==> (s:A->A) x IN group_carrier H) /\
      s(group_id H) = group_id H /\
      (!x y. x IN group_carrier H /\ y IN group_carrier H
             ==> s(group_mul H x y) = group_mul H (s x) (s y))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(H,H) (s:A->A)` THEN
      REWRITE_TAC[group_homomorphism] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ITER j (s:A->A) C IN group_carrier H /\
          ITER j (\X. group_mul H (s X) C) (group_id H) IN group_carrier H`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SIMP_TAC[ITER; GROUP_ID; GROUP_MUL]; ALL_TAC] THEN
    SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
     [ASM_SIMP_TAC[ITER; GROUP_MUL_LID; GROUP_MUL_RID]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[ITER] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ITER; GROUP_MUL; GROUP_MUL_ASSOC]) in

  let RING_MATRIX_ITER_NORM_SCALAR = prove
   (`!(l:B ring) f (C:B^N^N) d j.
          ring_homomorphism(l,l) f /\ ring_matrix l C /\ d IN ring_carrier l
          ==> ITER j (\X. ring_matrix_mul l (ring_matrix_map f X)
                            (ring_matrix_mul l (ring_matrix_scalar l d) C))
                     (ring_matrix_1 l) =
              ring_matrix_mul l
                (ring_matrix_scalar l (ITER j (\y. ring_mul l (f y) d) (ring_1
                  l)))
                (ITER j (\X. ring_matrix_mul l (ring_matrix_map f X) C)
                        (ring_matrix_1 l))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y. y IN ring_carrier l ==> (f:B->B) y IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. ring_matrix_map (f:B->B) (ring_matrix_scalar l p:B^N^N) =
          ring_matrix_scalar l (f p)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; ring_matrix_scalar] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ITER j (\y. ring_mul l ((f:B->B) y) d) (ring_1 l) IN ring_carrier l`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SIMP_TAC[ITER; RING_1; RING_MUL]; ALL_TAC] THEN
    SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
     [SIMP_TAC[ITER; RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID; RING_MATRIX_1];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[ITER] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix l (ITER j (\X. ring_matrix_mul l (ring_matrix_map (f:B->B) X)
                            (C:B^N^N)) (ring_matrix_1 l))`
    MP_TAC THENL
     [SPEC_TAC(`j:num`,`i:num`) THEN
      INDUCT_TAC THEN REWRITE_TAC[ITER; RING_MATRIX_1; RING_MATRIX_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ITER j (\y. ring_mul l ((f:B->B) y) d) (ring_1 l) IN ring_carrier l`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`ITER j (\X. ring_matrix_mul l (ring_matrix_map (f:B->B) X)
                            (C:B^N^N)) (ring_matrix_1 l)`,`b:B^N^N`) THEN
    SPEC_TAC(`ITER j (\y. ring_mul l ((f:B->B) y) d) (ring_1 l)`,`p:B`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix l (ring_matrix_map (f:B->B) (b:B^N^N))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`;
                   `ring_matrix_scalar l p:B^N^N`; `b:B^N^N`]
      RING_MATRIX_MAP_MUL) THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
      RING_MATRIX_MUL] THEN
    SUBGOAL_THEN
     `ring_matrix_mul l (ring_matrix_map (f:B->B) (b:B^N^N))
        (ring_matrix_mul l (ring_matrix_scalar l d) (C:B^N^N)) =
      ring_matrix_mul l (ring_matrix_scalar l d)
        (ring_matrix_mul l (ring_matrix_map f b) C)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_CENTRAL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR; RING_MATRIX_MUL;
                 RING_MATRIX_SCALAR_MUL] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MUL]) in

  let FINITE_FIELD_ITER_FROBENIUS_NORM = prove
   (`!(h:A->B) k l d.
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\ d IN ring_carrier
            l
          ==> ITER (extension_degree(k,l) h)
                (\y. ring_mul l
                       (if y IN ring_carrier l
                        then ring_pow l y (CARD(ring_carrier k)) else y)
                       d)
                (ring_1 l) =
              h(algebra_norm(k,l) h d)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(ring_carrier(k:A ring))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `ring_carrier(k:A ring)`] FINITE_IMAGE_INJ_EQ)
       THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM; ring_monomorphism];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier(l:B ring)` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `2 <= CARD(ring_carrier(k:A ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_FIELD_CARD_GE_2 THEN ASM_MESON_TAC[field_extension];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ALGEBRA_NORM_FINITE_FIELD_POW; CARD_EXTENSION_DEGREE] THEN
    ABBREV_TAC `q = CARD(ring_carrier(k:A ring))` THEN
    SPEC_TAC(`extension_degree(k,l) (h:A->B)`,`m:num`) THEN
    SUBGOAL_THEN
     `!j. ITER j (\y. ring_mul (l:B ring)
                       (if y IN ring_carrier l then ring_pow l y q else y)
                       (d:B))
                (ring_1 l) =
          ring_pow l d (ITER j (\n. q * n + 1) 0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; ring_pow] THEN
      ASM_SIMP_TAC[RING_POW; RING_POW_POW; RING_POW_ADD; RING_POW_1] THEN
      REWRITE_TAC[MULT_SYM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. (q - 1) * ITER j (\n. q * n + 1) 0 + 1 = q EXP j`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `?p. q = p + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
       [EXISTS_TAC `q - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ADD_SUB] THEN
      INDUCT_TAC THEN REWRITE_TAC[ITER; EXP; MULT_CLAUSES; ADD_CLAUSES] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC NUM_RING;
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ADD_SUB] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_MULT THEN ASM_ARITH_TAC) in

  let FROBENIUS_INTERTWINER_NORM_SCALAR = prove
   (`!(h:A->B) k l (G:K group) (rho:K->B^N^N) C.
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          group_homomorphism(G,general_linear_group l) rho /\
          (!m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                                           (\g. ring_mul l (c g) ((rho
                                        g)$u$v)))) /\
          C IN group_carrier(general_linear_group l) /\
          (!g. g IN group_carrier G
               ==> ring_matrix_mul l C (rho g) =
                   ring_matrix_mul l
                    (ring_matrix_map
                      (\x. if x IN ring_carrier l
                           then ring_pow l x (CARD(ring_carrier k)) else x)
                      (rho g)) C)
          ==> ?a. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                  ITER (extension_degree(k,l) h)
                    (\X. ring_matrix_mul l
                          (ring_matrix_map
                            (\x. if x IN ring_carrier l
                                 then ring_pow l x (CARD(ring_carrier k)) else
                                   x)
                            X) C)
                    (ring_matrix_1 l) = ring_matrix_scalar l (h a)`,
    let glm = prove
     (`!r:B ring. group_mul(general_linear_group r:(B^N^N)group) =
                  ring_matrix_mul r /\
                  group_id(general_linear_group r:(B^N^N)group) = ring_matrix_1
                    r`,
      REWRITE_TAC[GENERAL_LINEAR_GROUP]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_GROUP_FROBENIUS)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ABBREV_TAC `fr = (\x:B. if x IN ring_carrier(l:B ring)
                          then ring_pow l x (CARD(ring_carrier(k:A ring)))
                          else x)` THEN
    ABBREV_TAC `m = extension_degree(k,l) (h:A->B)` THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (fr:B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism(general_linear_group l,general_linear_group l)
        (ring_matrix_map (fr:B->B):B^N^N->B^N^N)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!X:B^N^N. ring_matrix l X ==> ITER m (ring_matrix_map (fr:B->B)) X = X`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ITER_RING_MATRIX_MAP] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_EQ THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      EXPAND_TAC "fr" THEN ASM_SIMP_TAC[ITER_RING_POW_MAP] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `m:num`]
        FINITE_FIELD_POW_CARD_EXP) THEN
      ASM_REWRITE_TAC[DIVIDES_REFL] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!X:B^N^N. X IN group_carrier(general_linear_group l)
                ==> ring_matrix_map (fr:B->B) X IN
                    group_carrier(general_linear_group l)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism(general_linear_group l,general_linear_group l)
          (ring_matrix_map (fr:B->B):B^N^N->B^N^N)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!X:B^N^N. X IN group_carrier(general_linear_group l) ==> ring_matrix l X`
    ASSUME_TAC THENL
     [SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> (rho:K->B^N^N) g IN group_carrier(general_linear_group l)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism(G,general_linear_group l) (rho:K->B^N^N)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ITER j (\X. ring_matrix_mul l (ring_matrix_map (fr:B->B) X) C)
                 (ring_matrix_1 l:B^N^N) IN group_carrier(general_linear_group
                   l)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
       [REWRITE_TAC[GSYM glm; GROUP_ID]; ALL_TAC] THEN
      MP_TAC(ISPECL [`general_linear_group l:(B^N^N)group`;
        `ring_matrix_map (fr:B->B)
          (ITER j (\X. ring_matrix_mul l (ring_matrix_map (fr:B->B) X) C)
                  (ring_matrix_1 l:B^N^N))`; `C:B^N^N`] GROUP_MUL) THEN
      ASM_SIMP_TAC[glm];
      ALL_TAC] THEN
    ABBREV_TAC
     `b = ITER m (\X. ring_matrix_mul l (ring_matrix_map (fr:B->B) X) C)
                 (ring_matrix_1 l:B^N^N)` THEN
    SUBGOAL_THEN `b IN group_carrier(general_linear_group l:(B^N^N)group)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> ring_matrix_mul l b ((rho:K->B^N^N) g) =
              ring_matrix_mul l (rho g) b`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`general_linear_group l:(B^N^N)group`;
                     `ring_matrix_map (fr:B->B):B^N^N->B^N^N`; `C:B^N^N`;
                     `(rho:K->B^N^N) g`; `m:num`] GROUP_ITER_NORM_INTERTWINE)
                       THEN
      ASM_SIMP_TAC[glm];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `G:K group`; `rho:K->B^N^N`; `b:B^N^N`]
      RING_MATRIX_COMMUTE_REP_IMP_SCALAR) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
    SUBGOAL_THEN `(fr:B->B) c = c` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_matrix_map (fr:B->B) (ring_matrix_scalar l c:B^N^N) =
        ring_matrix_scalar l c`
      MP_TAC THENL
       [MP_TAC(ISPECL [`general_linear_group l:(B^N^N)group`;
                       `ring_matrix_map (fr:B->B):B^N^N->B^N^N`; `C:B^N^N`;
                       `m:num`] GROUP_ITER_NORM_SUC) THEN
        ASM_SIMP_TAC[glm; ITER] THEN
        ASM_SIMP_TAC[GSYM RING_MATRIX_SCALAR_CENTRAL] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`general_linear_group l:(B^N^N)group`;
                       `ring_matrix_map (fr:B->B) (ring_matrix_scalar l
                         c:B^N^N)`;
                       `ring_matrix_scalar l c:B^N^N`; `C:B^N^N`]
          GROUP_MUL_RCANCEL) THEN
        ASM_SIMP_TAC[glm];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\M:B^N^N. M$1$1`) THEN REWRITE_TAC[] THEN
      SIMP_TAC[ring_matrix_map; ring_matrix_scalar; LAMBDA_BETA; LE_REFL;
               DIMINDEX_GE_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `c IN IMAGE (h:A->B) (ring_carrier k)` MP_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:B`]
        FINITE_FIELD_FROBENIUS_FIXED_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(fr:B->B) c = c` THEN EXPAND_TAC "fr" THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_matrix_scalar l c IN group_carrier(general_linear_group
       l:(B^N^N)group)` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_DET_SCALAR;
                 RING_0; RING_POW_ZERO; DIMINDEX_NONZERO] THEN
    ASM_SIMP_TAC[RING_UNIT_0; FIELD_IMP_NONTRIVIAL_RING]) in

  let FROBENIUS_INTERTWINER_NORM_ONE = prove
   (`!(h:A->B) k l (G:K group) (rho:K->B^N^N) C.
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          group_homomorphism(G,general_linear_group l) rho /\
          (!m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                                           (\g. ring_mul l (c g) ((rho
                                        g)$u$v)))) /\
          C IN group_carrier(general_linear_group l) /\
          (!g. g IN group_carrier G
               ==> ring_matrix_mul l C (rho g) =
                   ring_matrix_mul l
                    (ring_matrix_map
                      (\x. if x IN ring_carrier l
                           then ring_pow l x (CARD(ring_carrier k)) else x)
                      (rho g)) C)
          ==> ?D. D IN group_carrier(general_linear_group l) /\
                  (!g. g IN group_carrier G
                       ==> ring_matrix_mul l D (rho g) =
                           ring_matrix_mul l
                            (ring_matrix_map
                              (\x. if x IN ring_carrier l
                                   then ring_pow l x (CARD(ring_carrier k))
                                   else x)
                              (rho g)) D) /\
                  ITER (extension_degree(k,l) h)
                    (\X. ring_matrix_mul l
                          (ring_matrix_map
                            (\x. if x IN ring_carrier l
                                 then ring_pow l x (CARD(ring_carrier k)) else
                                   x)
                            X) D)
                    (ring_matrix_1 l) = ring_matrix_1 l`,
    let glm = prove
     (`!r:B ring. group_mul(general_linear_group r:(B^N^N)group) =
                  ring_matrix_mul r /\
                  group_id(general_linear_group r:(B^N^N)group) = ring_matrix_1
                    r`,
      REWRITE_TAC[GENERAL_LINEAR_GROUP]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `G:K group`;
                   `rho:K->B^N^N`; `C:B^N^N`]
      FROBENIUS_INTERTWINER_NORM_SCALAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ ring_homomorphism(k,l)
      (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      ALGEBRA_NORM_SURJECTIVE_FINITE) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; IN_DELETE] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_inv k (a:A)`) THEN
    SUBGOAL_THEN `ring_unit k (ring_inv k (a:A)) /\ ring_unit k a` MP_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_INV; FIELD_UNIT]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_homomorphism(l:B ring,l)
        (\x:B. if x IN ring_carrier l then ring_pow l x (CARD(ring_carrier(k:A
          ring)))
             else x)` ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
      ASM_SIMP_TAC[GALOIS_GROUP_FROBENIUS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix l (C:B^N^N) /\
      ring_matrix_scalar l d IN group_carrier(general_linear_group
        l:(B^N^N)group)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `C IN group_carrier(general_linear_group l:(B^N^N)group)` THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_SCALAR;
                   RING_MATRIX_DET_SCALAR] THEN
      ASM_SIMP_TAC[RING_UNIT_POW; FIELD_UNIT];
      ALL_TAC] THEN
    EXISTS_TAC `ring_matrix_mul l (ring_matrix_scalar l d) (C:B^N^N)` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`general_linear_group l:(B^N^N)group`;
                     `ring_matrix_scalar l d:B^N^N`; `C:B^N^N`] GROUP_MUL) THEN
      ASM_SIMP_TAC[glm];
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_matrix l ((rho:K->B^N^N) g)` ASSUME_TAC THENL
       [UNDISCH_TAC
         `group_homomorphism(G,general_linear_group l) (rho:K->B^N^N)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix l (ring_matrix_map
          (\x:B. if x IN ring_carrier(l:B ring)
                 then ring_pow l x (CARD(ring_carrier(k:A ring))) else x)
          ((rho:K->B^N^N) g))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `l:B ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_CENTRAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
       `\x:B. if x IN ring_carrier(l:B ring)
              then ring_pow l x (CARD(ring_carrier(k:A ring))) else x`;
                `C:B^N^N`; `d:B`; `extension_degree(k,l) (h:A->B)`]
      RING_MATRIX_ITER_NORM_SCALAR) THEN
    ASM_SIMP_TAC[FINITE_FIELD_ITER_FROBENIUS_NORM] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `algebra_norm(k,l) (h:A->B) d`)) THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_inv k (a:A)`; `a:A`]) THEN
    ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_LINV; FIELD_UNIT] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_MATRIX_SCALAR_1]) in

  let RING_SUM_LT_SHIFT = prove
   (`!r (f:num->A) m.
          (!j. j <= m ==> f j IN ring_carrier r)
          ==> ring_sum r {j | j < m} (\j. f(j + 1)) =
              ring_add r (ring_sub r (ring_sum r {j | j < m} f) (f 0)) (f m)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[LE_REFL] THEN RING_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `{j | j < SUC m} = m INSERT {j | j < m}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `j <= m ==> j <= SUC m`]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(f:num->A) 0 IN ring_carrier r /\ f m IN ring_carrier r /\
                  f (SUC m) IN ring_carrier r /\ f (m + 1) = f (SUC m)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ADD1] THEN ASM_MESON_TAC[LE_0; ARITH_RULE `m <= SUC m`;
                                           LE_REFL; ADD1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    SUBGOAL_THEN `ring_sum r {j | j < m} (f:num->A) IN ring_carrier r`
    MP_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC(RING_RULE
     `ring_add (r:A ring) c (ring_add r (ring_sub r s a) b) =
      ring_add r (ring_sub r (ring_add r b s) a) c`) THEN
    ASM_REWRITE_TAC[]) in

  let TWISTED_SUM_FROBENIUS_FIXED = prove
   (`!(h:A->B) k l (D:B^N^N) (c:num->B^N^N) (tsum:B^N->B^N).
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\ ring_matrix l D /\
          (!j. ring_matrix l (c j)) /\
          (!j. ring_matrix_map
                 (\x. if x IN ring_carrier l
                      then ring_pow l x (CARD(ring_carrier k)) else x) (c j) =
               ring_matrix_mul l D (c(SUC j))) /\
          c(extension_degree(k,l) h) = c 0 /\
          (!w. tsum w =
               lambda i. ring_sum l {j | j < extension_degree(k,l) h}
                 (\j. ring_matrix_vector_mul l (c j)
                       (lambda u. ring_pow l (w$u) (CARD(ring_carrier k) EXP j))
                      $i))
          ==> !w. ring_vector l w
                  ==> (lambda i. ring_pow l (tsum w$i) (CARD(ring_carrier k))) =
                      ring_matrix_vector_mul l D (tsum w)`,
    let vmap = prove
     (`!(a:B ring) (f:B->B) (m:B^N^N) (v:B^N).
          ring_homomorphism(a,a) f /\ ring_matrix a m /\ ring_vector a v
          ==> ring_matrix_vector_mul a (ring_matrix_map f m)
                ((lambda i. f(v$i)):B^N) =
              (lambda i. f(ring_matrix_vector_mul a m v$i))`,
      REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      FIRST_ASSUM(fun th ->
        W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th)
          o
          rand o snd)) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_SIMP_TAC[]) in
    let msum = prove
     (`!(a:B ring) (M:B^N^N) (y:num->B^N) s.
          FINITE s /\ ring_matrix a M /\ (!j. ring_vector a (y j))
          ==> ring_matrix_vector_mul a M (lambda i. ring_sum a s (\j. y j$i)) =
              lambda i. ring_sum a s (\j. ring_matrix_vector_mul a M (y j)$i)`,
      REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o snd) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:B^N` THEN DISCH_TAC THEN
    SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_GROUP_FROBENIUS)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ABBREV_TAC `fr = (\x:B. if x IN ring_carrier(l:B ring)
                          then ring_pow l x (CARD(ring_carrier(k:A ring)))
                          else x)` THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (fr:B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN ring_carrier l
                        ==> fr x = ring_pow l x (CARD(ring_carrier(k:A ring)))`
    ASSUME_TAC THENL [EXPAND_TAC "fr" THEN SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `extension_degree(k,l) (h:A->B)`] FINITE_FIELD_POW_CARD_EXP)
                     THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
    ABBREV_TAC `q = CARD(ring_carrier(k:A ring))` THEN
    ABBREV_TAC `m = extension_degree(k,l) (h:A->B)` THEN
    ABBREV_TAC `y = \j. ring_matrix_vector_mul l ((c:num->B^N^N) j)
                     (lambda u. ring_pow l ((w:B^N)$u) (q EXP j))` THEN
    SUBGOAL_THEN `!j. ring_vector l ((lambda u. ring_pow l ((w:B^N)$u) (q EXP
      j)):B^N)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_vector l (w:B^N)` THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA; RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `!j. ring_vector l ((y:num->B^N) j)` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL]; ALL_TAC]
       THEN
    SUBGOAL_THEN `(y:num->B^N) m = y 0` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN ASM_REWRITE_TAC[EXP; RING_POW_1] THEN
      AP_TERM_TAC THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
      X_GEN_TAC `u:num` THEN STRIP_TAC THEN
      ASM_SMT_TAC[ring_vector; RING_POW_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ((lambda i. (fr:B->B)((y:num->B^N) j$i)):B^N) =
          ring_matrix_vector_mul l (D:B^N^N) (y(SUC j))`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN EXPAND_TAC "y" THEN REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) vmap o lhand o snd) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC] THEN AP_TERM_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
      ASM_SMT_TAC[ring_vector; RING_POW; RING_POW_POW; EXP; MULT_SYM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((lambda i. ring_sum l {j | j < m}
         (\j. ring_matrix_vector_mul l ((c:num->B^N^N) j)
               (lambda u. ring_pow l ((w:B^N)$u) (q EXP j))$i)):B^N) =
      lambda i. ring_sum l {j | j < m} (\j. (y:num->B^N) j$i)`
    SUBST1_TAC THENL [EXPAND_TAC "y" THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `D:B^N^N`; `y:num->B^N`; `{j:num | j < m}`]
      msum) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!j. (y:num->B^N) j$i IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_vector]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow l (ring_sum l {j | j < m} (\j. (y:num->B^N) j$i)) q =
      (fr:B->B) (ring_sum l {j | j < m} (\j. y j$i))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUM]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
        lhand o snd)) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF] THEN
    SUBGOAL_THEN `!j. (fr:B->B) ((y:num->B^N) j$i) =
                      ring_matrix_vector_mul l (D:B^N^N) (y(j + 1))$i`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[GSYM ADD1] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl) o
        check (can (find_term ((=) `fr:B->B`)) o concl)) THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `ff = \j. ring_matrix_vector_mul l (D:B^N^N) ((y:num->B^N) j)$i`
      THEN
    SUBGOAL_THEN `!j. (ff:num->B) j IN ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "ff" THEN ASM_SMT_TAC[RING_VECTOR_MATRIX_VECTOR_MUL;
       ring_vector];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `ff:num->B`; `m:num`] RING_SUM_LT_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(ff:num->B) m = ff 0` SUBST1_TAC THENL
     [EXPAND_TAC "ff" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM; RING_RULE
     `a IN ring_carrier (r:B ring) ==> ring_add r (ring_sub r s a) a = s`] THEN
    EXPAND_TAC "ff" THEN REWRITE_TAC[]) in

  let FROBENIUS_POWERS_INDEPENDENT = prove
   (`!(h:A->B) k l (c:num->B).
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          (!i. i < extension_degree(k,l) h ==> c i IN ring_carrier l) /\
          (!x. x IN ring_carrier l
               ==> ring_sum l {i | i < extension_degree(k,l) h}
                     (\i. ring_mul l (c i)
                           (ring_pow l x (CARD(ring_carrier k) EXP i))) =
                   ring_0 l)
          ==> !i. i < extension_degree(k,l) h ==> c i = ring_0 l`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\
                  ring_homomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(ring_carrier(k:A ring))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `ring_carrier(k:A ring)`] FINITE_IMAGE_INJ_EQ)
       THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM; ring_monomorphism];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier(l:B ring)` THEN
      ASM_SMT_TAC[ring_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. i < j /\ j < extension_degree(k,l) (h:A->B)
            ==> ?x:B. x IN ring_carrier l /\
                      ~(ring_pow l x (CARD(ring_carrier(k:A ring)) EXP i) =
                        ring_pow l x (CARD(ring_carrier k) EXP j))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`; GSYM NOT_FORALL_THM] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                     `i + (extension_degree(k,l) (h:A->B) - j)`]
        FINITE_FIELD_POW_CARD_EXP) THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                     `extension_degree(k,l) (h:A->B)`]
        FINITE_FIELD_POW_CARD_EXP) THEN
      ASM_REWRITE_TAC[DIVIDES_REFL] THEN
      ABBREV_TAC `q = CARD(ring_carrier(k:A ring))` THEN
      ABBREV_TAC `m = extension_degree(k,l) (h:A->B)` THEN
      DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p <=> q)`) THEN CONJ_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `ring_pow l (x:B) (q EXP (i + (m - j))) =
                      ring_pow l (ring_pow l x (q EXP i)) (q EXP (m - j))`
        SUBST1_TAC THENL [ASM_SIMP_TAC[RING_POW_POW; EXP_ADD]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_pow l (x:B) (q EXP i) = ring_pow l x (q EXP j)`
        SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_POW_POW; GSYM EXP_ADD;
                     ARITH_RULE `j < (m:num) ==> j + (m - j) = m`];
        DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\i (x:B). ring_pow l x (CARD(ring_carrier(k:A ring)) EXP
      i)`;
                   `l:B ring`; `l:B ring`;
                   `{i:num | i < extension_degree(k,l) (h:A->B)}`; `c:num->B`]
      RING_HOMOMORPHISMS_INDEPENDENT) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG_LT] THEN CONJ_TAC
      THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `i:num`]
        RING_ENDOMORPHISM_POW_CARD) THEN
      ASM_SIMP_TAC[ring_endomorphism];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      DISJ_CASES_TAC(ARITH_RULE `i < j \/ j < (i:num) \/ i = j`) THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC) THENL
       [ASM_SMT_TAC[]; ASM_SMT_TAC[]]]) in

  let TWISTED_SUM_DUAL_COMBINATION = prove
   (`!l (c:num->B^N^N) (tsum:B^N->B^N) (g:num->B) (a:num->B) m q (w:B^N).
          (!j. ring_matrix l (c j)) /\ c 0 = ring_matrix_1 l /\ 0 < m /\
          (!t. t < m ==> g t IN ring_carrier l /\ a t IN ring_carrier l) /\
          (!i. i < m
               ==> ring_sum l {t | t < m}
                     (\t. ring_mul l (a t) (ring_pow l (g t) (q EXP i))) =
                   if i = 0 then ring_1 l else ring_0 l) /\
          (!w. tsum w =
               lambda i. ring_sum l {j | j < m}
                 (\j. ring_matrix_vector_mul l (c j)
                       (lambda u. ring_pow l (w$u) (q EXP j))$i)) /\
          ring_vector l w
          ==> group_sum (ring_vector_group l) {t | t < m}
                (\t. lambda i. ring_mul l (a t)
                       (tsum (lambda u. ring_mul l (g t) (w$u))$i)) = w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `ev = \j. (lambda u. ring_pow l ((w:B^N)$u) (q EXP j)):B^N` THEN
    SUBGOAL_THEN `!j. ring_vector l ((ev:num->B^N) j)` ASSUME_TAC THENL
     [EXPAND_TAC "ev" THEN UNDISCH_TAC `ring_vector l (w:B^N)` THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA; RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t j. t < m
            ==> ring_matrix_vector_mul l ((c:num->B^N^N) j)
                  (lambda u. ring_pow l (ring_mul l ((g:num->B) t) ((w:B^N)$u))
                                       (q EXP j)) =
                lambda i. ring_mul l (ring_pow l (g t) (q EXP j))
                            (ring_matrix_vector_mul l (c j) (ev j)$i)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `((lambda u. ring_pow l (ring_mul l ((g:num->B) t) ((w:B^N)$u))
                              (q EXP j)):B^N) =
        (lambda u. ring_mul l (ring_pow l (g t) (q EXP j)) ((ev:num->B^N) j$u))`
      SUBST1_TAC THENL
       [EXPAND_TAC "ev" THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
        REPEAT STRIP_TAC THEN ASM_SMT_TAC[ring_vector; RING_MUL_POW];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LMUL; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t < m
          ==> ring_vector l ((lambda i. ring_mul l ((a:num->B) t)
                ((tsum:B^N->B^N) (lambda u. ring_mul l ((g:num->B) t)
                                    ((w:B^N)$u))$i)):B^N)`
    ASSUME_TAC THENL
     [SIMP_TAC[ring_vector; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; LAMBDA_BETA; RING_SUM];
      ALL_TAC] THEN
    SIMP_TAC[CART_EQ] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_VECTOR_GROUP_SUM_COMPONENT o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC]
       THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `((w:B^N)$k) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_vector]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!(M:B^N^N) (v:B^N). (ring_matrix_vector_mul l M v)$k IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_VECTOR_MATRIX_VECTOR_MUL; ring_vector]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!(x:B) e.
        ((lambda u. ring_pow l (((lambda u. ring_mul l x ((w:B^N)$u)):B^N)$u)
                      e):B^N) =
        (lambda u. ring_pow l (ring_mul l x (w$u)) e)`
    ASSUME_TAC THENL [SIMP_TAC[CART_EQ; LAMBDA_BETA]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l {t | t < m}
        (\t. ring_sum l {j | j < m}
          (\j. ring_mul l (ring_mul l ((a:num->B) t)
                                      (ring_pow l ((g:num->B) t) (q EXP j)))
               ((ring_matrix_vector_mul l ((c:num->B^N^N) j)
                   ((ev:num->B^N) j))$k)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l {j | j < m}
        (\j. if j = 0
             then (ring_matrix_vector_mul l ((c:num->B^N^N) 0)
                     ((ev:num->B^N) 0))$k
             else ring_0 l)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `j = 0` THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_1] THEN
    EXPAND_TAC "ev" THEN ASM_SIMP_TAC[LAMBDA_BETA; EXP; RING_POW_1]) in

  let TWISTED_SUM_SPANNING = prove
   (`!(h:A->B) k l (c:num->B^N^N) (tsum:B^N->B^N).
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          (!j. ring_matrix l (c j)) /\ c 0 = ring_matrix_1 l /\
          (!w. tsum w =
               lambda i. ring_sum l {j | j < extension_degree(k,l) h}
                 (\j. ring_matrix_vector_mul l (c j)
                       (lambda u. ring_pow l (w$u) (CARD(ring_carrier k) EXP j))
                      $i))
          ==> module_span l (ring_vector_module l)
                (IMAGE tsum {w | ring_vector l w}) =
              {v:B^N | ring_vector l v}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `0 < extension_degree(k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0; FINITE_FIELD_GALOIS_EXTENSION;
                    LT_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `\i (x:B). ring_pow l x (CARD(ring_carrier(k:A ring)) EXP i)`;
      `{i | i < extension_degree(k,l) (h:A->B)}`; `ring_carrier(l:B ring)`]
     FUNCTIONS_INDEPENDENT_DUAL_POINTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      X_GEN_TAC `d:num->B` THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `d:num->B`]
        FROBENIUS_POWERS_INDEPENDENT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:num->B`; `a:num->num->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `ring_vector_group l:(B^N)group`;
         `\a (v:B^N). (lambda i. ring_mul l a (v$i)):B^N`;
         `IMAGE (tsum:B^N->B^N) {w | ring_vector l w}`] MODULE_SPAN_SUBSET) THEN
      REWRITE_TAC[GSYM ring_vector_module; MODULE_RING_VECTOR_MODULE;
                  RING_VECTOR_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:B^N` THEN DISCH_TAC THEN
    ABBREV_TAC
     `S = module_span l (ring_vector_module l)
            (IMAGE (tsum:B^N->B^N) {w | ring_vector l w})` THEN
    SUBGOAL_THEN `!v. ring_vector l (v:B^N) ==> (tsum:B^N->B^N) v IN S`
    ASSUME_TAC THENL
     [X_GEN_TAC `v:B^N` THEN DISCH_TAC THEN EXPAND_TAC "S" THEN
      MP_TAC(ISPECL [`l:B ring`; `ring_vector_group l:(B^N)group`;
         `\a (v:B^N). (lambda i. ring_mul l a (v$i)):B^N`;
         `IMAGE (tsum:B^N->B^N) {w | ring_vector l w}`]
         MODULE_SPAN_SUPERSET) THEN
      REWRITE_TAC[GSYM ring_vector_module; RING_VECTOR_GROUP] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[ring_vector; LAMBDA_BETA; RING_SUM];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `submodule l (ring_vector_module l) (S:B^N->bool)` MP_TAC THENL
     [EXPAND_TAC "S" THEN
      SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_RING_VECTOR_MODULE];
      ALL_TAC] THEN
    REWRITE_TAC[ring_vector_module; submodule] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `c:num->B^N^N`; `tsum:B^N->B^N`; `g:num->B`;
                   `(a:num->num->B) 0`; `extension_degree(k,l) (h:A->B)`;
                   `CARD(ring_carrier(k:A ring))`; `w:B^N`]
      TWISTED_SUM_DUAL_COMBINATION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `!t. t < extension_degree(k,l) (h:A->B)
          ==> ((lambda i. ring_mul l ((a:num->num->B) 0 t)
                 ((tsum:B^N->B^N)
                    (lambda u. ring_mul l ((g:num->B) t) ((w:B^N)$u))$i)):B^N)
              IN S`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `ring_vector l (w:B^N)` THEN REWRITE_TAC[ring_vector] THEN
      SIMP_TAC[LAMBDA_BETA] THEN ASM_SMT_TAC[RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_vector_group l:(B^N)group`; `S:B^N->bool`;
                   `{t | t < extension_degree(k,l) (h:A->B)}`;
                   `\t. (lambda i. ring_mul l ((a:num->num->B) 0 t)
                         ((tsum:B^N->B^N)
                            (lambda u. ring_mul l ((g:num->B) t)
                               ((w:B^N)$u))$i)):B^N`]
      GROUP_SUM_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[ABELIAN_RING_VECTOR_GROUP; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`subgroup_generated (ring_vector_group l) (S:B^N->bool)`;
                   `{t | t < extension_degree(k,l) (h:A->B)}`;
                   `\t. (lambda i. ring_mul l ((a:num->num->B) 0 t)
                         ((tsum:B^N->B^N)
                            (lambda u. ring_mul l ((g:num->B) t)
                               ((w:B^N)$u))$i)):B^N`] GROUP_SUM) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]) in

  let SPANNING_VECTORS_GENERAL_LINEAR_COLUMNS = prove
   (`!(l:B ring) (s:B^N->bool).
          field l /\ s SUBSET {v | ring_vector l v} /\
          module_span l (ring_vector_module l) s = {v | ring_vector l v}
          ==> ?Q:B^N^N. Q IN group_carrier(general_linear_group l) /\
                  !j. 1 <= j /\ j <= dimindex(:N) ==> (lambda i. Q$i$j) IN s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_vector_group l:(B^N)group`;
         `\a (v:B^N). (lambda i. ring_mul l a (v$i)):B^N`; `s:B^N->bool`]
         MODULE_SPANNING_CONTAINS_BASIS) THEN
    ASM_REWRITE_TAC[GSYM ring_vector_module; MODULE_RING_VECTOR_MODULE;
                    RING_VECTOR_GROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:B^N->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_vector_group l:(B^N)group`;
         `\a (v:B^N). (lambda i. ring_mul l a (v$i)):B^N`; `b0:B^N->bool`;
         `IMAGE (ring_vector_basis l:num->B^N) (1..dimindex(:N))`]
         MODULE_BASES_CARD_EQ) THEN
    REWRITE_TAC[GSYM ring_vector_module] THEN
    ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE;
                 RING_VECTOR_MODULE_BASIS_STANDARD] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(b0:B^N->bool) HAS_SIZE dimindex(:N)` MP_TAC THENL
     [FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG th]) THEN
      MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
      REWRITE_TAC[HAS_SIZE_NUMSEG_1; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MP_TAC THEN
      ASM_SIMP_TAC[RING_VECTOR_BASIS_EQ; TRIVIAL_RING_10];
      REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC] THEN
    MP_TAC(ISPEC `b0:B^N->bool` FINITE_INDEX_NUMSEG) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->B^N` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `module_basis l (ring_vector_module l) (b0:B^N->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[module_basis; ring_vector_module; module_independent;
                RING_VECTOR_GROUP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N) ==> ring_vector l ((f:num->B^N) i)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC `IMAGE (f:num->B^N) (1..dimindex(:N)) SUBSET
                   {v | ring_vector l v}` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i IN 1..dimindex(:N)
          ==> (@j. j IN 1..dimindex(:N) /\ (f:num->B^N) j = f i) = i`
    (LABEL_TAC "sel") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
      REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_vector_module l:(B^N)group#(B->B^N->B^N)`;
                   `f:num->B^N`] MODULE_ISOMORPHISM_RING_VECTOR_SUM) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MODULE_RING_VECTOR_MODULE] THEN
      REWRITE_TAC[ring_vector_module; FST; SND; RING_VECTOR_GROUP;
                  IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:B^N` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`IMAGE (f:num->B^N) (1..dimindex(:N))`;
        `\x:B^N. (v:B^N)$(@j. j IN 1..dimindex(:N) /\ f j = x)`]) THEN
      REWRITE_TAC[FINITE_IMAGE; FINITE_NUMSEG; SUBSET_REFL; FORALL_IN_IMAGE]
        THEN
      SUBGOAL_THEN
       `group_sum (ring_vector_group l) (IMAGE (f:num->B^N) (1..dimindex(:N)))
          (\x. (lambda i. ring_mul l
                 ((v:B^N)$(@j. j IN 1..dimindex(:N) /\ f j = x)) (x$i)):B^N) =
        group_sum (ring_vector_group l) (1..dimindex(:N))
          (\i. (lambda k. ring_mul l ((v:B^N)$i) ((f i)$k)):B^N)`
      SUBST1_TAC THENL
       [W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[ABELIAN_RING_VECTOR_GROUP]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
        USE_THEN "sel" (fun th -> SIMP_TAC[o_DEF; th]);
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [USE_THEN "sel" (fun th -> SIMP_TAC[th]) THEN
        REWRITE_TAC[IN_NUMSEG] THEN ASM_SMT_TAC[ring_vector];
        USE_THEN "sel" (fun th -> SIMP_TAC[th]) THEN
        REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC
     `fv = \v:B^N. group_sum (FST(ring_vector_module
       l:(B^N)group#(B->B^N->B^N)))
             (1..dimindex(:N))
             (\i. SND(ring_vector_module l:(B^N)group#(B->B^N->B^N)) (v$i)
                     ((f:num->B^N) i))` THEN
    DISCH_TAC THEN EXISTS_TAC `ring_matrix_of l (fv:B^N->B^N)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(fv:B^N->B^N) (ring_vector_basis l j) = f j` ASSUME_TAC THENL
     [EXPAND_TAC "fv" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_SUM_RING_VECTOR_BASIS THEN
      ASM_REWRITE_TAC[MODULE_RING_VECTOR_MODULE] THEN
      REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(lambda i. (ring_matrix_of l (fv:B^N->B^N))$i$j):B^N = f j`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_of]; ALL_TAC] THEN
    UNDISCH_TAC `(b0:B^N->bool) SUBSET s` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN ASM_SMT_TAC[]) in

  let GENERAL_LINEAR_HILBERT_90_FROBENIUS = prove
   (`!(h:A->B) k l (D:B^N^N).
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          D IN group_carrier(general_linear_group l) /\
          ITER (extension_degree(k,l) h)
            (\X. ring_matrix_mul l
                  (ring_matrix_map
                    (\x. if x IN ring_carrier l
                         then ring_pow l x (CARD(ring_carrier k)) else x) X) D)
            (ring_matrix_1 l) = ring_matrix_1 l
          ==> ?Q. Q IN group_carrier(general_linear_group l) /\
                  ring_matrix_map
                    (\x. if x IN ring_carrier l
                         then ring_pow l x (CARD(ring_carrier k)) else x) Q =
                  ring_matrix_mul l D Q`,
    let glm = prove
     (`!r:B ring. group_mul(general_linear_group r:(B^N^N)group) =
                  ring_matrix_mul r /\
                  group_id(general_linear_group r:(B^N^N)group) = ring_matrix_1
                    r`,
      REWRITE_TAC[GENERAL_LINEAR_GROUP]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_GROUP_FROBENIUS)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ABBREV_TAC `fr = (\x:B. if x IN ring_carrier(l:B ring)
                          then ring_pow l x (CARD(ring_carrier(k:A ring)))
                          else x)` THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (fr:B->B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism(general_linear_group l,general_linear_group l)
        (ring_matrix_map (fr:B->B):B^N^N->B^N^N)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    SUBGOAL_THEN
     `!X:B^N^N. X IN group_carrier(general_linear_group l)
                ==> ring_matrix_map (fr:B->B) X IN
                    group_carrier(general_linear_group l)`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME
       `group_homomorphism(general_linear_group l,general_linear_group l)
          (ring_matrix_map (fr:B->B):B^N^N->B^N^N)`) THEN
      SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix l (D:B^N^N)` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM glm]) THEN
    ABBREV_TAC
     `b = \j. ITER j (\X. group_mul (general_linear_group l)
                            (ring_matrix_map (fr:B->B) X) (D:B^N^N))
                     (group_id(general_linear_group l))` THEN
    SUBGOAL_THEN
     `!j. (b:num->B^N^N) j IN group_carrier(general_linear_group l) /\
          b(SUC j) = group_mul (general_linear_group l)
                       (ring_matrix_map (fr:B->B) (b j)) D`
    ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN REWRITE_TAC[ITER] THEN
      INDUCT_TAC THEN REWRITE_TAC[ITER; GROUP_ID] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `c = \j. group_inv (general_linear_group l) ((b:num->B^N^N) j)` THEN
    SUBGOAL_THEN
     `!j. (c:num->B^N^N) j IN group_carrier(general_linear_group l)`
    ASSUME_TAC THENL [EXPAND_TAC "c" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ring_matrix_map (fr:B->B) ((c:num->B^N^N) j) =
          group_mul (general_linear_group l) D (c(SUC j))`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN EXPAND_TAC "c" THEN ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                   GROUP_MUL_LID; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(c:num->B^N^N) (extension_degree(k,l) (h:A->B)) = c 0 /\
      c 0 = group_id(general_linear_group l)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN EXPAND_TAC "b" THEN
      ASM_REWRITE_TAC[ITER; GROUP_INV_ID];
      ALL_TAC] THEN
    ABBREV_TAC
     `tsum = \w:B^N. (lambda i. ring_sum l {j | j < extension_degree(k,l) h}
               (\j. ring_matrix_vector_mul l ((c:num->B^N^N) j)
                     (lambda u. ring_pow l (w$u)
                                  (CARD(ring_carrier(k:A ring)) EXP j))$i)):B^N`
                                    THEN
    SUBGOAL_THEN
     `!w:B^N. (tsum:B^N->B^N) w =
              lambda i. ring_sum l {j | j < extension_degree(k,l) (h:A->B)}
                (\j. ring_matrix_vector_mul l ((c:num->B^N^N) j)
                      (lambda u. ring_pow l (w$u)
                                   (CARD(ring_carrier(k:A ring)) EXP j))$i)`
    ASSUME_TAC THENL [EXPAND_TAC "tsum" THEN REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!j. ring_matrix l ((c:num->B^N^N) j)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `D:B^N^N`;
                   `c:num->B^N^N`; `tsum:B^N->B^N`]
      TWISTED_SUM_FROBENIUS_FIXED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[glm]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `c:num->B^N^N`; `tsum:B^N->B^N`] TWISTED_SUM_SPANNING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[glm]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`;
      `{v:B^N | ring_vector l v /\
                (lambda i. ring_pow l (v$i) (CARD(ring_carrier(k:A ring)))) =
                ring_matrix_vector_mul l (D:B^N^N) v}`]
     SPANNING_VECTORS_GENERAL_LINEAR_COLUMNS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `ring_vector_group l:(B^N)group`;
           `\a (v:B^N). (lambda i. ring_mul l a (v$i)):B^N`;
           `{v:B^N | ring_vector l v /\
                (lambda i. ring_pow l (v$i) (CARD(ring_carrier(k:A ring)))) =
                ring_matrix_vector_mul l (D:B^N^N) v}`] MODULE_SPAN_SUBSET) THEN
        REWRITE_TAC[GSYM ring_vector_module; MODULE_RING_VECTOR_MODULE;
                    RING_VECTOR_GROUP];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      MATCH_MP_TAC MODULE_SPAN_MONO THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `w:B^N` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[ring_vector; LAMBDA_BETA; RING_SUM];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:B^N^N` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix l (Q:B^N^N)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT;
             RING_MATRIX_MUL_COMPONENT] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o C AP_THM `i:num` o AP_TERM `($):B^N->num->B` o
               CONJUNCT2) THEN
    ASM_SIMP_TAC[LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
    SUBGOAL_THEN
     `ring_sum l (1..dimindex(:N))
        (\k. ring_mul l ((D:B^N^N)$i$k) (((lambda i. (Q:B^N^N)$i$j):B^N)$k)) =
      ring_sum l (1..dimindex(:N)) (\k. ring_mul l (D$i$k) (Q$k$j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "fr" THEN
    ASM_SMT_TAC[ring_matrix]) in

  let FROBENIUS_FIXED_REP_DESCENT = prove
   (`!(h:A->B) k l (G:K group) (rho:K->B^N^N).
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          group_homomorphism(G,general_linear_group l) rho /\
          (!g. g IN group_carrier G
               ==> ring_matrix_map
                     (\x. if x IN ring_carrier l
                          then ring_pow l x (CARD(ring_carrier k)) else x)
                     (rho g) = rho g)
          ==> ?psi. group_homomorphism(G,general_linear_group k) psi /\
                    !g. g IN group_carrier G
                        ==> rho g = ring_matrix_map h (psi g)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "fix")))) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `field(k:A ring) /\ field(l:B ring) /\ ring_monomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g i j. g IN group_carrier G /\ 1 <= i /\ i <= dimindex(:N) /\
              1 <= j /\ j <= dimindex(:N)
              ==> ?x. x IN ring_carrier k /\
                      (h:A->B) x = ((rho:K->B^N^N) g)$i$j`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `((rho:K->B^N^N) g)$i$j IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_matrix]; ALL_TAC] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                     `((rho:K->B^N^N) g)$i$j`]
        FINITE_FIELD_FROBENIUS_FIXED_IMAGE) THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN
      REMOVE_THEN "fix" (MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\X:B^N^N. X$i$j`) THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN MESON_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `psi = \g:K. (lambda i j. @x. x IN ring_carrier k /\
                     (h:A->B) x = ((rho:K->B^N^N) g)$i$j):A^N^N` THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> ring_matrix k ((psi:K->A^N^N) g) /\
              ring_matrix_map (h:A->B) (psi g) = (rho:K->B^N^N) g`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
              ==> (@x. x IN ring_carrier k /\
                       (h:A->B) x = ((rho:K->B^N^N) g)$i$j) IN ring_carrier k /\
                  h (@x. x IN ring_carrier k /\ h x = (rho g)$i$j) =
                  (rho g)$i$j`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "psi" THEN
      ASM_SIMP_TAC[ring_matrix; CART_EQ; LAMBDA_BETA;
                   RING_MATRIX_MAP_COMPONENT];
      ALL_TAC] THEN
    EXISTS_TAC `psi:K->A^N^N` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MATRIX_DET] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit l (ring_matrix_det l ((rho:K->B^N^N) g))`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix_det l ((rho:K->B^N^N) g) = ring_0 l`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                       `(psi:K->A^N^N) g`] RING_MATRIX_DET_MAP) THEN
        ASM_SIMP_TAC[ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                       RING_HOMOMORPHISM_0];
        ASM_SIMP_TAC[RING_UNIT_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL]];
      MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_MATRIX_MAP_INJECTIVE) THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL; GROUP_MUL; ISPECL
        [`k:A ring`; `l:B ring`; `h:A->B`] RING_MATRIX_MAP_MUL]]) in

  let FROBENIUS_COBOUNDARY_REP_DESCENT = prove
   (`!(h:A->B) k l (G:K group) (rho:K->B^N^N) D Q.
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          group_homomorphism(G,general_linear_group l) rho /\
          D IN group_carrier(general_linear_group l) /\
          (!g. g IN group_carrier G
               ==> ring_matrix_mul l D (rho g) =
                   ring_matrix_mul l
                    (ring_matrix_map
                      (\x. if x IN ring_carrier l
                           then ring_pow l x (CARD(ring_carrier k)) else x)
                      (rho g)) D) /\
          Q IN group_carrier(general_linear_group l) /\
          ring_matrix_map
            (\x. if x IN ring_carrier l
                 then ring_pow l x (CARD(ring_carrier k)) else x) Q =
          ring_matrix_mul l D Q
          ==> ?psi. group_homomorphism(G,general_linear_group k) psi /\
                    !g. g IN group_carrier G
                        ==> ring_matrix_mul l
                              (ring_matrix_mul l (ring_matrix_inv l Q) (rho g))
                              Q = ring_matrix_map h (psi g)`,
    let glm3 = prove
     (`!r:B ring.
         group_mul(general_linear_group r:(B^N^N)group) = ring_matrix_mul r /\
         group_inv(general_linear_group r:(B^N^N)group) = ring_matrix_inv r`,
      REWRITE_TAC[GENERAL_LINEAR_GROUP])
    and canc = prove
     (`!(H:C group) a z.
         a IN group_carrier H /\ z IN group_carrier H
         ==> group_mul H (group_inv H a) (group_mul H a z) = z`,
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_GROUP_FROBENIUS)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ABBREV_TAC `fr = (\x:B. if x IN ring_carrier(l:B ring)
                          then ring_pow l x (CARD(ring_carrier(k:A ring)))
                          else x)` THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (fr:B->B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism(general_linear_group l,general_linear_group l)
        (ring_matrix_map (fr:B->B):B^N^N->B^N^N)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    UNDISCH_TAC
     `group_homomorphism(general_linear_group l,general_linear_group l)
        (ring_matrix_map (fr:B->B):B^N^N->B^N^N)` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
        (GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] th))) THEN
    UNDISCH_TAC `group_homomorphism(G,general_linear_group l) (rho:K->B^N^N)`
      THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
        (GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] th))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM glm3]) THEN REWRITE_TAC[GSYM glm3] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> ring_matrix_map (fr:B->B) ((rho:K->B^N^N) g) =
              group_mul (general_linear_group l)
               (group_mul (general_linear_group l) D (rho g))
               (group_inv (general_linear_group l) D)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(MESON[GROUP_MUL_RCANCEL]
       `!G x y z:A. x IN group_carrier G /\ y IN group_carrier G /\
                    z IN group_carrier G /\
                    group_mul G x z = group_mul G y z ==> x = y`) THEN
      MAP_EVERY EXISTS_TAC [`general_linear_group l:(B^N^N)group`; `D:B^N^N`]
        THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                   GROUP_MUL_LINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `G:K group`;
      `\g:K. group_conjugation (general_linear_group l)
               (group_inv (general_linear_group l) (Q:B^N^N))
               ((rho:K->B^N^N) g)`] FROBENIUS_FIXED_REP_DESCENT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE
         THEN
        EXISTS_TAC `general_linear_group l:(B^N^N)group` THEN
        ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION; GROUP_INV];
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[group_conjugation; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
                   GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; canc] THEN
      MP_TAC(ISPECL [`general_linear_group l:(B^N^N)group`;
        `group_inv (general_linear_group l) (Q:B^N^N)`;
        `group_inv (general_linear_group l) (D:B^N^N)`;
        `group_mul (general_linear_group l) (D:B^N^N)
           (group_mul (general_linear_group l) ((rho:K->B^N^N) g) (Q:B^N^N))`]
        GROUP_MUL_ASSOC) THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SIMP_TAC[canc; GROUP_MUL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `psi:K->A^N^N` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `psi:K->A^N^N` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[group_conjugation; GROUP_INV_INV] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    ASM_SIMP_TAC[GROUP_INV]) in

  prove
   (`!(h:A->B) k l (G:K group) (rho:K->B^N^N).
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          group_homomorphism(G,general_linear_group l) rho /\
          (!m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                                           (\g. ring_mul l (c g) ((rho
                                        g)$u$v)))) /\
          (!g j. g IN group_carrier G
                 ==> coeff j (ring_matrix_charpoly l (rho g)) IN
                     IMAGE h (ring_carrier k))
          ==> ?(psi:K->A^N^N) Q.
                  group_homomorphism(G,general_linear_group k) psi /\
                  Q IN group_carrier(general_linear_group l) /\
                  !g. g IN group_carrier G
                      ==> ring_matrix_mul l
                            (ring_matrix_mul l (ring_matrix_inv l Q) (rho g)) Q
                              =
                          ring_matrix_map h (psi g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_GROUP_FROBENIUS)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`h:A->B`; `k:A ring`; `l:B ring`; `G:K group`; `rho:K->B^N^N`;
      `\x:B. if x IN ring_carrier l then ring_pow l x (CARD(ring_carrier(k:A
        ring)))
             else x`] GALOIS_TWIST_REP_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `G:K group`; `rho:K->B^N^N`;
      `\g:K. ring_matrix_map
              (\x:B. if x IN ring_carrier l
                     then ring_pow l x (CARD(ring_carrier(k:A ring))) else x)
              ((rho:K->B^N^N) g)`] RING_MATRIX_BRAUER_NESBITT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[field_extension]; ASM_SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `C:B^N^N` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `G:K group`;
                   `rho:K->B^N^N`; `C:B^N^N`] FROBENIUS_INTERTWINER_NORM_ONE)
                     THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:B^N^N` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `D:B^N^N`]
      GENERAL_LINEAR_HILBERT_90_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B^N^N` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `G:K group`;
                   `rho:K->B^N^N`; `D:B^N^N`; `Q:B^N^N`]
      FROBENIUS_COBOUNDARY_REP_DESCENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `psi:K->A^N^N` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`psi:K->A^N^N`; `Q:B^N^N`] THEN
    ASM_REWRITE_TAC[]);;
