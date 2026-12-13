(* ========================================================================= *)
(* The reduction of a simple type at the prime 2.                            *)
(*                                                                           *)
(* MG_S_PROP_D_TWO: a simple type wt at the prime 2 (an irreducible module   *)
(* of GL2(Z/2) that occurs once in the complex functions on the ordered      *)
(* pairs of distinct lines of (Z/2)^2 and is not trivial) has a line         *)
(* reduction without twist over every discrete valuation ring inside the     *)
(* complex numbers of residue characteristic 3: a lattice of wt reduces onto *)
(* the heart of the functions on the projective line over Z/2.               *)
(*                                                                           *)
(* The proof. GL2(Z/2) has six elements and acts simply transitively on the  *)
(* six pairs of lines: the stabilizer of the base pair is trivial, so by     *)
(* GROUP_ACTION_FUNCTIONS_ONCE_FIXED_LINE the module wt is a line, spanned   *)
(* by a function v with value 1 at the base pair, and the group acts on it   *)
(* by a character chq with values in the complex numbers. A character of     *)
(* GL2(Z/2) is trivial or the sign (GL2_MOD_2_CHARACTER): it is 1 at the     *)
(* identity and at the two matrices without eigenvalue, and -1 at the three  *)
(* matrices of order 2. As wt is not trivial, chq is the sign; so no vector  *)
(* is fixed by (1 1; 0 1), the trace at the two matrices without eigenvalue  *)
(* is 1, and 1 + 2 = 0 in the residue field: the hypotheses of               *)
(* GL2_CUSPIDAL_SPHERICAL_REDUCTION hold at q = 2 with the trivial sign      *)
(* character. Its reduction is converted into the form mgs_line_reduction    *)
(* as in the case of an odd prime.                                           *)
(*                                                                           *)
(* The file starts with general lemmas on the ring Z/2 and the group         *)
(* GL2(Z/2), in the manner of Library/linear_groups_mod_3.ml.                *)
(*                                                                           *)
(* Loading. The needs line brings MG_S_PROP_D with the lemmas on the pairs   *)
(* of lines and the files under it. type_invention_error is off for the      *)
(* needs line and on for the text of this file, which is read under          *)
(* prioritize_num with every numeral typed; the interface and the flag are   *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_s_propd_two_saved_invention = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_propd.ml";;

let mg_s_propd_two_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* The instance inst of the assumption labelled lab is put on the goal, and  *)
(* the tactic tac runs while that assumption is set aside (so that it cannot *)
(* rewrite its own instance to T).                                           *)

let mgs2_use lab inst tac =
  REMOVE_THEN lab (fun th ->
    MP_TAC(inst th) THEN tac THEN LABEL_TAC lab th);;

(* ========================================================================= *)
(* The ring Z/2 and the six elements of GL2(Z/2).                            *)
(* ========================================================================= *)

let IN_INTEGER_MOD_RING_2_CARRIER = prove
 (`!a:int. a IN ring_carrier(integer_mod_ring 2) <=> a = &0 \/ a = &1`,
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN INT_ARITH_TAC);;

let INTEGER_MOD_RING_2_CARRIER_01 = prove
 (`(&0:int) IN ring_carrier(integer_mod_ring 2) /\
   (&1:int) IN ring_carrier(integer_mod_ring 2)`,
  REWRITE_TAC[IN_INTEGER_MOD_RING_2_CARRIER] THEN
  CONV_TAC INT_REDUCE_CONV);;

let RING_UNIT_INTEGER_MOD_RING_2 = prove
 (`!a:int. ring_unit (integer_mod_ring 2) a <=> a = &1`,
  GEN_TAC THEN REWRITE_TAC[ring_unit; IN_INTEGER_MOD_RING_2_CARRIER;
                           INTEGER_MOD_RING_CLAUSES] THEN
  EQ_TAC THENL
   [REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_MUL_LZERO] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV THEN
    EXISTS_TAC `&1:int` THEN CONV_TAC INT_REDUCE_CONV]);;

(* The six elements: the identity, the three matrices of order 2 and the two *)
(* matrices of order 3.                                                      *)

let GL2_MOD_2_ELEMENTS = prove
 (`group_carrier(general_linear_group(integer_mod_ring 2):(int^2^2)group) =
   {ring_mat2 (&1) (&0) (&0) (&1), ring_mat2 (&1) (&1) (&0) (&1),
    ring_mat2 (&1) (&0) (&1) (&1), ring_mat2 (&0) (&1) (&1) (&0),
    ring_mat2 (&0) (&1) (&1) (&1), ring_mat2 (&1) (&1) (&1) (&0)}`,
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_2_CARRIER; RING_UNIT_INTEGER_MOD_RING_2;
                IMP_CONJ] THEN
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 4 (DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; IN_INSERT; NOT_IN_EMPTY;
                RING_MAT2_EQ] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY;
                IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_2_CARRIER; RING_UNIT_INTEGER_MOD_RING_2;
                INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV]);;

let GL2_MOD_2_ID = prove
 (`group_id(general_linear_group(integer_mod_ring 2):(int^2^2)group) =
   ring_mat2 (&1) (&0) (&0) (&1)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2; RING_MAT2_EQ;
              INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The products that are used below.                                         *)

let GL2_MOD_2_TABLE = prove
 (`group_mul (general_linear_group(integer_mod_ring 2))
     (ring_mat2 (&1) (&1) (&0) (&1)) (ring_mat2 (&1) (&1) (&0) (&1)) =
   ring_mat2 (&1) (&0) (&0) (&1) /\
   group_mul (general_linear_group(integer_mod_ring 2))
     (ring_mat2 (&0) (&1) (&1) (&0)) (ring_mat2 (&0) (&1) (&1) (&0)) =
   ring_mat2 (&1) (&0) (&0) (&1) /\
   group_mul (general_linear_group(integer_mod_ring 2))
     (ring_mat2 (&1) (&1) (&0) (&1)) (ring_mat2 (&0) (&1) (&1) (&0)) =
   ring_mat2 (&1) (&1) (&1) (&0) /\
   group_mul (general_linear_group(integer_mod_ring 2))
     (ring_mat2 (&0) (&1) (&1) (&0)) (ring_mat2 (&1) (&1) (&0) (&1)) =
   ring_mat2 (&0) (&1) (&1) (&1) /\
   group_mul (general_linear_group(integer_mod_ring 2))
     (ring_mat2 (&0) (&1) (&1) (&0)) (ring_mat2 (&1) (&1) (&1) (&0)) =
   ring_mat2 (&1) (&0) (&1) (&1) /\
   group_mul (general_linear_group(integer_mod_ring 2))
     (ring_mat2 (&1) (&1) (&1) (&0)) (ring_mat2 (&1) (&1) (&1) (&0)) =
   ring_mat2 (&0) (&1) (&1) (&1) /\
   group_mul (general_linear_group(integer_mod_ring 2))
     (ring_mat2 (&1) (&1) (&1) (&0)) (ring_mat2 (&0) (&1) (&1) (&1)) =
   ring_mat2 (&1) (&0) (&0) (&1)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_MOD_RING_2_CARRIER_01] THEN
  REWRITE_TAC[RING_MAT2_EQ; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The matrices without eigenvalue are the two matrices of order 3.          *)

let GL2_MOD_2_ELLIPTIC = prove
 (`!s. gl2_elliptic (integer_mod_ring 2) s
       ==> s = ring_mat2 (&0) (&1) (&1) (&1) \/
           s = ring_mat2 (&1) (&1) (&1) (&0)`,
  GEN_TAC THEN
  REWRITE_TAC[gl2_elliptic; GL2_MOD_2_ELEMENTS; IN_INSERT; NOT_IN_EMPTY;
              IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2;
           INTEGER_MOD_RING_2_CARRIER_01] THEN
  REWRITE_TAC[RING_MAT2_EQ; INTEGER_MOD_RING_CLAUSES;
              IN_INTEGER_MOD_RING_2_CARRIER] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[] THEN EXISTS_TAC `&1:int` THEN CONV_TAC INT_REDUCE_CONV);;

(* A character of GL2(Z/2) with values in the complex numbers is trivial or  *)
(* the sign: -1 at (1 1; 0 1), 1 or -1 everywhere, and 1 at the matrices     *)
(* without eigenvalue.                                                       *)

let GL2_MOD_2_CHARACTER = prove
 (`!chq:int^2^2->complex.
        chq (ring_mat2 (&1) (&0) (&0) (&1)) = Cx(&1) /\
        (!s s'. s IN group_carrier(general_linear_group(integer_mod_ring 2)) /\
                s' IN group_carrier(general_linear_group(integer_mod_ring 2))
                ==> chq (group_mul (general_linear_group(integer_mod_ring 2))
                                  s s') = chq s * chq s')
        ==> (!s. s IN group_carrier(general_linear_group(integer_mod_ring 2))
                 ==> chq s = Cx(&1)) \/
            chq (ring_mat2 (&1) (&1) (&0) (&1)) = --Cx(&1) /\
            (!s. s IN group_carrier(general_linear_group(integer_mod_ring 2))
                 ==> chq s = Cx(&1) \/ chq s = --Cx(&1)) /\
            (!s. gl2_elliptic (integer_mod_ring 2) s ==> chq s = Cx(&1))`,
  let u = `ring_mat2 (&1) (&1) (&0) (&1):int^2^2`
  and w = `ring_mat2 (&0) (&1) (&1) (&0):int^2^2`
  and r = `ring_mat2 (&0) (&1) (&1) (&1):int^2^2`
  and r' = `ring_mat2 (&1) (&1) (&1) (&0):int^2^2` in
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mul")) THEN
  MAP_EVERY (fun (x,y) -> USE_THEN "mul" (MP_TAC o SPECL [x; y]))
   [r',r; r',r'; w,r'; w,u; u,w; w,w; u,u] THEN
  REMOVE_THEN "mul" (K ALL_TAC) THEN
  ASM_REWRITE_TAC[GL2_MOD_2_ELEMENTS; IN_INSERT; NOT_IN_EMPTY;
                  GL2_MOD_2_TABLE] THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(chq:int^2^2->complex) (ring_mat2 (&1) (&1) (&1) (&0)) = Cx(&1) /\
      chq (ring_mat2 (&0) (&1) (&1) (&1)) = Cx(&1) /\
      chq (ring_mat2 (&0) (&1) (&1) (&0)) =
      chq (ring_mat2 (&1) (&1) (&0) (&1)) /\
      chq (ring_mat2 (&1) (&0) (&1) (&1)) =
      chq (ring_mat2 (&1) (&1) (&0) (&1)) /\
      (chq (ring_mat2 (&1) (&1) (&0) (&1)) = Cx(&1) \/
       chq (ring_mat2 (&1) (&1) (&0) (&1)) = --Cx(&1))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC th THEN CONV_TAC COMPLEX_FIELD; ALL_TAC; ALL_TAC]) THENL
   [DISJ1_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `s:int^2^2` THEN
      DISCH_THEN(MP_TAC o MATCH_MP GL2_MOD_2_ELLIPTIC) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* A simple type at any prime q: the functions of wt fixed by the stabilizer *)
(* of the base pair are a line, spanned by a function v with value 1 at the  *)
(* base pair.                                                                *)
(* ========================================================================= *)

let MGS_SIMPLE_TYPE_FIXED_LINE = prove
 (`!q wt.
        prime q /\ mgs_simple_type q wt
        ==> ?v. v IN wt /\
                (!h. h IN group_stabilizer
                            (general_linear_group (integer_mod_ring q))
                            (mgs_pairs_act q) (ml_line_pairs_base q)
                     ==> mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
                           h v = v) /\
                v (ml_line_pairs_base q) = Cx(&1) /\
                (!y. y IN wt /\
                     (!h. h IN group_stabilizer
                                 (general_linear_group (integer_mod_ring q))
                                 (mgs_pairs_act q) (ml_line_pairs_base q)
                          ==> mgs_fun_act q (mgs_pairs_act q)
                                (ml_line_pairs q) h y = y)
                     ==> y = SND(product_module (ml_line_pairs q)
                                  (\pr:(int^2->bool)#(int^2->bool).
                                       ring_module complex_ring))
                                (y (ml_line_pairs_base q)) v)`,
  let gt = `general_linear_group (integer_mod_ring q):(int^2^2)group`
  and xs = `ml_line_pairs q` and x0 = `ml_line_pairs_base q`
  and paq = `mgs_pairs_act q`
  and pm =
   `product_module (ml_line_pairs q)
      (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)`
  and actp =
   `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
    int^2^2->((int^2->bool)#(int^2->bool)->complex)->
    ((int^2->bool)#(int^2->bool)->complex)`
  and wtt = `wt:((int^2->bool)#(int^2->bool)->complex)->bool` in
  let fpm = mk_icomb(`FST:A#B->A`,pm) in
  let pf = MATCH_MP (ISPECL [`q:num`; `complex_ring`] MGS_PAIRS_FACTS)
                    (ASSUME `prime q`) in
  let pform = el 3 (CONJUNCTS pf) and pmod = el 4 (CONJUNCTS pf) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[mgs_simple_type] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "once") (LABEL_TAC "nt")))) THEN
  MAP_EVERY ASSUME_TAC
   [el 0 (CONJUNCTS pf); el 1 (CONJUNCTS pf); el 2 (CONJUNCTS pf); pmod] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field (integer_mod_ring q) /\
    FINITE(ring_carrier(integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(`FINITE:(int^2^2->bool)->bool`,
      mk_comb(`group_carrier:(int^2^2)group->int^2^2->bool`,gt)))
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  REWRITE_TAC[FST; TRIVIAL_GROUP_SUBGROUP_GENERATED_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   (mk_exists(`y:(int^2->bool)#(int^2->bool)->complex`,
      mk_conj(mk_comb(mk_comb(
        `(IN):((int^2->bool)#(int^2->bool)->complex)->
              (((int^2->bool)#(int^2->bool)->complex)->bool)->bool`,
        `y:(int^2->bool)#(int^2->bool)->complex`),wtt),
       mk_neg(mk_eq(`y:(int^2->bool)#(int^2->bool)->complex`,
                    mk_icomb(`group_id:A group->A`,fpm))))))
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; gt; xs; paq; actp; x0; wtt]
    GROUP_ACTION_FUNCTIONS_ONCE_FIXED_LINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING; pform] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
      MATCH_MP_TAC MGS_PAIRS_TRANSITIVE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC
       `e:((int^2->bool)#(int^2->bool)->complex)->
          ((int^2->bool)#(int^2->bool)->complex)` THEN
      DISCH_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      USE_THEN "once" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[COMPLEX_RING_CLAUSES]]);;

(* ========================================================================= *)
(* Group modules that are a line. If every element y of a group module is    *)
(* lam(y) v for a vector v and a linear form lam with lam(v) = 1, then the   *)
(* group acts by the character s |-> lam(s v): each s acts as the scalar     *)
(* lam(s v), the character is multiplicative, {v} is a basis, and the        *)
(* trace of s is lam(s v).                                                   *)
(* ========================================================================= *)

let GROUP_MODULE_LINE = prove
 (`!(k:A ring) (G:K group) (H:B group) (e:A->B->B) act v lam.
        group_module k G (H,e) act /\ v IN group_carrier H /\
        module_homomorphism k ((H,e),ring_module k) lam /\
        lam v = ring_1 k /\
        (!y. y IN group_carrier H ==> y = e (lam y) v)
        ==> (!s y. s IN group_carrier G /\ y IN group_carrier H
                   ==> act s y = e (lam (act s v)) y) /\
            lam (act (group_id G) v) = ring_1 k /\
            (!s s'. s IN group_carrier G /\ s' IN group_carrier G
                    ==> lam (act (group_mul G s s') v) =
                        ring_mul k (lam (act s v)) (lam (act s' v))) /\
            module_basis k (H,e) {v} /\
            (!s. s IN group_carrier G
                 ==> module_trace k (H,e) (act s) = lam (act s v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "line" o gl2ts_guard))))) THEN
  REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "lamc")
     (CONJUNCTS_THEN2 (LABEL_TAC "lam0") (K ALL_TAC)))
   (LABEL_TAC "lamlin")) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(gl2ts_action th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i ths))
     ["mod",0; "clo",1; "one",2; "mul",3; "lin",7]) THEN
  SUBGOAL_THEN
   `!s y. s IN group_carrier G /\ y IN group_carrier H
          ==> (act:K->B->B) s y = e ((lam:B->A) (act s v)) y`
  (LABEL_TAC "chi" o gl2ts_guard) THENL
   [MAP_EVERY X_GEN_TAC [`s:K`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(act:K->B->B) s v IN group_carrier H` ASSUME_TAC THENL
     [USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "line" (MP_TAC o SPEC `(act:K->B->B) s v` o gl2ts_plain) THEN
    USE_THEN "line" (MP_TAC o SPEC `y:B` o gl2ts_plain) THEN
    ASM_REWRITE_TAC[] THEN
    mgs2_use "lamc" (SPEC `(act:K->B->B) s v`) (ASM_REWRITE_TAC[]) THEN
    mgs2_use "lamc" (SPEC `y:B`) (ASM_REWRITE_TAC[]) THEN
    SPEC_TAC(`(lam:B->A) ((act:K->B->B) s v)`,`d:A`) THEN
    SPEC_TAC(`(lam:B->A) y`,`c:A`) THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `d:A`] THEN DISCH_TAC THEN DISCH_TAC THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    mgs2_use "lin" (SPECL [`s:K`; `c:A`; `v:B`]) (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mod" (fun th ->
      MP_TAC(SPECL [`c:A`; `d:A`; `v:B`] (MATCH_MP MODULE_MUL_SMUL th)) THEN
      MP_TAC(SPECL [`d:A`; `c:A`; `v:B`] (MATCH_MP MODULE_MUL_SMUL th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_basis k (H:B group,e:A->B->B) {v}` ASSUME_TAC THENL
   [REWRITE_TAC[module_basis; module_independent] THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `t = {v:B}` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `(x:B) IN t` THEN UNDISCH_TAC `t SUBSET {v:B}` THEN
        SET_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o GEN_REWRITE_RULE I [IN_SING]) THEN
      SUBGOAL_THEN `(c:B->A) v IN ring_carrier k` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_SING]; ALL_TAC] THEN
      SUBGOAL_THEN `(e:A->B->B) (c v) v IN group_carrier H` ASSUME_TAC THENL
       [USE_THEN "mod" (fun th ->
          MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GROUP_SUM_SING]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `lam:B->A`) THEN
      mgs2_use "lamlin" (SPECL [`(c:B->A) v`; `v:B`])
        (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `(c:B->A) v`] RING_MUL_RID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `H:B group`; `e:A->B->B`; `v:B`]
        MODULE_SPAN_SING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `a:A`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        USE_THEN "mod" (fun th ->
          MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN EXISTS_TAC `(lam:B->A) y` THEN CONJ_TAC THENL
         [USE_THEN "lamc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "line" (fun th -> MATCH_MP_TAC(gl2ts_plain th)) THEN
          ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "chi" (ACCEPT_TAC o gl2ts_plain);
    mgs2_use "one" (SPEC `v:B`) (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:K`; `s':K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(act:K->B->B) s' v IN group_carrier H` ASSUME_TAC THENL
     [USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    mgs2_use "mul" (SPECL [`s:K`; `s':K`; `v:B`]) (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "chi" (MP_TAC o SPECL [`s:K`; `(act:K->B->B) s' v`] o
                    gl2ts_plain) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "lamlin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lamc" MATCH_MP_TAC THEN USE_THEN "clo" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(act:K->B->B) s v IN group_carrier H` ASSUME_TAC THENL
     [USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:K` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module]) THEN
    USE_THEN "chi" (MP_TAC o SPECL [`s:K`; `v:B`] o gl2ts_plain) THEN
    mgs2_use "lamc" (SPEC `(act:K->B->B) s v`) (ASM_REWRITE_TAC[]) THEN
    ABBREV_TAC `d:A = lam ((act:K->B->B) s v)` THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(e:A->B->B) d v IN group_carrier H` ASSUME_TAC THENL
     [USE_THEN "mod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(H:B group,e:A->B->B)`; `(act:K->B->B) s`; `{v:B}`;
      `\(y:B) (z:B). (d:A)`] MODULE_TRACE_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_SING; FST; SND; IN_SING; GROUP_SUM_SING] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_SUM_SING] THEN
      ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* A simple type at the prime 2 is a line: the stabilizer of the base pair   *)
(* is trivial.                                                               *)
(* ========================================================================= *)

let MGS_TYPE_TWO_LINE = prove
 (`!wt. mgs_simple_type 2 wt
        ==> ?v. v IN wt /\ v (ml_line_pairs_base 2) = Cx(&1) /\
                (!y. y IN wt
                     ==> y = SND(product_module (ml_line_pairs 2)
                                  (\pr:(int^2->bool)#(int^2->bool).
                                       ring_module complex_ring))
                                (y (ml_line_pairs_base 2)) v)`,
  let pf = MATCH_MP (ISPECL [`2`; `complex_ring`] MGS_PAIRS_FACTS) PRIME_2 in
  let pid = REWRITE_RULE[GL2_MOD_2_ID]
             (el 2 (CONJUNCTS(gl2ts_action(el 4 (CONJUNCTS pf))))) in
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [mgs_simple_type]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(LABEL_TAC "wsub" o CONJUNCT1 o
    REWRITE_RULE[subgroup_of; SUBSET]) THEN
  MP_TAC(ISPECL
   [`2`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`]
   MGS_SIMPLE_TYPE_FIXED_LINE) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `v:(int^2->bool)#(int^2->bool)->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vline")))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:(int^2->bool)#(int^2->bool)->complex` THEN DISCH_TAC THEN
  USE_THEN "vline" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:int^2^2` THEN
  REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `h:int^2^2 = ring_mat2 (&1) (&0) (&0) (&1)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`2`; `h:int^2^2`] MGS_PAIRS_STABILIZER) THEN
    ASM_REWRITE_TAC[PRIME_2; RING_UNIT_INTEGER_MOD_RING_2;
                    INTEGER_MOD_RING_CLAUSES] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC pid THEN USE_THEN "wsub" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The group acts on a simple type at 2 by the sign character.               *)
(* ========================================================================= *)

let MGS_TYPE_TWO_CHARACTER = prove
 (`!wt. mgs_simple_type 2 wt
        ==> ?v chq.
              v IN wt /\ v (ml_line_pairs_base 2) = Cx(&1) /\
              (!y. y IN wt
                   ==> y = SND(product_module (ml_line_pairs 2)
                                (\pr:(int^2->bool)#(int^2->bool).
                                     ring_module complex_ring))
                              (y (ml_line_pairs_base 2)) v) /\
              (!s y. s IN group_carrier
                            (general_linear_group (integer_mod_ring 2)) /\
                     y IN wt
                     ==> mgs_fun_act 2 (mgs_pairs_act 2) (ml_line_pairs 2)
                           s y =
                         SND(product_module (ml_line_pairs 2)
                              (\pr:(int^2->bool)#(int^2->bool).
                                   ring_module complex_ring)) (chq s) y) /\
              module_basis complex_ring
               (subgroup_generated
                 (FST(product_module (ml_line_pairs 2)
                       (\pr:(int^2->bool)#(int^2->bool).
                            ring_module complex_ring))) wt,
                SND(product_module (ml_line_pairs 2)
                      (\pr:(int^2->bool)#(int^2->bool).
                           ring_module complex_ring))) {v} /\
              (!s. s IN group_carrier
                          (general_linear_group (integer_mod_ring 2))
                   ==> module_trace complex_ring
                        (subgroup_generated
                          (FST(product_module (ml_line_pairs 2)
                                (\pr:(int^2->bool)#(int^2->bool).
                                     ring_module complex_ring))) wt,
                         SND(product_module (ml_line_pairs 2)
                               (\pr:(int^2->bool)#(int^2->bool).
                                    ring_module complex_ring)))
                        (mgs_fun_act 2 (mgs_pairs_act 2) (ml_line_pairs 2) s) =
                       chq s) /\
              chq (ring_mat2 (&1) (&0) (&0) (&1)) = Cx(&1) /\
              chq (ring_mat2 (&1) (&1) (&0) (&1)) = --Cx(&1) /\
              (!s. s IN group_carrier
                          (general_linear_group (integer_mod_ring 2))
                   ==> chq s = Cx(&1) \/ chq s = --Cx(&1)) /\
              (!s. gl2_elliptic (integer_mod_ring 2) s ==> chq s = Cx(&1))`,
  let fnty = `:(int^2->bool)#(int^2->bool)->complex` in
  let pm =
   `product_module (ml_line_pairs 2)
      (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)`
  and vt = mk_var("v",fnty) and yt = mk_var("y",fnty)
  and wtt = `wt:((int^2->bool)#(int^2->bool)->complex)->bool`
  and x0 = `ml_line_pairs_base 2`
  and gt = `general_linear_group (integer_mod_ring 2):(int^2^2)group` in
  let fpm = mk_icomb(`FST:A#B->A`,pm) and spm = mk_icomb(`SND:A#B->B`,pm) in
  let actf =
   `mgs_fun_act 2 (mgs_pairs_act 2) (ml_line_pairs 2):
    int^2^2->((int^2->bool)#(int^2->bool)->complex)->
    ((int^2->bool)#(int^2->bool)->complex)` in
  let lamt = mk_abs(mk_var("x",fnty),mk_comb(mk_var("x",fnty),x0)) in
  let cht =
    mk_abs(`s:int^2^2`,
           mk_comb(list_mk_comb(actf,[`s:int^2^2`; vt]),x0)) in
  let pf = MATCH_MP (ISPECL [`2`; `complex_ring`] MGS_PAIRS_FACTS) PRIME_2 in
  let x0in = el 1 (CONJUNCTS pf) in
  let pmodule = el 0 (CONJUNCTS(gl2ts_action(el 4 (CONJUNCTS pf)))) in
  let m1 = REWRITE_RULE[COMPLEX_RING_CLAUSES]
            (MATCH_MP (REWRITE_RULE[PAIR]
              (ISPECL [`complex_ring`; fpm; spm] MODULE_1_SMUL)) pmodule) in
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MGS_TYPE_TWO_LINE) THEN
  DISCH_THEN(X_CHOOSE_THEN vt (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "line" o gl2ts_guard)))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [mgs_simple_type]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "nt")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(LABEL_TAC "wsub" o CONJUNCT1 o
    REWRITE_RULE[subgroup_of; SUBSET]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(ISPECL
   [`complex_ring`; gt; mk_icomb(mk_icomb(
      `subgroup_generated:A group->(A->bool)->A group`,fpm),wtt);
    spm; actf; vt; lamt] GROUP_MODULE_LINE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      MP_TAC(ISPECL
       [`complex_ring`; `ml_line_pairs 2`;
        `\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring`; x0]
       MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[x0in];
      USE_THEN "line" (ACCEPT_TAC o gl2ts_plain)];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; GL2_MOD_2_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "chi" o gl2ts_guard)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPEC cht GL2_MOD_2_CHARACTER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (LABEL_TAC "triv") STRIP_ASSUME_TAC) THENL
   [REMOVE_THEN "nt" (fun th ->
      MP_TAC th THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)) THEN
    MAP_EVERY X_GEN_TAC [`s:int^2^2`; yt] THEN STRIP_TAC THEN
    USE_THEN "chi" (MP_TAC o SPECL [`s:int^2^2`; yt] o gl2ts_plain) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    mgs2_use "triv" (SPEC `s:int^2^2`) (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC m1 THEN USE_THEN "wsub" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [vt; cht] THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "line" (ACCEPT_TAC o gl2ts_plain);
      USE_THEN "chi" (ACCEPT_TAC o gl2ts_plain)]]);;

(* ========================================================================= *)
(* The reduction of a lattice of a simple type at 2 onto the heart, for the  *)
(* ring of the elements of os and the inclusion into the complex numbers.    *)
(* ========================================================================= *)

let MGS_TYPE_TWO_REDUCTION = prove
 (`!wt os (kf:K ring) pl.
        mgs_simple_type 2 wt /\ mgs_res_ring os kf pl /\
        ring_char kf divides 3
        ==> gl2_line_reduction 2 (subring_generated complex_ring os)
              (\x:complex. x) complex_ring kf pl
              (subgroup_generated
                (FST(product_module (ml_line_pairs 2)
                      (\pr:(int^2->bool)#(int^2->bool).
                           ring_module complex_ring))) wt,
               SND(product_module (ml_line_pairs 2)
                     (\pr:(int^2->bool)#(int^2->bool).
                          ring_module complex_ring)))
              (mgs_fun_act 2 (mgs_pairs_act 2) (ml_line_pairs 2))`,
  let fnty = `:(int^2->bool)#(int^2->bool)->complex` in
  let pm =
   `product_module (ml_line_pairs 2)
      (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)`
  and vt = mk_var("v",fnty) and yt = mk_var("y",fnty)
  and wtt = `wt:((int^2->bool)#(int^2->bool)->complex)->bool`
  and x0 = `ml_line_pairs_base 2`
  and gt = `general_linear_group (integer_mod_ring 2):(int^2^2)group`
  and bt = `subring_generated complex_ring (os:complex->bool)`
  and jbt =
   `{x | x IN ring_carrier (subring_generated complex_ring os) /\
         ~ring_unit (subring_generated complex_ring os) x}`
  and sgt =
   `\s:int^2^2. ring_1 (subring_generated complex_ring (os:complex->bool))`
  and actf =
   `mgs_fun_act 2 (mgs_pairs_act 2) (ml_line_pairs 2):
    int^2^2->((int^2->bool)#(int^2->bool)->complex)->
    ((int^2->bool)#(int^2->bool)->complex)`
  and et = `ring_mat2 (&1) (&0) (&0) (&1):int^2^2`
  and ut = `ring_mat2 (&1) (&1) (&0) (&1):int^2^2` in
  let fpm = mk_icomb(`FST:A#B->A`,pm) and spm = mk_icomb(`SND:A#B->B`,pm) in
  let mt =
    mk_pair(mk_icomb(mk_icomb(
      `subgroup_generated:A group->(A->bool)->A group`,fpm),wtt),spm) in
  let lamt = mk_abs(mk_var("x",fnty),mk_comb(mk_var("x",fnty),x0)) in
  let pf = MATCH_MP (ISPECL [`2`; `complex_ring`] MGS_PAIRS_FACTS) PRIME_2 in
  let x0in = el 1 (CONJUNCTS pf) in
  let pmodule = el 0 (CONJUNCTS(gl2ts_action(el 4 (CONJUNCTS pf)))) in
  let m1 = REWRITE_RULE[COMPLEX_RING_CLAUSES]
            (MATCH_MP (REWRITE_RULE[PAIR]
              (ISPECL [`complex_ring`; fpm; spm] MODULE_1_SMUL)) pmodule)
  and m0 = REWRITE_RULE[COMPLEX_RING_CLAUSES]
            (MATCH_MP (REWRITE_RULE[PAIR]
              (ISPECL [`complex_ring`; fpm; spm] MODULE_0_SMUL)) pmodule) in
  let hm = `permutation_heart_module (cuspidal_projline 2) (kf:K ring)`
  and augt = `permutation_augmentation (cuspidal_projline 2) (kf:K ring)`
  and cont = `permutation_constants (cuspidal_projline 2) (kf:K ring)`
  and qa =
   `group_quotient_module_action
      (permutation_augmentation_module (cuspidal_projline 2) (kf:K ring))
      (permutation_constants (cuspidal_projline 2) kf) (cuspidal_ind 2 kf)`
  and twa =
   `\(s:int^2^2) (y:((int^2->bool)->K)->bool).
       SND(permutation_heart_module (cuspidal_projline 2) (kf:K ring))
          (ring_1 kf)
          (group_quotient_module_action
            (permutation_augmentation_module (cuspidal_projline 2) kf)
            (permutation_constants (cuspidal_projline 2) kf)
            (cuspidal_ind 2 kf) s y)` in
  let gmh = list_mk_comb(`group_module:K ring->(int^2^2)group->
      (((int^2->bool)->K)->bool)group#
      (K->(((int^2->bool)->K)->bool)->(((int^2->bool)->K)->bool))->
      (int^2^2->(((int^2->bool)->K)->bool)->(((int^2->bool)->K)->bool))->
      bool`,[`kf:K ring`; gt; hm; qa])
  and m1h = REWRITE_RULE[PAIR]
    (ISPECL [`kf:K ring`; mk_icomb(`FST:A#B->A`,hm);
             mk_icomb(`SND:A#B->B`,hm)] MODULE_1_SMUL) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[mgs_res_ring; DVR; residue_map] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "ker" o check (fun th ->
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "ring_kernel")) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`maximal_ideal:complex ring->(complex->bool)->bool`,
                    bt),jbt))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [bt; jbt] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):complex->(complex->bool)->bool`,`Cx(&3)`),jbt))
  ASSUME_TAC THENL
   [USE_THEN "ker" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `Cx(&3) = ring_of_num (subring_generated complex_ring os) 3`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED; COMPLEX_RING_OF_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MGS_TYPE_TWO_CHARACTER) THEN
  DISCH_THEN(X_CHOOSE_THEN vt (X_CHOOSE_THEN `chq:int^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "line" o gl2ts_guard)
       (CONJUNCTS_THEN2 (LABEL_TAC "chi" o gl2ts_guard)
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tr")
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 (LABEL_TAC "chv")
               (LABEL_TAC "che")))))))))))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [mgs_simple_type]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(LABEL_TAC "wsub" o CONJUNCT1 o
    REWRITE_RULE[subgroup_of; SUBSET]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  SUBGOAL_THEN
   (mk_forall(yt,mk_imp(mk_comb(mk_comb(
      `(IN):((int^2->bool)#(int^2->bool)->complex)->
            (((int^2->bool)#(int^2->bool)->complex)->bool)->bool`,yt),wtt),
      mk_eq(list_mk_comb(actf,[et; yt]),yt))))
  (LABEL_TAC "b1") THENL
   [X_GEN_TAC yt THEN DISCH_TAC THEN
    USE_THEN "chi" (MP_TAC o SPECL [et; yt] o gl2ts_plain) THEN
    ASM_REWRITE_TAC[GL2_MOD_2_ELEMENTS; IN_INSERT] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC m1 THEN
    USE_THEN "wsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(yt,mk_imp(mk_comb(mk_comb(
      `(IN):((int^2->bool)#(int^2->bool)->complex)->
            (((int^2->bool)#(int^2->bool)->complex)->bool)->bool`,yt),wtt),
      mk_eq(list_mk_comb(actf,[ut; yt]),
            list_mk_comb(spm,[`--Cx(&1)`; yt])))))
  (LABEL_TAC "b2") THENL
   [X_GEN_TAC yt THEN DISCH_TAC THEN
    USE_THEN "chi" (MP_TAC o SPECL [ut; yt] o gl2ts_plain) THEN
    ASM_REWRITE_TAC[GL2_MOD_2_ELEMENTS; IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; bt; `\x:complex. x`; `complex_ring`; `kf:K ring`; `pl:complex->K`;
    jbt; mt; actf; vt; lamt; mk_icomb(mk_icomb(`(INSERT):A->(A->bool)->
    (A->bool)`,vt),mk_const("EMPTY",[fnty,`:A`])); sgt]
   GL2_CUSPIDAL_SPHERICAL_REDUCTION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ACCEPT_TAC PRIME_2;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_ACCEPT_TAC RING_MONOMORPHISM_INCLUSION;
      ACCEPT_TAC FIELD_COMPLEX_RING;
      ACCEPT_TAC RING_CHAR_COMPLEX_RING;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[FINITE_SING];
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[CARD_SING] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[FST; RING_UNIT_INTEGER_MOD_RING_2;
                  INTEGER_MOD_RING_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FST; INTEGER_MOD_RING_CLAUSES;
                  IN_INTEGER_MOD_RING_2_CARRIER;
                  CONJUNCT2 SUBGROUP_GENERATED] THEN
      CONV_TAC INT_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC yt THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `&1:int`)) THEN
      CONV_TAC INT_REDUCE_CONV THEN
      mgs2_use "b2" (SPEC yt) (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o
        REWRITE_RULE[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] o
        C AP_THM x0) THEN
      SIMP_TAC[RESTRICTION_DEFINED; x0in] THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP
        (COMPLEX_FIELD `--Cx(&1) * z = z ==> z = Cx(&0)`)) THEN
      USE_THEN "line" (MP_TAC o SPEC yt o gl2ts_plain) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC m0 THEN USE_THEN "wsub" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_UNIT_INTEGER_MOD_RING_2; INTEGER_MOD_RING_CLAUSES] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FST; SND; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC yt THEN STRIP_TAC THEN
      EXISTS_TAC (mk_comb(yt,x0)) THEN
      USE_THEN "line" (fun th -> MATCH_MP_TAC(gl2ts_plain th)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      MP_TAC(ISPECL
       [`complex_ring`; `ml_line_pairs 2`;
        `\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring`; x0]
       MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[x0in];
      REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FST; RING_UNIT_INTEGER_MOD_RING_2;
                  INTEGER_MOD_RING_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      AP_THM_TAC THEN USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `gm:int^2^2` THEN DISCH_TAC THEN
      mgs2_use "tr" (SPEC `gm:int^2^2`) (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      mgs2_use "chv" (SPEC `gm:int^2^2`) (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
       [MATCH_MP_TAC RATIONAL_COMPLEX_RING_OF_INT THEN
        REWRITE_TAC[RATIONAL_NUM];
        REWRITE_TAC[GSYM CX_NEG] THEN
        MATCH_MP_TAC RATIONAL_COMPLEX_RING_OF_INT THEN
        SIMP_TAC[RATIONAL_NEG; RATIONAL_NUM]];
      REWRITE_TAC[];
      REWRITE_TAC[] THEN SIMP_TAC[RING_MUL_LID; RING_1];
      REWRITE_TAC[];
      REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`gm:int^2^2`; `t:complex`] THEN REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [gl2_elliptic]) THEN
      mgs2_use "tr" (SPEC `gm:int^2^2`) (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      mgs2_use "che" (SPEC `gm:int^2^2`) (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
                  COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM;
                  COMPLEX_MUL_LID; GSYM CX_ADD] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`2`; `kf:K ring`] GL2_PROJLINE_HEART_SUBMODULES) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`2`; `kf:K ring`] GL2_PROJLINE_HEART_SEQUENCE) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[gl2_line_reduction] THEN
  MAP_EVERY EXISTS_TAC [augt; cont] THEN
  ASM_REWRITE_TAC[GSYM permutation_augmentation_module;
                  GSYM permutation_heart_module] THEN
  MATCH_MP_TAC GROUP_LATTICE_REDUCTION_ACTION_EQ THEN
  EXISTS_TAC twa THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:int^2^2`; `x:((int^2->bool)->K)->bool`] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(gl2ts_action (ASSUME gmh)) THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP m1h (CONJUNCT1 th)) THEN
    MATCH_MP_TAC(el 1 (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE THEOREM.                                                              *)
(* ========================================================================= *)

let MG_S_PROP_D_TWO = prove
 (`!wt os (kf:K ring) pl.
        mgs_simple_type 2 wt /\ mgs_res_ring os kf pl /\ ring_char kf = 3
        ==> mgs_line_reduction 2 os kf pl wt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o MATCH_MP (MESON[DIVIDES_REFL]
     `!n. n = 3 ==> n divides 3`)))) THEN
  MP_TAC(ISPECL
   [`wt:((int^2->bool)#(int^2->bool)->complex)->bool`; `os:complex->bool`;
    `kf:K ring`; `pl:complex->K`] MGS_TYPE_TWO_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [mgs_res_ring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP o
    CONJUNCT1 o GEN_REWRITE_RULE I [mgs_simple_type]) THEN
  REWRITE_TAC[gl2_line_reduction; mgs_line_reduction; mgs_sq_module;
              mgs_sq_act] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MGS_LATTICE_REDUCTION_OF_GROUP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_s_propd_two_saved_interface;;
type_invention_error := mg_s_propd_two_saved_invention;;
