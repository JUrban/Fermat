(* ========================================================================= *)
(* The auxiliary primes of the two cyclic descents of Langlands-Tunnell:     *)
(* AUX_PRIME_P and AUX_SPLIT_PRIME.                                          *)
(*                                                                           *)
(* AUX_PRIME_P: for a number field L, Galois over its prime field with       *)
(* group isomorphic to GL2(F3) by e, with lt_det_dictionary_row L e, and     *)
(* every M > 0 there is a rational prime p with M dividing p + 1 such that   *)
(* every prime Q of O_L above p has trivial inertia group and a Frobenius    *)
(* element of order 8.                                                       *)
(*                                                                           *)
(* AUX_SPLIT_PRIME_GEN: for number fields k and l with h : k -> l and a      *)
(* finite set s there is a nonzero prime u of O_k outside s whose fibre      *)
(* prime_fibre (k,l) h u has extension_degree (k,l) h elements. The          *)
(* statement AUX_SPLIT_PRIME is the case of a cyclic extension of prime      *)
(* degree: it follows by unfolding cbd_cyclic_extension (the                 *)
(* derivation is given below; neither "Galois" nor "cyclic" is used).        *)
(*                                                                           *)
(* Routes. AUX_PRIME_P: NUMBER_FIELD_FROBENIUS_CONGRUENCE_DERIVED_COSET of   *)
(* ANT/frobenius_congruence.ml for the modulus 3 M and c = 3 M - 1 gives an  *)
(* element a of the group such that every a o d, d in the derived subgroup,  *)
(* is in the Frobenius division of infinitely many primes p == -1 (mod 3     *)
(* M). Such a prime is 2 modulo 3, so by the dictionary row its Frobenius    *)
(* elements have determinant 2, and a is not in lt_det_ker                   *)
(* (LT_DET_KER_FROBENIUS_DIVISION): e a has determinant 2. The matrix x0 =   *)
(* [[0,1],[1,1]] has determinant 2 and order 8                               *)
(* (GL2_F3_ORDER_EIGHT_EXPLICIT); with b the element of the group over x0,   *)
(* d = a^-1 b has determinant 1, so e d is a commutator of GL2(F3)           *)
(* (GL2_F3_DET_ONE_COMMUTATOR, an 81-case computation with witnesses found   *)
(* by search) and d lies in the derived subgroup. A prime p for a o d = b    *)
(* has Frobenius elements of order 8 at all primes above it                  *)
(* (NUMBER_FIELD_FROBENIUS_DIVISION_PRIMES_Q). No cube root of unity of L    *)
(* and no compositum is used here: the compositum with the cyclotomic field  *)
(* is inside the library theorem. AUX_SPLIT_PRIME_GEN:                       *)
(* NUMBER_FIELD_TOTALLY_SPLIT_INFINITE of ANT/split_primes.ml and            *)
(* TOTALLY_SPLIT_CARD of ANT/splitting_types.ml.                             *)
(*                                                                           *)
(* Uses: ANT/frobenius_congruence.ml, ANT/split_primes.ml,                   *)
(* FLT/ltlift.ml (GL2(F3): LT_Z3_CARRIER_CASES, LT_Z3_UNIT_CASES,            *)
(* LT_Z3_MAT2_MUL_CONV, LT_GROUP_POW_CONV), FLT/ltgalois.ml                  *)
(* (lt_det_ker, lt_det_dictionary_row, LT_DET_KER_NORMAL_SUBGROUP) and       *)
(* FLT/semilocal_ideles.ml (prime_fibre). type_invention_error is            *)
(* switched off before every needs line and put back after the last one (as  *)
(* in FLT/ltlinesproof.ml); the numeral priority num is set after the        *)
(* needs lines and the interface is restored at the end.                     *)
(* ========================================================================= *)

let cbd_aux_primes_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "ANT/frobenius_congruence.ml";;
type_invention_error := false;;
needs "ANT/split_primes.ml";;
type_invention_error := false;;
needs "FLT/ltlift.ml";;
type_invention_error := false;;
needs "FLT/ltgalois.ml";;
type_invention_error := false;;
needs "FLT/semilocal_ideles.ml";;
needs "ANT/frobenius_congruence_lemmas.ml";;
type_invention_error := cbd_aux_primes_saved_tie;;

let cbd_aux_primes_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* GL2(F3): every element of determinant 1 is a commutator, so it lies in    *)
(* the derived subgroup; an explicit element of order 8 and determinant 2.   *)
(* ------------------------------------------------------------------------- *)

(* On one case ring_mat2 a b c d (entries 0, 1, 2) of an 81-way split: for   *)
(* determinant 1 the tactic supplies y and z with y z = z (y x), found by    *)
(* search in OCaml, and then runs ev.                                        *)
let GL2_F3_COMMUTATOR_CASE_TAC =
  let mul (a,b,c,d) (a',b',c',d') =
    ((a*a'+b*c') mod 3,(a*b'+b*d') mod 3,
     (c*a'+d*c') mod 3,(c*b'+d*d') mod 3) in
  let all =
    let l = [0;1;2] in
    List.concat(List.map (fun a -> List.concat(List.map (fun b ->
      List.concat(List.map (fun c -> List.map (fun d -> (a,b,c,d)) l) l))
      l)) l) in
  let det (a,b,c,d) = ((a*d - b*c) mod 3 + 3) mod 3 in
  let gl = List.filter (fun x -> det x <> 0) all in
  let witness x =
    let rec find l =
      match l with
        [] -> failwith "GL2_F3_COMMUTATOR_CASE_TAC: no witness"
      | y::ys ->
          (try y,List.find (fun z -> mul y z = mul z (mul y x)) gl
           with Not_found -> find ys) in
    find gl in
  let mat2 = `ring_mat2:int->int->int->int->int^2^2` in
  let mki n = mk_intconst(Num.num_of_int n) in
  let mk (p,q,r,s) = list_mk_comb(mat2,map mki [p;q;r;s]) in
  fun ev -> W(fun (asl,w) ->
    let m = find_term (fun t -> match strip_comb t with
               (Const("ring_mat2",_),[_;_;_;_]) -> true | _ -> false) w in
    let x = match map (Num.int_of_num o dest_intconst) (snd(strip_comb m)) with
              [a;b;c;d] -> (a,b,c,d)
            | _ -> failwith "GL2_F3_COMMUTATOR_CASE_TAC" in
    if det x <> 1 then ev
    else let y,z = witness x in
         REPEAT DISCH_TAC THEN MAP_EVERY EXISTS_TAC [mk y; mk z] THEN ev);;

let GL2_F3_DET_ONE_COMMUTATOR = prove
 (`!x:int^2^2.
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3) x = &1
        ==> ?y z. y IN group_carrier
                        (general_linear_group(integer_mod_ring 3)) /\
                  z IN group_carrier
                        (general_linear_group(integer_mod_ring 3)) /\
                  ring_matrix_mul (integer_mod_ring 3) y z =
                  ring_matrix_mul (integer_mod_ring 3) z
                   (ring_matrix_mul (integer_mod_ring 3) y x)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[LT_Z3_CARRIER_CASES; IMP_CONJ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  GL2_F3_COMMUTATOR_CASE_TAC
   (REWRITE_TAC[RING_MATRIX_MAT2; INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[LT_Z3_UNIT_CASES; RING_MAT2_EQ; ring_sub;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]));;

let GL2_F3_DET_ONE_DERIVED_SUBGROUP = prove
 (`!x:int^2^2.
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3) x = &1
        ==> x IN derived_subgroup(general_linear_group(integer_mod_ring 3))`,
  let lemma = prove
   (`!G x y z:A.
        x IN group_carrier G /\ y IN group_carrier G /\ z IN group_carrier G /\
        group_mul G y z = group_mul G z (group_mul G y x)
        ==> x = group_mul G (group_inv G y)
                 (group_mul G (group_inv G z) (group_mul G y z))`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MAP_EVERY UNDISCH_TAC
     [`(z:A) IN group_carrier G`; `(y:A) IN group_carrier G`;
      `(x:A) IN group_carrier G`] THEN
    REWRITE_TAC[IMP_IMP] THEN GROUP_TAC) in
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GL2_F3_DET_ONE_COMMUTATOR o
    CONJ (ASSUME `(x:int^2^2) IN
      group_carrier(general_linear_group(integer_mod_ring 3))`)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:int^2^2`; `z:int^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(integer_mod_ring 3):(int^2^2)group`;
    `x:int^2^2`; `y:int^2^2`; `z:int^2^2`] lemma) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(integer_mod_ring 3):(int^2^2)group`;
    `y:int^2^2`; `z:int^2^2`] COMMUTATOR_IN_DERIVED_SUBGROUP) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

let GL2_F3_ORDER_EIGHT_EXPLICIT = prove
 (`ring_mat2 (&0) (&1) (&1) (&1) IN
   group_carrier(general_linear_group(integer_mod_ring 3)) /\
   ring_matrix_det (integer_mod_ring 3) (ring_mat2 (&0) (&1) (&1) (&1)) =
   &2 /\
   group_element_order (general_linear_group(integer_mod_ring 3))
                       (ring_mat2 (&0) (&1) (&1) (&1)) = 8`,
  MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[LT_Z3_UNIT_CASES; LT_Z3_CARRIER_CASES; ring_sub;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV;
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[LT_Z3_CARRIER_CASES; ring_sub; INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV;
    DISCH_TAC THEN
    MATCH_MP_TAC GROUP_ELEMENT_ORDER_UNIQUE_PRIME_COFACTORS THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `p = 2` SUBST1_TAC THENL
       [UNDISCH_TAC `(p:num) divides 8` THEN
        REWRITE_TAC[ARITH_RULE `8 = 2 EXP 3`] THEN
        ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME; PRIME_2];
        CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV)];
      ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV LT_GROUP_POW_CONV) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* A rational prime whose Frobenius elements lie in the division of an       *)
(* element of lt_det_ker is 1 modulo 3 (lt_det_dictionary_row).              *)
(* ------------------------------------------------------------------------- *)

let LT_DET_KER_FROBENIUS_DIVISION = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) b p.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e /\
        b IN lt_det_ker L e /\
        prime p /\ ~(p = 3) /\
        unramified (integer_ring,ring_of_integers L) (ring_of_int L)
                   (ideal_generated integer_ring {&p}) /\
        (?Q u. prime_ideal (ring_of_integers L) Q /\ ring_of_num L p IN Q /\
               u IN group_carrier
                     (galois_group(subfield_generated L {},L) I) /\
               group_carrier
                (subgroup_generated
                  (galois_group(subfield_generated L {},L) I)
                  {frobenius_element (subfield_generated L {},L) I
                                     (ring_of_integers L) Q}) =
               IMAGE (group_conjugation
                       (galois_group(subfield_generated L {},L) I) u)
                (group_carrier
                  (subgroup_generated
                    (galois_group(subfield_generated L {},L) I) {b})))
        ==> p MOD 3 = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`]
    LT_DET_KER_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `p:num`; `Q:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_FROBENIUS_CONJUGATE_PRIMES_Q) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ABBREV_TAC `G = galois_group(subfield_generated L {},L) (I:A->A)` THEN
  ABBREV_TAC
   `w = frobenius_element (subfield_generated L {},L) (I:A->A)
                          (ring_of_integers L) Q` THEN
  SUBGOAL_THEN `(w:A->A) IN lt_det_ker L (e:(A->A)->int^2^2)` MP_TAC THENL
   [SUBGOAL_THEN
     `(w:A->A) IN group_carrier(subgroup_generated G {w})`
    MP_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`G:(A->A)group`; `lt_det_ker L (e:(A->A)->int^2^2)`;
                   `{b:A->A}`] SUBGROUP_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:A->A`) THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[lt_det_ker; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers L) (Q:A->bool)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_of_num (L:A ring) p IN {ring_0 L}` THEN
    REWRITE_TAC[IN_SING] THEN
    MP_TAC(ISPEC `L:A ring` RING_CHAR_EQ_0) THEN
    UNDISCH_TAC `number_field(L:A ring)` THEN REWRITE_TAC[number_field] THEN
    ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`p:num`; `Q:A->bool`] o
    GEN_REWRITE_RULE I [lt_det_dictionary_row]) THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING; INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary prime p: for every modulus M a prime p = -1 mod M,          *)
(* unramified in L, whose Frobenius elements in Gal(L/Q) have order 8.       *)
(* ------------------------------------------------------------------------- *)

let AUX_PRIME_P = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
   number_field L /\
   galois_extension(subfield_generated L {},L) I /\
   group_isomorphism
     (galois_group(subfield_generated L {},L) I,
      general_linear_group(integer_mod_ring 3)) e /\
   lt_det_dictionary_row L e
   ==> (!M. ~(M = 0)
      ==> ?p. prime p /\ (p + 1) MOD M = 0 /\
              !Q. prime_ideal (ring_of_integers (L:A ring)) Q /\
                  ring_of_num L p IN Q
                  ==> group_carrier
                        (inertia_group ((subfield_generated L {}):A ring,L) I
                           (ring_of_integers L) Q) = {I} /\
                      group_element_order
                        (galois_group ((subfield_generated L {}),L) I)
                        (frobenius_element ((subfield_generated L {}),L) I
                           (ring_of_integers L) Q) =
                      8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `M:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_isomorphism]) THEN
  REWRITE_TAC[group_isomorphisms; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `e':int^2^2->A->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q. 3 * M = q + 1` (X_CHOOSE_TAC `q:num`) THENL
   [EXISTS_TAC `3 * M - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. (p == q) (mod (q + 1))
        ==> (p + 1) MOD M = 0 /\ p MOD 3 = 2 /\ ~(p = 3)`
  (LABEL_TAC "arith") THENL
   [X_GEN_TAC `p:num` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
     `(p == q) (mod (q + 1)) ==> (q + 1) divides (p + 1)`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP (NUMBER_RULE
       `!a b n:num. (a * b) divides n ==> b divides n`) th) THEN
      MP_TAC(MATCH_MP (NUMBER_RULE
       `!a b n:num. (a * b) divides n ==> a divides n`) th)) THEN
    REWRITE_TAC[DIVIDES_MOD] THEN
    SUBGOAL_THEN `(p + 1) MOD 3 = 0 <=> p MOD 3 = 2` SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
      MP_TAC(SPECL [`p:num`; `3`] MOD_LT_EQ) THEN
      SPEC_TAC(`p MOD 3`,`r:num`) THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `3 MOD 3 = 2` THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `q + 1`; `q:num`]
    NUMBER_FIELD_FROBENIUS_CONGRUENCE_DERIVED_COSET) THEN
  ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
  ANTS_TAC THENL [REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inf" o CONJUNCT2))) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`]
    LT_DET_KER_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated L {},L) (I:A->A)` THEN
  SUBGOAL_THEN
   `group_id G = (I:A->A) /\ group_inv G = (inverse:(A->A)->A->A) /\
    group_mul G = ((o):(A->A)->(A->A)->A->A)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `~((a:A->A) IN lt_det_ker L (e:(A->A)->int^2^2))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "inf" (MP_TAC o REWRITE_RULE[I_O_ID] o SPEC `I:A->A`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[IN_SUBGROUP_ID; SUBGROUP_DERIVED_SUBGROUP]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] o
      MATCH_MP INFINITE_NONEMPTY) THEN
    USE_THEN "arith" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`; `a:A->A`; `p:num`]
      LT_DET_KER_FROBENIUS_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`Q:A->bool`; `u:A->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC GL2_F3_ORDER_EIGHT_EXPLICIT THEN
  ABBREV_TAC `x0:int^2^2 = ring_mat2 (&0) (&1) (&1) (&1)` THEN
  SUBGOAL_THEN
   `(e':int^2^2->A->A) x0 IN group_carrier G /\
    (e:(A->A)->int^2^2) (e' x0) = x0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `group_homomorphism
       (general_linear_group(integer_mod_ring 3),G) (e':int^2^2->A->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `b:A->A = (e':int^2^2->A->A) x0` THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (e:(A->A)->int^2^2) x IN
            group_carrier(general_linear_group(integer_mod_ring 3)) /\
            ring_unit (integer_mod_ring 3)
              (ring_matrix_det (integer_mod_ring 3) (e x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism
         (G,general_linear_group(integer_mod_ring 3))
         (e:(A->A)->int^2^2)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring 3) ((e:(A->A)->int^2^2) a) = &2`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `a:A->A`) THEN
    UNDISCH_TAC `~((a:A->A) IN lt_det_ker L (e:(A->A)->int^2^2))` THEN
    ASM_REWRITE_TAC[lt_det_ker; IN_ELIM_THM; LT_Z3_UNIT_CASES] THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d:A->A = inverse (a:A->A) o (b:A->A)` THEN
  SUBGOAL_THEN `(d:A->A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    SUBGOAL_THEN `inverse (a:A->A) o (b:A->A) =
                  group_mul G (group_inv G a) b`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:A->A) IN derived_subgroup G` ASSUME_TAC THENL
   [SUBGOAL_THEN `(d:A->A) = (e':int^2^2->A->A) ((e:(A->A)->int^2^2) d)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group(integer_mod_ring 3):(int^2^2)group`;
      `G:(A->A)group`; `e':int^2^2->A->A`]
     DERIVED_SUBGROUP_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GL2_F3_DET_ONE_DERIVED_SUBGROUP THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(e:(A->A)->int^2^2) d =
      group_mul (general_linear_group(integer_mod_ring 3))
       (group_inv (general_linear_group(integer_mod_ring 3)) (e a)) (e b)`
    SUBST1_TAC THENL
     [EXPAND_TAC "d" THEN
      SUBGOAL_THEN `inverse (a:A->A) o (b:A->A) =
                    group_mul G (group_inv G a) b`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GROUP_INV;
        MATCH_MP GROUP_HOMOMORPHISM_MUL th;
        MATCH_MP GROUP_HOMOMORPHISM_INV th]) o check (fun th ->
          concl th =
          `group_homomorphism
            (G,general_linear_group(integer_mod_ring 3))
            (e:(A->A)->int^2^2)`));
      ALL_TAC] THEN
    MP_TAC(ISPEC `integer_mod_ring 3`
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_RING_MATRIX_DET)) THEN
    DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th) THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV th)) THEN
    REWRITE_TAC[UNIT_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `(e:(A->A)->int^2^2) a`) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_inv (general_linear_group(integer_mod_ring 3))
         ((e:(A->A)->int^2^2) a)`;
      `(e:(A->A)->int^2^2) b`]) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `ring_unit (integer_mod_ring 3) (&2)` MP_TAC THENL
     [REWRITE_TAC[LT_Z3_UNIT_CASES]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MUL_LINV) THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A->A) o (d:A->A) = b` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    SUBGOAL_THEN `(a:A->A) permutes ring_carrier L` MP_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_PERMUTES THEN
      MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated L {}:A ring`] THEN
      ASM_REWRITE_TAC[];
      MESON_TAC[PERMUTES_INVERSES]];
    ALL_TAC] THEN
  USE_THEN "inf" (MP_TAC o SPEC `d:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "arith" (MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`L:A ring`; `p:num`; `b:A->A`]
    NUMBER_FIELD_FROBENIUS_DIVISION_PRIMES_Q) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `Q:A->bool` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`e:(A->A)->int^2^2`; `G:(A->A)group`;
    `general_linear_group(integer_mod_ring 3):(int^2^2)group`; `b:A->A`]
   GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary prime u: in an extension of number fields infinitely many   *)
(* primes split completely, so one of them lies outside any finite set, and  *)
(* its fibre has as many elements as the degree. The statement               *)
(* AUX_SPLIT_PRIME follows by unfolding cbd_cyclic_extension:                *)
(*   REWRITE_TAC[cbd_cyclic_extension] THEN REPEAT STRIP_TAC THEN            *)
(*   MATCH_MP_TAC AUX_SPLIT_PRIME_GEN THEN ASM_REWRITE_TAC[]                 *)
(* ------------------------------------------------------------------------- *)

let AUX_SPLIT_PRIME_GEN = prove
 (`!(k:A ring) (l:B ring) h s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        FINITE s
        ==> ?u. prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
                ~(u IN s) /\
                prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    NUMBER_FIELD_TOTALLY_SPLIT_INFINITE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(MP_TAC o SPEC `s:(A->bool)->bool` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] INFINITE_DIFF_FINITE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DIFF; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[prime_fibre; HAS_SIZE] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:A->bool`]
    TOTALLY_SPLIT_CARD) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]);;

the_interface := cbd_aux_primes_saved_interface;;
