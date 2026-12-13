(* ========================================================================= *)
(* Langlands-Tunnell at 3: the twist of a class space by a power of a Hecke  *)
(* character of                                                              *)
(* finite order. For a Hecke character om of finite order of a number field  *)
(* k, a natural number n and a function f on GL2 of the adeles, the twist is *)
(*   TWF f = \g. f g * om(det g) pow n,                                      *)
(* and for a function fa on GL2 of the infinite adeles                       *)
(*   TWA fa = \x. if x IN GL2 then fa x * om(det x,1) pow n else fa x.       *)
(*                                                                           *)
(*   D12_TWIST_LEVEL        every level contains a level on whose            *)
(*                          determinants the character is 1                  *)
(*   D12_TWIST_ARCH_FACTOR  TWA maps the archimedean algebra to itself,      *)
(*                          commutes with the left Casimir operators, and is *)
(*                          the identity when k has no real place            *)
(*   D12_TWIST_CLASS_SPACE  if om is 1 on the determinants of the level U,   *)
(*                          TWF maps the class space of the table            *)
(*                          ((N,a,b),chi,ch) for the character xi and the    *)
(*                          level U into the class space of the twisted      *)
(*                          table ((N,om(unif)^n a,om(unif)^(2n) b),chi,     *)
(*                          ch o TWA) for xi om^(2n), and keeps members that *)
(*                          are not zero                                     *)
(*   CBD_CUSPIDAL_SCALAR_LAW  the second eigenvalue of a cuspidal table is   *)
(*                          N(P) xi(uniformizer at P) outside a finite set   *)
(*   D12_TWIST              the main statement: the twisted table is         *)
(*                          cuspidal, with the Casimir eigenvalue of the     *)
(*                          given one, and with the same archimedean         *)
(*                          character when k has no real place               *)
(*   D12_TWIST_BC           the main statement: the formal base change       *)
(*                          of the twisted eigensystem (from                 *)
(*                          FORMAL_BASE_CHANGE_TWIST_NORM)                   *)
(*   D12_TWIST_XI_POSITIVE  the twisted central character stays positive on  *)
(*                          the ideles with finite part 1                    *)
(*                                                                           *)
(* General lemmas: FINITE_UNIFORM_RADIUS (one radius for finitely many       *)
(* points) and COMPLEX_FUNCTION_SPAN_MUL_POINTWISE (the span of a set of     *)
(* functions that is stable under multiplication by a function is stable     *)
(* under it).                                                                *)
(*                                                                           *)
(* Method. om o det is a continuous homomorphism of GL2 of the adeles to the *)
(* complex numbers of absolute value 1 (the determinant is continuous for    *)
(* the idele topology: PART 1), it is 1 on GL2 of the field, on the          *)
(* unipotent matrices and on the images of the isometries of determinant 1   *)
(* at the infinite places, and on the infinite ideles that are positive at   *)
(* the real embeddings (FINITE_ORDER_HECKE_CHARACTER_INFINITE_POSITIVE of    *)
(* FLT/cbd_twist_bc.ml). The level: by compactness as in                     *)
(* GPS_PRINCIPAL_SAME of FLT/cbd_gps_levels.ml, for the bad set s            *)
(* enlarged by the ramified primes of om: an element of all the principal    *)
(* levels of the powers of an ideal inside these primes has the component 1  *)
(* there, so the character is 1 on its determinant                           *)
(* (HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL), and a subgroup of the       *)
(* complex numbers close to 1 is trivial. The archimedean factors: the       *)
(* multiplier x |-> om(det x,1) pow n on GL2 of the infinite adeles is       *)
(* continuous, constant along short segments (the quotient of the            *)
(* determinants stays positive at the real embeddings), and invariant under  *)
(* multiplication by the images of the matrices of determinant 1 at an       *)
(* infinite place, so it preserves test factors, bi-finiteness of a type     *)
(* and commutes with the left derivatives of the Casimir operators. The      *)
(* class space: clause by clause of the definition, with the same Hecke      *)
(* representatives.                                                          *)
(*                                                                           *)
(* Loading: FLT/cbd_defs.ml; then FLT/cbd_gps_levels.ml (the level           *)
(* rules; it loads FLT/cbd_gps_domain.ml, where GPS_SHRINK is proved,        *)
(* and FLT/cbd_stf_testfn.ml); then FLT/cbd_twist_bc.ml. The file            *)
(* pins the numeral priorities after its needs lines and restores the        *)
(* interface at its end.                                                     *)
(* ========================================================================= *)

let cbd_twist_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_levels.ml";;
type_invention_error := false;;
needs "FLT/cbd_twist_bc.ml";;
type_invention_error := true;;

let cbd_twist_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Types of the adeles of k:A ring, of the 2 x 2 matrices over them, of the  *)
(* finite adeles, of the infinite adeles and the matrices over them, of the  *)
(* completions (parsing only; removed at the end of the file).               *)
new_type_abbrev("cbdtw_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("cbdtw_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("cbdtw_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("cbdtw_ia",`:(A->complex)->complex`);;
new_type_abbrev("cbdtw_ig",`:((A->complex)->complex)^2^2`);;
new_type_abbrev("cbdtw_lf",`:(num->A->bool)#(num->A->bool)->bool`);;

(* ========================================================================= *)
(* PART 0. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* One radius for finitely many (it is the local lemma                       *)
(* SPM_FINITE_UNIFORM_EPS of FLT/glinfadeleopen.ml).                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_UNIFORM_RADIUS = prove
 (`!(s:C->bool) (P:C->real->bool).
     FINITE s /\
     (!x. x IN s ==> ?e. &0 < e /\ !t. abs t < e ==> P x t)
     ==> ?e. &0 < e /\ !x t. x IN s /\ abs t < e ==> P x t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `ee:C->real` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  EXISTS_TAC `inf((&1) INSERT IMAGE (ee:C->real) s)` THEN
  MP_TAC(ISPEC `(&1) INSERT IMAGE (ee:C->real) s` INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_INSERT; IN_IMAGE] THEN
  STRIP_TAC THEN CONJ_TAC THEN
  ASM_SMT_TAC[REAL_LT_01; REAL_LTE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Pointwise multiplication by a function cm maps the span of a set of       *)
(* functions that it preserves into itself.                                  *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_MUL_POINTWISE = prove
 (`!(s:(B->complex)->bool) (cm:B->complex).
        (!h. h IN s ==> (\x. h x * cm x) IN s)
        ==> !f. f IN complex_function_span s
                ==> (\x. f x * cm x) IN complex_function_span s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
  X_GEN_TAC `f:B->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
   (X_CHOOSE_THEN `h:num->B->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `c:num->complex`;
    `\(i:num) (x:B). (h:num->B->complex) i x * (cm:B->complex) x`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[ETA_AX];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG; COMPLEX_MUL_ASSOC]]);;

(* ========================================================================= *)
(* PART 1. COPIES OF GENERAL LEMMAS OF THE TREE THAT ARE NOT IN THIS         *)
(* CLOSURE.                                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The determinant is continuous from GL2 of the adeles to the ideles with   *)
(* the idele topology. These four theorems are CONTINUOUS_MAP_RESTRICTED_    *)
(* PRODUCT_UNITS, CONTINUOUS_MAP_INTO_FINITE_IDELE_TOPOLOGY,                 *)
(* CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY and CONTINUOUS_MAP_RING_MATRIX_DET_    *)
(* IDELE of FLT/thetalift.ml, with their proofs; that file is not in         *)
(* the closure of FLT/cbd_defs.ml (it loads after it only with the           *)
(* constant eta hidden). The bound variable g of the original is gx here.    *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNITS = prove
 (`!k (tops:K->A topology) (R:K->A ring) (s:K->A->bool) (top:B topology)
     (f:B->K->A) (gx:B->K->A).
        (!i. i IN k
             ==> topspace(tops i) = ring_carrier(R i) /\
                 open_in (tops i) (s i) /\ s i subring_of R i /\
                 open_in (subtopology (tops i) {x | ring_unit (R i) x})
                         {y | ring_unit (subring_generated (R i) (s i)) y}) /\
        continuous_map (top,restricted_product_topology k tops s) f /\
        continuous_map (top,restricted_product_topology k tops s) gx /\
        (!x i. x IN topspace top /\ i IN k
               ==> ring_mul (R i) (f x i) (gx x i) = ring_1 (R i))
        ==> continuous_map
             (top,restricted_product_topology k
                   (\i. subtopology (tops i) {x | ring_unit (R i) x})
                   (\i. {y | ring_unit (subring_generated (R i) (s i)) y}))
             f`,
  (REPEAT GEN_TAC THEN
    REWRITE_TAC[FORALL_AND_THM;
                TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    STRIP_TAC) THEN
    (SUBGOAL_THEN
     `!i y:A. (i:K) IN k
              ==> (ring_unit (subring_generated ((R:K->A ring) i) (s i)) y <=>
                   y IN s i /\ ?z. z IN s i /\ ring_mul (R i) y z = ring_1 (R
                     i))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_unit] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `!i:K. i IN k ==> (s:K->A->bool) i SUBSET ring_carrier(R i)`
    ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC]) THEN
    (SUBGOAL_THEN
     `!x. x IN topspace top
          ==> (f:B->K->A) x IN topspace(restricted_product_topology k tops s)
            /\
              (gx:B->K->A) x IN topspace(restricted_product_topology k tops s)`
    MP_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[continuous_map]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; cartesian_product;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC) THEN
    (REWRITE_TAC[continuous_map; TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY;
                cartesian_product; IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY;
                IN_INTER] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B) IN topspace top`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[ring_unit] THEN
        ASM_SMT_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{i | i IN k /\ ~((f:B->K->A) x i IN s i)} UNION
                    {i | i IN k /\ ~((gx:B->K->A) x i IN s i)}` THEN
        ASM_REWRITE_TAC[FINITE_UNION] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN ASM_SMT_TAC[]];
      ALL_TAC]) THEN
    (X_GEN_TAC `u:(K->A)->bool` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY o
      lhand o snd) THEN
    ANTS_TAC THENL [BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
      SUBST1_TAC] THEN
    BETA_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x0:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f:B->K->A) x0`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:K->A->bool`
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[OPEN_IN_SUBTOPOLOGY;
      RIGHT_IMP_EXISTS_THM;
                                     SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `w:K->A->bool`)) THEN
    (EXISTS_TAC
     `{x | x IN topspace top /\
           (f:B->K->A) x IN
           cartesian_product k
            (\i. if v i = {y | ring_unit (subring_generated ((R:K->A ring) i)
                                            (s i)) y}
                 then s i else w i)} INTER
      {x | x IN topspace top /\
           (gx:B->K->A) x IN
           cartesian_product k
            (\i. if v i = {y | ring_unit (subring_generated ((R:K->A ring) i)
                                            (s i)) y}
                 then s i else topspace((tops:K->A topology) i))}` THEN
    REPEAT CONJ_TAC) THENL
    [MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
      (MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `restricted_product_topology k (tops:K->A topology) s` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
      BETA_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[OPEN_IN_TOPSPACE];
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          FINITE_SUBSET)) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
        COND_CASES_TAC THEN ASM_SMT_TAC[]]);
     RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM]) THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; cartesian_product] THEN
      REWRITE_TAC[COND_RAND; COND_EXPAND] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[EXTENSION; IN_ELIM_THM; IN_INTER]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
      REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_RINV_UNIQUE; SUBSET;
        ring_unit];
     (REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B) IN topspace top`)) THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        free_in `x:B` (concl th) && is_comb(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "cartesian_product"
                                 with Failure _ -> false)) (concl th)))) THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
    (RULE_ASSUM_TAC(fun th -> try MP (SPEC `i:K` th) (ASSUME `(i:K) IN k`)
                              with Failure _ -> th) THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_comb(concl th) && is_cond(rand(concl th))))) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THENL
    [FIRST_ASSUM(fun th -> if is_conj(concl th) && is_eq(rand(concl th)) &&
        lhs(rand(concl th)) = `(v:K->A->bool) i`
        then SUBST1_TAC(SYM(CONJUNCT2 th)) else failwith "no") THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `(v:K->A->bool) i`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `(gx:B->K->A) x i` THEN ASM_SIMP_TAC[];
     REWRITE_TAC[IN_INTER; IN_ELIM_THM; ring_unit] THEN REPEAT DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `(gx:B->K->A) x i` THEN
        ASM_SIMP_TAC[]]]);;

let CBD_TWIST_CONTINUOUS_MAP_INTO_FINITE_IDELE_TOPOLOGY = prove
 (`!(r:A ring) (top:B topology) f.
        dedekind_domain r /\
        continuous_map (top,finite_adele_topology r) f /\
        continuous_map (top,finite_adele_topology r)
                       (\x. ring_inv (finite_adele_ring r) (f x)) /\
        (!x. x IN topspace top ==> ring_unit (finite_adele_ring r) (f x))
        ==> continuous_map (top,finite_idele_topology r) f`,
  (REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})}`;
      `adic_completion_field_topology (r:A ring)`;
      `\P. fraction_ring(adic_completion_ring (r:A ring) P)`;
      `\P:A->bool. IMAGE (ring_fractionate (adic_completion_ring (r:A ring) P)
                           {a | ring_regular (adic_completion_ring r P) a})
                          (ring_carrier(adic_completion_ring r P))`;
      `top:B topology`;
      `f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `\x:B. ring_inv (finite_adele_ring (r:A ring))
              ((f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) x)`]
     CBD_TWIST_CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNITS) THEN
    BETA_TAC THEN
    REWRITE_TAC[GSYM finite_adele_topology; GSYM finite_idele_topology] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC) THENL
    [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY)
        THEN
      ASM_REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS;
                   SUBRING_ADIC_COMPLETION_INTEGERS];
     FIRST_ASSUM ACCEPT_TAC;
     FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `P:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_unit (finite_adele_ring r)
         ((f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) x)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
      REWRITE_TAC[FINITE_ADELE_RING] THEN BETA_TAC THEN
      DISCH_THEN(MP_TAC o C AP_THM `P:A->bool`) THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]]);;

let CBD_TWIST_CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY = prove
 (`!(k:A ring) (top:B topology)
    (f:B->(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))).
        number_field k /\
        continuous_map (top,adele_topology k) f /\
        continuous_map (top,adele_topology k)
                       (\x. ring_inv (adele_ring k) (f x)) /\
        (!x. x IN topspace top ==> ring_unit (adele_ring k) (f x))
        ==> continuous_map (top,idele_topology k) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN topspace top
          ==> ring_unit (infinite_adele_ring (k:A ring)) (FST(f x)) /\
              ring_unit (finite_adele_ring (ring_of_integers k)) (SND(f x)) /\
              ring_inv (finite_adele_ring (ring_of_integers k)) (SND(f x)) =
              SND(ring_inv (adele_ring k) (f x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[ADELE_RING_UNIT_FST; ADELE_RING_UNIT_SND] THEN
    MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                   `finite_adele_ring (ring_of_integers (k:A ring))`]
                  RING_HOMOMORPHISM_SND) THEN
    REWRITE_TAC[GSYM adele_ring] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRWISE] THEN CONJ_TAC THENL
   [REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST];
    MATCH_MP_TAC CBD_TWIST_CONTINUOUS_MAP_INTO_FINITE_IDELE_TOPOLOGY THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `SND o (\x:B. ring_inv (adele_ring (k:A ring)) (f x))` THEN
      ASM_SIMP_TAC[o_THM] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND]]]);;

let CBD_TWIST_CONTINUOUS_MAP_RING_MATRIX_DET_IDELE = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              idele_topology k)
             (ring_matrix_det (adele_ring k):cbdtw_ad^2^2->cbdtw_ad)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> continuous_map
               (general_linear_topology (adele_ring (k:A ring))
                                        (adele_topology k),
                adele_topology k)
               (\gx:cbdtw_ad^2^2. gx$i$j) /\
              continuous_map
               (general_linear_topology (adele_ring k) (adele_topology k),
                adele_topology k)
               (\gx:cbdtw_ad^2^2. (ring_matrix_inv (adele_ring k) gx)$i$j)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  MATCH_MP_TAC CBD_TWIST_CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
    REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
       (cbdtw_ad^2^2)topology`;
      `\(i:num) (j:num) (gx:cbdtw_ad^2^2). gx$i$j`; `1..2`]
     CONTINUOUS_MAP_RING_DET) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\gx:cbdtw_ad^2^2. ring_matrix_det (adele_ring (k:A ring))
                     (ring_matrix_inv (adele_ring k) gx)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_GENERAL_LINEAR_GROUP;
               RING_MATRIX_DET_INV];
      REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
      MP_TAC(ISPECL
       [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
        `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
         (cbdtw_ad^2^2)topology`;
        `\(i:num) (j:num) (gx:cbdtw_ad^2^2).
            (ring_matrix_inv (adele_ring (k:A ring)) gx)$i$j`; `1..2`]
       CONTINUOUS_MAP_RING_DET) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]];
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP]]);;

(* ========================================================================= *)
(* PART 2. THE CHARACTER OF THE DETERMINANT.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Determinants of adelic matrices: the two parts, scalar and unipotent      *)
(* matrices, the images of GL2 of the infinite adeles and of the matrices of *)
(* determinant 1 at an infinite place.                                       *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_DET_FST_SND = prove
 (`!(k:A ring) (x:cbdtw_gl).
        ring_matrix (adele_ring k) x
        ==> FST(ring_matrix_det (adele_ring k) x) =
            ring_matrix_det (infinite_adele_ring k) (ring_matrix_map FST x) /\
            SND(ring_matrix_det (adele_ring k) x) =
            ring_matrix_det (finite_adele_ring(ring_of_integers k))
                            (ring_matrix_map SND x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adele_ring] THEN DISCH_TAC THEN
  CONJ_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_DET_MAP THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND]);;

let CBD_TWIST_DET_SCALAR = prove
 (`!(k:A ring) (a:cbdtw_ad).
        ring_unit (adele_ring k) a
        ==> (ring_matrix_scalar (adele_ring k) a:cbdtw_gl) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_det (adele_ring k)
              (ring_matrix_scalar (adele_ring k) a:cbdtw_gl) =
            ring_mul (adele_ring k) a a`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2]]);;

let CBD_TWIST_DET_UNIPOTENT = prove
 (`!(k:A ring) (q:cbdtw_ad).
        q IN ring_carrier(adele_ring k)
        ==> (ring_mat2 (ring_1(adele_ring k)) q (ring_0(adele_ring k))
                       (ring_1(adele_ring k)):cbdtw_gl) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_det (adele_ring k)
              (ring_mat2 (ring_1(adele_ring k)) q (ring_0(adele_ring k))
                         (ring_1(adele_ring k)):cbdtw_gl) =
            ring_1(adele_ring k)`,
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2;
           RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
           RING_UNIT_1]);;

let CBD_TWIST_DET_ARCH_EMBEDDING = prove
 (`!(k:A ring) (y:cbdtw_ig).
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_gl_embedding k y IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_det (adele_ring k) (arch_gl_embedding k y) =
            (ring_matrix_det (infinite_adele_ring k) y,
             ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ADELE_GL2_EMBEDDINGS_IN]; ALL_TAC] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (arch_gl_embedding (k:A ring) (y:cbdtw_ig)) = y /\
    ring_matrix_map SND (arch_gl_embedding k y) =
    (ring_matrix_1 (finite_adele_ring(ring_of_integers k)):cbdtw_fa^2^2)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; arch_gl_embedding;
             ring_matrix_1; FST; SND];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[ADELICGL2_PAIR_EQ] THEN REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[CBD_TWIST_DET_FST_SND; RING_MATRIX_DET_1]);;

let CBD_TWIST_COMPLEX_DET_CNJ = prove
 (`!c:complex^2^2.
        ring_matrix_det complex_ring ((lambda i j. cnj(c$i$j)):complex^2^2) =
        cnj(ring_matrix_det complex_ring c)`,
  GEN_TAC THEN
  SUBGOAL_THEN `!p:complex^2^2. ring_matrix complex_ring p` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; ring_sub; COMPLEX_RING_CLAUSES;
               LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_NEG; CNJ_MUL]);;

let CBD_TWIST_DET_ARCH_INF_INCL = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2).
        ring_matrix (infinite_adele_ring k) (arch_inf_gl_incl_at k w c) /\
        ring_matrix_det complex_ring c = Cx(&1)
        ==> ring_matrix_det (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w c) =
            ring_1(infinite_adele_ring k)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC
   [`complex_embeddings (k:A ring)`; `\e:A->complex. (:complex)`] THEN
  MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                 `arch_inf_gl_incl_at (k:A ring) w c`] RING_MATRIX_DET) THEN
  MP_TAC(ISPEC `infinite_adele_ring (k:A ring)` RING_1) THEN
  REWRITE_TAC[CONJUNCT1 INFINITE_ADELE_RING; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`; `complex_ring`;
    `\z:cbdtw_ia. z (e:A->complex)`;
    `arch_inf_gl_incl_at (k:A ring) w c`] RING_MATRIX_DET_MAP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT; INFINITE_ADELE_RING;
               RESTRICTION] THEN
  REPEAT(COND_CASES_TAC THEN
         ASM_REWRITE_TAC[CBD_TWIST_COMPLEX_DET_CNJ; CNJ_CX; RING_MATRIX_DET_1;
                         COMPLEX_RING_CLAUSES]));;

let CBD_TWIST_DET_ARCH_INCL = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2).
        ring_matrix (adele_ring k) (arch_gl_incl_at k w c) /\
        ring_matrix_det complex_ring c = Cx(&1)
        ==> ring_matrix_det (adele_ring k) (arch_gl_incl_at k w c) =
            ring_1(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (arch_gl_incl_at (k:A ring) w c) =
    arch_inf_gl_incl_at k w c /\
    ring_matrix_map SND (arch_gl_incl_at k w c) =
    (ring_matrix_1 (finite_adele_ring(ring_of_integers k)):cbdtw_fa^2^2)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; arch_inf_gl_incl_at;
             arch_gl_incl_at; ring_matrix_1; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring k)
      (ring_matrix_map FST (arch_gl_incl_at (k:A ring) w c))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  ONCE_REWRITE_TAC[ADELICGL2_PAIR_EQ] THEN
  ASM_SIMP_TAC[CBD_TWIST_DET_FST_SND; RING_MATRIX_DET_1;
               CBD_TWIST_DET_ARCH_INF_INCL] THEN
  REWRITE_TAC[adele_ring; PROD_RING; FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* The character om o det on GL2 of the adeles: it is multiplicative,        *)
(* continuous, of absolute value 1 (finite order), 1 on GL2 of the field, on *)
(* the unipotent matrices and on the images of the isometries of             *)
(* determinant 1 at the infinite places; scalar matrices give the square.    *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_OM_ONE = prove
 (`!(k:A ring) (om:cbdtw_ad->complex).
        hecke_character k om ==> om(ring_1(adele_ring k)) = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_character] THEN
  DISCH_THEN(MP_TAC o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1) THEN
  REWRITE_TAC[UNIT_GROUP; COMPLEX_RING_CLAUSES]);;

let CBD_TWIST_OM_DET_MUL = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) (x:cbdtw_gl) y.
        hecke_character k om /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> om(ring_matrix_det (adele_ring k)
                 (ring_matrix_mul (adele_ring k) x y)) =
            om(ring_matrix_det (adele_ring k) x) *
            om(ring_matrix_det (adele_ring k) y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM;
              IN_GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_MUL]);;

let CBD_TWIST_OM_DET_GLOBAL = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) (q:A^2^2).
        number_field k /\ hecke_character k om /\
        q IN group_carrier(general_linear_group k)
        ==> om(ring_matrix_det (adele_ring k)
                 (ring_matrix_map (adele_map k) q)) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_character; IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `adele_ring (k:A ring)`;
                 `adele_map (k:A ring)`; `q:A^2^2`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `ring_matrix_det k (q:A^2^2)` THEN ASM_REWRITE_TAC[]);;

let CBD_TWIST_OM_DET_NORM = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) (x:cbdtw_gl).
        finite_order_hecke_character k om /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> norm(om(ring_matrix_det (adele_ring k) x)) = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP FINITE_ORDER_HECKE_CHARACTER_UNITARY) THEN
  REWRITE_TAC[unitary_hecke_character; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

let CBD_TWIST_OM_DET_CONTINUOUS = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) n.
        number_field k /\ hecke_character k om
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
             (\x:cbdtw_gl. om(ring_matrix_det (adele_ring k) x) pow n)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_POW THEN
  SUBGOAL_THEN
   `(\x:cbdtw_gl. (om:cbdtw_ad->complex) (ring_matrix_det (adele_ring k) x)) =
    om o ring_matrix_det (adele_ring (k:A ring))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[CBD_TWIST_CONTINUOUS_MAP_RING_MATRIX_DET_IDELE] THEN
  ASM_MESON_TAC[hecke_character]);;

let CBD_TWIST_OM_DET_SCALAR = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) a (x:cbdtw_gl).
        hecke_character k om /\ ring_unit (adele_ring k) a /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> om(ring_matrix_det (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) a) x)) =
            om a pow 2 * om(ring_matrix_det (adele_ring k) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:cbdtw_ad`] CBD_TWIST_DET_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CBD_TWIST_OM_DET_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_POW_2] THEN
  UNDISCH_TAC `hecke_character (k:A ring) (om:cbdtw_ad->complex)` THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

let CBD_TWIST_OM_DET_UNIPOTENT = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) q (x:cbdtw_gl).
        hecke_character k om /\ q IN ring_carrier(adele_ring k) /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> om(ring_matrix_det (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (ring_1(adele_ring k)) q (ring_0(adele_ring k))
                               (ring_1(adele_ring k))) x)) =
            om(ring_matrix_det (adele_ring k) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:cbdtw_ad`] CBD_TWIST_DET_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CBD_TWIST_OM_DET_MUL; CBD_TWIST_OM_ONE; COMPLEX_MUL_LID]);;

let CBD_TWIST_OM_DET_ARCH_INCL = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) w m (x:cbdtw_gl).
        hecke_character k om /\ w IN infinite_places k /\
        m IN arch_row_isometry0 k w /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> om(ring_matrix_det (adele_ring k)
                 (ring_matrix_mul (adele_ring k) x (arch_gl_incl_at k w m))) =
            om(ring_matrix_det (adele_ring k) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
    ARCH_GL_INCL_AT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
    CBD_TWIST_DET_ARCH_INCL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `arch_gl_incl_at (k:A ring) w m IN
        group_carrier(general_linear_group(adele_ring k))` THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      UNDISCH_TAC `(m:complex^2^2) IN arch_row_isometry0 (k:A ring) w` THEN
      SIMP_TAC[arch_row_isometry0; IN_ELIM_THM]];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[CBD_TWIST_OM_DET_MUL; CBD_TWIST_OM_ONE; COMPLEX_MUL_RID]);;

let CBD_TWIST_OM_DET_ARCH_EMBEDDING = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) (y:cbdtw_ig) (x:cbdtw_gl).
        hecke_character k om /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> om(ring_matrix_det (adele_ring k)
                 (ring_matrix_mul (adele_ring k) x (arch_gl_embedding k y))) =
            om(ring_matrix_det (adele_ring k) x) *
            om(ring_matrix_det (infinite_adele_ring k) y,
               ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:cbdtw_ig`] CBD_TWIST_DET_ARCH_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CBD_TWIST_OM_DET_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The character on GL2 of the infinite adeles, x |-> om(det x,1): it is     *)
(* multiplicative, 1 on the images of the matrices of determinant 1 at an    *)
(* infinite place, constant along short segments, and 1 when the field has   *)
(* no real place.                                                            *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_INF_PAIR = prove
 (`!(k:A ring) (y:cbdtw_ia) y'.
        (ring_unit (infinite_adele_ring k) y
         ==> ring_unit (adele_ring k)
               (y,ring_1(finite_adele_ring(ring_of_integers k)))) /\
        ring_mul (adele_ring k)
          (y,ring_1(finite_adele_ring(ring_of_integers k)))
          (y',ring_1(finite_adele_ring(ring_of_integers k))) =
        (ring_mul (infinite_adele_ring k) y y',
         ring_1(finite_adele_ring(ring_of_integers k))) /\
        (ring_1(infinite_adele_ring k),
         ring_1(finite_adele_ring(ring_of_integers k))) =
        ring_1(adele_ring k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; RING_UNIT_PROD_RING;
              RING_UNIT_1] THEN
  SIMP_TAC[RING_MUL_LID; RING_1]);;

let CBD_TWIST_OM_INF_ONE = prove
 (`!(k:A ring) (om:cbdtw_ad->complex).
        hecke_character k om
        ==> om(ring_1(infinite_adele_ring k),
               ring_1(finite_adele_ring(ring_of_integers k))) = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CBD_TWIST_INF_PAIR] THEN
  ASM_SIMP_TAC[CBD_TWIST_OM_ONE]);;

let CBD_TWIST_OM_INF_MUL = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) (x:cbdtw_ig) y.
        hecke_character k om /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> om(ring_matrix_det (infinite_adele_ring k)
                 (ring_matrix_mul (infinite_adele_ring k) x y),
               ring_1(finite_adele_ring(ring_of_integers k))) =
            om(ring_matrix_det (infinite_adele_ring k) x,
               ring_1(finite_adele_ring(ring_of_integers k))) *
            om(ring_matrix_det (infinite_adele_ring k) y,
               ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM;
              IN_GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL;
    GSYM(CONJUNCT1(CONJUNCT2(SPEC_ALL CBD_TWIST_INF_PAIR)))] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[CBD_TWIST_INF_PAIR]);;

let CBD_TWIST_OM_INF_INV = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) (x:cbdtw_ig).
        hecke_character k om /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> om(ring_matrix_det (infinite_adele_ring k)
                 (group_inv (general_linear_group(infinite_adele_ring k)) x),
               ring_1(finite_adele_ring(ring_of_integers k))) =
            inv(om(ring_matrix_det (infinite_adele_ring k) x,
                   ring_1(finite_adele_ring(ring_of_integers k))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `om:cbdtw_ad->complex`;
    `group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
               (x:cbdtw_ig)`;
    `x:cbdtw_ig`] CBD_TWIST_OM_INF_MUL) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[GROUP_MUL_LINV] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1] THEN
  ASM_SIMP_TAC[CBD_TWIST_OM_INF_ONE] THEN
  CONV_TAC COMPLEX_FIELD);;

let CBD_TWIST_OM_INF_INCL = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) w c (x:cbdtw_ig).
        hecke_character k om /\
        arch_inf_gl_incl_at k w c IN
        group_carrier(general_linear_group(infinite_adele_ring k)) /\
        ring_matrix_det complex_ring c = Cx(&1) /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> om(ring_matrix_det (infinite_adele_ring k)
                 (ring_matrix_mul (infinite_adele_ring k)
                    (arch_inf_gl_incl_at k w c) x),
               ring_1(finite_adele_ring(ring_of_integers k))) =
            om(ring_matrix_det (infinite_adele_ring k) x,
               ring_1(finite_adele_ring(ring_of_integers k))) /\
            om(ring_matrix_det (infinite_adele_ring k)
                 (ring_matrix_mul (infinite_adele_ring k) x
                    (arch_inf_gl_incl_at k w c)),
               ring_1(finite_adele_ring(ring_of_integers k))) =
            om(ring_matrix_det (infinite_adele_ring k) x,
               ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:complex^2^2`]
    CBD_TWIST_DET_ARCH_INF_INCL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `arch_inf_gl_incl_at (k:A ring) w c IN
      group_carrier(general_linear_group(infinite_adele_ring k))` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[CBD_TWIST_OM_INF_MUL; CBD_TWIST_OM_INF_ONE; COMPLEX_MUL_LID;
               COMPLEX_MUL_RID]);;

let CBD_TWIST_OM_INF_NO_REAL = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) (x:cbdtw_ig).
        finite_order_hecke_character k om /\
        real_infinite_places k = {} /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> om(ring_matrix_det (infinite_adele_ring k) x,
               ring_1(finite_adele_ring(ring_of_integers k))) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY;
              IN_GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC FINITE_ORDER_HECKE_CHARACTER_INFINITE_POSITIVE THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY]);;

(* The determinant of a matrix of infinite adeles at an embedding.           *)

let CBD_TWIST_INF_DET_EVAL = prove
 (`!(k:A ring) (x:cbdtw_ig) e.
        ring_matrix (infinite_adele_ring k) x /\ e IN complex_embeddings k
        ==> ring_matrix_det (infinite_adele_ring k) x e =
            (x$1$1) e * (x$2$2) e - (x$1$2) e * (x$2$1) e`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; INFINITE_ADELE_RING_SUB;
               INFINITE_ADELE_RING; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Along a line x + t u in GL2 of the infinite adeles the character is       *)
(* constant near t = 0: the quotient of the determinants at each embedding   *)
(* is a quadratic polynomial in t divided by its value at 0, so its real     *)
(* part is positive for small t, uniformly over the finitely many            *)
(* embeddings; the quotient is then an infinite idele that is positive at    *)
(* the real embeddings.                                                      *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_CPOLY_RE_POS_NEAR = prove
 (`!a b c d p q r s:complex.
     ~(a * c - p * r = Cx(&0))
     ==> ?e. &0 < e /\
             !t. abs t < e
                 ==> &0 < Re(((a + Cx t * b) * (c + Cx t * d) -
                              (p + Cx t * q) * (r + Cx t * s)) *
                             inv(a * c - p * r))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `d0:complex = a * c - p * r` THEN
  ABBREV_TAC `d1:complex = a * d + b * c - p * s - q * r` THEN
  ABBREV_TAC `d2:complex = b * d - q * s` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. ((a + Cx t * b) * (c + Cx t * d) - (p + Cx t * q) * (r + Cx t * s)) *
        inv d0 =
        Cx(&1) + (Cx t * d1 + Cx t * Cx t * d2) * inv d0`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["d1"; "d2"] THEN
    UNDISCH_TAC `~(d0 = Cx(&0))` THEN EXPAND_TAC "d0" THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC
   `min (&1) (norm(d0:complex) /
              (&2 * (norm(d1:complex) + norm(d2:complex) + &1)))` THEN
  SUBGOAL_THEN `&0 < norm(d0:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  MP_TAC(ISPEC `d1:complex` NORM_POS_LE) THEN
  MP_TAC(ISPEC `d2:complex` NORM_POS_LE) THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &2 * (norm(d1:complex) + norm(d2:complex) + &1)`
  ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_DIV; REAL_LT_01; REAL_LT_RDIV_EQ] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  REWRITE_TAC[RE_ADD; RE_CX] THEN
  MATCH_MP_TAC(REAL_ARITH `abs(x) < &1 ==> &0 < &1 + x`) THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `norm((Cx t * d1 + Cx t * Cx t * d2) * inv d0)` THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN
  SUBGOAL_THEN `abs t * abs t * norm(d2:complex) <= abs t * norm d2`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= abs t * norm(d1:complex) /\ &0 <= abs t * norm(d2:complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Cx t * d1`; `Cx t * Cx t * d2`] NORM_TRIANGLE) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ASM_REAL_ARITH_TAC);;

let CBD_TWIST_INF_LINE_DET_EVAL = prove
 (`!(k:A ring) (x:cbdtw_ig) (u:cbdtw_ig) t e.
        ring_matrix (infinite_adele_ring k)
          ((lambda i j. RESTRICTION (complex_embeddings k)
              (\e'. (x$i$j) e' + Cx t * (u$i$j) e')):cbdtw_ig) /\
        e IN complex_embeddings k
        ==> ring_matrix_det (infinite_adele_ring k)
              ((lambda i j. RESTRICTION (complex_embeddings k)
                  (\e'. (x$i$j) e' + Cx t * (u$i$j) e')):cbdtw_ig) e =
            ((x$1$1) e + Cx t * (u$1$1) e) * ((x$2$2) e + Cx t * (u$2$2) e) -
            ((x$1$2) e + Cx t * (u$1$2) e) * ((x$2$1) e + Cx t * (u$2$1) e)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CBD_TWIST_INF_DET_EVAL] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RESTRICTION]);;

let CBD_TWIST_OM_INF_LINE = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) (x:cbdtw_ig) (u:cbdtw_ig).
        number_field k /\ finite_order_hecke_character k om /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
        ==> ?d. &0 < d /\
                !t. abs t < d
                    ==> ((lambda i j. RESTRICTION (complex_embeddings k)
                            (\e. (x$i$j) e + Cx t * (u$i$j) e)):cbdtw_ig) IN
                        group_carrier(general_linear_group
                                       (infinite_adele_ring k)) /\
                        om(ring_matrix_det (infinite_adele_ring k)
                             ((lambda i j. RESTRICTION (complex_embeddings k)
                                (\e. (x$i$j) e + Cx t * (u$i$j) e)):cbdtw_ig),
                           ring_1(finite_adele_ring(ring_of_integers k))) =
                        om(ring_matrix_det (infinite_adele_ring k) x,
                           ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring k) (x:cbdtw_ig) /\
    ring_unit (infinite_adele_ring k)
      (ring_matrix_det (infinite_adele_ring k) x)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `hecke_character (k:A ring) (om:cbdtw_ad->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings k
        ==> ~(((x:cbdtw_ig)$1$1) e * (x$2$2) e - (x$1$2) e * (x$2$1) e =
              Cx(&0))`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:cbdtw_ig`; `e:A->complex`]
      CBD_TWIST_INF_DET_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `ring_unit (infinite_adele_ring k)
        (ring_matrix_det (infinite_adele_ring k) (x:cbdtw_ig))` THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:cbdtw_ig`; `u:cbdtw_ig`]
    GL_INFINITE_ADELE_LINE_OPEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "line"))) THEN
  MP_TAC(ISPECL
   [`complex_embeddings (k:A ring)`;
    `\(e:A->complex) (t:real).
        &0 < Re(((((x:cbdtw_ig)$1$1) e + Cx t * ((u:cbdtw_ig)$1$1) e) *
                 ((x$2$2) e + Cx t * (u$2$2) e) -
                 ((x$1$2) e + Cx t * (u$1$2) e) *
                 ((x$2$1) e + Cx t * (u$2$1) e)) *
                inv((x$1$1) e * (x$2$2) e - (x$1$2) e * (x$2$1) e))`]
   FINITE_UNIFORM_RADIUS) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBD_TWIST_CPOLY_RE_POS_NEAR THEN
    USE_THEN "nz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pos"))) THEN
  EXISTS_TAC `min d1 d2:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  USE_THEN "line" (MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `yt:cbdtw_ig =
    lambda i j. RESTRICTION (complex_embeddings (k:A ring))
                  (\e. ((x:cbdtw_ig)$i$j) e +
                       Cx t * ((u:cbdtw_ig)$i$j) e)` THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring k) (yt:cbdtw_ig) /\
    ring_unit (infinite_adele_ring k)
      (ring_matrix_det (infinite_adele_ring k) yt)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings k
        ==> ring_matrix_det (infinite_adele_ring k) (yt:cbdtw_ig) e =
            (((x:cbdtw_ig)$1$1) e + Cx t * ((u:cbdtw_ig)$1$1) e) *
            ((x$2$2) e + Cx t * (u$2$2) e) -
            ((x$1$2) e + Cx t * (u$1$2) e) *
            ((x$2$1) e + Cx t * (u$2$1) e) /\
            ring_matrix_det (infinite_adele_ring k) x e =
            (x$1$1) e * (x$2$2) e - (x$1$2) e * (x$2$1) e`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `x:cbdtw_ig`; `u:cbdtw_ig`; `t:real`;
                     `e:A->complex`] CBD_TWIST_INF_LINE_DET_EVAL) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBD_TWIST_INF_DET_EVAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `da:cbdtw_ia = ring_matrix_det (infinite_adele_ring k) (yt:cbdtw_ig)` THEN
  ABBREV_TAC
   `db:cbdtw_ia = ring_matrix_det (infinite_adele_ring k) (x:cbdtw_ig)` THEN
  SUBGOAL_THEN
   `da IN cartesian_product (complex_embeddings (k:A ring))
                            (\e. (:complex)) /\
    (!e. e IN complex_embeddings k
         ==> (da:cbdtw_ia) (RESTRICTION (ring_carrier k) (cnj o e)) =
             cnj(da e)) /\
    (!e. e IN complex_embeddings k ==> ~(da e = Cx(&0))) /\
    (!e. e IN complex_embeddings k
         ==> (db:cbdtw_ia) (RESTRICTION (ring_carrier k) (cnj o e)) =
             cnj(db e)) /\
    (!e. e IN complex_embeddings k ==> ~(db e = Cx(&0)))`
  (fun th ->
     let ths = CONJUNCTS th in
     ASSUME_TAC(el 0 ths) THEN LABEL_TAC "ca" (el 1 ths) THEN
     LABEL_TAC "na" (el 2 ths) THEN LABEL_TAC "cb" (el 3 ths) THEN
     LABEL_TAC "nb" (el 4 ths)) THENL
   [UNDISCH_TAC `ring_unit (infinite_adele_ring (k:A ring)) (da:cbdtw_ia)` THEN
    UNDISCH_TAC `ring_unit (infinite_adele_ring (k:A ring)) (db:cbdtw_ia)` THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `zt:cbdtw_ia = RESTRICTION (complex_embeddings (k:A ring))
                    (\e. (da:cbdtw_ia) e * inv((db:cbdtw_ia) e))` THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings k
        ==> (zt:cbdtw_ia) e = (da:cbdtw_ia) e * inv((db:cbdtw_ia) e)`
  (LABEL_TAC "zt") THENL
   [EXPAND_TAC "zt" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (infinite_adele_ring (k:A ring)) (zt:cbdtw_ia)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "zt" THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; CNJ_MUL; CNJ_INV];
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      USE_THEN "zt" (MP_TAC o SPEC `e:A->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; DE_MORGAN_THM] THEN
      CONJ_TAC THENL
       [USE_THEN "na" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "nb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(om:cbdtw_ad->complex)
      (zt,ring_1(finite_adele_ring(ring_of_integers (k:A ring)))) = Cx(&1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_ORDER_HECKE_CHARACTER_INFINITE_POSITIVE THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:A->complex` THEN
    REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "zt" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ev" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (infinite_adele_ring (k:A ring)) (zt:cbdtw_ia) db = da`
  (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`complex_embeddings (k:A ring)`; `\e:A->complex. (:complex)`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                IN_UNIV] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "zt" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "nb" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(SPEC_ALL CBD_TWIST_INF_PAIR)))] THEN
  UNDISCH_TAC `hecke_character (k:A ring) (om:cbdtw_ad->complex)` THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(zt:cbdtw_ia,ring_1(finite_adele_ring(ring_of_integers (k:A ring))))`;
    `(db:cbdtw_ia,ring_1(finite_adele_ring(ring_of_integers (k:A ring))))`] o
   CONJUNCT1 o CONJUNCT2) THEN
  ASM_SIMP_TAC[CBD_TWIST_INF_PAIR; COMPLEX_MUL_LID]);;

(* ========================================================================= *)
(* PART 3. D12_TWIST_LEVEL.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An integral element of the finite adelic group whose components at the    *)
(* ramified primes of the character are 1 has om(det) = 1: its determinant   *)
(* is an integral unit idele with infinite part 1 and component 1 at these   *)
(* primes (HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL).                      *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_OM_DET_TRIVIAL_COMPONENTS = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) rs (x:cbdtw_gl).
        number_field k /\ hecke_character k om /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN rs)
             ==> hecke_unramified_at k om P) /\
        x IN finite_adelic_gl_subgroup k /\
        x IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
        (!p. p IN rs /\ prime_ideal (ring_of_integers k) p /\
             ~(p = {ring_0 k})
             ==> local_at k p x =
                 group_id(general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p))))
        ==> om(ring_matrix_det (adele_ring k) x) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "hc" (el 1 ths) THEN
    LABEL_TAC "unr" (el 2 ths) THEN LABEL_TAC "fin" (el 3 ths) THEN
    LABEL_TAC "lz" (el 4 ths) THEN LABEL_TAC "loc" (el 5 ths)) THEN
  USE_THEN "lz" (STRIP_ASSUME_TAC o
    REWRITE_RULE[adelic_level_zero; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k) (x:cbdtw_gl) /\
    ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) x)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:cbdtw_gl`] CBD_TWIST_DET_FST_SND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "hc" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  MATCH_MP_TAC HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `rs:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_EMPTY; DEDEKIND_RING_OF_INTEGERS;
                 IN_ELIM_THM] THEN
    MATCH_MP_TAC FINITE_LEVEL_ZERO_DET_INTEGRAL_UNIT THEN
    EXISTS_TAC `ring_carrier(ring_of_integers (k:A ring))` THEN
    REWRITE_TAC[ring_matrix_map] THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "fin" (SUBST1_TAC o CONJUNCT2 o
      REWRITE_RULE[IN_FINITE_ADELIC_GL_SUBGROUP_FST]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers (k:A ring))`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
      `\a:cbdtw_fa. a (p:A->bool)`;
      `ring_matrix_map SND (x:cbdtw_gl):cbdtw_fa^2^2`]
     RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        MATCH_MP_TAC RING_MATRIX_MAP THEN
        EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM(ISPECL [`k:A ring`; `p:A->bool`; `x:cbdtw_gl`]
      GPSD_LOCAL_AT)] THEN
    USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1]]);;

(* ------------------------------------------------------------------------- *)
(* The image under om o det of a subgroup of GL2 of the adeles is a subgroup *)
(* of the nonzero complex numbers.                                           *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_OM_DET_SUBGROUP_IMAGE = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) (h:cbdtw_gl->bool).
        hecke_character k om /\
        h subgroup_of general_linear_group(adele_ring k)
        ==> IMAGE (\x. om(ring_matrix_det (adele_ring k) x)) h
            subgroup_of unit_group complex_ring`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_character] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:cbdtw_gl. (om:cbdtw_ad->complex) (ring_matrix_det (adele_ring k) x)) =
    om o ring_matrix_det (adele_ring (k:A ring))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `general_linear_group(adele_ring (k:A ring)):(cbdtw_gl)group` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `unit_group(adele_ring (k:A ring))` THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_DET]);;

(* ------------------------------------------------------------------------- *)
(* D12_TWIST_LEVEL: every level contains a level on whose determinants the   *)
(* character is 1. By compactness, as GPS_PRINCIPAL_SAME of                  *)
(* FLT/cbd_gps_levels.ml, for the bad set enlarged by the ramified           *)
(* primes of the character: for a nonzero ideal j inside exactly these       *)
(* primes the principal levels of the powers of j are compact, closed and    *)
(* nested; an element of all of them has the component 1 at these primes, so *)
(* it lies in the level and om(det) is 1 on it; hence one of them lies in    *)
(* the level and in the open set where om(det) is at distance less than 1    *)
(* from 1, and there om(det) = 1 because a subgroup of the complex numbers   *)
(* that close to 1 is trivial.                                               *)
(* ------------------------------------------------------------------------- *)

let D12_TWIST_LEVEL = prove
 (`!(k:A ring) s U om.
   number_field k /\ cbd_level k s U /\ finite_order_hecke_character k om
   ==> ?s' U'. cbd_level k s' U' /\ U' SUBSET U /\ s SUBSET s' /\
               !g. g IN U' ==> om(ring_matrix_det (adele_ring k) g) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `hecke_character (k:A ring) (om:cbdtw_ad->complex)`
  (LABEL_TAC "hc") THENL
   [ASM_MESON_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  ABBREV_TAC
   `rs = {P:A->bool | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\
                      ~hecke_unramified_at k (om:cbdtw_ad->complex) P}` THEN
  SUBGOAL_THEN `FINITE (rs:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "rs" THEN MATCH_MP_TAC HECKE_CHARACTER_FINITELY_RAMIFIED THEN
    USE_THEN "hc"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN rs)
        ==> hecke_unramified_at k (om:cbdtw_ad->complex) P`
  (LABEL_TAC "unr") THENL
   [EXPAND_TAC "rs" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_level]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MP_TAC(GEN_REWRITE_RULE I [OPEN_IN_SUBTOPOLOGY] (el 2 ths)) THEN
    ASSUME_TAC(el 3 ths) THEN LABEL_TAC "sp" (el 4 ths) THEN
    LABEL_TAC "six" (el 5 ths)) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:cbdtw_gl->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      LABEL_TAC "tu" (MATCH_MP (SET_RULE
       `u = t INTER w ==> !x:B. x IN t /\ x IN w ==> x IN u`) th) THEN
      LABEL_TAC "ut" (MATCH_MP (SET_RULE
       `u = t INTER w ==> !x:B. x IN u ==> x IN t`) th)))) THEN
  SUBGOAL_THEN
   `!p. p IN (s:(A->bool)->bool) UNION rs
        ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})`
  (LABEL_TAC "pr") THENL
   [REWRITE_TAC[IN_UNION] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THENL
     [USE_THEN "sp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `(p:A->bool) IN rs` THEN EXPAND_TAC "rs" THEN
      SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
   (ISPECL [`ring_of_integers (k:A ring)`; `(s:(A->bool)->bool) UNION rs`]
     DEDEKIND_FINITE_PRIMES_COMMON_IDEAL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN USE_THEN "pr" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` (fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "jin" (el 2 ths) THEN LABEL_TAC "jout" (el 3 ths))) THEN
  SUBGOAL_THEN
   `!n. compact_in
         (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
         (adelic_principal_level k (ideal_pow (ring_of_integers k) j n) INTER
          finite_adelic_gl_subgroup k:cbdtw_gl->bool)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COMPACT_IN_ADELIC_PRINCIPAL_LEVEL_FINITE_GL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in
     (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
     {x:cbdtw_gl |
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        (om:cbdtw_ad->complex) (ring_matrix_det (adele_ring k) x) IN
        ball(Cx(&1),&1)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\x:cbdtw_gl.
          (om:cbdtw_ad->complex) (ring_matrix_det (adele_ring k) x) pow 1`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
       :(cbdtw_gl)topology`;
      `euclidean:(complex)topology`; `ball(Cx(&1),&1)`]
     OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[CBD_TWIST_OM_DET_CONTINUOUS; GSYM OPEN_IN; OPEN_BALL] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; COMPLEX_POW_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(cbdtw_gl)topology`;
    `\n. adelic_principal_level (k:A ring)
           (ideal_pow (ring_of_integers k) j n) INTER
         finite_adelic_gl_subgroup k:cbdtw_gl->bool`;
    `(t:cbdtw_gl->bool) INTER
     {x:cbdtw_gl |
        x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        (om:cbdtw_ad->complex) (ring_matrix_det (adele_ring k) x) IN
        ball(Cx(&1),&1)}`] COMPACT_IN_NEST_SUBSET_OPEN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_INTER] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY];
      MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN DISCH_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `(a:B->bool) SUBSET b ==> a INTER c SUBSET b INTER c`) THEN
      MATCH_MP_TAC ADELIC_PRINCIPAL_LEVEL_MONO THEN
      MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
      REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_INTER] THEN
      X_GEN_TAC `x:cbdtw_gl` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x:cbdtw_gl) IN finite_adelic_gl_subgroup k /\
        x IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
        x IN group_carrier(general_linear_group(adele_ring k))`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[GPSL_PRINCIPAL_SUBSET_LEVEL_ZERO; SUBSET];
          FIRST_ASSUM(MP_TAC o CONJUNCT2 o SPEC `0`) THEN
          SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!p. p IN (s:(A->bool)->bool) UNION rs
            ==> local_at k p (x:cbdtw_gl) =
                group_id(general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))`
      (LABEL_TAC "lc") THENL
       [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC GPSL_PRINCIPAL_INTERS_TRIVIAL THEN
        EXISTS_TAC `\n. ideal_pow (ring_of_integers (k:A ring)) j n` THEN
        REWRITE_TAC[] THEN ASM_SIMP_TAC[IDEAL_POW_MONO];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "ut" MATCH_MP_TAC THEN USE_THEN "six" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
        USE_THEN "lc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];
        MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`;
                       `rs:(A->bool)->bool`; `x:cbdtw_gl`]
          CBD_TWIST_OM_DET_TRIVIAL_COMPONENTS) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
          USE_THEN "lc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];
          DISCH_THEN SUBST1_TAC THEN
          REWRITE_TAC[CENTRE_IN_BALL; REAL_LT_01]]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (LABEL_TAC "sub")) THEN
  SUBGOAL_THEN
   `~(ideal_pow (ring_of_integers (k:A ring)) j n = {ring_0 k})`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
     (ISPECL [`ring_of_integers (k:A ring)`; `j:A->bool`; `n:num`]
       IDEAL_POW_EQ_ZERO)) THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 k}) /\
        ideal_pow (ring_of_integers k) j n SUBSET p
        ==> p IN (s:(A->bool)->bool) UNION rs`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "jout" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `p:A->bool`; `j:A->bool`; `n:num`]
     IDEAL_POW_SUBSET_PRIME_IDEAL) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_level (k:A ring) ((s:(A->bool)->bool) UNION rs)
      (adelic_principal_level k (ideal_pow (ring_of_integers k) j n) INTER
       finite_adelic_gl_subgroup k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPS_LEVEL_PRINCIPAL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; FINITE_UNION] THEN
    USE_THEN "pr" ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(s:(A->bool)->bool) UNION rs`;
    `adelic_principal_level (k:A ring)
       (ideal_pow (ring_of_integers k) j n) INTER
     finite_adelic_gl_subgroup k:cbdtw_gl->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_UNION] THEN
  USE_THEN "sub" (MP_TAC o REWRITE_RULE[SUBSET; IN_INTER; IN_ELIM_THM]) THEN
  DISCH_THEN(LABEL_TAC "in") THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `x:cbdtw_gl` THEN
    STRIP_TAC THEN USE_THEN "tu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "in" (MP_TAC o SPEC `x:cbdtw_gl`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `om:cbdtw_ad->complex`;
    `adelic_principal_level (k:A ring)
       (ideal_pow (ring_of_integers k) j n) INTER
     finite_adelic_gl_subgroup k:cbdtw_gl->bool`]
   CBD_TWIST_OM_DET_SUBGROUP_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_level]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    COMPLEX_NO_SMALL_SUBGROUPS)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_INTER] THEN X_GEN_TAC `x:cbdtw_gl` THEN
    STRIP_TAC THEN USE_THEN "in" (MP_TAC o SPEC `x:cbdtw_gl`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_BALL; dist] THEN MESON_TAC[NORM_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_SING; IN_INTER] THEN DISCH_TAC THEN
  X_GEN_TAC `x:cbdtw_gl` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(om:cbdtw_ad->complex) (ring_matrix_det (adele_ring k) (x:cbdtw_gl))`) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `x:cbdtw_gl` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 4. D12_TWIST_ARCH_FACTOR.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The character x |-> om(det x,1) is continuous on GL2 of the infinite      *)
(* adeles: det is continuous into the infinite ideles, y |-> (y,1) into the  *)
(* ideles.                                                                   *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_OM_INF_CONTINUOUS = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) n.
        number_field k /\ hecke_character k om
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                                      (infinite_adele_topology k),
              euclidean)
             (\x:cbdtw_ig.
                 om(ring_matrix_det (infinite_adele_ring k) x,
                    ring_1(finite_adele_ring(ring_of_integers k))) pow n)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_POW THEN
  SUBGOAL_THEN
   `(\x:cbdtw_ig.
        (om:cbdtw_ad->complex)
        (ring_matrix_det (infinite_adele_ring k) x,
         ring_1(finite_adele_ring(ring_of_integers (k:A ring))))) =
    om o (\y:cbdtw_ia. (y,ring_1(finite_adele_ring(ring_of_integers k)))) o
    ring_matrix_det (infinite_adele_ring k)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (k:A ring)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[hecke_character]] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `infinite_idele_topology (k:A ring)` THEN CONJ_TAC THENL
   [REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> continuous_map
                   (general_linear_topology (infinite_adele_ring (k:A ring))
                                            (infinite_adele_topology k),
                    infinite_adele_topology k)
                   (\gx:cbdtw_ig. gx$i$j) /\
                  continuous_map
                   (general_linear_topology (infinite_adele_ring k)
                                            (infinite_adele_topology k),
                    infinite_adele_topology k)
                   (\gx:cbdtw_ig.
                       (ring_matrix_inv (infinite_adele_ring k) gx)$i$j)`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY THEN
        ASM_REWRITE_TAC[DIMINDEX_2] THEN
        REWRITE_TAC[REWRITE_RULE[topological_ring]
          TOPOLOGICAL_RING_INFINITE_ADELE_RING];
        ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
      REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
      MP_TAC(ISPECL
       [`infinite_adele_ring (k:A ring)`;
        `infinite_adele_topology (k:A ring)`;
        `general_linear_topology (infinite_adele_ring (k:A ring))
                                 (infinite_adele_topology k)
         :(cbdtw_ig)topology`;
        `\(i:num) (j:num) (gx:cbdtw_ig). gx$i$j`; `1..2`]
       CONTINUOUS_MAP_RING_DET) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG;
                   TOPOLOGICAL_RING_INFINITE_ADELE_RING];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                  IN_ELIM_THM] THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP]];
    REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                CONTINUOUS_MAP_CONST] THEN
    DISJ2_TAC THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_IDELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
                 IN_ELIM_THM; RING_UNIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* Derivatives at 0 of a function of one real variable times a constant.     *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_VECTOR_DERIVATIVE_EVENTUALLY_CMUL = prove
 (`!(p:real^1->complex) p' a d0.
        &0 < d0 /\
        (!t. dist(t,lift(&0)) < d0 ==> p' t = p t * a) /\
        p differentiable (at (lift(&0)))
        ==> p' differentiable (at (lift(&0))) /\
            vector_derivative p' (at (lift(&0))) =
            vector_derivative p (at (lift(&0))) * a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((p':real^1->complex) has_vector_derivative
     (a * vector_derivative (p:real^1->complex) (at (lift(&0)))))
    (at (lift(&0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real^1. a * (p:real^1->complex) t`; `d0:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
      ASM_REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[has_vector_derivative];
    GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_REWRITE_TAC[]]);;

let CBD_TWIST_VECTOR_DERIVATIVE_CMUL = prove
 (`!(p:real^1->complex) a.
        ~(a = Cx(&0))
        ==> ((\t. p t * a) differentiable (at (lift(&0))) <=>
             p differentiable (at (lift(&0)))) /\
            (p differentiable (at (lift(&0)))
             ==> vector_derivative (\t. p t * a) (at (lift(&0))) =
                 vector_derivative p (at (lift(&0))) * a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT
   `(q ==> p /\ r) /\ (p ==> q) ==> (p <=> q) /\ (q ==> r)`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC CBD_TWIST_VECTOR_DERIVATIVE_EVENTUALLY_CMUL THEN
    EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[REAL_LT_01];
    MP_TAC(ISPECL
     [`\t:real^1. (p:real^1->complex) t * a`; `p:real^1->complex`;
      `inv(a:complex)`; `&1`] CBD_TWIST_VECTOR_DERIVATIVE_EVENTUALLY_CMUL) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN UNDISCH_TAC `~(a = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The product of an archimedean test factor with a continuous function cm   *)
(* on GL2 of the infinite adeles that is constant along short segments is a  *)
(* test factor (cut off: the factor itself outside the group). The family of *)
(* the product: the functions that agree on the group with a member of the   *)
(* family of the factor times cm; a directional derivative of such a         *)
(* function is the derivative of the member times cm. After                  *)
(* STFC_ARCH_TEST_FACTOR_EQ_ON_GROUP of FLT/cbd_stf_convolution.ml (the      *)
(* case cm = 1).                                                             *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_ARCH_TEST_FACTOR_MULTIPLIER = prove
 (`!(k:A ring) (cm:cbdtw_ig->complex) (fa:cbdtw_ig->complex).
        number_field k /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
                                  (infinite_adele_topology k),
          euclidean) cm /\
        (!(x:cbdtw_ig) (u:cbdtw_ig).
            x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
            (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
            ==> ?d. &0 < d /\
                    !t. abs t < d
                        ==> cm ((lambda i j. RESTRICTION (complex_embeddings k)
                                   (\e. (x$i$j) e + Cx t * (u$i$j) e))
                                :cbdtw_ig) = cm x) /\
        is_arch_test_factor k fa
        ==> is_arch_test_factor k
             (\x. if x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                  then fa x * cm x else fa x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_test_factor; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cc")
   (CONJUNCTS_THEN2 (LABEL_TAC "loc")
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:(cbdtw_ig->complex)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fam")))
     (X_CHOOSE_THEN `c:cbdtw_ig->bool` STRIP_ASSUME_TAC))))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `c:cbdtw_ig->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:cbdtw_ig` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO]] THEN
  EXISTS_TAC
   `{q':cbdtw_ig->complex |
     ?q. q IN d /\
         !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> q' x = q x * (cm:cbdtw_ig->complex) x}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `fa:cbdtw_ig->complex` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q':cbdtw_ig->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:cbdtw_ig->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qq"))) THEN
  USE_THEN "fam" (MP_TAC o SPEC `q:cbdtw_ig->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "der")) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:cbdtw_ig. (q:cbdtw_ig->complex) x * (cm:cbdtw_ig->complex) x` THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:cbdtw_ig` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "qq" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `u:cbdtw_ig` THEN DISCH_TAC THEN
  USE_THEN "der" (MP_TAC o SPEC `u:cbdtw_ig`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dif") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x:cbdtw_ig.
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ?d0. &0 < d0 /\
                 !t:real^1.
                    dist(t,lift(&0)) < d0
                    ==> (q':cbdtw_ig->complex)
                        ((lambda i j.
                            RESTRICTION (complex_embeddings (k:A ring))
                             (\e. ((x:cbdtw_ig)$i$j) e +
                                  Cx(drop t) * ((u:cbdtw_ig)$i$j) e))
                         :cbdtw_ig) =
                        (q:cbdtw_ig->complex)
                        ((lambda i j.
                            RESTRICTION (complex_embeddings (k:A ring))
                             (\e. ((x:cbdtw_ig)$i$j) e +
                                  Cx(drop t) * ((u:cbdtw_ig)$i$j) e))
                         :cbdtw_ig) *
                        (cm:cbdtw_ig->complex) x`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `x:cbdtw_ig` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:cbdtw_ig`; `u:cbdtw_ig`]
      GL_INFINITE_ADELE_LINE_OPEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "line"))) THEN
    USE_THEN "loc" (MP_TAC o SPECL [`x:cbdtw_ig`; `u:cbdtw_ig`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cst"))) THEN
    EXISTS_TAC `min d1 d2:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    X_GEN_TAC `t:real^1` THEN
    REWRITE_TAC[DIST_1; LIFT_DROP; REAL_SUB_RZERO] THEN STRIP_TAC THEN
    USE_THEN "line" (MP_TAC o SPEC `drop t`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "cst" (MP_TAC o SPEC `drop t`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "qq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:cbdtw_ig.
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> (\t:real^1. (q':cbdtw_ig->complex)
                        ((lambda i j.
                            RESTRICTION (complex_embeddings (k:A ring))
                             (\e. ((x:cbdtw_ig)$i$j) e +
                                  Cx(drop t) * ((u:cbdtw_ig)$i$j) e))
                         :cbdtw_ig))
            differentiable (at (lift(&0))) /\
            vector_derivative
             (\t:real^1. (q':cbdtw_ig->complex)
                         ((lambda i j.
                             RESTRICTION (complex_embeddings (k:A ring))
                              (\e. ((x:cbdtw_ig)$i$j) e +
                                   Cx(drop t) * ((u:cbdtw_ig)$i$j) e))
                          :cbdtw_ig))
             (at (lift(&0))) =
            vector_derivative
             (\t:real^1. (q:cbdtw_ig->complex)
                         ((lambda i j.
                             RESTRICTION (complex_embeddings (k:A ring))
                              (\e. ((x:cbdtw_ig)$i$j) e +
                                   Cx(drop t) * ((u:cbdtw_ig)$i$j) e))
                          :cbdtw_ig))
             (at (lift(&0))) *
            (cm:cbdtw_ig->complex) x`
  (LABEL_TAC "tw") THENL
   [X_GEN_TAC `x:cbdtw_ig` THEN DISCH_TAC THEN
    USE_THEN "ev" (MP_TAC o SPEC `x:cbdtw_ig`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CBD_TWIST_VECTOR_DERIVATIVE_EVENTUALLY_CMUL THEN
    EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "dif" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:cbdtw_ig` THEN DISCH_TAC THEN
    USE_THEN "tw" (MP_TAC o SPEC `x:cbdtw_ig`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x:cbdtw_ig.
       vector_derivative
        (\t:real^1. (q:cbdtw_ig->complex)
                    ((lambda i j.
                        RESTRICTION (complex_embeddings (k:A ring))
                         (\e. ((x:cbdtw_ig)$i$j) e +
                              Cx(drop t) * ((u:cbdtw_ig)$i$j) e))
                     :cbdtw_ig))
        (at (lift(&0)))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:cbdtw_ig` THEN DISCH_TAC THEN
  USE_THEN "tw" (MP_TAC o SPEC `x:cbdtw_ig`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The spaces of archimedean factors of a given type at an infinite place,   *)
(* and of a cut of types, are stable under multiplication by a function cm   *)
(* that is invariant under right multiplication by the images of the         *)
(* isometries of determinant 1.                                              *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_ARCH_FACTOR_TYPE_SUBMODULE_MUL = prove
 (`!(k:A ring) w nr (cm:cbdtw_ig->complex) f.
        (!m x. m IN arch_row_isometry0 k w /\
               x IN group_carrier(general_linear_group(infinite_adele_ring k))
               ==> cm(ring_matrix_mul (infinite_adele_ring k) x
                        (arch_inf_gl_incl_at k w m)) = cm x) /\
        f IN arch_factor_type_submodule_at k w nr
        ==> (\x. f x * cm x) IN arch_factor_type_submodule_at k w nr`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `rho:complex^2^2->num->num->complex`;
    `cm:cbdtw_ig->complex`] THEN
  REWRITE_TAC[arch_factor_type_submodule_at; LET_DEF; LET_END_DEF] THEN
  X_GEN_TAC `f:cbdtw_ig->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") MP_TAC) THEN
  SPEC_TAC(`f:cbdtw_ig->complex`,`f:cbdtw_ig->complex`) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_MUL_POINTWISE THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `h:cbdtw_ig->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->cbdtw_ig->complex`
   (X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`\(j:num) (x:cbdtw_ig).
        (t:num->cbdtw_ig->complex) j x * (cm:cbdtw_ig->complex) x`;
    `c:num->complex`] THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG; COMPLEX_MUL_ASSOC];
    ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cbdtw_ig` THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG; COMPLEX_MUL_ASSOC]]);;

let CBD_TWIST_ARCH_FACTOR_CUT_SUBMODULE_MUL = prove
 (`!(k:A ring) tys (cm:cbdtw_ig->complex) f.
        (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
                 x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
                 ==> cm(ring_matrix_mul (infinite_adele_ring k) x
                          (arch_inf_gl_incl_at k w m)) = cm x) /\
        f IN arch_factor_cut_submodule k tys
        ==> (\x. f x * cm x) IN arch_factor_cut_submodule k tys`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`card:(A->real)->num`;
    `rep:(A->real)->num->num#(complex^2^2->num->num->complex)`;
    `cm:cbdtw_ig->complex`; `f:cbdtw_ig->complex`] THEN
  REWRITE_TAC[arch_factor_cut_submodule; LET_DEF; LET_END_DEF;
              IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sp"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:cbdtw_ig` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  USE_THEN "sp" (MP_TAC o SPEC `w:A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SPEC_TAC(`f:cbdtw_ig->complex`,`f:cbdtw_ig->complex`) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_MUL_POINTWISE THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `h:cbdtw_ig->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBD_TWIST_ARCH_FACTOR_TYPE_SUBMODULE_MUL THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The left derivative along a flow of matrices of determinant 1 at an       *)
(* infinite place commutes with the multiplication by a function cm that is  *)
(* invariant under left multiplication by the flow and not zero on the       *)
(* group: the path of the product is the path of the function times a        *)
(* constant, whether it is differentiable or not.                            *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_LEFT_DERIV = prove
 (`!(k:A ring) w (cm:cbdtw_ig->complex) (d:real->complex^2^2)
    (q:cbdtw_ig->complex) (q':cbdtw_ig->complex).
        (!t. arch_inf_gl_incl_at k w (d t) IN
             group_carrier(general_linear_group(infinite_adele_ring k))) /\
        (!t y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
               ==> cm(ring_matrix_mul (infinite_adele_ring k)
                        (arch_inf_gl_incl_at k w (d t)) y) = cm y) /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> ~(cm y = Cx(&0))) /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> q' y = q y * cm y)
        ==> !y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
                ==> (if (\t:real^1.
                            q'(ring_matrix_mul (infinite_adele_ring k)
                                 (arch_inf_gl_incl_at k w (d(--(drop t))))
                                 y))
                        differentiable (at (lift(&0)))
                     then vector_derivative
                           (\t:real^1.
                               q'(ring_matrix_mul (infinite_adele_ring k)
                                    (arch_inf_gl_incl_at k w (d(--(drop t))))
                                    y))
                           (at (lift(&0)))
                     else Cx(&0)) =
                    (if (\t:real^1.
                            q(ring_matrix_mul (infinite_adele_ring k)
                                 (arch_inf_gl_incl_at k w (d(--(drop t))))
                                 y))
                        differentiable (at (lift(&0)))
                     then vector_derivative
                           (\t:real^1.
                               q(ring_matrix_mul (infinite_adele_ring k)
                                    (arch_inf_gl_incl_at k w (d(--(drop t))))
                                    y))
                           (at (lift(&0)))
                     else Cx(&0)) * cm y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:cbdtw_ig` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. (q':cbdtw_ig->complex)
                 (ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k w (d(--(drop t)))) y)) =
    (\t:real^1. (q:cbdtw_ig->complex)
                 (ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k w (d(--(drop t)))) y) *
                (cm:cbdtw_ig->complex) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
    SUBGOAL_THEN
     `ring_matrix_mul (infinite_adele_ring k)
        (arch_inf_gl_incl_at (k:A ring) w
           ((d:real->complex^2^2)(--(drop t)))) (y:cbdtw_ig) IN
      group_carrier(general_linear_group(infinite_adele_ring k))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(\t:real^1. (q:cbdtw_ig->complex)
                 (ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k w (d(--(drop t)))) y))`;
    `(cm:cbdtw_ig->complex) y`] CBD_TWIST_VECTOR_DERIVATIVE_CMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO]);;

(* All entries of a 2 x 2 matrix of real numbers are real, also at indices   *)
(* out of range.                                                             *)

let CBD_TWIST_REAL_MAT2 = prove
 (`!a b c d i j.
        real((ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d):complex^2^2)$i$j)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `i:num`
   (INST_TYPE [`:2`,`:N`; `:complex^2`,`:A`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `j:num`
   (INST_TYPE [`:2`,`:N`; `:complex`,`:A`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ring_mat2; LAMBDA_BETA] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[REAL_CX]);;

(* ------------------------------------------------------------------------- *)
(* The left Casimir operator at an infinite place commutes with the          *)
(* multiplication by such a function: it is built from the left derivatives  *)
(* along flows of determinant 1 (real at a real place).                      *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_LEFT_CASIMIR = prove
 (`!(k:A ring) w (cm:cbdtw_ig->complex) (fa:cbdtw_ig->complex).
        w IN infinite_places k /\
        (!c y. (w IN real_infinite_places k ==> !i j. real(c$i$j)) /\
               c$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1) /\
               y IN group_carrier(general_linear_group(infinite_adele_ring k))
               ==> cm(ring_matrix_mul (infinite_adele_ring k)
                        (arch_inf_gl_incl_at k w c) y) = cm y) /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> ~(cm y = Cx(&0)))
        ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
                ==> arch_left_casimir k w
                      (\x. if x IN group_carrier
                                    (general_linear_group
                                      (infinite_adele_ring k))
                           then fa x * cm x else fa x) x =
                    arch_left_casimir k w fa x * cm x`,
  let flow_tac =
    GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ASM_REWRITE_TAC[CBD_TWIST_REAL_MAT2] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_MUL_LID;
                COMPLEX_MUL_RID; COMPLEX_SUB_RZERO] THEN
    REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM REAL_EXP_ADD; REAL_ADD_RINV; REAL_EXP_0] in
  let ld = `ld:(real->complex^2^2)->(cbdtw_ig->complex)->cbdtw_ig->complex`
  and del =
   `del:(real->complex^2^2)->(real->complex^2^2)->(cbdtw_ig->complex)->
        cbdtw_ig->complex`
  and fa = `fa:cbdtw_ig->complex`
  and tw =
   `(\x:cbdtw_ig.
        if x IN group_carrier(general_linear_group(infinite_adele_ring k))
        then (fa:cbdtw_ig->complex) x * (cm:cbdtw_ig->complex) x
        else fa x)` in
  let mh =
   `(\t:real. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t))))`
  and me = `(\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))`
  and mf = `(\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1)))`
  and mhc =
   `(\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t)))`
  and mih =
   `(\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                        (cexp(--(Cx t * ii))))`
  and mie = `(\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1)))`
  and mif = `(\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1)))` in
  let ld2 m q = mk_comb(mk_comb(ld,m),q)
  and del3 m mi q = mk_comb(mk_comb(mk_comb(del,m),mi),q) in
  let LD_STEP lbl m q q' prev =
    USE_THEN "ldp" (MP_TAC o SPECL [m; q; q']) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [flow_tac; USE_THEN prev ACCEPT_TAC];
      DISCH_THEN(LABEL_TAC lbl)]
  and DEL_STEP lbl m mi q q' prev =
    USE_THEN "delp" (MP_TAC o SPECL [m; mi; q; q']) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [flow_tac; flow_tac; USE_THEN prev ACCEPT_TAC];
      DISCH_THEN(LABEL_TAC lbl)] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "nz"))) THEN
  X_GEN_TAC `x:cbdtw_ig` THEN DISCH_TAC THEN
  PURE_REWRITE_TAC[arch_left_casimir] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  PURE_REWRITE_TAC[GSYM arch_inf_gl_incl_at] THEN
  ABBREV_TAC
   `ld = \(d:real->complex^2^2) (q:cbdtw_ig->complex) (y:cbdtw_ig).
            if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring (k:A ring))
                               (arch_inf_gl_incl_at k w (d(--(drop t)))) y))
               differentiable (at (lift(&0)))
            then vector_derivative
                  (\t:real^1. q(ring_matrix_mul (infinite_adele_ring k)
                                 (arch_inf_gl_incl_at k w (d(--(drop t)))) y))
                  (at (lift(&0)))
            else Cx(&0)` THEN
  ABBREV_TAC
   `del = \(m:real->complex^2^2) (mi:real->complex^2^2)
           (q:cbdtw_ig->complex) (y:cbdtw_ig).
             Cx(&1 / &2) *
             ((ld:(real->complex^2^2)->(cbdtw_ig->complex)->
                  cbdtw_ig->complex) m q y -
              ii * ld mi q y)` THEN
  SUBGOAL_THEN
   `!(d:real->complex^2^2) (q:cbdtw_ig->complex) (q':cbdtw_ig->complex).
        (!t. (w IN real_infinite_places (k:A ring)
              ==> !i j. real(((d:real->complex^2^2) t)$i$j)) /\
             (d t)$1$1 * (d t)$2$2 - (d t)$1$2 * (d t)$2$1 = Cx(&1)) /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> q' y = q y * (cm:cbdtw_ig->complex) y)
        ==> !y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
                ==> (ld:(real->complex^2^2)->(cbdtw_ig->complex)->
                        cbdtw_ig->complex) d q' y =
                    ld d q y * cm y`
  (LABEL_TAC "ldp") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "ld" THEN
    MATCH_MP_TAC CBD_TWIST_LEFT_DERIV THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SPM_K3_INCL_RGL_C THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "inv" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(m:real->complex^2^2) (mi:real->complex^2^2)
     (q:cbdtw_ig->complex) (q':cbdtw_ig->complex).
        (!t. (w IN real_infinite_places (k:A ring)
              ==> !i j. real(((m:real->complex^2^2) t)$i$j)) /\
             (m t)$1$1 * (m t)$2$2 - (m t)$1$2 * (m t)$2$1 = Cx(&1)) /\
        (!t. (w IN real_infinite_places (k:A ring)
              ==> !i j. real(((mi:real->complex^2^2) t)$i$j)) /\
             (mi t)$1$1 * (mi t)$2$2 - (mi t)$1$2 * (mi t)$2$1 = Cx(&1)) /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> q' y = q y * (cm:cbdtw_ig->complex) y)
        ==> !y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
                ==> (del:(real->complex^2^2)->(real->complex^2^2)->
                         (cbdtw_ig->complex)->cbdtw_ig->complex) m mi q' y =
                    del m mi q y * cm y`
  (LABEL_TAC "delp") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:cbdtw_ig` THEN
    DISCH_TAC THEN EXPAND_TAC "del" THEN
    USE_THEN "ldp" (MP_TAC o SPECL
     [`mi:real->complex^2^2`; `q:cbdtw_ig->complex`;
      `q':cbdtw_ig->complex`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:cbdtw_ig`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ldp" (MP_TAC o SPECL
     [`m:real->complex^2^2`; `q:cbdtw_ig->complex`;
      `q':cbdtw_ig->complex`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:cbdtw_ig`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> (\x:cbdtw_ig.
                if x IN group_carrier
                         (general_linear_group(infinite_adele_ring k))
                then (fa:cbdtw_ig->complex) x * (cm:cbdtw_ig->complex) x
                else fa x) y =
            fa y * cm y`
  (LABEL_TAC "f0") THENL [SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(w:A->real) IN real_infinite_places k` THEN
  ASM_REWRITE_TAC[] THENL
   [LD_STEP "a1" mh fa tw "f0" THEN
    LD_STEP "a2" mf fa tw "f0" THEN
    LD_STEP "b1" mh (ld2 mh fa) (ld2 mh tw) "a1" THEN
    LD_STEP "b2" me (ld2 mf fa) (ld2 mf tw) "a2" THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    DEL_STEP "c1" mhc mih fa tw "f0" THEN
    DEL_STEP "c2" mf mif fa tw "f0" THEN
    DEL_STEP "d1" mhc mih (del3 mhc mih fa) (del3 mhc mih tw) "c1" THEN
    DEL_STEP "d2" me mie (del3 mf mif fa) (del3 mf mif tw) "c2" THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* A factor that is bi-finite of a type stays so after multiplication by a   *)
(* function cm (cut off: the factor itself outside the group) when cm and    *)
(* cm o inverse are invariant under right multiplication by the images of    *)
(* the isometries of determinant 1.                                          *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_ARCH_FACTOR_BI_FINITE_MUL = prove
 (`!(k:A ring) tys (cm:cbdtw_ig->complex) (fa:cbdtw_ig->complex).
        (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
                 x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
                 ==> cm(ring_matrix_mul (infinite_adele_ring k) x
                          (arch_inf_gl_incl_at k w m)) = cm x) /\
        (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
                 x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
                 ==> cm(group_inv (general_linear_group(infinite_adele_ring k))
                          (ring_matrix_mul (infinite_adele_ring k) x
                             (arch_inf_gl_incl_at k w m))) =
                     cm(group_inv
                         (general_linear_group(infinite_adele_ring k)) x)) /\
        is_arch_factor_bi_finite k tys fa
        ==> is_arch_factor_bi_finite k tys
             (\x. if x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                  then fa x * cm x else fa x)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`card:(A->real)->num`;
    `rep:(A->real)->num->num#(complex^2^2->num->num->complex)`;
    `cm:cbdtw_ig->complex`; `fa:cbdtw_ig->complex`] THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_factor_dual_cut_submodule] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2
   (LABEL_TAC "h2") (CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2")))) THEN
  SUBGOAL_THEN
   `!y:cbdtw_ig.
        ~(y IN group_carrier(general_linear_group(infinite_adele_ring k)))
        ==> (fa:cbdtw_ig->complex) y = Cx(&0)`
  ASSUME_TAC THENL
   [USE_THEN "b2" (MP_TAC o REWRITE_RULE
     [arch_factor_cut_submodule; LET_DEF; LET_END_DEF; IN_ELIM_THM]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x:cbdtw_ig.
          if x IN group_carrier(general_linear_group(infinite_adele_ring k))
          then (if group_inv (general_linear_group(infinite_adele_ring k))
                             x IN
                   group_carrier(general_linear_group(infinite_adele_ring k))
                then (fa:cbdtw_ig->complex)
                     (group_inv (general_linear_group(infinite_adele_ring k))
                                x) *
                     (cm:cbdtw_ig->complex)
                     (group_inv (general_linear_group(infinite_adele_ring k))
                                x)
                else fa(group_inv
                         (general_linear_group(infinite_adele_ring k)) x))
          else Cx(&0)) =
      (\x. (\x. if x IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                then fa(group_inv
                         (general_linear_group(infinite_adele_ring k)) x)
                else Cx(&0)) x *
           (\x. cm(group_inv
                    (general_linear_group(infinite_adele_ring k)) x)) x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cbdtw_ig` THEN BETA_TAC THEN
      ASM_CASES_TAC
       `(x:cbdtw_ig) IN
        group_carrier(general_linear_group(infinite_adele_ring k))` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    MATCH_MP_TAC CBD_TWIST_ARCH_FACTOR_CUT_SUBMODULE_MUL THEN
    BETA_TAC THEN CONJ_TAC THENL
     [USE_THEN "h2" ACCEPT_TAC; USE_THEN "b1" ACCEPT_TAC];
    SUBGOAL_THEN
     `(\x:cbdtw_ig.
          if x IN group_carrier(general_linear_group(infinite_adele_ring k))
          then (fa:cbdtw_ig->complex) x * (cm:cbdtw_ig->complex) x
          else fa x) =
      (\x. fa x * cm x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cbdtw_ig` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    MATCH_MP_TAC CBD_TWIST_ARCH_FACTOR_CUT_SUBMODULE_MUL THEN
    CONJ_TAC THENL
     [USE_THEN "h1" ACCEPT_TAC; USE_THEN "b2" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* D12_TWIST_ARCH_FACTOR: the twist of an element of the archimedean algebra *)
(* by x |-> om(det x,1)^n is in the algebra (summand by summand, with the    *)
(* same K-types), it commutes with the left Casimir operators, and it is the *)
(* identity when the field has no real place.                                *)
(* ------------------------------------------------------------------------- *)

let D12_TWIST_ARCH_FACTOR = prove
 (`!(k:A ring) om n fa.
   number_field k /\ finite_order_hecke_character k om /\
   fa IN cbd_arch_algebra k (cbd_ktypes k)
   ==> (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring k))
            then fa x *
                 om(ring_matrix_det (infinite_adele_ring k) x,
                    ring_1(finite_adele_ring(ring_of_integers k))) pow n
            else fa x) IN cbd_arch_algebra k (cbd_ktypes k) /\
       (!w x. w IN infinite_places k /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> arch_left_casimir k w
                    (\x. if x IN group_carrier
                                  (general_linear_group
                                    (infinite_adele_ring k))
                         then fa x *
                              om(ring_matrix_det (infinite_adele_ring k) x,
                                 ring_1(finite_adele_ring
                                         (ring_of_integers k))) pow n
                         else fa x) x =
                  arch_left_casimir k w fa x *
                  om(ring_matrix_det (infinite_adele_ring k) x,
                     ring_1(finite_adele_ring(ring_of_integers k))) pow n) /\
       (real_infinite_places k = {}
        ==> (\x. if x IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                 then fa x *
                      om(ring_matrix_det (infinite_adele_ring k) x,
                         ring_1(finite_adele_ring(ring_of_integers k))) pow n
                 else fa x) = fa)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_character (k:A ring) (om:cbdtw_ad->complex)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  (* the multiplier is not zero on the group *)
  SUBGOAL_THEN
   `!y:cbdtw_ig.
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ~((om:cbdtw_ad->complex)
              (ring_matrix_det (infinite_adele_ring (k:A ring)) y,
               ring_1(finite_adele_ring(ring_of_integers k))) = Cx(&0))`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `y:cbdtw_ig` THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `hecke_character (k:A ring) (om:cbdtw_ad->complex)` THEN
    REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[CBD_TWIST_INF_PAIR];
    ALL_TAC] THEN
  (* right invariance under the isometries of determinant 1 *)
  SUBGOAL_THEN
   `!w m (y:cbdtw_ig).
        w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ring_matrix_mul (infinite_adele_ring k) y
              (arch_inf_gl_incl_at k w m) IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            (om:cbdtw_ad->complex)
            (ring_matrix_det (infinite_adele_ring (k:A ring))
               (ring_matrix_mul (infinite_adele_ring k) y
                  (arch_inf_gl_incl_at k w m)),
             ring_1(finite_adele_ring(ring_of_integers k))) =
            om(ring_matrix_det (infinite_adele_ring k) y,
               ring_1(finite_adele_ring(ring_of_integers k)))`
  (LABEL_TAC "ri") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
      ARCH_INF_GL_INCL_AT_IN_GL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `w:A->real`;
                     `m:complex^2^2`; `y:cbdtw_ig`] CBD_TWIST_OM_INF_INCL) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(m:complex^2^2) IN arch_row_isometry0 (k:A ring) w` THEN
      SIMP_TAC[arch_row_isometry0; IN_ELIM_THM]];
    ALL_TAC] THEN
  (* summands *)
  SUBGOAL_THEN
   `!(fb:cbdtw_ig->complex) chi.
        is_arch_test_factor k fb /\
        is_arch_factor_bi_finite k (arch_type_of_char chi) fb
        ==> is_arch_test_factor k
             (\x. if x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                  then fb x *
                       (\x:cbdtw_ig.
                           (om:cbdtw_ad->complex)
                           (ring_matrix_det (infinite_adele_ring k) x,
                            ring_1(finite_adele_ring(ring_of_integers k)))
                           pow n) x
                  else fb x) /\
            is_arch_factor_bi_finite k (arch_type_of_char chi)
             (\x. if x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                  then fb x *
                       (\x:cbdtw_ig.
                           (om:cbdtw_ad->complex)
                           (ring_matrix_det (infinite_adele_ring k) x,
                            ring_1(finite_adele_ring(ring_of_integers k)))
                           pow n) x
                  else fb x)`
  (LABEL_TAC "sm") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBD_TWIST_ARCH_TEST_FACTOR_MULTIPLIER THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CBD_TWIST_OM_INF_CONTINUOUS THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN BETA_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `x:cbdtw_ig`;
                     `u:cbdtw_ig`] CBD_TWIST_OM_INF_LINE) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `d:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REFL_TAC;
      MATCH_MP_TAC CBD_TWIST_ARCH_FACTOR_BI_FINITE_MUL THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN CONJ_TAC THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "ri" (MP_TAC o SPECL
       [`w:A->real`; `m:complex^2^2`; `x:cbdtw_ig`]) THEN
      (ANTS_TAC THENL
        [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
      ASM_SIMP_TAC[CBD_TWIST_OM_INF_INV]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `(fa:cbdtw_ig->complex) IN
      cbd_arch_algebra (k:A ring) (cbd_ktypes k)` THEN
    REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
      `faj:num->cbdtw_ig->complex`
      (CONJUNCTS_THEN2 (LABEL_TAC "fj") SUBST1_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`m:num`;
      `\(j:num) (x:cbdtw_ig).
          if x IN group_carrier(general_linear_group(infinite_adele_ring k))
          then (faj:num->cbdtw_ig->complex) j x *
               (\x:cbdtw_ig.
                   (om:cbdtw_ad->complex)
                   (ring_matrix_det (infinite_adele_ring (k:A ring)) x,
                    ring_1(finite_adele_ring(ring_of_integers k)))
                   pow n) x
          else faj j x`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "fj" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `chi:(A->real)->complex^2^2->complex` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "sm" (MP_TAC o SPECL
       [`(faj:num->cbdtw_ig->complex) j`;
        `chi:(A->real)->complex^2^2->complex`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cbdtw_ig` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT]];
    MAP_EVERY X_GEN_TAC [`w:A->real`; `x:cbdtw_ig`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`;
      `(\x:cbdtw_ig.
           (om:cbdtw_ad->complex)
           (ring_matrix_det (infinite_adele_ring (k:A ring)) x,
            ring_1(finite_adele_ring(ring_of_integers k))) pow n)`;
      `fa:cbdtw_ig->complex`] CBD_TWIST_LEFT_CASIMIR) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`c:complex^2^2`; `y:cbdtw_ig`] THEN STRIP_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `w:A->real`;
                     `c:complex^2^2`; `y:cbdtw_ig`] CBD_TWIST_OM_INF_INCL) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SPM_K3_INCL_RGL_C THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `ring_matrix complex_ring (c:complex^2^2)`
        ASSUME_TAC THENL
         [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV];
          ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; ring_sub;
                     COMPLEX_RING_CLAUSES; GSYM complex_sub]];
      X_GEN_TAC `y:cbdtw_ig` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_POW_EQ_0]];
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cbdtw_ig` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `x:cbdtw_ig`]
      CBD_TWIST_OM_INF_NO_REAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_RID]]);;

(* ========================================================================= *)
(* PART 5. D12_TWIST_CLASS_SPACE.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The character on a double coset U d U of a subgroup on which it is 1.     *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_OM_DET_DOUBLE_COSET = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) (U:cbdtw_gl->bool) (d:cbdtw_gl)
    (x:cbdtw_gl).
        hecke_character k om /\
        U subgroup_of general_linear_group(adele_ring k) /\
        (!gx. gx IN U ==> om(ring_matrix_det (adele_ring k) gx) = Cx(&1)) /\
        d IN group_carrier(general_linear_group(adele_ring k)) /\
        x IN group_setmul (general_linear_group(adele_ring k))
               (right_coset (general_linear_group(adele_ring k)) U d) U
        ==> x IN group_carrier(general_linear_group(adele_ring k)) /\
            om(ring_matrix_det (adele_ring k) x) =
            om(ring_matrix_det (adele_ring k) d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_setmul; right_coset; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tr")
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:cbdtw_gl` (X_CHOOSE_THEN `u2:cbdtw_gl`
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `u1:cbdtw_gl` (X_CHOOSE_THEN `d':cbdtw_gl`
          STRIP_ASSUME_TAC))
       ASSUME_TAC)
     ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  SUBGOAL_THEN
   `(u1:cbdtw_gl) IN group_carrier(general_linear_group(adele_ring k)) /\
    (u2:cbdtw_gl) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k) (u1:cbdtw_gl) d IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GPSD_GL_MUL; CBD_TWIST_OM_DET_MUL; COMPLEX_MUL_LID;
               COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The constant terms of the twist vanish with those of the function: on the *)
(* unipotent matrices the determinant is 1, so the twist of the integrand is *)
(* the integrand times a constant (on the carrier of the box measure).       *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_CONSTANT_TERM = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) n hm wb (f:cbdtw_gl->complex).
        number_field k /\ hecke_character k om /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
              ==> constant_term (general_linear_group(adele_ring k))
                    (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                   (restrict_measure hm (adelic_box k wb)))
                    (\x. ring_mat2 (ring_1(adele_ring k)) x
                                   (ring_0(adele_ring k))
                                   (ring_1(adele_ring k)))
                    f gx = Cx(&0))
        ==> !gx. gx IN group_carrier(general_linear_group(adele_ring k))
                 ==> constant_term (general_linear_group(adele_ring k))
                       (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                      (restrict_measure hm (adelic_box k wb)))
                       (\x. ring_mat2 (ring_1(adele_ring k)) x
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k)))
                       (\gx. f gx *
                             om(ring_matrix_det (adele_ring k) gx) pow n)
                       gx = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    ASSUME_TAC(el 2 ths) THEN ASSUME_TAC(el 3 ths) THEN
    LABEL_TAC "ct" (el 4 ths)) THEN
  X_GEN_TAC `gx:cbdtw_gl` THEN DISCH_TAC THEN
  USE_THEN "ct" (MP_TAC o SPEC `gx:cbdtw_gl`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[constant_term] THEN DISCH_THEN(LABEL_TAC "zero") THEN
  SUBGOAL_THEN
   `adelic_box (k:A ring) wb IN measure_sets (hm:(cbdtw_ad)measure_space) /\
    &0 < inv(measure_value hm (adelic_box k wb))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
        MATCH_MP HAAR_MEASURE_CARRIER_BOREL_COMPACT) THEN
      MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_INV THEN
      MATCH_MP_TAC ADELIC_BOX_HAAR_MEASURE_POS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral
      (measure_scale (inv(measure_value hm (adelic_box k wb)))
                     (restrict_measure hm (adelic_box k wb)))
      (\q:cbdtw_ad.
          (om:cbdtw_ad->complex) (ring_matrix_det (adele_ring k) gx) pow n *
          (f:cbdtw_gl->complex)
          (group_mul (general_linear_group(adele_ring k))
             (ring_mat2 (ring_1(adele_ring k)) q (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) gx))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; RESTRICT_MEASURE] THEN
    X_GEN_TAC `q:cbdtw_ad` THEN REWRITE_TAC[adelic_box; IN_ELIM_THM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    ASM_SIMP_TAC[CBD_TWIST_OM_DET_UNIPOTENT] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    USE_THEN "zero" SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The set on which the smoothness clause of a cusp form is stated is the    *)
(* finite adelic group.                                                      *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_FINITE_ADELIC_GL_SUBGROUP_ALT = prove
 (`!k:A ring.
        {gx:cbdtw_gl |
           gx IN group_carrier(general_linear_group(adele_ring k)) /\
           ((lambda i j. FST(gx$i$j)):cbdtw_ig) =
           ring_mat2 (ring_1(infinite_adele_ring k))
                     (ring_0(infinite_adele_ring k))
                     (ring_0(infinite_adele_ring k))
                     (ring_1(infinite_adele_ring k))} =
        finite_adelic_gl_subgroup k`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_FINITE_ADELIC_GL_SUBGROUP_FST] THEN
  REWRITE_TAC[ring_matrix_map; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2]);;

(* ------------------------------------------------------------------------- *)
(* The twist of a square integrable function on a slab domain that vanishes  *)
(* off the group is square integrable: the multiplier is continuous, hence   *)
(* measurable, and has absolute value 1 on the group.                        *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_MEASURE_LP = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) n alpha beta s0 (f:cbdtw_gl->complex).
        number_field k /\ finite_order_hecke_character k om /\
        is_slab_fundamental_domain k alpha beta s0 /\
        (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
              ==> f gx = Cx(&0)) /\
        f IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m)
                s0) (&2)
        ==> (\gx. f gx * om(ring_matrix_det (adele_ring k) gx) pow n) IN
            measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m)
                s0) (&2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_lp; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fo")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "z")
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  SUBGOAL_THEN `hecke_character (k:A ring) (om:cbdtw_ad->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(SPEC_ALL MEASURE_MEASURABLE_COMPLEX_MUL_CNJ)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                     `s0:cbdtw_gl->bool`] GPSD_SLAB_DOMAIN_FINITE) THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[MEASURE_FINITE_SUBSET_SETS; SUBSET];
      MP_TAC(ISPECL
       [`k:A ring`;
        `\gx:cbdtw_gl.
            (om:cbdtw_ad->complex) (ring_matrix_det (adele_ring k) gx) pow n`]
       GPSD_CONTINUOUS_MEASURABLE) THEN
      ASM_SIMP_TAC[CBD_TWIST_OM_DET_CONTINUOUS]];
    SUBGOAL_THEN
     `(\x:cbdtw_gl.
          norm((f:cbdtw_gl->complex) x *
               (om:cbdtw_ad->complex) (ring_matrix_det (adele_ring k) x) pow n)
          rpow &2) =
      (\x. norm(f x) rpow &2)`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cbdtw_gl` THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_CASES_TAC
     `(x:cbdtw_gl) IN group_carrier(general_linear_group(adele_ring k))` THENL
     [ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; CBD_TWIST_OM_DET_NORM;
                   REAL_POW_ONE; REAL_MUL_RID];
      USE_THEN "z" (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_LZERO])]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of the twist of a function with an archimedean factor is  *)
(* the twist of the convolution with the twisted factor: on the image of GL2 *)
(* of the infinite adeles the determinant is (det y,1).                      *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_ARCH_CONV = prove
 (`!(k:A ring) (om:cbdtw_ad->complex) n (fa:cbdtw_ig->complex)
    (f:cbdtw_gl->complex) gx.
        number_field k /\ hecke_character k om /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_arch_conv k fa
              (\gx. f gx * om(ring_matrix_det (adele_ring k) gx) pow n) gx =
            om(ring_matrix_det (adele_ring k) gx) pow n *
            cbd_arch_conv k
              (\x. if x IN group_carrier
                            (general_linear_group(infinite_adele_ring k))
                   then fa x *
                        om(ring_matrix_det (infinite_adele_ring k) x,
                           ring_1(finite_adele_ring(ring_of_integers k)))
                        pow n
                   else fa x) f gx`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_arch_conv] THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  MP_TAC(MATCH_MP HAAR_MEASURE_CARRIER_BOREL_COMPACT
   (UNDISCH(ISPEC `k:A ring` SPM_ARCH_HAAR_GL2))) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  X_GEN_TAC `y:cbdtw_ig` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CBD_TWIST_OM_DET_ARCH_EMBEDDING; COMPLEX_POW_MUL] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Membership in a class space unfolded (fifteen clauses, in this order: the *)
(* two on the central character, the bad set, the vanishing off GL2, three   *)
(* for the automorphic function, the constant terms, smoothness, continuity, *)
(* the level, the Hecke operators and the central elements at the good       *)
(* primes, the K-type, the archimedean algebra).                             *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_MEMBER =
  (GEN_REWRITE_CONV RAND_CONV [cbd_class_space] THENC
   REWRITE_CONV[IN_ELIM_THM] THENC
   REWRITE_CONV[production_pins_of; isotypic_cusp_form_at; adelic_cusp_form;
                automorphic_function])
  `(f:cbdtw_gl->complex) IN
   cbd_class_space (k:A ring) s0 xc U s chis ((N,a,b),chi,ac)`;;

(* ------------------------------------------------------------------------- *)
(* D12_TWIST_CLASS_SPACE: the twist of a member of a class space by om o     *)
(* det, for a character om of finite order that is 1 on the determinants of  *)
(* the level, is a member of the class space of the twisted table, and it is *)
(* nonzero with the member. Clause by clause.                                *)
(* ------------------------------------------------------------------------- *)

let D12_TWIST_CLASS_SPACE = prove
 (`!(k:A ring) alpha beta s0 xi U s N a b chi ch om n f.
   number_field k /\ hecke_character k xi /\
   finite_order_hecke_character k om /\
   is_slab_fundamental_domain k alpha beta s0 /\ cbd_level k s U /\
   (!g. g IN U ==> om(ring_matrix_det (adele_ring k) g) = Cx(&1)) /\
   f IN cbd_class_space k s0 xi U s (cbd_ktypes k) ((N,a,b),chi,ch)
   ==> (\g. f g * om(ring_matrix_det (adele_ring k) g) pow n) IN
       cbd_class_space k s0 (\z. xi z * om z pow (2 * n)) U s (cbd_ktypes k)
         ((N,(\P. om(uniformizer_idele k P) pow n * a P),
             (\P. om(uniformizer_idele k P) pow (2 * n) * b P)),
          chi,
          (\fa. ch (\x. if x IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                        then fa x *
                             om(ring_matrix_det (infinite_adele_ring k) x,
                                ring_1(finite_adele_ring(ring_of_integers k)))
                             pow n
                        else fa x))) /\
       (~(f = (\g. Cx(&0)))
        ==> ~((\g. f g * om(ring_matrix_det (adele_ring k) g) pow n) =
              (\g. Cx(&0))))`,
  let om_right_tac =
    MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `gx:cbdtw_gl`;
                   `x:cbdtw_gl`] CBD_TWIST_OM_DET_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "ug" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ou" (MP_TAC o SPEC `x:cbdtw_gl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RID] in
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:cbdtw_gl->bool`;
    `xc:cbdtw_ad->complex`; `U:cbdtw_gl->bool`; `s:(A->bool)->bool`;
    `N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `chi:(A->real)->complex^2^2->complex`;
    `ac:(cbdtw_ig->complex)->complex`; `om:cbdtw_ad->complex`; `n:num`;
    `f:cbdtw_gl->complex`] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "hx" (el 1 ths) THEN
    LABEL_TAC "fo" (el 2 ths) THEN LABEL_TAC "sl" (el 3 ths) THEN
    LABEL_TAC "lev" (el 4 ths) THEN LABEL_TAC "ou" (el 5 ths) THEN
    LABEL_TAC "mem" (el 6 ths)) THEN
  USE_THEN "fo" (LABEL_TAC "ho" o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_order_hecke_character]) THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:cbdtw_ad->complex`; `om:cbdtw_ad->complex`;
                 `2 * n`] HECKE_CHARACTER_TWIST_POW) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "tw")] THEN
  USE_THEN "lev" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] th) in
    LABEL_TAC "usub" (el 0 ths) THEN LABEL_TAC "uop" (el 2 ths)) THEN
  SUBGOAL_THEN
   `!x:cbdtw_gl.
        x IN U
        ==> x IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
  (LABEL_TAC "ug") THENL
   [USE_THEN "usub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  USE_THEN "mem" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [CBD_TWIST_MEMBER] th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i ths))
     ["c1",0; "c2",1; "c3",2; "c4",3; "a1",4; "a2",5; "a3",6; "ct",7;
      "c6",8; "c7",9; "c8",10; "c9",11; "c10",12; "kt",13; "cv",14]) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    (* the twist of a nonzero member is nonzero *)
    REWRITE_TAC[FUN_EQ_THM; CONTRAPOS_THM] THEN
    DISCH_THEN(LABEL_TAC "zero") THEN X_GEN_TAC `gx:cbdtw_gl` THEN
    ASM_CASES_TAC
     `(gx:cbdtw_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    THENL
     [ALL_TAC; USE_THEN "c4" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
    SUBGOAL_THEN
     `~((om:cbdtw_ad->complex)
        (ring_matrix_det (adele_ring (k:A ring)) (gx:cbdtw_gl)) = Cx(&0))`
    ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
      MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `gx:cbdtw_gl`]
        CBD_TWIST_OM_DET_NORM) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "zero" (MP_TAC o
      REWRITE_RULE[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0] o SPEC `gx:cbdtw_gl`) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC (MP_TAC o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[]] THEN
  GEN_REWRITE_TAC I [CBD_TWIST_MEMBER] THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [(* c1: the twisted character is multiplicative on the ideles *)
    REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "tw" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM]) THEN
    DISCH_THEN(fun th -> SIMP_TAC[th]);
    (* c2: it does not vanish on the ideles *)
    REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "tw" (MP_TAC o CONJUNCT1 o
      REWRITE_RULE[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM]) THEN
    DISCH_THEN(fun th -> SIMP_TAC[th]);
    (* c3: the bad set is finite *)
    USE_THEN "c3" ACCEPT_TAC;
    (* c4: zero off GL2 *)
    X_GEN_TAC `gx:cbdtw_gl` THEN DISCH_TAC THEN
    USE_THEN "c4" (MP_TAC o SPEC `gx:cbdtw_gl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO];
    (* a1: invariance under the global points *)
    MAP_EVERY X_GEN_TAC [`c:A^2^2`; `gx:cbdtw_gl`] THEN STRIP_TAC THEN
    USE_THEN "a1" (MP_TAC o SPECL [`c:A^2^2`; `gx:cbdtw_gl`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] GPSD_GLOBAL_POINTS_IN_GL) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `om:cbdtw_ad->complex`;
      `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2):cbdtw_gl`;
      `gx:cbdtw_gl`] CBD_TWIST_OM_DET_MUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `c:A^2^2`]
      CBD_TWIST_OM_DET_GLOBAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LID];
    (* a2: the central character *)
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`z:cbdtw_ad`; `gx:cbdtw_gl`] THEN STRIP_TAC THEN
    USE_THEN "a2" (MP_TAC o SPECL [`z:cbdtw_ad`; `gx:cbdtw_gl`]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `z:cbdtw_ad`;
                   `gx:cbdtw_gl`] CBD_TWIST_OM_DET_SCALAR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    (* a3: square integrable on the slab domain *)
    MP_TAC(ISPECL
     [`k:A ring`; `om:cbdtw_ad->complex`; `n:num`; `alpha:real`;
      `beta:real`; `s0:cbdtw_gl->bool`; `f:cbdtw_gl->complex`]
     CBD_TWIST_MEASURE_LP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    (* ct: the constant terms *)
    MATCH_MP_TAC CBD_TWIST_CONSTANT_TERM THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [CONV_TAC SELECT_CONV THEN MATCH_MP_TAC ADELE_RING_HAAR_EXISTS THEN
      FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC SELECT_CONV THEN MATCH_MP_TAC RING_OF_INTEGERS_FREE THEN
      FIRST_ASSUM ACCEPT_TAC];
    (* c6: smoothness, with the neighbourhood cut by the level *)
    USE_THEN "c6" (X_CHOOSE_THEN `v0:cbdtw_gl->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "v0")))) THEN
    EXISTS_TAC `(v0:cbdtw_gl->bool) INTER U` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[CBD_TWIST_FINITE_ADELIC_GL_SUBGROUP_ALT] THEN
      USE_THEN "uop" ACCEPT_TAC;
      REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN USE_THEN "usub" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`gx:cbdtw_gl`; `x:cbdtw_gl`] THEN
      REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
      USE_THEN "v0" (MP_TAC o SPECL [`gx:cbdtw_gl`; `x:cbdtw_gl`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN om_right_tac];
    (* c7: continuity *)
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN USE_THEN "c7" ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `n:num`]
        CBD_TWIST_OM_DET_CONTINUOUS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
    (* c8: right invariance under the level *)
    MAP_EVERY X_GEN_TAC [`gx:cbdtw_gl`; `x:cbdtw_gl`] THEN STRIP_TAC THEN
    USE_THEN "c8" (MP_TAC o SPECL [`gx:cbdtw_gl`; `x:cbdtw_gl`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN om_right_tac;
    (* c9: the Hecke operators at the good primes, same representatives *)
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    USE_THEN "c9" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `reps:num->cbdtw_gl` (fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "r1" (el 0 ths) THEN LABEL_TAC "r2" (el 1 ths) THEN
      LABEL_TAC "r3" (el 2 ths) THEN LABEL_TAC "r4" (el 3 ths))) THEN
    EXISTS_TAC `reps:num->cbdtw_gl` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "r1" ACCEPT_TAC; USE_THEN "r2" ACCEPT_TAC;
      USE_THEN "r3" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `gx:cbdtw_gl` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_HECKE_GENERATOR_DET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC "hd")] THEN
    SUBGOAL_THEN
     `!i. i IN 0..ideal_norm (ring_of_integers (k:A ring)) P
          ==> (om:cbdtw_ad->complex)
              (ring_matrix_det (adele_ring k)
                 (ring_matrix_mul (adele_ring k) (gx:cbdtw_gl) (reps i))) =
              om(ring_matrix_det (adele_ring k) gx) *
              om(uniformizer_idele k P)`
    (LABEL_TAC "ri") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `om:cbdtw_ad->complex`; `U:cbdtw_gl->bool`;
        `hecke_generator (k:A ring) P`; `(reps:num->cbdtw_gl) i`]
       CBD_TWIST_OM_DET_DOUBLE_COSET) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "r1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "hd" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      MATCH_MP_TAC CBD_TWIST_OM_DET_MUL THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum (0..ideal_norm (ring_of_integers (k:A ring)) P)
           (\i. (f:cbdtw_gl->complex)
                (ring_matrix_mul (adele_ring k) gx (reps i)) *
                ((om:cbdtw_ad->complex) (ring_matrix_det (adele_ring k) gx) *
                 om(uniformizer_idele k P)) pow n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "ri" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    USE_THEN "r4" (MP_TAC o SPEC `gx:cbdtw_gl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_MUL] THEN REWRITE_TAC[COMPLEX_MUL_AC];
    (* c10: the central elements at the good primes *)
    MAP_EVERY X_GEN_TAC [`P:A->bool`; `gx:cbdtw_gl`] THEN STRIP_TAC THEN
    USE_THEN "c10" (MP_TAC o SPECL [`P:A->bool`; `gx:cbdtw_gl`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `om:cbdtw_ad->complex`;
      `ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`;
      `gx:cbdtw_gl`] CBD_TWIST_OM_DET_SCALAR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_HECKE_GENERATOR_DET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    (* kt: the K-type at the infinite places *)
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    USE_THEN "kt" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[has_arch_character_at0] THEN DISCH_THEN(LABEL_TAC "kw") THEN
    MAP_EVERY X_GEN_TAC [`m:complex^2^2`; `gx:cbdtw_gl`] THEN STRIP_TAC THEN
    USE_THEN "kw" (MP_TAC o SPECL [`m:complex^2^2`; `gx:cbdtw_gl`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `w:A->real`;
                   `m:complex^2^2`; `gx:cbdtw_gl`]
      CBD_TWIST_OM_DET_ARCH_INCL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    (* cv: the archimedean algebra acts by the character at the twisted *)
    (* factor                                                           *)
    X_GEN_TAC `fa:cbdtw_ig->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `n:num`;
                   `fa:cbdtw_ig->complex`] D12_TWIST_ARCH_FACTOR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    USE_THEN "cv" (MP_TAC o SPEC
     `\x:cbdtw_ig.
         if x IN group_carrier
                  (general_linear_group(infinite_adele_ring (k:A ring)))
         then (fa:cbdtw_ig->complex) x *
              (om:cbdtw_ad->complex)
              (ring_matrix_det (infinite_adele_ring k) x,
               ring_1(finite_adele_ring(ring_of_integers k))) pow n
         else fa x`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "cvt")] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gx:cbdtw_gl` THEN
    ASM_CASES_TAC
     `(gx:cbdtw_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    THENL
     [MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `n:num`;
                     `fa:cbdtw_ig->complex`; `f:cbdtw_gl->complex`;
                     `gx:cbdtw_gl`] CBD_TWIST_ARCH_CONV) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "cvt" SUBST1_TAC THEN
      REWRITE_TAC[] THEN REWRITE_TAC[COMPLEX_MUL_AC];
      ASM_REWRITE_TAC[cbd_arch_conv] THEN
      USE_THEN "c4" (MP_TAC o SPEC `gx:cbdtw_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]]]);;

(* ========================================================================= *)
(* PART 6. CBD_CUSPIDAL_SCALAR_LAW.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* CBD_CUSPIDAL_SCALAR_LAW: the second eigenvalue of a cuspidal table at a   *)
(* good prime P is N(P) times the value of the central character at the      *)
(* uniformizer. A nonzero member f of a class space of the table has f(z y)  *)
(* = xi(z) f(y) for the scalar matrix of an idele z, and f(z y) = b(P) f(y)  *)
(* / N(P) for z the determinant of the Hecke generator at P, which is the    *)
(* uniformizer idele.                                                        *)
(* ------------------------------------------------------------------------- *)

let CBD_CUSPIDAL_SCALAR_LAW = prove
 (`!(k:A ring) xi chis N a b chi ch.
   number_field k /\ hecke_character k xi /\
   cbd_cuspidal k xi chis ((N,a,b),chi,ch)
   ==> ?t. FINITE t /\
           !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN t)
               ==> b P = Cx(&(ideal_norm (ring_of_integers k) P)) *
                         xi(uniformizer_idele k P)`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `xc:cbdtw_ad->complex`;
    `chis:((A->real)->complex^2^2->complex)->bool`; `N:A->bool`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `chi:(A->real)->complex^2^2->complex`;
    `ac:(cbdtw_ig->complex)->complex`] THEN
  REWRITE_TAC[cbd_cuspidal] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `U:cbdtw_gl->bool`
   (X_CHOOSE_THEN `s:(A->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ne")))) THEN
  MP_TAC(ISPEC `k:A ring` EXISTS_IS_SLAB_FUNDAMENTAL_DOMAIN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `alpha:real` (X_CHOOSE_THEN `beta:real`
   (X_CHOOSE_TAC `s0:cbdtw_gl->bool`))) THEN
  USE_THEN "ne" (MP_TAC o SPECL
   [`alpha:real`; `beta:real`; `s0:cbdtw_gl->bool`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:cbdtw_gl->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "mem")
     (MP_TAC o REWRITE_RULE[FUN_EQ_THM; NOT_FORALL_THM]))) THEN
  DISCH_THEN(X_CHOOSE_TAC `y0:cbdtw_gl`) THEN
  USE_THEN "mem" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [CBD_TWIST_MEMBER] th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i ths))
     ["c3",2; "c4",3; "a2",5; "c10",12]) THEN
  SUBGOAL_THEN
   `(y0:cbdtw_gl) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "c4" (MP_TAC o SPEC `y0:cbdtw_gl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `s:(A->bool)->bool` THEN
  CONJ_TAC THENL [USE_THEN "c3" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `&0 < &(ideal_norm (ring_of_integers (k:A ring)) P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`]
     IDELE_NORM_POS) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      GPSD_HECKE_GENERATOR_DET_NORM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  USE_THEN "a2" (MP_TAC o SPECL
   [`ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`;
    `y0:cbdtw_gl`]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "c10" (MP_TAC o SPECL [`P:A->bool`; `y0:cbdtw_gl`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_HECKE_GENERATOR_DET) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(GEN_ALL(COMPLEX_FIELD
   `~(y = Cx(&0)) /\ ~(c = Cx(&0)) /\ inv c * bp * y = x * y
    ==> bp = c * x`)) THEN
  EXISTS_TAC `(f:cbdtw_gl->complex) y0` THEN
  ASM_REWRITE_TAC[CX_INJ] THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* PART 7. THE MAIN STATEMENTS.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* D12_TWIST: the twisted table is cuspidal on a smaller level on whose      *)
(* determinants the character is 1 (D12_TWIST_LEVEL; GPS_SHRINK of           *)
(* FLT/cbd_gps_domain.ml moves the member to it), it has the Casimir         *)
(* eigenvalue of the given table and, when the field has no real place, the  *)
(* same archimedean character (D12_TWIST_ARCH_FACTOR).                       *)
(* ------------------------------------------------------------------------- *)

let D12_TWIST = prove
 (`!(k:A ring) xi N a b chi ch om n.
     number_field k /\ hecke_character k xi /\ has_modulus k xi (&1) /\
     finite_order_hecke_character k om /\
     cbd_cuspidal k xi (cbd_ktypes k) ((N,a,b),chi,ch)
     ==> hecke_character k (\z. xi z * om z pow (2 * n)) /\
         has_modulus k (\z. xi z * om z pow (2 * n)) (&1) /\
         ?ch'. cbd_cuspidal k (\z. xi z * om z pow (2 * n)) (cbd_ktypes k)
                 ((N,(\P. om(uniformizer_idele k P) pow n * a P),
                     (\P. om(uniformizer_idele k P) pow (2 * n) * b P)),
                  chi,ch') /\
               (!lam. cbd_table_casimir k (cbd_ktypes k) ((N,a,b),chi,ch) lam
                      ==> cbd_table_casimir k (cbd_ktypes k)
                            ((N,(\P. om(uniformizer_idele k P) pow n * a P),
                              (\P. om(uniformizer_idele k P) pow (2 * n) *
                                   b P)),
                             chi,ch') lam) /\
               (real_infinite_places k = {}
                ==> !fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
                         ==> ch' fa = ch fa)`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `xc:cbdtw_ad->complex`; `N:A->bool`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `chi:(A->real)->complex^2^2->complex`;
    `ac:(cbdtw_ig->complex)->complex`; `om:cbdtw_ad->complex`; `n:num`] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "hx" (el 1 ths) THEN
    LABEL_TAC "mod" (el 2 ths) THEN LABEL_TAC "fo" (el 3 ths) THEN
    LABEL_TAC "cusp" (el 4 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:cbdtw_ad->complex`; `om:cbdtw_ad->complex`;
                 `&1`; `n:num`] HECKE_CHARACTER_TWIST_FINITE_ORDER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `\fa:cbdtw_ig->complex.
       (ac:(cbdtw_ig->complex)->complex)
       (\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring (k:A ring)))
            then fa x *
                 (om:cbdtw_ad->complex)
                 (ring_matrix_det (infinite_adele_ring k) x,
                  ring_1(finite_adele_ring(ring_of_integers k))) pow n
            else fa x)` THEN
  REPEAT CONJ_TAC THENL
   [(* the twisted table is cuspidal *)
    USE_THEN "cusp" (MP_TAC o GEN_REWRITE_RULE I [cbd_cuspidal]) THEN
    DISCH_THEN(X_CHOOSE_THEN `U:cbdtw_gl->bool`
     (X_CHOOSE_THEN `s:(A->bool)->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "lev") (LABEL_TAC "ne")))) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:cbdtw_gl->bool`;
                   `om:cbdtw_ad->complex`] D12_TWIST_LEVEL) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:(A->bool)->bool`
     (X_CHOOSE_THEN `U1:cbdtw_gl->bool` (fun th ->
        let ths = CONJUNCTS th in
        LABEL_TAC "lev1" (el 0 ths) THEN LABEL_TAC "u1" (el 1 ths) THEN
        LABEL_TAC "s1" (el 2 ths) THEN LABEL_TAC "ou" (el 3 ths)))) THEN
    REWRITE_TAC[cbd_cuspidal] THEN
    MAP_EVERY EXISTS_TAC [`U1:cbdtw_gl->bool`; `s1:(A->bool)->bool`] THEN
    CONJ_TAC THENL [USE_THEN "lev1" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`alpha:real`; `beta:real`; `s0:cbdtw_gl->bool`] THEN
    DISCH_TAC THEN
    USE_THEN "ne" (MP_TAC o SPECL
     [`alpha:real`; `beta:real`; `s0:cbdtw_gl->bool`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:cbdtw_gl->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC
     `\gx:cbdtw_gl.
         (f:cbdtw_gl->complex) gx *
         (om:cbdtw_ad->complex)
         (ring_matrix_det (adele_ring (k:A ring)) gx) pow n` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:cbdtw_gl->bool`;
      `xc:cbdtw_ad->complex`; `U1:cbdtw_gl->bool`; `s1:(A->bool)->bool`;
      `N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`;
      `chi:(A->real)->complex^2^2->complex`;
      `ac:(cbdtw_ig->complex)->complex`; `om:cbdtw_ad->complex`; `n:num`;
      `f:cbdtw_gl->complex`] D12_TWIST_CLASS_SPACE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; `s0:cbdtw_gl->bool`;
        `xc:cbdtw_ad->complex`; `U:cbdtw_gl->bool`; `s:(A->bool)->bool`;
        `U1:cbdtw_gl->bool`; `s1:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
        `((N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex),
          chi:(A->real)->complex^2^2->complex,
          ac:(cbdtw_ig->complex)->complex)`] GPS_SHRINK) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* the Casimir eigenvalue *)
    X_GEN_TAC `lam:complex` THEN REWRITE_TAC[cbd_table_casimir] THEN
    DISCH_THEN(LABEL_TAC "cas") THEN
    MAP_EVERY X_GEN_TAC [`w:A->real`; `fa:cbdtw_ig->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `n:num`;
                   `fa:cbdtw_ig->complex`] D12_TWIST_ARCH_FACTOR) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lc" o CONJUNCT1)) THEN
    USE_THEN "cas" (MP_TAC o SPECL
     [`w:A->real`;
      `\x:cbdtw_ig.
         if x IN group_carrier
                  (general_linear_group(infinite_adele_ring (k:A ring)))
         then (fa:cbdtw_ig->complex) x *
              (om:cbdtw_ad->complex)
              (ring_matrix_det (infinite_adele_ring k) x,
               ring_1(finite_adele_ring(ring_of_integers k))) pow n
         else fa x`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cbdtw_ig` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lc" (MP_TAC o SPECL [`w:A->real`; `x:cbdtw_ig`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    (* without real places the character is unchanged on the algebra *)
    DISCH_TAC THEN X_GEN_TAC `fa:cbdtw_ig->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `n:num`;
                   `fa:cbdtw_ig->complex`] D12_TWIST_ARCH_FACTOR) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* D12_TWIST_BC: from FORMAL_BASE_CHANGE_TWIST_NORM of                       *)
(* FLT/cbd_twist_bc.ml.                                                      *)
(* ------------------------------------------------------------------------- *)

let D12_TWIST_BC = prove
 (`!(k:A ring) (l:B ring) h sg N a b om n.
     cbd_cyclic_extension (k,l) h sg /\
     finite_order_hecke_character k om /\
     (!z. ring_unit (adele_ring l) z
          ==> om(idelic_norm (k,l) h z) = Cx(&1))
     ==> agrees_away_from_finite l
           (formal_base_change (k,l) h complex_ring
              (N,(\P. om(uniformizer_idele k P) pow n * a P),
                 (\P. om(uniformizer_idele k P) pow (2 * n) * b P)))
           (formal_base_change (k,l) h complex_ring (N,a,b))`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `N:A->bool`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`; `om:cbdtw_ad->complex`;
    `n:num`] THEN
  REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`; `om:cbdtw_ad->complex`; `n:num`]
   FORMAL_BASE_CHANGE_TWIST_NORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* D12_TWIST_XI_POSITIVE: on the ideles with finite part 1 the square of the *)
(* character is 1 (FINITE_ORDER_HECKE_CHARACTER_INFINITE), so the twist by   *)
(* an even power does not change the central character there.                *)
(* ------------------------------------------------------------------------- *)

let D12_TWIST_XI_POSITIVE = prove
 (`!(k:A ring) xi om n.
   number_field k /\ finite_order_hecke_character k om /\
   cbd_xi_positive k xi
   ==> cbd_xi_positive k (\z. xi z * om z pow (2 * n))`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `xc:cbdtw_ad->complex`; `om:cbdtw_ad->complex`; `n:num`] THEN
  REWRITE_TAC[cbd_xi_positive] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pos"))) THEN
  X_GEN_TAC `z:cbdtw_ad` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `om:cbdtw_ad->complex`; `z:cbdtw_ad`]
    FINITE_ORDER_HECKE_CHARACTER_INFINITE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "pos" (MP_TAC o SPEC `z:cbdtw_ad`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE; COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* End of the file: the type abbreviations are removed, the interface and    *)
(* the flag are restored.                                                    *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "cbdtw_ad";;
remove_type_abbrev "cbdtw_gl";;
remove_type_abbrev "cbdtw_fa";;
remove_type_abbrev "cbdtw_ia";;
remove_type_abbrev "cbdtw_ig";;
remove_type_abbrev "cbdtw_lf";;
the_interface := cbd_twist_saved_interface;;
type_invention_error := cbd_twist_saved_tie;;
