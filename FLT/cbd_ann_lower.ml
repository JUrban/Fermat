(* ========================================================================= *)
(* The lower side of the comparison for the annihilator (Langlands-Tunnell): *)
(* the lower companion acts on every class space over k by the scalar of the *)
(* companion over l at the formal lift of the table.                         *)
(*                                                                           *)
(* General lemmas (first three sections):                                    *)
(* SATAKE_POW_COMPOSE: the composition law P_n(P_m(s,e),e^m) = P_(m n)(s,e)  *)
(* of the Satake power sums satake_pow, in any commutative ring (from the    *)
(* product rule SATAKE_POW_ADD_SUB of FLT/cbd_lp_transport.ml).              *)
(* CPRODUCT_UNIONS_IMAGE: a product over a union of pairwise disjoint finite *)
(*   sets.                                                                   *)
(* HECKE_CONVOLUTION_ITLIST_*, HECKE_CONVOLUTION_ITER_REPLICATE: iterated    *)
(*   convolutions along lists in a Hecke algebra.                            *)
(*                                                                           *)
(* The statements of the interface:                                          *)
(* ANN_LOWER_UPPER_ANNIHILATED: the first conjunct of ANN_LOWER_ANNIHILATED  *)
(*   (the companion over l is annihilated by h a).                           *)
(* ANN_LOWER_SCALAR: conv_op k fe v = cbd_comp_scalar l (h a) (formal lift)  *)
(*   * conv_op k f v for the lower companion fe of f and v in any class      *)
(*   space over k.                                                           *)
(* ANN_LOWER_CLASS: the same with the scalar of a table over l that is a     *)
(*   lift of the table of the class (cbd_table_lift).                        *)
(*                                                                           *)
(* Route. The j-th term of the lower companion is a function with a unit     *)
(* factorization whose archimedean factor is the designated partner of the   *)
(* j-th archimedean piece and whose component at a prime p of a is the       *)
(* partner dk of the j-th finite piece above p. (1) dk = fs p convolved with *)
(* power sums of p (ANN_LOWER_PARTNER_FIN, LP_PARTNER_UNIQUE), so a chain of *)
(* pure test functions leads from f to a tensor with these components and    *)
(* the archimedean factor of f, each step multiplying the operator on the    *)
(* class by a power sum of the Satake parameters (STF_PURE_REPLACE,          *)
(* LP_POWER_SUM_SPHERICAL_CLASS). (2) Two functions with the same finite     *)
(* components act on the class proportionally to the values of the           *)
(* character at their archimedean factors (STF_CLASS_ARCH_FACTOR). (3) The   *)
(* values of the character at the partners of the archimedean pieces: the    *)
(* partner of a convolution is the convolution of the partners (LS_K3_CONV,  *)
(* CR_ARCH_PARTNER_CONV), the pieces commute with convolution on both sides  *)
(* (ANN_COMP_PIECES, ANN_ARCH_WAVE_CONVOLUTION), and the operator of a       *)
(* convolution of two level units is the product of the two values           *)
(* (GPS_CLASS_LEVEL_UNIT, STF_CONVOLUTION_CONV_OP, STF_CONV_PURE): so the    *)
(* ratio in cbd_comp_scalar does not depend on the factor. (4) The product   *)
(* over the primes of h a is regrouped over the primes of a, with the        *)
(* composition law at the lifted parameters (residue degree n DIV g,         *)
(* valuation of h a = valuation of a: p is unramified). (5) The sum over the *)
(* terms is taken from the tree (CONV_OP_INTEGRAND_INTEGRABLE,               *)
(* FLT/spectralcuspcosetsum.ml).                                             *)
(*                                                                           *)
(* The file uses LS_K3, LS_K3_CONV (FLT/cbd_split_k3_join.ml).               *)
(* ========================================================================= *)
(* Pruned for this repository: 60 of the 61 theorems of this file are kept.  *)

let cbd_ann_lower_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspcosetsum.ml";;
(* ANN_PLACE_DATUM, ANN_POWER_SUM_CLAUSES, ANN_POWER_SUM_SPHERICAL.          *)
type_invention_error := false;;
needs "FLT/cbd_ann_finite.ml";;
(* ANN_ARCH_WAVE_VALUES, _ACCEPTED, _CONVOLUTION.                            *)
type_invention_error := false;;
needs "FLT/cbd_ann_complex.ml";;
(* ANN_COMP_PIECES (cbd_ann_companion.ml), ANN_COMP_ANNIHILATED              *)
(* (cbd_ann_companion_kernel.ml).                                            *)
type_invention_error := false;;
needs "FLT/cbd_ann_companion.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_companion_kernel.ml";;
(* The files on the trace formula: STF_CLASS_ARCH_FACTOR, STF_PURE_REPLACE,  *)
(* STF_LEVEL_UNIT_PURE, STF_CONVOLUTION_CONV_OP (cbd_stf_testfn.ml),         *)
(* STF_CONV_PURE (cbd_stf_convolution.ml), GPS_CLASS_LEVEL_UNIT              *)
(* (cbd_gps_class.ml).                                                       *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* LP_POWER_SUM_SPHERICAL_CLASS.                                             *)
type_invention_error := false;;
needs "FLT/cbd_lp_class.ml";;
(* The designated partner at the place C over R: CR_ARCH_PARTNER,            *)
(* CR_ARCH_PARTNER_CONV.                                                     *)
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
(* SATAKE_POW_IN_CARRIER, SATAKE_POW_ADD_SUB (the product rule of the Satake *)
(* power sums).                                                              *)
type_invention_error := false;;
needs "FLT/cbd_lp_transport.ml";;
(* The split primes and the designated partners at unramified primes:        *)
(* LS_SPLIT_ISO (cbd_split_tensor.ml), LS_SPHERICAL_CONVOLUTION              *)
(* (cbd_split_corollaries.ml), LP_PARTNER_UNIQUE (cbd_lp_unique.ml),         *)
(* ANN_LOWER_PARTNER_FIN (cbd_lp_partner.ml).                                *)
type_invention_error := false;;
needs "FLT/cbd_split_tensor.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_corollaries.ml";;
type_invention_error := false;;
needs "FLT/cbd_lp_unique.ml";;
type_invention_error := false;;
needs "FLT/cbd_lp_partner.ml";;
(* LS_K3, LS_K3_CONV.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_split_k3_join.ml";;
type_invention_error := true;;

let cbd_ann_lower_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* the free variable of a goal with a given name *)
let cbdann7_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("cbdann7_fv: no free variable "^name);;

(* does a term mention a constant? *)
let cbdann7_has (c:string) (t:term) =
  can (find_term (fun u -> is_const u && fst(dest_const u) = c)) t;;

(* does a term mention a variable with a given name? *)
let cbdann7_mentions (name:string) (t:term) =
  can (find_term (fun u -> is_var u && fst(dest_var u) = name)) t;;

(* ========================================================================= *)
(* The composition law of the Satake power sums in a commutative ring.       *)
(* ========================================================================= *)

(* The composition law: P_n(P_m(a,b), b^m) = P_(m n)(a,b).                   *)

let SATAKE_POW_COMPOSE = prove
 (`!(r:A ring) m n a b.
     a IN ring_carrier r /\ b IN ring_carrier r
     ==> satake_pow r n (satake_pow r m a b) (ring_pow r b m) =
         satake_pow r (m * n) a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q:num. satake_pow r q (satake_pow r m (a:A) b) (ring_pow r b m) =
            satake_pow r (m * q) a b /\
            satake_pow r (q + 1) (satake_pow r m a b) (ring_pow r b m) =
            satake_pow r (m * (q + 1)) a b`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; satake_pow]; ALL_TAC] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  REWRITE_TAC[ADD1; ARITH_RULE `((q:num) + 1) + 1 = q + 2`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[satake_pow] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`; `(m:num) * q + m`; `m:num`]
    SATAKE_POW_ADD_SUB) THEN
  ASM_REWRITE_TAC[LE_ADDR; ADD_SUB] THEN
  SUBGOAL_THEN
   `(m:num) * (q + 1) = m * q + m /\ m * (q + 2) = (m * q + m) + m`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SIMP_TAC[SATAKE_POW_IN_CARRIER]);;

(* ========================================================================= *)
(* A product over a union of pairwise disjoint finite sets (the analogue of  *)
(* CARD_UNIONS_IMAGE).                                                       *)
(* ========================================================================= *)

let CPRODUCT_UNIONS_IMAGE = prove
 (`!(f:K->A->bool) (c:A->complex) s.
        FINITE s /\ (!t. t IN s ==> FINITE(f t)) /\
        (!t u. t IN s /\ u IN s /\ ~(t = u) ==> f t INTER f u = {})
        ==> cproduct (UNIONS(IMAGE f s)) c =
            cproduct s (\i. cproduct (f i) c)`,
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[IMAGE_CLAUSES] THEN
  REWRITE_TAC[UNIONS_0; UNIONS_INSERT; NOT_IN_EMPTY; IN_INSERT] THEN
  REWRITE_TAC[CPRODUCT_CLAUSES] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CPRODUCT_UNION THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_UNIONS; FORALL_IN_IMAGE] THEN
  ASM SET_TAC[]);;

(* ========================================================================= *)
(* Iterated convolutions along lists in the Hecke algebra of a group G with  *)
(* a subgroup u whose unit is a Hecke function.                              *)
(* ========================================================================= *)

let HECKE_CONVOLUTION_ITLIST_IN_HECKE_FUNCTIONS = prove
 (`!(G:A group) u (r0:R ring) (w:N->A->R) ns.
     u subgroup_of G /\
     hecke_indicator G u r0 (group_id G) IN hecke_functions G u r0 /\
     (!n. w n IN hecke_functions G u r0)
     ==> ITLIST (\n z. hecke_convolution G u r0 (w n) z) ns
           (hecke_indicator G u r0 (group_id G)) IN hecke_functions G u r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`ns:N list`,`ns:N list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN
  MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN ASM_REWRITE_TAC[]);;

let HECKE_CONVOLUTION_ITLIST_RIGHT_IN_HECKE_FUNCTIONS = prove
 (`!(G:A group) u (r0:R ring) (w:N->A->R) ns y.
     u subgroup_of G /\ (!n. w n IN hecke_functions G u r0) /\
     y IN hecke_functions G u r0
     ==> ITLIST (\n z. hecke_convolution G u r0 z (w n)) ns y
         IN hecke_functions G u r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`ns:N list`,`ns:N list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN
  MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN ASM_REWRITE_TAC[]);;

let HECKE_CONVOLUTION_ITLIST_LMUL = prove
 (`!(G:A group) u (r0:R ring) (w:N->A->R) ns z.
     u subgroup_of G /\
     hecke_indicator G u r0 (group_id G) IN hecke_functions G u r0 /\
     (!n. w n IN hecke_functions G u r0) /\
     z IN hecke_functions G u r0
     ==> hecke_convolution G u r0
           (ITLIST (\n z. hecke_convolution G u r0 (w n) z) ns
              (hecke_indicator G u r0 (group_id G))) z =
         ITLIST (\n z. hecke_convolution G u r0 (w n) z) ns z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`ns:N list`,`ns:N list`) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST] THEN MATCH_MP_TAC HECKE_CONVOLUTION_LID THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKE_CONVOLUTION_ASSOC THEN
  ASM_SIMP_TAC[HECKE_CONVOLUTION_ITLIST_IN_HECKE_FUNCTIONS]);;

let HECKE_CONVOLUTION_ITER_REPLICATE = prove
 (`!(G:A group) u (r0:R ring) (w:N->A->R) (q:num) m b.
     ITER q (hecke_convolution G u r0 (w m)) b =
     ITLIST (\n z. hecke_convolution G u r0 (w n) z) (REPLICATE q m) b`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; REPLICATE; ITLIST]);;

let HECKE_CONVOLUTION_ITLIST_FLAT = prove
 (`!(G:A group) u (r0:R ring) (w:N->A->R) (q:num) (e:M->N) l.
     u subgroup_of G /\
     hecke_indicator G u r0 (group_id G) IN hecke_functions G u r0 /\
     (!n. w n IN hecke_functions G u r0)
     ==> ITLIST (\i z. hecke_convolution G u r0
                         (ITER q (hecke_convolution G u r0 (w (e i)))
                            (hecke_indicator G u r0 (group_id G))) z)
           l (hecke_indicator G u r0 (group_id G)) =
         ITLIST (\n z. hecke_convolution G u r0 (w n) z)
           (ITLIST (\i acc. APPEND (REPLICATE q (e i)) acc) l [])
           (hecke_indicator G u r0 (group_id G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`l:M list`,`l:M list`) THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; ITLIST_APPEND; HECKE_CONVOLUTION_ITER_REPLICATE] THEN
  MATCH_MP_TAC HECKE_CONVOLUTION_ITLIST_LMUL THEN
  ASM_SIMP_TAC[HECKE_CONVOLUTION_ITLIST_IN_HECKE_FUNCTIONS]);;

let HECKE_CONVOLUTION_ITLIST_REVERSE = prove
 (`!(G:A group) u (r0:R ring) (w:N->A->R) ns y.
     u subgroup_of G /\
     hecke_indicator G u r0 (group_id G) IN hecke_functions G u r0 /\
     (!n. w n IN hecke_functions G u r0) /\
     y IN hecke_functions G u r0
     ==> hecke_convolution G u r0 y
           (ITLIST (\n z. hecke_convolution G u r0 (w n) z) ns
              (hecke_indicator G u r0 (group_id G))) =
         ITLIST (\n z. hecke_convolution G u r0 z (w n)) (REVERSE ns) y`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT DISCH_TAC THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[REVERSE; ITLIST] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HECKE_CONVOLUTION_RID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:A->R` THEN DISCH_TAC THEN
  REWRITE_TAC[REVERSE; ITLIST; ITLIST_APPEND] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `hecke_convolution (G:A group) u (r0:R ring) y ((w:N->A->R) h)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC HECKE_CONVOLUTION_ASSOC THEN
  ASM_SIMP_TAC[HECKE_CONVOLUTION_ITLIST_IN_HECKE_FUNCTIONS]);;

(* ------------------------------------------------------------------------- *)
(* Products along a list, in the form in which cbd_comp_scalar writes them:  *)
(* ITLIST (\n z. c n * z) l (Cx(&1)).                                        *)
(* ------------------------------------------------------------------------- *)

let CBDANN7_PROD_APPEND = prove
 (`!(c:A->complex) l1 l2.
     ITLIST (\n z. c n * z) (APPEND l1 l2) (Cx(&1)) =
     ITLIST (\n z. c n * z) l1 (Cx(&1)) * ITLIST (\n z. c n * z) l2 (Cx(&1))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; ITLIST; COMPLEX_MUL_LID; COMPLEX_MUL_ASSOC]);;

let CBDANN7_PROD_REVERSE = prove
 (`!(c:A->complex) l.
     ITLIST (\n z. c n * z) (REVERSE l) (Cx(&1)) =
     ITLIST (\n z. c n * z) l (Cx(&1))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[REVERSE; ITLIST; CBDANN7_PROD_APPEND; COMPLEX_MUL_RID] THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

let CBDANN7_PROD_REPLICATE = prove
 (`!(c:A->complex) (q:num) x.
     ITLIST (\n z. c n * z) (REPLICATE q x) (Cx(&1)) = c x pow q`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[REPLICATE; ITLIST; complex_pow]);;

let CBDANN7_PROD_POW = prove
 (`!(c:A->complex) (q:num) l.
     ITLIST (\n z. c n * z) l (Cx(&1)) pow q =
     ITLIST (\n z. c n pow q * z) l (Cx(&1))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; COMPLEX_POW_ONE; COMPLEX_POW_MUL]);;

(* The flattened list of the exponents of a composition, each q times.       *)

let CBDANN7_PROD_FLAT = prove
 (`!(c:num->complex) (q:num) (e:num->num) l.
     ITLIST (\n z. c n * z)
       (ITLIST (\i acc. APPEND (REPLICATE q (e i)) acc) l []) (Cx(&1)) =
     ITLIST (\i z. c (e i) pow q * z) l (Cx(&1))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; CBDANN7_PROD_APPEND; CBDANN7_PROD_REPLICATE]);;

(* ========================================================================= *)
(* The first conjunct of ANN_LOWER_ANNIHILATED: the companion over l of the  *)
(* upper function is annihilated by h a (ANN_COMP_ANNIHILATED over l).       *)
(* ========================================================================= *)

let ANN_LOWER_UPPER_ANNIHILATED = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
    pa pf psl fa ff fs ph f ph' fe md.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pf psl fa ff fs ph f ph' fe
     ==> cbd_annihilated l (h a) md ph'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_annihilator_pair; cbd_comparison_levels;
              cbd_cyclic_extension] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `cbd_companion (l:B ring) ((h:A->B) a)
      (cbd_primes_above (k:A ring,l) h s1) ph ph'`
   ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check
      (fun th -> cbdann7_has "cbd_lower_companion" (concl th))) THEN
    REWRITE_TAC[cbd_lower_companion; cbd_companion; cbd_companion_from] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  EVERY_ASSUM(fun th ->
    if cbdann7_has "cbd_annihilator_element" (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[cbd_annihilator_element] th)
    else ALL_TAC) THEN
  W(fun gl -> let v = cbdann7_fv gl in
      MP_TAC(ISPECL [v "l"; mk_comb(v "h",v "a")] ANN_COMP_ANNIHILATED)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  W(fun gl -> let v = cbdann7_fv gl in
      DISCH_THEN(MP_TAC o ISPECL
        [v "Ul";
         `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s`;
         v "Ml"; v "md";
         `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s1`;
         v "ph"; v "ph'"])) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The spherical Hecke algebra at a prime: what the chain of test functions  *)
(* needs (subgroup, unit, associativity, a convolution with 0).              *)
(* ========================================================================= *)

let CBDANN7_LOCAL_INTEGRAL_SUBGROUP = prove
 (`!(k:A ring) (p:A->bool).
     number_field k /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> local_integral_set k p subgroup_of
         general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ANN_PLACE_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC
   `general_linear_group
      (adic_completion_ring (ring_of_integers (k:A ring)) p)
    :((num->A->bool)^2^2)group` THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let CBDANN7_HALF_HECKE = prove
 (`!(G:A group) u (f:A->complex).
     (\x. Cx(&2) * f x) IN hecke_functions G u complex_ring
     ==> f IN hecke_functions G u complex_ring`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV;
              COMPLEX_ENTIRE; COMPLEX_EQ_MUL_LCANCEL; CX_INJ;
              REAL_OF_NUM_EQ; ARITH_EQ]);;

let CBDANN7_UNIT_SPHERICAL = prove
 (`!(k:A ring) (p:A->bool).
     number_field k /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> hecke_indicator
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
           (local_integral_set k p) complex_ring
           (group_id
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p))))
         IN cbd_local_spherical k p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_local_spherical] THEN
  MATCH_MP_TAC CBDANN7_HALF_HECKE THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `0`] ANN_POWER_SUM_SPHERICAL) THEN
  ASM_REWRITE_TAC[cbd_local_spherical] THEN
  REWRITE_TAC[CONJUNCT1(SPEC_ALL ANN_POWER_SUM_CLAUSES)]);;

(* ========================================================================= *)
(* The primes of h a above the primes of a: the fibre of an unramified       *)
(* prime (contraction, valuation, residue degree), and the primes of h a as  *)
(* the disjoint union of the fibres.                                         *)
(* ========================================================================= *)

let CBDANN7_FIBRE_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p Q.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     Q IN prime_fibre (k,l) h p
     ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
         IMAGE h p SUBSET Q /\
         {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q} = p /\
         FINITE(prime_fibre (k,l) h p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ACCEPT_TAC o SYM));;

let CBDANN7_PRIME_FIBRE_NONEMPTY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> ~(prime_fibre (k,l) h p = {})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_CARD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM prime_fibre; CARD_CLAUSES] THEN
  ARITH_TAC);;

let CBDANN7_FIBRE_VALUATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p Q a.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     Q IN prime_fibre (k,l) h p /\
     ramification_index (ring_of_integers k,ring_of_integers l) h Q = 1 /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
     ==> dedekind_valuation (ring_of_integers l,l) I Q (h a) =
         dedekind_valuation (ring_of_integers k,k) I p a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    CBDANN7_FIBRE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `a:A`]
    NUMBER_FIELD_VALUATION_RAMIFICATION_INDEX) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; INT_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

(* The residue degree at an unramified prime of a cyclic extension of prime  *)
(* degree: the degree divided by the number of primes above.                 *)

let CBDANN7_FIBRE_RESIDUE_DEGREE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg p Q.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     (!P. P IN prime_fibre (k,l) h p
          ==> ramification_index
                (ring_of_integers k,ring_of_integers l) h P = 1) /\
     Q IN prime_fibre (k,l) h p
     ==> residue_degree (ring_of_integers k,ring_of_integers l) h Q =
         extension_degree (k,l) h DIV CARD(prime_fibre (k,l) h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k:A ring,l:B ring) h p
        ==> prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P`
  ASSUME_TAC THENL [REWRITE_TAC[prime_fibre; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_CASES_TAC `?w:B->bool. prime_fibre (k:A ring,l:B ring) h p = {w}` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool`) THEN
    UNDISCH_TAC `(Q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p` THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `CARD {w:B->bool} = 1` SUBST1_TAC THENL
     [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; NOT_IN_EMPTY;
               ARITH];
      ALL_TAC] THEN
    REWRITE_TAC[DIV_1] THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers (l:B ring)) w /\
      IMAGE (h:A->B) p SUBSET w /\
      ramification_index (ring_of_integers (k:A ring),ring_of_integers l)
        h w = 1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SING] THEN ASM_MESON_TAC[IN_SING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `w:B->bool`]
      NUMBER_FIELD_RESIDUE_DEGREE_EQ_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[GSYM prime_fibre] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    LS_SPLIT_ISO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o CONJUNCT1) THEN
  SUBGOAL_THEN `~(extension_degree (k:A ring,l:B ring) h = 0)`
  ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_REFL] THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k:A ring,l:B ring) h p
        ==> 1 <= residue_degree
                   (ring_of_integers k,ring_of_integers l) h P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `P:B->bool`] NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[GSYM prime_fibre] THEN
  SUBGOAL_THEN
   `nsum (prime_fibre (k:A ring,l:B ring) h p)
      (\P. ramification_index (ring_of_integers k,ring_of_integers l) h P *
           residue_degree (ring_of_integers k,ring_of_integers l) h P) =
    nsum (prime_fibre (k,l) h p)
      (\P. residue_degree (ring_of_integers k,ring_of_integers l) h P)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `1 <= x /\ ~(1 < x) ==> x = 1`) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\P:B->bool. 1`;
    `\P:B->bool. residue_degree
       (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h P`;
    `prime_fibre (k:A ring,l:B ring) h p`] NSUM_LT) THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; LT_REFL] THEN
  EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[]);;

(* The primes of h a are the primes above the primes of a.                   *)

let CBDANN7_ANN_PRIMES_ABOVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     ~(h a = ring_0 l)
     ==> (!p. p IN cbd_ann_primes k a
              ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
         cbd_ann_primes l (h a) =
         UNIONS (IMAGE (prime_fibre (k,l) h) (cbd_ann_primes k a)) /\
         (!p p'. p IN cbd_ann_primes k a /\ p' IN cbd_ann_primes k a /\
                 ~(p = p')
                 ==> prime_fibre (k,l) h p INTER prime_fibre (k,l) h p' =
                     {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN cbd_ann_primes (k:A ring) a
        ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(a:A) IN {ring_0 k}` THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[UNIONS_IMAGE; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:B->bool` THEN
    REWRITE_TAC[cbd_ann_primes; prime_fibre; IN_ELIM_THM] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC
       `{x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
             (h:A->B) x IN Q}` THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `(h:A->B) a IN {ring_0 l}` THEN
        ASM_REWRITE_TAC[IN_SING];
        SIMP_TAC[]];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`p:A->bool`; `p':A->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] CBDANN7_FIBRE_FACTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p':A->bool`;
                   `Q:B->bool`] CBDANN7_FIBRE_FACTS) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* Class spaces: members are continuous and vanish off GL2 of the adeles;    *)
(* conv_op is additive over finite sums of functions with unit               *)
(* factorizations (from the tree: CONV_OP_INTEGRAND_INTEGRABLE).             *)
(* ========================================================================= *)

let CBDANN7_CLASS_MEMBER = prove
 (`!(k:A ring) s0 xc lev s chis nt ea eb chi cht v.
     v IN cbd_class_space k s0 xc lev s chis ((nt,ea,eb),chi,cht)
     ==> continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) v /\
         (!x. ~(x IN group_carrier(general_linear_group(adele_ring k)))
              ==> v x = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM; production_pins_of;
              isotypic_cusp_form_at] THEN
  SIMP_TAC[]);;

let CBDANN7_UNIT_FACTORIZATION_FACTORIZABLE = prove
 (`!(k:A ring) s1 f fa ffin fs.
     is_unit_factorization k s1 f fa ffin fs /\
     (!x. ~(x IN group_carrier(general_linear_group(adele_ring k)))
          ==> f x = Cx(&0))
     ==> is_factorizable_test_fn k f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_unit_factorization; is_factorizable_test_fn] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`fa:((A->complex)->complex)^2^2->complex`;
    `ffin:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  ASM_REWRITE_TAC[]);;

let CBDANN7_CONV_OP_VSUM = prove
 (`!(k:A ring) (m:num)
    (fj:num->(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    v.
     number_field k /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       v /\
     (!j. j < m ==> is_factorizable_test_fn k (fj j))
     ==> conv_op k (\x. vsum {j | j < m} (\j. fj j x)) v =
         (\x. vsum {j | j < m} (\j. conv_op k (fj j) v x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; conv_op] THEN
  X_GEN_TAC
   `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  REWRITE_TAC[right_convolution] THEN
  SUBGOAL_THEN
   `(\y. v(group_mul (general_linear_group(adele_ring (k:A ring))) x y) *
         vsum {j | j < m} (\j. (fj:num->(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                                  j y)) =
    (\y. vsum {j | j < m}
           (\j. v(group_mul (general_linear_group(adele_ring k)) x y) *
                fj j y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(@mh:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           measure_space.
         haar_measure (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring k) (adele_topology k)) mh)`;
    `\(j:num) y. v(group_mul (general_linear_group(adele_ring (k:A ring)))
                      x y) *
                 (fj:num->(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                   j y`;
    `{j:num | j < m}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONV_OP_INTEGRAND_INTEGRABLE THEN ASM_SIMP_TAC[];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ========================================================================= *)
(* The chain of pure test functions: one power sum at one prime at a time    *)
(* (STF_PURE_REPLACE, LP_POWER_SUM_SPHERICAL_CLASS).                         *)
(* ========================================================================= *)

(* A convolution of spherical functions whose first factor vanishes on the   *)
(* group vanishes (the side condition of STF_PURE_REPLACE).                  *)

let CBDANN7_SPHERICAL_CONV_ZERO = prove
 (`!(k:A ring) (p:A->bool) f1 f2.
     number_field k /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     f1 IN cbd_local_spherical k p /\ f2 IN cbd_local_spherical k p /\
     (!x. x IN group_carrier
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))
          ==> f1 x = Cx(&0))
     ==> !x. hecke_convolution
               (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
               (local_integral_set k p) complex_ring f1 f2 x = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`;
    `f1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
    LS_SPHERICAL_CONVOLUTION) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`;
    `f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
    LS_SPHERICAL_CONVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[cbd_local_convolution] THEN
  X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\y. (f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) y *
         f1(ring_matrix_mul
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (group_inv
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers (k:A ring)) p)))
                y) (x:((num->A->bool)#(num->A->bool)->bool)^2^2))) =
    (\y. Cx(&0))`
  SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `y:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
  ASM_CASES_TAC
   `(y:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
    group_carrier
     (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)))`
  THENL
   [SUBGOAL_THEN
     `ring_matrix_mul
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
        (group_inv
          (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
          y)
        (x:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      group_carrier
       (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) p)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
        GENERAL_LINEAR_GROUP)))] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
    UNDISCH_TAC
     `(f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) IN
      cbd_local_spherical (k:A ring) p` THEN
    REWRITE_TAC[cbd_local_spherical; hecke_functions; IN_ELIM_THM;
                COMPLEX_RING_CLAUSES] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]);;

(* One step: the component at p is convolved with one power sum.             *)

let CBDANN7_CHAIN_STEP = prove
 (`!(k:A ring) alpha beta s0 xc md lev s nt ea eb chi cht s1 p v.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht) /\
     p IN s1 /\ ~(p IN s) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> !(n:num) f fa ffin cs.
           cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
           is_unit_factorization k s1 f fa ffin cs /\
           fa IN cbd_arch_algebra k (cbd_ktypes k) /\
           cs p IN cbd_local_spherical k p
           ==> ?f' ffin'.
                 cbd_pure_test_fn k (cbd_ktypes k) lev s1 f' /\
                 is_unit_factorization k s1 f' fa ffin'
                   (\q. if q = p
                        then hecke_convolution
                               (general_linear_group
                                 (fraction_ring
                                   (adic_completion_ring
                                      (ring_of_integers k) p)))
                               (local_integral_set k p) complex_ring
                               (cs p) (cbd_hecke_power_sum k p n)
                        else cs q) /\
                 hecke_convolution
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p)))
                   (local_integral_set k p) complex_ring
                   (cs p) (cbd_hecke_power_sum k p n)
                 IN cbd_local_spherical k p /\
                 conv_op k f' v =
                 (\x. satake_pow complex_ring n (ea p) (eb p) *
                      conv_op k f v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke_convolution
      (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)))
      (local_integral_set k p) complex_ring
      ((cs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p)
      (cbd_hecke_power_sum k p n)
    IN cbd_local_spherical k p`
  ASSUME_TAC THENL
   [W(fun gl -> let fv = cbdann7_fv gl in
        MP_TAC(ISPECL
         [fv "k"; fv "p"; mk_comb(fv "cs",fv "p");
          list_mk_comb(`cbd_hecke_power_sum:A ring->(A->bool)->num->
             ((num->A->bool)#(num->A->bool)->bool)^2^2->complex`,
             [fv "k"; fv "p"; fv "n"])]
         LS_SPHERICAL_CONVOLUTION)) THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL];
    ALL_TAC] THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "s"; fv "lev"; fv "s1"; fv "f"; fv "fa"; fv "ffin";
        fv "cs"; fv "fa";
        `\q:A->bool.
            if q = p
            then hecke_convolution
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers (k:A ring)) p)))
                   (local_integral_set k p) complex_ring
                   ((cs:(A->bool)->
                        ((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p)
                   (cbd_hecke_power_sum k p n)
            else cs q`]
       STF_PURE_REPLACE)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q:A->bool = p` THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    W(fun gl -> let fv = cbdann7_fv gl in
        MP_TAC(ISPECL
         [fv "k"; fv "p"; mk_comb(fv "cs",fv "p");
          list_mk_comb(`cbd_hecke_power_sum:A ring->(A->bool)->num->
             ((num->A->bool)#(num->A->bool)->bool)^2^2->complex`,
             [fv "k"; fv "p"; fv "n"])]
         CBDANN7_SPHERICAL_CONV_ZERO)) THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f':(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN
     `ffin':((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
     STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`f':(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `ffin':((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
  THEN ASM_REWRITE_TAC[] THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "p"; fv "n"; fv "alpha"; fv "beta"; fv "s0"; fv "xc";
        fv "md"; fv "lev"; fv "s"; fv "nt"; fv "ea"; fv "eb"; fv "chi";
        fv "cht"; fv "s1"; fv "f"; fv "fa"; fv "ffin"; fv "cs"; fv "f'";
        fv "ffin'"; fv "v"]
       LP_POWER_SUM_SPHERICAL_CLASS)) THEN
  ASM_REWRITE_TAC[]);;

(* A list of power sums at one prime.                                        *)

let CBDANN7_CHAIN_PRIME = prove
 (`!(k:A ring) alpha beta s0 xc md lev s nt ea eb chi cht s1 p v.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht) /\
     p IN s1 /\ ~(p IN s) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> !ns f fa ffin cs.
           cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
           is_unit_factorization k s1 f fa ffin cs /\
           fa IN cbd_arch_algebra k (cbd_ktypes k) /\
           cs p IN cbd_local_spherical k p
           ==> ?f' ffin' cs'.
                 cbd_pure_test_fn k (cbd_ktypes k) lev s1 f' /\
                 is_unit_factorization k s1 f' fa ffin' cs' /\
                 (!q. cs' q =
                      if q = p
                      then ITLIST
                             (\n y. hecke_convolution
                                      (general_linear_group
                                        (fraction_ring
                                          (adic_completion_ring
                                             (ring_of_integers k) p)))
                                      (local_integral_set k p) complex_ring
                                      y (cbd_hecke_power_sum k p n))
                             ns (cs p)
                      else cs q) /\
                 conv_op k f' v =
                 (\x. ITLIST (\n z. satake_pow complex_ring n (ea p) (eb p) *
                                    z) ns (Cx(&1)) *
                      conv_op k f v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md"; fv "lev";
        fv "s"; fv "nt"; fv "ea"; fv "eb"; fv "chi"; fv "cht"; fv "s1";
        fv "p"; fv "v"] CBDANN7_CHAIN_STEP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "step") THEN
  SUBGOAL_THEN
   `!ns (y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
        y IN cbd_local_spherical (k:A ring) p
        ==> ITLIST
              (\n y. hecke_convolution
                       (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p)))
                       (local_integral_set k p) complex_ring
                       y (cbd_hecke_power_sum k p n))
              ns y IN cbd_local_spherical k p`
  (LABEL_TAC "clo") THENL
   [REWRITE_TAC[cbd_local_spherical] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HECKE_CONVOLUTION_ITLIST_RIGHT_IN_HECKE_FUNCTIONS THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM cbd_local_spherical] THEN
    ASM_SIMP_TAC[CBDANN7_LOCAL_INTEGRAL_SUBGROUP; ANN_POWER_SUM_SPHERICAL];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    W(fun gl -> let fv = cbdann7_fv gl in
        MAP_EVERY EXISTS_TAC [fv "f"; fv "ffin"; fv "cs"]) THEN
    ASM_REWRITE_TAC[ITLIST; COMPLEX_MUL_LID; ETA_AX] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      FIRST_X_ASSUM(MP_TAC o SPECL [fv "f"; fv "fa"; fv "ffin"; fv "cs"])) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f1:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN
     `ffin1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
     (X_CHOOSE_THEN
       `cs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
       (fun th ->
          let pf,th1 = CONJ_PAIR th in
          let fac,th2 = CONJ_PAIR th1 in
          let c1,r1 = CONJ_PAIR th2 in
          ASSUME_TAC pf THEN ASSUME_TAC fac THEN
          SUBGOAL_THEN
           `(cs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                 complex) p IN cbd_local_spherical (k:A ring) p`
          ASSUME_TAC THENL
           [REWRITE_TAC[c1] THEN USE_THEN "clo" MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          W(fun gl -> let fv = cbdann7_fv gl in
              REMOVE_THEN "step" (MP_TAC o SPECL
               [fv "h"; fv "f1"; fv "fa"; fv "ffin1"; fv "cs1"])) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN
           `f':(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
               complex`
           (X_CHOOSE_THEN
             `ffin':((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
                    complex`
             STRIP_ASSUME_TAC)) THEN
          MAP_EVERY EXISTS_TAC
           [`f':(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
               complex`;
            `ffin':((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
                   complex`;
            `\q:A->bool.
                if q = p
                then hecke_convolution
                       (general_linear_group
                         (fraction_ring
                           (adic_completion_ring
                              (ring_of_integers (k:A ring)) p)))
                       (local_integral_set k p) complex_ring
                       ((cs1:(A->bool)->
                             ((num->A->bool)#(num->A->bool)->bool)^2^2->
                             complex) p)
                       (cbd_hecke_power_sum k p h)
                else cs1 q`] THEN
          ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [X_GEN_TAC `q:A->bool` THEN REWRITE_TAC[c1; ITLIST] THEN
            COND_CASES_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[r1; ITLIST; COMPLEX_MUL_ASSOC]])))));;

(* Lists of power sums at the primes of a finite set.                        *)

let CBDANN7_CHAIN_SET = prove
 (`!(k:A ring) alpha beta s0 xc md lev s nt ea eb chi cht s1 v.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht)
     ==> !t. FINITE t
             ==> !(ws:(A->bool)->num list) f fa ffin cs.
                   cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
                   is_unit_factorization k s1 f fa ffin cs /\
                   fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                   (!p. p IN t
                        ==> p IN s1 /\ ~(p IN s) /\
                            prime_ideal (ring_of_integers k) p /\
                            ~(p = {ring_0 k}) /\
                            cs p IN cbd_local_spherical k p)
                   ==> ?f' ffin' cs'.
                         cbd_pure_test_fn k (cbd_ktypes k) lev s1 f' /\
                         is_unit_factorization k s1 f' fa ffin' cs' /\
                         (!q. cs' q =
                              if q IN t
                              then ITLIST
                                     (\n y. hecke_convolution
                                              (general_linear_group
                                                (fraction_ring
                                                  (adic_completion_ring
                                                     (ring_of_integers k) q)))
                                              (local_integral_set k q)
                                              complex_ring
                                              y (cbd_hecke_power_sum k q n))
                                     (ws q) (cs q)
                              else cs q) /\
                         conv_op k f' v =
                         (\x. cproduct t
                                (\q. ITLIST
                                       (\n z. satake_pow complex_ring n
                                                (ea q) (eb q) * z)
                                       (ws q) (Cx(&1))) *
                              conv_op k f v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    W(fun gl -> let fv = cbdann7_fv gl in
        MAP_EVERY EXISTS_TAC [fv "f"; fv "ffin"; fv "cs"]) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES; COMPLEX_MUL_LID; ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p0:A->bool`; `t0:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      REMOVE_THEN "ih" (MP_TAC o SPECL
        [fv "ws"; fv "f"; fv "fa"; fv "ffin"; fv "cs"])) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p0:A->bool` o check (fun th ->
    is_forall(concl th) && cbdann7_has "cbd_local_spherical" (concl th))) THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f1:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN
     `ffin1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
     (X_CHOOSE_THEN
       `cs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
       (fun th ->
          let pf,th1 = CONJ_PAIR th in
          let fac,th2 = CONJ_PAIR th1 in
          let c1,r1 = CONJ_PAIR th2 in
          ASSUME_TAC pf THEN ASSUME_TAC fac THEN
          SUBGOAL_THEN
           `(cs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                 complex) p0 IN cbd_local_spherical (k:A ring) p0`
          ASSUME_TAC THENL
           [REWRITE_TAC[c1] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          W(fun gl -> let fv = cbdann7_fv gl in
              MP_TAC(ISPECL
               [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md";
                fv "lev"; fv "s"; fv "nt"; fv "ea"; fv "eb"; fv "chi";
                fv "cht"; fv "s1"; fv "p0"; fv "v"] CBDANN7_CHAIN_PRIME)) THEN
          ASM_REWRITE_TAC[] THEN
          W(fun gl -> let fv = cbdann7_fv gl in
              DISCH_THEN(MP_TAC o SPECL
               [mk_comb(fv "ws",fv "p0"); fv "f1"; fv "fa"; fv "ffin1";
                fv "cs1"])) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN
           `f':(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
               complex`
           (X_CHOOSE_THEN
             `ffin':((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
                    complex`
             (X_CHOOSE_THEN
               `cs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                    complex`
               (fun th' ->
                  let pf',th1' = CONJ_PAIR th' in
                  let fac',th2' = CONJ_PAIR th1' in
                  let c2,r2 = CONJ_PAIR th2' in
                  MAP_EVERY EXISTS_TAC
                   [`f':(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                        ->complex`;
                    `ffin':((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                           ^2^2->complex`;
                    `cs':(A->bool)->
                         ((num->A->bool)#(num->A->bool)->bool)^2^2->
                         complex`] THEN
                  REWRITE_TAC[pf'; fac'] THEN CONJ_TAC THENL
                   [X_GEN_TAC `q:A->bool` THEN
                    REWRITE_TAC[c2; c1; IN_INSERT] THEN
                    ASM_CASES_TAC `q:A->bool = p0` THEN ASM_REWRITE_TAC[];
                    REWRITE_TAC[r2; r1] THEN
                    ASM_SIMP_TAC[CPRODUCT_CLAUSES;
                                 COMPLEX_MUL_ASSOC]])))))))));;

(* ========================================================================= *)
(* The archimedean pieces: folds of the wave operator over a list of         *)
(* places (values, acceptance, convolution in the second argument).          *)
(* ========================================================================= *)

let CBDANN7_WAVE_FOLD_VALUES = prove
 (`!(k:A ring) (c:(A->real)->real) (r:(A->real)->real) ws.
     number_field k /\ real_infinite_places k = {} /\
     (!v. MEM v ws ==> v IN infinite_places k)
     ==> !fa fb.
           (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
                ==> fa x = fb x)
           ==> !x. x IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> ITLIST (\v fb. cbd_arch_wave k v (c v) (r v) fb) ws fa
                         x =
                       ITLIST (\v fb. cbd_arch_wave k v (c v) (r v) fb) ws fb
                         x`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; MEM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST; MEM] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MATCH_MP_TAC ANN_ARCH_WAVE_VALUES THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDANN7_WAVE_FOLD_CONV = prove
 (`!(k:A ring) (c:(A->real)->real) (r:(A->real)->real) ws.
     number_field k /\ real_infinite_places k = {} /\
     (!v. MEM v ws ==> v IN infinite_places k /\ &0 < r v)
     ==> !fa fb.
           fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k
           ==> ITLIST (\v fb. cbd_arch_wave k v (c v) (r v) fb) ws fb
               IN cbd_arch_accepted k /\
               !x. x IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> ITLIST (\v fb. cbd_arch_wave k v (c v) (r v) fb) ws
                         (cbd_arch_convolution k fa fb) x =
                       cbd_arch_convolution k fa
                         (ITLIST (\v fb. cbd_arch_wave k v (c v) (r v) fb)
                            ws fb) x`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; MEM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST; MEM] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`fa:((A->complex)->complex)^2^2->complex`;
    `fb:((A->complex)->complex)^2^2->complex`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->real) IN infinite_places k /\ &0 < (r:(A->real)->real) h`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ANN_ARCH_WAVE_ACCEPTED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `cbd_arch_wave (k:A ring) h ((c:(A->real)->real) h)
      ((r:(A->real)->real) h)
      (cbd_arch_convolution k fa
         (ITLIST (\v fb. cbd_arch_wave k v (c v) (r v) fb) t fb)) x` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL
     [`k:A ring`; `h:A->real`; `(c:(A->real)->real) h`;
      `(r:(A->real)->real) h`;
      `ITLIST (\v fb. cbd_arch_wave (k:A ring) v ((c:(A->real)->real) v)
                        ((r:(A->real)->real) v) fb) t
         (cbd_arch_convolution k fa fb)`;
      `cbd_arch_convolution (k:A ring) fa
         (ITLIST (\v fb. cbd_arch_wave k v ((c:(A->real)->real) v)
                           ((r:(A->real)->real) v) fb) t fb)`]
     ANN_ARCH_WAVE_VALUES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NOT_IN_EMPTY];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(SPECL
     [`k:A ring`; `h:A->real`; `(c:(A->real)->real) h`;
      `(r:(A->real)->real) h`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `ITLIST (\v fb. cbd_arch_wave (k:A ring) v ((c:(A->real)->real) v)
                        ((r:(A->real)->real) v) fb) t
         (fb:((A->complex)->complex)^2^2->complex)`;
      `x:((A->complex)->complex)^2^2`]
     ANN_ARCH_WAVE_CONVOLUTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]);;

(* The archimedean piece of a part i, and the composite along a composition. *)

let CBDANN7_COMP_WAVE_FACTS = prove
 (`!(k:A ring) a (i:num).
     number_field k /\ real_infinite_places k = {} /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
     ==> (!fa fb.
            (!x. x IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
                 ==> fa x = fb x)
            ==> !x. x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                    ==> cbd_comp_wave k a i fa x = cbd_comp_wave k a i fb x) /\
         (!fa fb.
            fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k
            ==> cbd_comp_wave k a i fb IN cbd_arch_accepted k /\
                !x. x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                    ==> cbd_comp_wave k a i (cbd_arch_convolution k fa fb) x =
                        cbd_arch_convolution k fa (cbd_comp_wave k a i fb) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_comp_wave] THEN
  SUBGOAL_THEN
   `!v. MEM v (list_of_set (infinite_places (k:A ring)))
        ==> v IN infinite_places k /\ &0 < inv(sqrt(v (a:A))) pow i`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEM_LIST_OF_SET; FINITE_INFINITE_PLACES] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_INV THEN
    MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC INFINITE_PLACES_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `\v:A->real. &i * log(v (a:A))`;
      `\v:A->real. inv(sqrt(v (a:A))) pow i`;
      `list_of_set (infinite_places (k:A ring))`]
     CBDANN7_WAVE_FOLD_VALUES) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL
     [`k:A ring`; `\v:A->real. &i * log(v (a:A))`;
      `\v:A->real. inv(sqrt(v (a:A))) pow i`;
      `list_of_set (infinite_places (k:A ring))`]
     CBDANN7_WAVE_FOLD_CONV) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

let CBDANN7_COMP_FOLD = prove
 (`!(k:A ring) a.
     number_field k /\ real_infinite_places k = {} /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
     ==> !(l:num list) fa fb.
           fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k
           ==> ITLIST (\i fb. cbd_comp_wave k a i fb) l fb
               IN cbd_arch_accepted k /\
               !x. x IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> ITLIST (\i fb. cbd_comp_wave k a i fb) l
                         (cbd_arch_convolution k fa fb) x =
                       cbd_arch_convolution k fa
                         (ITLIST (\i fb. cbd_comp_wave k a i fb) l fb) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`fa:((A->complex)->complex)^2^2->complex`;
    `fb:((A->complex)->complex)^2^2->complex`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`; `h:num`] CBDANN7_COMP_WAVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "val") (LABEL_TAC "cnv")) THEN
  REMOVE_THEN "cnv" (MP_TAC o SPECL
   [`fa:((A->complex)->complex)^2^2->complex`;
    `ITLIST (\i fb. cbd_comp_wave (k:A ring) a i fb) t
       (fb:((A->complex)->complex)^2^2->complex)`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `cbd_comp_wave (k:A ring) a h
      (cbd_arch_convolution k fa
         (ITLIST (\i fb. cbd_comp_wave k a i fb) t fb)) x` THEN
  CONJ_TAC THENL
   [USE_THEN "val" (MP_TAC o SPECL
     [`ITLIST (\i fb. cbd_comp_wave (k:A ring) a i fb) t
         (cbd_arch_convolution k fa fb)`;
      `cbd_arch_convolution (k:A ring) fa
         (ITLIST (\i fb. cbd_comp_wave k a i fb) t fb)`]) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The j-th archimedean piece commutes with convolution in the second        *)
(* argument (the first argument is the fifth clause of ANN_COMP_PIECES).     *)

let CBDANN7_COMP_ARCH_CONV_RIGHT = prove
 (`!(k:A ring) a.
     number_field k /\ real_infinite_places k = {} /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
     ==> !(j:num) fa fb x.
           fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
           x IN group_carrier(general_linear_group(infinite_adele_ring k))
           ==> cbd_arch_convolution k fa (cbd_comp_arch k a j fb) x =
               cbd_comp_arch k a j (cbd_arch_convolution k fa fb) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`] CBDANN7_COMP_FOLD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`EL j (cbd_comp_list (k:A ring) a)`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fb:((A->complex)->complex)^2^2->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cbd_comp_arch] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[cbd_arch_convolution] THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `(a:complex) * c * w = c * a * w`] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

(* The archimedean part of an element of GL2 of the adeles (the local lemma  *)
(* fst_gl of ADELE_GL2_IWASAWA, FLT/automorphic.ml).                         *)

let CBDANN7_ADELE_GL2_FST = prove
 (`!(k:A ring)
    (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N).
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> ring_matrix_map FST x IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`infinite_adele_ring(k:A ring)`;
                 `finite_adele_ring(ring_of_integers(k:A ring))`]
                RING_HOMOMORPHISM_FST) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
  REWRITE_TAC[GSYM adele_ring; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

(* A function with a unit factorization is determined on GL2 of the adeles   *)
(* by its components and by the values of its archimedean factor on GL2.     *)

let CBDANN7_UNIT_FACTORIZATION_UNIQUE = prove
 (`!(k:A ring) s f1 fa1 ff1 f2 fa2 ff2 fs.
     is_unit_factorization k s f1 fa1 ff1 fs /\
     is_unit_factorization k s f2 fa2 ff2 fs /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa1 x = fa2 x)
     ==> !x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> f1 x = f2 x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN STRIP_TAC THEN
  X_GEN_TAC
   `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    ADELICGL2_SND_GL) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    CBDANN7_ADELE_GL2_FST) THEN
  ASM_REWRITE_TAC[ring_matrix_map] THEN REPEAT DISCH_TAC THEN
  BINOP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN s)
        ==> (lambda i j.
               (((lambda i j. SND((x:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                    $i$j)):((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                           ^2^2)$i$j) p) IN local_integral_set k p`
  THENL
   [ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `(ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex)
        (lambda i j. SND((x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)) =
      Cx(&0) /\
      (ff2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex)
        (lambda i j. SND(x$i$j)) = Cx(&0)`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; GSYM CONJ_ASSOC] THEN
    TRY(MESON_TAC[])]);;

(* ========================================================================= *)
(* The character of the archimedean algebra on a class: two pairs of factors *)
(* with the same convolution have the same product of values (level units:   *)
(* GPS_CLASS_LEVEL_UNIT, STF_LEVEL_UNIT_PURE, STF_CONV_PURE,                 *)
(* STF_CONVOLUTION_CONV_OP). No exact multiplicativity is needed.            *)
(* ========================================================================= *)

let CBDANN7_CONV_OP_CMUL = prove
 (`!(k:A ring) f
    (w:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) a.
     conv_op k f (\x. a * w x) = (\x. a * conv_op k f w x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; conv_op; right_convolution] THEN
  X_GEN_TAC
   `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

let CBDANN7_LEVEL_UNIT_PAIR = prove
 (`!(k:A ring) s0 xc lev s nt ea eb chi cht v.
     number_field k /\ cbd_level k s lev /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht)
     ==> ?c c0.
           &0 < c /\
           !fa fb.
              fa IN cbd_arch_algebra k (cbd_ktypes k) /\
              fb IN cbd_arch_algebra k (cbd_ktypes k)
              ==> conv_op k
                    (cbd_convolution k (cbd_level_unit k lev fa)
                                       (cbd_level_unit k lev fb)) v =
                  (\x. (Cx c * cht fb) * (Cx c * cht fa * v x)) /\
                  ?ffw. is_unit_factorization k s
                          (cbd_convolution k (cbd_level_unit k lev fa)
                                             (cbd_level_unit k lev fb))
                          (\x. Cx c0 * cbd_arch_convolution k fa fb x) ffw
                          (\p. cbd_local_convolution k p
                                 (\x. if x IN IMAGE (local_at k p) lev
                                      then Cx(&1) else Cx(&0))
                                 (\x. if x IN IMAGE (local_at k p) lev
                                      then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "s0"; fv "xc"; fv "lev"; fv "s";
        `cbd_ktypes (k:A ring)`; fv "nt"; fv "ea"; fv "eb"; fv "chi";
        fv "cht"; fv "v"] CBDANN7_CLASS_MEMBER)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL [fv "k"; fv "s"; fv "lev"] GPS_CLASS_LEVEL_UNIT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lu"))) THEN
  MP_TAC(ISPEC `k:A ring` STF_CONV_PURE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cp"))) THEN
  MAP_EVERY EXISTS_TAC [`c:real`; `c0:real`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`fa:((A->complex)->complex)^2^2->complex`;
    `fb:((A->complex)->complex)^2^2->complex`] THEN
  STRIP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL [fv "k"; fv "s"; fv "lev"; fv "fb"]
               STF_LEVEL_UNIT_PURE) THEN
      MP_TAC(ISPECL [fv "k"; fv "s"; fv "lev"; fv "fa"]
               STF_LEVEL_UNIT_PURE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC
      `ffa:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`))
  THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC
      `ffb:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`))
  THEN
  CONJ_TAC THENL
   [W(fun gl -> let fv = cbdann7_fv gl in
        MP_TAC(ISPECL
         [fv "k";
          `cbd_level_unit (k:A ring) lev
             (fa:((A->complex)->complex)^2^2->complex)`;
          `cbd_level_unit (k:A ring) lev
             (fb:((A->complex)->complex)^2^2->complex)`;
          fv "v"] STF_CONVOLUTION_CONV_OP)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[cbd_pure_test_fn]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    W(fun gl -> let fv = cbdann7_fv gl in
        REMOVE_THEN "lu" (fun th ->
          MP_TAC(SPECL
           [fv "s0"; fv "xc";
            `(nt:A->bool,ea:(A->bool)->complex,eb:(A->bool)->complex)`;
            fv "chi"; fv "cht"; fv "fa"; fv "v"] th) THEN
          MP_TAC(SPECL
           [fv "s0"; fv "xc";
            `(nt:A->bool,ea:(A->bool)->complex,eb:(A->bool)->complex)`;
            fv "chi"; fv "cht"; fv "fb"; fv "v"] th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; CBDANN7_CONV_OP_CMUL] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    W(fun gl -> let fv = cbdann7_fv gl in
        REMOVE_THEN "cp" (MP_TAC o SPECL
         [fv "s";
          `cbd_level_unit (k:A ring) lev
             (fa:((A->complex)->complex)^2^2->complex)`;
          fv "fa"; fv "ffa";
          `\(p:A->bool) (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
              if x IN IMAGE (local_at (k:A ring) p) lev
              then Cx(&1) else Cx(&0)`;
          `cbd_level_unit (k:A ring) lev
             (fb:((A->complex)->complex)^2^2->complex)`;
          fv "fb"; fv "ffb";
          `\(p:A->bool) (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
              if x IN IMAGE (local_at (k:A ring) p) lev
              then Cx(&1) else Cx(&0)`])) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `cbd_level (k:A ring) s lev` THEN
      REWRITE_TAC[cbd_level] THEN SIMP_TAC[];
      REWRITE_TAC[]]]);;

let CBDANN7_CLASS_ARCH_PRODUCT = prove
 (`!(k:A ring) s0 xc lev s nt ea eb chi cht v fa1 fb1 fa2 fb2.
     number_field k /\ cbd_level k s lev /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht) /\
     ~(v = (\x. Cx(&0))) /\
     fa1 IN cbd_arch_algebra k (cbd_ktypes k) /\
     fb1 IN cbd_arch_algebra k (cbd_ktypes k) /\
     fa2 IN cbd_arch_algebra k (cbd_ktypes k) /\
     fb2 IN cbd_arch_algebra k (cbd_ktypes k) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> cbd_arch_convolution k fa1 fb1 x =
              cbd_arch_convolution k fa2 fb2 x)
     ==> cht fa1 * cht fb1 = cht fa2 * cht fb2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "s0"; fv "xc"; fv "lev"; fv "s"; fv "nt"; fv "ea";
        fv "eb"; fv "chi"; fv "cht"; fv "v"] CBDANN7_LEVEL_UNIT_PAIR)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `c0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "key")))) THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      REMOVE_THEN "key" (fun th ->
        MP_TAC(SPECL [fv "fa2"; fv "fb2"] th) THEN
        MP_TAC(SPECL [fv "fa1"; fv "fb1"] th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1")
    (X_CHOOSE_THEN
      `ffw1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
      (LABEL_TAC "f1"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e2")
    (X_CHOOSE_THEN
      `ffw2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
      (LABEL_TAC "f2"))) THEN
  SUBGOAL_THEN
   `cbd_convolution (k:A ring) (cbd_level_unit k lev fa1)
                    (cbd_level_unit k lev fb1) =
    cbd_convolution k (cbd_level_unit k lev fa2) (cbd_level_unit k lev fb2)`
  (LABEL_TAC "ww") THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC
     `x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    ASM_CASES_TAC
     `(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    THENL
     [USE_THEN "f1" (fun t1 -> USE_THEN "f2" (fun t2 ->
        let a1 = snd(strip_comb(concl t1))
        and a2 = snd(strip_comb(concl t2)) in
        MP_TAC(ISPECL
         [el 0 a1; el 1 a1; el 2 a1; el 3 a1; el 4 a1;
          el 2 a2; el 3 a2; el 4 a2; el 5 a1]
         CBDANN7_UNIT_FACTORIZATION_UNIQUE))) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[cbd_convolution]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~((v:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) =
      (\x. Cx(&0)))` THEN
  REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `x0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  REMOVE_THEN "e1" MP_TAC THEN REMOVE_THEN "ww" SUBST1_TAC THEN
  REMOVE_THEN "e2" SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM
   `x0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(Cx c = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  UNDISCH_TAC
   `~((v:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      x0 = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* The designated partner at infinity, for both kinds of extensions (split:  *)
(* LS_K3, LS_K3_CONV; C over R: CR_ARCH_PARTNER, CR_ARCH_PARTNER_CONV).      *)
(* ========================================================================= *)

let CBDANN7_PARTNER = prove
 (`!(k:A ring) (l:B ring) h sg.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h
     ==> (!pb. pb IN cbd_arch_accepted l
               ==> cbd_arch_partner (k,l) h sg (cbd_ktypes k) pb
                     (if real_infinite_places k = {}
                      then cbd_split_arch_partner (k,l) h sg pb
                      else cbd_real_arch_partner (k,l) h sg pb) /\
                   (if real_infinite_places k = {}
                    then cbd_split_arch_partner (k,l) h sg pb
                    else cbd_real_arch_partner (k,l) h sg pb) IN
                   cbd_arch_algebra k (cbd_ktypes k)) /\
         (!pb1 pb2.
               pb1 IN cbd_arch_accepted l /\ pb2 IN cbd_arch_accepted l
               ==> (if real_infinite_places k = {}
                    then cbd_split_arch_partner (k,l) h sg
                           (cbd_arch_convolution l pb1 pb2)
                    else cbd_real_arch_partner (k,l) h sg
                           (cbd_arch_convolution l pb1 pb2)) =
                   cbd_arch_convolution k
                     (if real_infinite_places k = {}
                      then cbd_split_arch_partner (k,l) h sg pb1
                      else cbd_real_arch_partner (k,l) h sg pb1)
                     (if real_infinite_places k = {}
                      then cbd_split_arch_partner (k,l) h sg pb2
                      else cbd_real_arch_partner (k,l) h sg pb2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_kind] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [W(fun gl -> let fv = cbdann7_fv gl in
          MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"; fv "pb"] LS_K3)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      W(fun gl -> let fv = cbdann7_fv gl in
          MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"; fv "pb1"; fv "pb2"]
                   LS_K3_CONV)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    SUBGOAL_THEN `~(real_infinite_places (k:A ring) = {})` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN cbd_arch_accepted (l:B ring)
          ==> z IN cbd_arch_algebra l (cbd_ktypes l) /\
              arch_bi_invariant l z`
    ASSUME_TAC THENL
     [REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [W(fun gl -> let fv = cbdann7_fv gl in
          MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"; fv "pb"]
                   CR_ARCH_PARTNER)) THEN
      ASM_SIMP_TAC[];
      W(fun gl -> let fv = cbdann7_fv gl in
          MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"; fv "pb1"; fv "pb2"]
                   CR_ARCH_PARTNER_CONV)) THEN
      ASM_SIMP_TAC[]]]);;

(* The ratio of the values of ch o partner at the j-th archimedean piece of  *)
(* an accepted factor and at the factor does not depend on the factor.       *)

let CBDANN7_ARCH_RATIO = prove
 (`!(k:A ring) (l:B ring) h sg b s0 xc lev s nt ea eb chi cht v (j:num)
    z1 z2.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     b IN ring_carrier(ring_of_integers l) /\ ~(b = ring_0 l) /\
     cbd_level k s lev /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht) /\
     ~(v = (\x. Cx(&0))) /\
     j < cbd_comp_card l b /\
     z1 IN cbd_arch_accepted l /\ z2 IN cbd_arch_accepted l
     ==> cht (if real_infinite_places k = {}
              then cbd_split_arch_partner (k,l) h sg (cbd_comp_arch l b j z1)
              else cbd_real_arch_partner (k,l) h sg (cbd_comp_arch l b j z1)) *
         cht (if real_infinite_places k = {}
              then cbd_split_arch_partner (k,l) h sg z2
              else cbd_real_arch_partner (k,l) h sg z2) =
         cht (if real_infinite_places k = {}
              then cbd_split_arch_partner (k,l) h sg z1
              else cbd_real_arch_partner (k,l) h sg z1) *
         cht (if real_infinite_places k = {}
              then cbd_split_arch_partner (k,l) h sg (cbd_comp_arch l b j z2)
              else cbd_real_arch_partner (k,l) h sg (cbd_comp_arch l b j z2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"] CBDANN7_PARTNER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pt") (LABEL_TAC "pc")) THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL [fv "l"; fv "b"] ANN_COMP_PIECES)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "acc" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "cl" (el 4 (CONJUNCTS th))) THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL [fv "l"; fv "b"] CBDANN7_COMP_ARCH_CONV_RIGHT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cr") THEN
  SUBGOAL_THEN
   `!z. z IN cbd_arch_accepted (l:B ring)
        ==> z IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l z`
  (LABEL_TAC "ab") THENL
   [REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_comp_arch (l:B ring) b j z1 IN cbd_arch_accepted l /\
    cbd_comp_arch l b j z2 IN cbd_arch_accepted l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "acc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_arch_convolution (l:B ring) (cbd_comp_arch l b j z1) z2 =
    cbd_arch_convolution l z1 (cbd_comp_arch l b j z2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN
    ASM_CASES_TAC
     `(x:((B->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))`
    THENL
     [TRANS_TAC EQ_TRANS
       `cbd_comp_arch (l:B ring) b j (cbd_arch_convolution l z1 z2)
          (x:((B->complex)->complex)^2^2)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "cl" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN USE_THEN "cr" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[cbd_arch_convolution]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN cbd_arch_accepted (l:B ring)
        ==> (if real_infinite_places (k:A ring) = {}
             then cbd_split_arch_partner (k,l) (h:A->B) sg z
             else cbd_real_arch_partner (k,l) h sg z) IN
            cbd_arch_algebra k (cbd_ktypes k)`
  (LABEL_TAC "pa") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `z:((B->complex)->complex)^2^2->complex`)
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
      let fv = cbdann7_fv (asl,w) in
      let lhs,rhs = dest_eq w in
      let x1 = rand(lhand lhs) and y1 = rand(rand lhs)
      and x2 = rand(lhand rhs) and y2 = rand(rand rhs) in
      let cv = `cbd_arch_convolution (k:A ring)` in
      SUBGOAL_THEN
       (mk_eq(list_mk_comb(cv,[x1;y1]),list_mk_comb(cv,[x2;y2])))
       ASSUME_TAC THENL
       [REMOVE_THEN "pc" (fun th ->
          MP_TAC(SPECL [rand(rand x1); rand(rand y1)] th) THEN
          MP_TAC(SPECL [rand(rand x2); rand(rand y2)] th)) THEN
        ASM_SIMP_TAC[] THEN TRY(ASM_MESON_TAC[]);
        MP_TAC(ISPECL
         [fv "k"; fv "s0"; fv "xc"; fv "lev"; fv "s"; fv "nt"; fv "ea";
          fv "eb"; fv "chi"; fv "cht"; fv "v"; x1; y1; x2; y2]
         CBDANN7_CLASS_ARCH_PRODUCT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN USE_THEN "pa" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]));;

(* ========================================================================= *)
(* The bridge: a function with a unit factorization against a pure test      *)
(* function with the same components up to power sums (STF_CLASS_ARCH_       *)
(* FACTOR and the chain).                                                    *)
(* ========================================================================= *)

let CBDANN7_LOWER_KILLED = prove
 (`!(k:A ring) s0 xc lev s nt ea eb chi cht s1 v f fa ffin cs.
     number_field k /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht) /\
     is_unit_factorization k s1 f fa ffin cs /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\ cht fa = Cx(&0)
     ==> conv_op k f v = (\x. Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "s0"; fv "xc"; fv "lev"; fv "s";
        `(nt:A->bool,ea:(A->bool)->complex,eb:(A->bool)->complex)`;
        fv "chi"; fv "cht"; fv "s1"; fv "cs"; fv "v"]
       STF_CLASS_ARCH_FACTOR)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `tt:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (fun th -> W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(SPECL [fv "f"; fv "fa"; fv "ffin"] th)))) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC
   `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
   `(x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[conv_op]]);;

let CBDANN7_LOWER_TERM = prove
 (`!(k:A ring) alpha beta s0 xc md lev s nt ea eb chi cht s1 v
    f fa ffin fs ft fb effin cs t (ws:(A->bool)->num list).
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht) /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
     is_unit_factorization k s1 f fa ffin fs /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\
     is_unit_factorization k s1 ft fb effin cs /\
     fb IN cbd_arch_algebra k (cbd_ktypes k) /\
     FINITE t /\
     (!p. p IN t
          ==> p IN s1 /\ ~(p IN s) /\
              prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
              fs p IN cbd_local_spherical k p) /\
     (!p. p IN s1
          ==> cs p =
              if p IN t
              then ITLIST
                     (\n y. hecke_convolution
                              (general_linear_group
                                (fraction_ring
                                  (adic_completion_ring
                                     (ring_of_integers k) p)))
                              (local_integral_set k p) complex_ring
                              y (cbd_hecke_power_sum k p n))
                     (ws p) (fs p)
              else fs p)
     ==> !x. cht fa * conv_op k ft v x =
             cht fb *
             cproduct t
               (\p. ITLIST (\n z. satake_pow complex_ring n (ea p) (eb p) * z)
                           (ws p) (Cx(&1))) *
             conv_op k f v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md"; fv "lev";
        fv "s"; fv "nt"; fv "ea"; fv "eb"; fv "chi"; fv "cht"; fv "s1";
        fv "v"] CBDANN7_CHAIN_SET)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:(A->bool)->bool`) THEN ASM_REWRITE_TAC[] THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      DISCH_THEN(MP_TAC o SPECL
        [fv "ws"; fv "f"; fv "fa"; fv "ffin"; fv "fs"])) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f':(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN
     `ffin':((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
     (X_CHOOSE_THEN
       `cs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
       (fun th ->
          let pf,th1 = CONJ_PAIR th in
          let fac,th2 = CONJ_PAIR th1 in
          let c1,r1 = CONJ_PAIR th2 in
          ASSUME_TAC pf THEN ASSUME_TAC fac THEN
          SUBGOAL_THEN
           `is_unit_factorization (k:A ring) s1 ft fb effin
              (cs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                   complex)`
          ASSUME_TAC THENL
           [MATCH_MP_TAC CBDANN5_FACTORIZATION_COMPS_EQ THEN
            EXISTS_TAC
             `cs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                 complex` THEN
            ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
            ASM_SIMP_TAC[] THEN REWRITE_TAC[c1];
            ALL_TAC] THEN
          W(fun gl -> let fv = cbdann7_fv gl in
              MP_TAC(ISPECL
               [fv "k"; fv "s0"; fv "xc"; fv "lev"; fv "s";
                `(nt:A->bool,ea:(A->bool)->complex,eb:(A->bool)->complex)`;
                fv "chi"; fv "cht"; fv "s1"; fv "cs'"; fv "v"]
               STF_CLASS_ARCH_FACTOR)) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN
           `tt:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
               complex`
           (fun br -> W(fun gl -> let fv = cbdann7_fv gl in
              MP_TAC(SPECL [fv "f'"; fv "fa"; fv "ffin'"] br) THEN
              MP_TAC(SPECL [fv "ft"; fv "fb"; fv "effin"] br)))) THEN
          ASM_REWRITE_TAC[] THEN REWRITE_TAC[r1] THEN
          DISCH_THEN(LABEL_TAC "b1") THEN DISCH_THEN(LABEL_TAC "b2") THEN
          X_GEN_TAC
           `x:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
          ASM_CASES_TAC
           `(x:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
            group_carrier(general_linear_group(adele_ring (k:A ring)))`
          THENL
           [REMOVE_THEN "b1" (MP_TAC o SPEC
             `x:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
            REMOVE_THEN "b2" (MP_TAC o SPEC
             `x:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
            ASM_REWRITE_TAC[] THEN
            DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
            CONV_TAC COMPLEX_RING;
            ASM_REWRITE_TAC[conv_op; COMPLEX_MUL_RZERO]])))));;

(* ========================================================================= *)
(* The component of the j-th term at a prime p of a: the component of f      *)
(* convolved with power sums of p (ANN_LOWER_PARTNER_FIN, LP_PARTNER_UNIQUE, *)
(* and the lists of convolutions).                                           *)
(* ========================================================================= *)

let CBDANN7_FIN_COMPONENT = prove
 (`!(k:A ring) (l:B ring) h sg a p (j:num) psl y y'.
     cbd_cyclic_extension (k,l) h sg /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ a IN p /\
     (!Q. Q IN prime_fibre (k,l) h p
          ==> ramification_index
                (ring_of_integers k,ring_of_integers l) h Q = 1 /\
              psl Q IN cbd_local_spherical l Q) /\
     j < cbd_comp_card l (h a) /\
     cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p psl) y /\
     cbd_local_partner (k,l) h sg p
       (cbd_fibre_tensor (k,l) h p
          (\Q. hecke_convolution
                 (general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers l) Q)))
                 (local_integral_set l Q) complex_ring
                 (psl Q) (cbd_comp_fin l (h a) j Q))) y'
     ==> y' =
         ITLIST
           (\n z. hecke_convolution
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) p)))
                    (local_integral_set k p) complex_ring
                    z (cbd_hecke_power_sum k p n))
           (REVERSE
             (ITLIST
               (\i acc. APPEND
                  (REPLICATE (CARD(prime_fibre (k,l) h p))
                     ((extension_degree (k,l) h DIV
                       CARD(prime_fibre (k,l) h p)) *
                      i * num_of_int(dedekind_valuation
                                       (ring_of_integers k,k) I p a)))
                  acc)
               (EL j (cbd_comp_list l (h a))) []))
           y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "a"; fv "p"; fv "j"; fv "psl";
        fv "y"] ANN_LOWER_PARTNER_FIN)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pf") THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      USE_THEN "pf" (fun th ->
        let args = snd(strip_comb(concl th)) in
        MP_TAC(ISPECL
         [fv "k"; fv "l"; fv "h"; fv "sg"; fv "p"; el 4 args; fv "y'";
          el 5 args] LP_PARTNER_UNIQUE))) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool` o check (fun th ->
      is_forall(concl th) && cbdann7_has "ramification_index" (concl th)))
    THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) IN
    cbd_local_spherical (k:A ring) p`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `cbd_local_partner (k:A ring,l:B ring) h sg p
        (cbd_fibre_tensor (k,l) h p psl) y` THEN
    REWRITE_TAC[cbd_local_partner] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_integral_set (k:A ring) p subgroup_of
    (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) p))
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)group) /\
    hecke_indicator
      (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
      (local_integral_set k p) complex_ring
      (group_id
        (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) p))))
    IN hecke_functions
         (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
         (local_integral_set k p) complex_ring /\
    (!n. cbd_hecke_power_sum k p n IN
         hecke_functions
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
           (local_integral_set k p) complex_ring) /\
    y IN hecke_functions
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
           (local_integral_set k p) complex_ring`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM cbd_local_spherical] THEN
    ASM_SIMP_TAC[CBDANN7_LOCAL_INTEGRAL_SUBGROUP; CBDANN7_UNIT_SPHERICAL;
                 ANN_POWER_SUM_SPHERICAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `local_integral_set (k:A ring) p`; `complex_ring`;
    `cbd_hecke_power_sum (k:A ring) p`;
    `CARD(prime_fibre (k:A ring,l:B ring) h p)`;
    `\i:num. (extension_degree (k:A ring,l:B ring) h DIV
              CARD(prime_fibre (k,l) h p)) *
             i * num_of_int(dedekind_valuation
                              (ring_of_integers k,k) I p a)`;
    `EL j (cbd_comp_list (l:B ring) ((h:A->B) a))`]
   HECKE_CONVOLUTION_ITLIST_FLAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC HECKE_CONVOLUTION_ITLIST_REVERSE THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The scalar of the lifted table over the fibre of an unramified prime p of *)
(* a: the product over the primes Q above p of the power sums at the lifted  *)
(* parameters = the product of the power sums at p along the flattened list  *)
(* (SATAKE_POW_COMPOSE, residue degree n DIV g, valuation of h a at Q).      *)
(* ========================================================================= *)

let CBDANN7_SCALAR_FIBRE = prove
 (`!(k:A ring) (l:B ring) h sg a p (ea:(A->bool)->complex) eb
    (ll:num list).
     cbd_cyclic_extension (k,l) h sg /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     (!Q. Q IN prime_fibre (k,l) h p
          ==> ramification_index
                (ring_of_integers k,ring_of_integers l) h Q = 1)
     ==> cproduct (prime_fibre (k,l) h p)
           (\Q. ITLIST
                  (\i z. satake_pow complex_ring
                           (i * num_of_int
                                  (dedekind_valuation
                                     (ring_of_integers l,l) I Q (h a)))
                           (satake_pow complex_ring
                              (residue_degree
                                 (ring_of_integers k,ring_of_integers l) h Q)
                              (ea {x | x IN ring_carrier(ring_of_integers k) /\
                                       h x IN Q})
                              (eb {x | x IN ring_carrier(ring_of_integers k) /\
                                       h x IN Q}))
                           (ring_pow complex_ring
                              (eb {x | x IN ring_carrier(ring_of_integers k) /\
                                       h x IN Q})
                              (residue_degree
                                 (ring_of_integers k,ring_of_integers l) h Q))
                         * z)
                  ll (Cx(&1))) =
         ITLIST (\n z. satake_pow complex_ring n (ea p) (eb p) * z)
           (REVERSE
             (ITLIST
               (\i acc. APPEND
                  (REPLICATE (CARD(prime_fibre (k,l) h p))
                     ((extension_degree (k,l) h DIV
                       CARD(prime_fibre (k,l) h p)) *
                      i * num_of_int(dedekind_valuation
                                       (ring_of_integers k,k) I p a)))
                  acc)
               ll []))
           (Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  REWRITE_TAC[CBDANN7_PROD_REVERSE; CBDANN7_PROD_FLAT] THEN
  SUBGOAL_THEN `FINITE(prime_fibre (k:A ring,l:B ring) h p)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cproduct (prime_fibre (k:A ring,l:B ring) h p)
      (\Q:B->bool.
          ITLIST
            (\i z. satake_pow complex_ring
                     ((extension_degree (k,l) h DIV
                       CARD(prime_fibre (k,l) h p)) *
                      i * num_of_int(dedekind_valuation
                                       (ring_of_integers k,k) I p (a:A)))
                     ((ea:(A->bool)->complex) p) (eb p) * z)
            (ll:num list) (Cx(&1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] CBDANN7_FIBRE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
                   `Q:B->bool`] CBDANN7_FIBRE_RESIDUE_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`; `a:A`] CBDANN7_FIBRE_VALUATION) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[SATAKE_POW_COMPOSE; COMPLEX_RING_CLAUSES; IN_UNIV];
    ASM_SIMP_TAC[CPRODUCT_CONST; CBDANN7_PROD_POW]]);;

(* ========================================================================= *)
(* The lower companion: the primes of a, the partner at infinity.            *)
(* ========================================================================= *)

let CBDANN7_LOWER_PRIMES = prove
 (`!(k:A ring) (l:B ring) h sg s a psl.
     cbd_cyclic_extension (k,l) h sg /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     ~(h a = ring_0 l) /\
     (!p Q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
            ~(p IN s) /\ Q IN prime_fibre (k,l) h p
            ==> ramification_index
                  (ring_of_integers k,ring_of_integers l) h Q = 1) /\
     (!Q. Q IN cbd_primes_above (k,l) h s ==> ~(h a IN Q)) /\
     (!Q. Q IN cbd_ann_primes l (h a) ==> psl Q IN cbd_local_spherical l Q)
     ==> !p. p IN cbd_ann_primes k a
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                 a IN p /\ ~(p IN s) /\
                 (!Q. Q IN prime_fibre (k,l) h p
                      ==> ramification_index
                            (ring_of_integers k,ring_of_integers l) h Q = 1 /\
                          psl Q IN cbd_local_spherical l Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
    CBDANN7_ANN_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pr")
    (CONJUNCTS_THEN2 (LABEL_TAC "un") (K ALL_TAC))) THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:A) IN p` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:A->bool) IN cbd_ann_primes (k:A ring) a` THEN
    REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((p:A->bool) IN s)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      CBDANN7_PRIME_FIBRE_NONEMPTY) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `Q:B->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool` o check (fun th ->
      cbdann7_has "cbd_primes_above" (concl th))) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [REWRITE_TAC[cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN
      EXISTS_TAC `prime_fibre (k:A ring,l:B ring) h p` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(Q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p` THEN
      REWRITE_TAC[prime_fibre; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `p:A->bool` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "un" SUBST1_TAC THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[]]);;

let CBDANN7_ARCH_PARTNER_EQ = prove
 (`!(k:A ring) (l:B ring) h sg chis pb fb.
     cbd_arch_partner (k,l) h sg chis pb fb
     ==> fb = (if real_infinite_places k = {}
               then cbd_split_arch_partner (k,l) h sg pb
               else cbd_real_arch_partner (k,l) h sg pb)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_partner] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_MESON_TAC[NOT_IN_EMPTY]);;

(* The j-th term of the lower companion against f, with the product over the *)
(* primes of h a as cbd_comp_scalar writes it.                               *)

let CBDANN7_LOWER_TERM_J = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 xc md lev s nt ea eb chi cht
    s1 v a psl f fa ffin fs (j:num) ft fb effin dk.
     cbd_cyclic_extension (k,l) h sg /\
     is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht) /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     ~(h a = ring_0 l) /\
     FINITE s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
     is_unit_factorization k s1 f fa ffin fs /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\
     (!p. p IN cbd_ann_primes k a
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
              a IN p /\ ~(p IN s) /\
              (!Q. Q IN prime_fibre (k,l) h p
                   ==> ramification_index
                         (ring_of_integers k,ring_of_integers l) h Q = 1 /\
                       psl Q IN cbd_local_spherical l Q)) /\
     (!p. p IN cbd_ann_primes k a
          ==> p IN s1 /\
              cbd_local_partner (k,l) h sg p
                (cbd_fibre_tensor (k,l) h p psl) (fs p)) /\
     j < cbd_comp_card l (h a) /\
     is_unit_factorization k s1 ft fb effin
       (\p. if a IN p then dk p else fs p) /\
     fb IN cbd_arch_algebra k (cbd_ktypes k) /\
     (!p. p IN cbd_ann_primes k a
          ==> cbd_local_partner (k,l) h sg p
                (cbd_fibre_tensor (k,l) h p
                   (\Q. hecke_convolution
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers l) Q)))
                          (local_integral_set l Q) complex_ring
                          (psl Q) (cbd_comp_fin l (h a) j Q)))
                (dk p))
     ==> !x. cht fa * conv_op k ft v x =
             cht fb *
             cproduct (cbd_ann_primes l (h a))
               (\Q. ITLIST
                  (\i z. satake_pow complex_ring
                           (i * num_of_int
                                  (dedekind_valuation
                                     (ring_of_integers l,l) I Q (h a)))
                           (satake_pow complex_ring
                              (residue_degree
                                 (ring_of_integers k,ring_of_integers l) h Q)
                              (ea {x | x IN ring_carrier(ring_of_integers k) /\
                                       h x IN Q})
                              (eb {x | x IN ring_carrier(ring_of_integers k) /\
                                       h x IN Q}))
                           (ring_pow complex_ring
                              (eb {x | x IN ring_carrier(ring_of_integers k) /\
                                       h x IN Q})
                              (residue_degree
                                 (ring_of_integers k,ring_of_integers l) h Q))
                         * z)
                  (EL j (cbd_comp_list l (h a))) (Cx(&1))) *
             conv_op k f v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  SUBGOAL_THEN `FINITE(cbd_ann_primes (k:A ring) a)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s1:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) && cbdann7_has "cbd_local_partner" (concl th) &&
      cbdann7_mentions "fs" (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
      let fv = cbdann7_fv (asl,w) in
      let prodl = lhand(rand(rand(snd(dest_forall w)))) in
      let flat = `\p:A->bool. REVERSE
         (ITLIST
           (\i acc. APPEND
              (REPLICATE (CARD(prime_fibre (k:A ring,l:B ring) h p))
                 ((extension_degree (k,l) h DIV
                   CARD(prime_fibre (k,l) h p)) *
                  i * num_of_int(dedekind_valuation
                                   (ring_of_integers k,k) I p (a:A))))
              acc)
           (EL j (cbd_comp_list l (h a))) [])` in
      let prodk = mk_comb(mk_comb(
         `cproduct:((A->bool)->bool)->((A->bool)->complex)->complex`,
         `cbd_ann_primes (k:A ring) a`),
         mk_abs(`p:A->bool`,
           vsubst [mk_comb(flat,`p:A->bool`),`wlist:num list`]
            `ITLIST (\n z. satake_pow complex_ring n
                             ((ea:(A->bool)->complex) p) (eb p) * z)
                    (wlist:num list) (Cx(&1))`)) in
      SUBGOAL_THEN (mk_eq(prodl,prodk)) SUBST1_TAC THENL
       [MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "a"]
          CBDANN7_ANN_PRIMES_ABOVE) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        MP_TAC(ISPECL
         [`prime_fibre (k:A ring,l:B ring) h`; rand prodl;
          `cbd_ann_primes (k:A ring) a`] CPRODUCT_UNIONS_IMAGE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
          MATCH_MP_TAC FINITE_PRIME_FIBRE THEN
          ASM_SIMP_TAC[RING_OF_INTEGERS];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [fv "k"; fv "l"; fv "h"; fv "sg"; fv "a"; `p:A->bool`; fv "ea";
          fv "eb"; `EL j (cbd_comp_list (l:B ring) ((h:A->B) a))`]
         CBDANN7_SCALAR_FIBRE) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
          DISCH_THEN(fun th -> REWRITE_TAC[th])];
        MP_TAC(ISPECL
         [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md";
          fv "lev"; fv "s"; fv "nt"; fv "ea"; fv "eb"; fv "chi"; fv "cht";
          fv "s1"; fv "v"; fv "f"; fv "fa"; fv "ffin"; fv "fs"; fv "ft";
          fv "fb"; fv "effin";
          `\p:A->bool. if (a:A) IN p
                       then (dk:(A->bool)->
                              ((num->A->bool)#(num->A->bool)->bool)^2^2->
                              complex) p
                       else fs p`;
          `cbd_ann_primes (k:A ring) a`; flat] CBDANN7_LOWER_TERM) THEN
        REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
            REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
              is_forall(concl th) &&
              cbdann7_has "cbd_ann_primes" (concl th)))) THEN
            ASM_REWRITE_TAC[cbd_local_partner] THEN SIMP_TAC[];
            ALL_TAC] THEN
          X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes (k:A ring) a <=> a IN p`
          ASSUME_TAC THENL
           [REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
            ASM_SIMP_TAC[] THEN TRY(ASM_MESON_TAC[]);
            ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
          MATCH_MP_TAC CBDANN7_FIN_COMPONENT THEN
          MAP_EVERY EXISTS_TAC
           [`sg:B->B`;
            `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
                 complex`] THEN
          ASM_SIMP_TAC[] THEN TRY(ASM_SMT_TAC[]);
          DISCH_THEN ACCEPT_TAC]]));;

(* ========================================================================= *)
(* ANN_LOWER_SCALAR. The proof of the core statement (the table written as   *)
(* ((nt,ea,eb),chi,cht)) is cut in two tactics.                              *)
(* ========================================================================= *)

(* First tactic: the case v = 0, the hypotheses unpacked, the facts on the   *)
(* primes of a and on the partners, the sum over the terms.                  *)

let cbdann7_core_tac1 : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `(v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) =
    (\x. Cx(&0))`
  THENL
   [ASM_REWRITE_TAC[CBDANN5_CONV_OP_ZERO; COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_annihilator_pair]) THEN
  EVERY_ASSUM(fun th ->
    if cbdann7_has "cbd_annihilator_element" (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[cbd_annihilator_element] th)
    else ALL_TAC) THEN
  SUBGOAL_THEN
   `FINITE (s1:(A->bool)->bool) /\
    (!p. p IN s1
         ==> prime_ideal (ring_of_integers (k:A ring)) p /\
             ~(p = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_pure_test_fn (k:A ring) (cbd_ktypes k) lev s1 f` THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[cbd_companion_terms] o
    GEN_REWRITE_RULE I [cbd_lower_companion]) THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "s0k"; fv "xc"; fv "lev"; fv "s";
        `cbd_ktypes (k:A ring)`; fv "nt"; fv "ea"; fv "eb"; fv "chi";
        fv "cht"; fv "v"] CBDANN7_CLASS_MEMBER)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "s"; fv "a"; fv "psl"]
       CBDANN7_LOWER_PRIMES)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool` o check (fun th ->
      is_forall(concl th) &&
      cbdann7_has "cbd_local_spherical" (concl th) &&
      cbdann7_has "cbd_primes_above" (concl th))) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "pp")] THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; `cbd_ktypes (k:A ring)`; fv "pa";
        fv "fa"] CBDANN7_ARCH_PARTNER_EQ)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"] CBDANN7_PARTNER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pt" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!z. z IN cbd_arch_accepted (l:B ring)
        ==> z IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l z`
  (LABEL_TAC "ab") THENL
   [REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN cbd_arch_accepted (l:B ring)
        ==> (if real_infinite_places (k:A ring) = {}
             then cbd_split_arch_partner (k,l) (h:A->B) sg z
             else cbd_real_arch_partner (k,l) h sg z) IN
            cbd_arch_algebra k (cbd_ktypes k)`
  (LABEL_TAC "pa") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `z:((B->complex)->complex)^2^2->complex`)
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL [fv "l"; mk_comb(fv "h",fv "a")] ANN_COMP_PIECES)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "acc" (el 1 (CONJUNCTS th))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "fex")) THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; `cbd_comp_card (l:B ring) ((h:A->B) a)`; fv "ej"; fv "v"]
       CBDANN7_CONV_OP_VSUM)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_var t && fst(dest_var t) = "ej"))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ]
          CBDANN7_UNIT_FACTORIZATION_FACTORIZABLE) th)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC];;

(* Second tactic: term by term. If the character vanishes at the partner of  *)
(* pa, both sides are 0 (CBDANN7_LOWER_KILLED; the value at the partner of   *)
(* the piece is 0 by CBDANN7_ARCH_RATIO at z2 = the piece). Otherwise the    *)
(* factor chosen by cbd_comp_scalar is accepted with a nonzero value, and    *)
(* CBDANN7_ARCH_RATIO and CBDANN7_LOWER_TERM_J give the term.                *)

let CBDANN7_RATIO_ALG = prove
 (`!a d b n e p f.
     ~(a = Cx(&0)) /\ ~(d = Cx(&0)) /\ b * d = a * n /\ a * e = b * p * f
     ==> e = (p * n / d) * f`,
  CONV_TAC COMPLEX_FIELD);;

(* A sum term by term against a common right factor. (No simplification *)
(* here: SIMP_TAC would reduce the inner conditionals of the scalar by    *)
(* the conditions of the outer ones.)                                     *)

let CBDANN7_VSUM_EQ_RMUL = prove
 (`!(s:A->bool) (f1:A->complex) f2 c.
     FINITE s /\ (!x. x IN s ==> f1 x = f2 x * c)
     ==> vsum s f1 = vsum s f2 * c`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]);;

let cbdann7_zpb = `zpb:((B->complex)->complex)^2^2->complex`;;

let cbdann7_if_tm =
  `if real_infinite_places (k:A ring) = {}
   then cbd_split_arch_partner (k,l:B ring) (h:A->B) sg zpb
   else cbd_real_arch_partner (k,l) h sg zpb`;;

let cbdann7_piece_tm = `cbd_comp_arch (l:B ring) ((h:A->B) a) j zpb`;;

(* the partner and the j-th piece of a term z (goal variables k l h sg a j) *)
let cbdann7_if (z:term) = vsubst [z,cbdann7_zpb] cbdann7_if_tm;;
let cbdann7_piece (z:term) = vsubst [z,cbdann7_zpb] cbdann7_piece_tm;;

let cbdann7_core_tac2 : tactic =
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC
   `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  REWRITE_TAC[formal_base_change; cbd_comp_scalar] THEN
  MATCH_MP_TAC CBDANN7_VSUM_EQ_RMUL THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
    is_forall(concl th) && cbdann7_mentions "ej" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP CBDANN7_ARCH_PARTNER_EQ o
    check (fun th -> cbdann7_has "cbd_arch_partner" (concl th) &&
                     cbdann7_mentions "faj" (concl th))) THEN
  SUBGOAL_THEN
   `cbd_comp_arch (l:B ring) ((h:A->B) a) j pa IN cbd_arch_accepted l`
  ASSUME_TAC THENL
   [USE_THEN "acc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let fv = cbdann7_fv (asl,w) in
    let pa = fv "pa" and cht = fv "cht" and jv = `j:num` in
    let ifpa = cbdann7_if pa and ifpc = cbdann7_if (cbdann7_piece pa) in
    let algk = `cbd_arch_algebra (k:A ring) (cbd_ktypes k)` in
    let zero = `Cx(&0)` in
    let d4 = find (fun t -> not(is_forall t) &&
                            cbdann7_has "is_unit_factorization" t &&
                            cbdann7_mentions "ej" t)
                  (map (concl o snd) asl) in
    let lam = rand d4 and ffp = rand(rator d4) in
    let ejj = mk_comb(fv "ej",jv) and dkjj = mk_comb(fv "dkj",jv) in
    let cls = [fv "k"; fv "s0k"; fv "xc"; fv "lev"; fv "s"; fv "nt";
               fv "ea"; fv "eb"; fv "chi"; cht] in
    let ratio z2 =
      ISPECL
       ([fv "k"; fv "l"; fv "h"; fv "sg"; mk_comb(fv "h",fv "a")] @
        tl cls @ [fv "v"; jv; pa; z2]) CBDANN7_ARCH_RATIO in
    let inop = `(IN):ELT->(ELT->bool)->bool` in
    SUBGOAL_THEN (mk_conj(mk_icomb(mk_icomb(inop,ifpa),algk),
                          mk_icomb(mk_icomb(inop,ifpc),algk)))
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "pa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC (mk_eq(mk_comb(cht,ifpa),zero)) THENL
     [MP_TAC(ratio (cbdann7_piece pa)) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ENTIRE] THEN DISCH_TAC THEN
      MP_TAC(ISPECL (cls @ [fv "s1"; fv "v"; ejj; ifpc; ffp; lam])
        CBDANN7_LOWER_KILLED) THEN
      MP_TAC(ISPECL (cls @ [fv "s1"; fv "v"; fv "f"; ifpa; fv "ffin";
                            fv "fs"]) CBDANN7_LOWER_KILLED) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO];
      W(fun (asl,w) ->
        let fa0 = find_term is_select w in
        let bv,bod = dest_select fa0 in
        SUBGOAL_THEN (vsubst [fa0,bv] bod) STRIP_ASSUME_TAC THENL
         [CONV_TAC SELECT_CONV THEN EXISTS_TAC pa THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ratio fa0) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [fv "k"; fv "l"; fv "h"; fv "sg"; fv "alphak"; fv "betak";
          fv "s0k"; fv "xc"; fv "mdk"; fv "lev"; fv "s"; fv "nt"; fv "ea";
          fv "eb"; fv "chi"; cht; fv "s1"; fv "v"; fv "a"; fv "psl";
          fv "f"; ifpa; fv "ffin"; fv "fs"; jv; ejj; ifpc; ffp; dkjj]
         CBDANN7_LOWER_TERM_J) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(ASSUME_TAC o SPEC
         `x:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
        MATCH_MP_TAC CBDANN7_RATIO_ALG THEN
        MAP_EVERY EXISTS_TAC
         [mk_comb(cht,ifpa); mk_comb(cht,ifpc)] THEN
        ASM_REWRITE_TAC[])]);;

let CBDANN7_LOWER_SCALAR_CORE = prove
 (`!(k:A ring) (l:B ring) h sg u s lev levl mi a s1
    pa pf psl fa ffin fs ph f ph' fex
    alphak betak s0k xc mdk nt ea eb chi cht chil v.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     cbd_comparison_levels (k,l) h sg u s lev levl /\
     cbd_annihilator_pair (k,l) h s lev levl mi a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) levl (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pf psl fa ffin fs ph f ph' fex /\
     is_slab_fundamental_domain k alphak betak s0k /\
     hecke_character k xc /\ has_modulus k xc mdk /\
     v IN cbd_class_space k s0k xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht)
     ==> conv_op k fex v =
         (\x. cbd_comp_scalar l (h a)
                (formal_base_change (k,l) h complex_ring (nt,ea,eb),chil,
                 (\pb. cht
                         (if real_infinite_places k = {}
                          then cbd_split_arch_partner (k,l) h sg pb
                          else cbd_real_arch_partner (k,l) h sg pb))) *
              conv_op k f v x)`,
  cbdann7_core_tac1 THEN cbdann7_core_tac2);;

(* ------------------------------------------------------------------------- *)
(* ANN_LOWER_SCALAR in the text of the interface: the table is one variable  *)
(* tb there.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ANN_LOWER_SCALAR = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
   pa pf psl fa ff fs ph f ph' fe
   alphak betak s0k xi mdk tb chil v.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pf psl fa ff fs ph f ph' fe /\
     is_slab_fundamental_domain k alphak betak s0k /\
     hecke_character k xi /\ has_modulus k xi mdk /\
     v IN cbd_class_space k s0k xi Uk s (cbd_ktypes k) tb
     ==> conv_op k fe v =
         (\g. cbd_comp_scalar l (h a)
                (formal_base_change (k,l) h complex_ring (FST tb),chil,
                 (\pb. SND(SND tb)
                         (if real_infinite_places k = {}
                          then cbd_split_arch_partner (k,l) h sg pb
                          else cbd_real_arch_partner (k,l) h sg pb))) *
              conv_op k f v g)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MATCH_ACCEPT_TAC CBDANN7_LOWER_SCALAR_CORE);;

(* ========================================================================= *)
(* ANN_LOWER_CLASS: the scalar at the formal lift is the scalar of a table   *)
(* over l that is a lift of the table of the class (cbd_table_lift), unless  *)
(* the character over l vanishes on all accepted factors; then the operator  *)
(* of f on the class is 0.                                                   *)
(* ========================================================================= *)

let CBDANN7_ACCEPTED = prove
 (`!(l:B ring) z.
     z IN cbd_arch_accepted l
     ==> z IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l z`,
  REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[]);;

let CBDANN7_RATIO_CANCEL = prove
 (`!c x y. ~(c = Cx(&0)) ==> (c * x) / (c * y) = x / y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `c * ic = Cx(&1) ==> (c * x) * ic * iy = x * iy`) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RINV]);;

(* The archimedean data of a lower companion: pa is accepted, fa is its      *)
(* designated partner and lies in the algebra of k.                          *)

let CBDANN7_LOWER_COMPANION_ARCH = prove
 (`!(k:A ring) (l:B ring) h sg a s1 pa pf psl fa ffin fs ph f ph' fex.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     cbd_lower_companion (k,l) h sg a s1 pa pf psl fa ffin fs ph f ph' fex
     ==> pa IN cbd_arch_accepted l /\
         fa = (if real_infinite_places k = {}
               then cbd_split_arch_partner (k,l) h sg pa
               else cbd_real_arch_partner (k,l) h sg pa) /\
         is_unit_factorization k s1 f fa ffin fs /\
         fa IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[cbd_companion_terms] o
    GEN_REWRITE_RULE I [cbd_lower_companion]) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; `cbd_ktypes (k:A ring)`; fv "pa";
        fv "fa"] CBDANN7_ARCH_PARTNER_EQ)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL [fv "l"; fv "pa"] CBDANN7_ACCEPTED) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"] CBDANN7_PARTNER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC (fv "pa") o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The values of the character over k at the designated partners: a nonzero  *)
(* constant times the values of the character over l.                        *)

let CBDANN7_LIFT_VALUES = prove
 (`!(k:A ring) (l:B ring) h sg sl nt ea eb chi cht ntl eal ebl chil chtl.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     cbd_table_lift (k,l) h sg (cbd_ktypes k) (cbd_ktypes l) sl
       ((nt,ea,eb),chi,cht) ((ntl,eal,ebl),chil,chtl)
     ==> ?c. ~(c = Cx(&0)) /\
             !z. z IN cbd_arch_accepted l
                 ==> cht (if real_infinite_places k = {}
                          then cbd_split_arch_partner (k,l) h sg z
                          else cbd_real_arch_partner (k,l) h sg z) =
                     c * chtl z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [cbd_table_lift])))) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tl")) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:((B->complex)->complex)^2^2->complex` THEN DISCH_TAC THEN
  USE_THEN "tl" MATCH_MP_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL [fv "l"; fv "z"] CBDANN7_ACCEPTED) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"] CBDANN7_PARTNER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC (fv "z") o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The scalar of the companion at the formal lift, with the character over k *)
(* read at the designated partners, is the scalar at a lift of the table, if *)
(* the character over l is not 0 at some accepted factor: the parameters     *)
(* agree at the primes of b (outside sl), the two chosen factors are one     *)
(* factor, and the constant cancels in the ratio.                            *)

let CBDANN7_SCALAR_LIFT = prove
 (`!(k:A ring) (l:B ring) h sg sl b nt ea eb chi cht ntl eal ebl chil chtl
    chil'.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     b IN ring_carrier(ring_of_integers l) /\ ~(b = ring_0 l) /\
     (!Q. Q IN sl ==> ~(b IN Q)) /\
     cbd_table_lift (k,l) h sg (cbd_ktypes k) (cbd_ktypes l) sl
       ((nt,ea,eb),chi,cht) ((ntl,eal,ebl),chil,chtl) /\
     (?z. z IN cbd_arch_accepted l /\ ~(chtl z = Cx(&0)))
     ==> cbd_comp_scalar l b
           (formal_base_change (k,l) h complex_ring (nt,ea,eb),chil',
            (\pb. cht (if real_infinite_places k = {}
                       then cbd_split_arch_partner (k,l) h sg pb
                       else cbd_real_arch_partner (k,l) h sg pb))) =
         cbd_comp_scalar l b ((ntl,eal,ebl),chil,chtl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "sl"; fv "nt"; fv "ea";
        fv "eb"; fv "chi"; fv "cht"; fv "ntl"; fv "eal"; fv "ebl";
        fv "chil"; fv "chtl"] CBDANN7_LIFT_VALUES)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "val"))) THEN
  FIRST_X_ASSUM(LABEL_TAC "eig" o CONJUNCT1 o
    REWRITE_RULE[formal_base_change; FST; SND] o
    GEN_REWRITE_RULE I [cbd_table_lift]) THEN
  REWRITE_TAC[cbd_comp_scalar; formal_base_change] THEN
  SUBGOAL_THEN
   `!zf. zf IN cbd_arch_accepted (l:B ring) /\
         ~(cht (if real_infinite_places (k:A ring) = {}
                then cbd_split_arch_partner (k,l) (h:A->B) sg zf
                else cbd_real_arch_partner (k,l) h sg zf) = Cx(&0)) <=>
         zf IN cbd_arch_accepted l /\ ~(chtl zf = Cx(&0))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `zf:((B->complex)->complex)^2^2->complex` THEN
    ASM_CASES_TAC
     `(zf:((B->complex)->complex)^2^2->complex) IN
      cbd_arch_accepted (l:B ring)` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "val"
     (MP_TAC o SPEC `zf:((B->complex)->complex)^2^2->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE];
    ALL_TAC] THEN
  W(fun (asl,w) ->
      let fa0 = find_term is_select w in
      let bv,bod = dest_select fa0 in
      SUBGOAL_THEN (vsubst [fa0,bv] bod) STRIP_ASSUME_TAC THENL
       [CONV_TAC SELECT_CONV THEN
        EXISTS_TAC `z:((B->complex)->complex)^2^2->complex` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC]) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN BINOP_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `Q:B->bool` THEN
    REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `(b:B) IN Q` THEN
        ASM_REWRITE_TAC[IN_SING];
        DISCH_TAC THEN
        UNDISCH_TAC `!Q:B->bool. Q IN sl ==> ~((b:B) IN Q)` THEN
        DISCH_THEN(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    W(fun (asl,w) ->
        let fv = cbdann7_fv (asl,w) in
        let fa0 = find_term is_select w in
        MP_TAC(ISPECL [fv "l"; fv "b"] ANN_COMP_PIECES) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`j:num`; fa0] o el 1 o CONJUNCTS)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CBDANN7_RATIO_CANCEL THEN ASM_REWRITE_TAC[]]);;

(* The statement with the tables written out.                                *)

let CBDANN7_LOWER_CLASS_CORE = prove
 (`!(k:A ring) (l:B ring) h sg u s lev levl mi a s1
    pa pf psl fa ffin fs ph f ph' fex
    alphak betak s0k xc mdk alphal betal s0l xcl mdl
    nt ea eb chi cht ntl eal ebl chil chtl v.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     cbd_comparison_levels (k,l) h sg u s lev levl /\
     cbd_annihilator_pair (k,l) h s lev levl mi a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) levl (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pf psl fa ffin fs ph f ph' fex /\
     is_slab_fundamental_domain k alphak betak s0k /\
     hecke_character k xc /\ has_modulus k xc mdk /\
     is_slab_fundamental_domain l alphal betal s0l /\
     hecke_character l xcl /\ has_modulus l xcl mdl /\
     ~(cbd_class_space l s0l xcl levl (cbd_primes_above (k,l) h s)
         (cbd_ktypes l) ((ntl,eal,ebl),chil,chtl) SUBSET {(\x. Cx(&0))}) /\
     cbd_table_lift (k,l) h sg (cbd_ktypes k) (cbd_ktypes l)
       (cbd_primes_above (k,l) h s)
       ((nt,ea,eb),chi,cht) ((ntl,eal,ebl),chil,chtl) /\
     v IN cbd_class_space k s0k xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht)
     ==> conv_op k fex v =
         (\x. cbd_comp_scalar l (h a) ((ntl,eal,ebl),chil,chtl) *
              conv_op k f v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_annihilator_pair]) THEN
  EVERY_ASSUM(fun th ->
    if cbdann7_has "cbd_annihilator_element" (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[cbd_annihilator_element] th)
    else ALL_TAC) THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "lev";
        fv "levl"; fv "mi"; fv "a"; fv "s1"; fv "pa"; fv "pf"; fv "psl";
        fv "fa"; fv "ffin"; fv "fs"; fv "ph"; fv "f"; fv "ph'"; fv "fex";
        fv "alphak"; fv "betak"; fv "s0k"; fv "xc"; fv "mdk"; fv "nt";
        fv "ea"; fv "eb"; fv "chi"; fv "cht"; fv "chil"; fv "v"]
       CBDANN7_LOWER_SCALAR_CORE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC
   `?z. z IN cbd_arch_accepted (l:B ring) /\ ~(chtl z = Cx(&0))`
  THENL
   [W(fun gl -> let fv = cbdann7_fv gl in
        MP_TAC(ISPECL
         [fv "k"; fv "l"; fv "h"; fv "sg";
          `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s`;
          mk_comb(fv "h",fv "a"); fv "nt"; fv "ea"; fv "eb"; fv "chi";
          fv "cht"; fv "ntl"; fv "eal"; fv "ebl"; fv "chil"; fv "chtl";
          fv "chil"] CBDANN7_SCALAR_LIFT)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  REWRITE_TAC[TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  DISCH_THEN(LABEL_TAC "nz") THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "a"; fv "s1"; fv "pa";
        fv "pf"; fv "psl"; fv "fa"; fv "ffin"; fv "fs"; fv "ph"; fv "f";
        fv "ph'"; fv "fex"] CBDANN7_LOWER_COMPANION_ARCH)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 2 cs; el 3 cs] THEN
    SUBST_ALL_TAC (el 1 cs)) THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg";
        `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s`;
        fv "nt"; fv "ea"; fv "eb"; fv "chi"; fv "cht"; fv "ntl";
        fv "eal"; fv "ebl"; fv "chil"; fv "chtl"] CBDANN7_LIFT_VALUES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:complex`
        (MP_TAC o SPEC (fv "pa") o CONJUNCT2)) THEN
      REMOVE_THEN "nz" (MP_TAC o SPEC (fv "pa"))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN DISCH_TAC THEN
  W(fun gl -> let fv = cbdann7_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "s0k"; fv "xc"; fv "lev"; fv "s"; fv "nt"; fv "ea";
        fv "eb"; fv "chi"; fv "cht"; fv "s1"; fv "v"; fv "f";
        cbdann7_if (fv "pa"); fv "ffin"; fv "fs"] CBDANN7_LOWER_KILLED)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* ANN_LOWER_CLASS in the text of the interface.                             *)
(* ------------------------------------------------------------------------- *)

let ANN_LOWER_CLASS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
   pa pf psl fa ff fs ph f ph' fe
   alphak betak s0k xi mdk alphal betal s0l xil mdl tb tbl v.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pf psl fa ff fs ph f ph' fe /\
     is_slab_fundamental_domain k alphak betak s0k /\
     hecke_character k xi /\ has_modulus k xi mdk /\
     is_slab_fundamental_domain l alphal betal s0l /\
     hecke_character l xil /\ has_modulus l xil mdl /\
     ~(cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
         (cbd_ktypes l) tbl SUBSET {(\g. Cx(&0))}) /\
     cbd_table_lift (k,l) h sg (cbd_ktypes k) (cbd_ktypes l)
       (cbd_primes_above (k,l) h s) tb tbl /\
     v IN cbd_class_space k s0k xi Uk s (cbd_ktypes k) tb
     ==> conv_op k fe v =
         (\g. cbd_comp_scalar l (h a) tbl * conv_op k f v g)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MATCH_ACCEPT_TAC CBDANN7_LOWER_CLASS_CORE);;

the_interface := cbd_ann_lower_saved_interface;;
type_invention_error := cbd_ann_lower_saved_tie;;
