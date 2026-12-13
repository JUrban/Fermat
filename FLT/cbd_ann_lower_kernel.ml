(* ========================================================================= *)
(* Langlands-Tunnell: the annihilation of the lower companion,               *)
(* ANN_LOWER_ANNIHILATED (its second conjunct; the first is                  *)
(* ANN_LOWER_UPPER_ANNIHILATED of FLT/cbd_ann_lower.ml), and                 *)
(* ANN_LOWER_ARCH_ZERO.                                                      *)
(*                                                                           *)
(* k is the lower field of a cyclic extension l of degree d, l without real  *)
(* places, of one of the two kinds of cbd_arch_kind: k without real places   *)
(* (the infinite places split) or k with one infinite place, real, and       *)
(* d = 2 (C over R). f is a pure test function over k, fe the lower          *)
(* companion: the sum over the compositions j of the pure tensors ej j with  *)
(* the designated partners of the components of the j-th term of the         *)
(* companion over l for h a.                                                 *)
(*                                                                           *)
(* The proof follows FLT/cbd_ann_companion_kernel.ml                         *)
(* and uses its ring of the translations by diagonal elements of GL2 of the  *)
(* adeles of k (cbd_ann_shift_ring k). With H the horocycle kernel of f,     *)
(* the kernel of ej j is coef_j t_j(H x)(y) for an operator t_j of the ring  *)
(* (CBDANN7B_TERM_KERNEL), built up on the predicate cbd_ann_lower_kernel:   *)
(*  - at a prime p of a (good, unramified; g primes of l above it, each of   *)
(*    degree f = d / g) the partner of the tensor over the fibre of the      *)
(*    power sums of exponent i h_p is the g-fold convolution of the power    *)
(*    sum of exponent f i h_p (CBDANN7_FIN_COMPONENT), and each              *)
(*    factor acts by ANN_POWER_SUM_KERNEL: cbd_ann_lower_prime_op;           *)
(*  - at an infinite place w of l over the place vb w of k the partner of a  *)
(*    wave piece acts as x^i + y^i with x = t shift by diag(t^-e,1) and      *)
(*    y = t^-1 shift by diag(1,t^-e) at vb w, t = |h a|_w, e = 1 where the   *)
(*    places split and e = 2 at C over R: cbd_ann_lower_place_op. The two    *)
(*    kinds enter only through the rule cbd_ann_lower_wave_rule, proved in   *)
(*    each kind from statements on the designated partner at infinity        *)
(*    (CBDANN7B_WAVE_RULE_SPLIT, CBDANN7B_WAVE_RULE_REAL).                   *)
(* The index set of the orbit norm is the set of the primes of h a and of    *)
(* the infinite places of l, with the translations of the places of k        *)
(* below; gam times the product of the first translations is the             *)
(* translation by D = D0^d, D0 = cbd_ann_shift_elt k a (CBDANN7B_NORM_SHIFT, *)
(* CBDANN7B_INDEX_FORM). Newton's identities over the compositions           *)
(* (RING_ORBIT_NORM_COMPOSITIONS_FACTOR) give the kernel of fe as            *)
(* cof(H x)(y) - cof(H x)(D y) (CBDANN7B_SUM_FACTOR, CBDANN7B_LOWER_FACTOR). *)
(* H x is invariant under D0 diag(a,1) (CBDANN7B_BASE_INVARIANCE), hence     *)
(* under D diag(a^d,1) (CBDANN7B_PRINCIPAL_POWER), and the last proof of     *)
(* FLT/cbd_ann_companion_kernel.ml with the element D and the field          *)
(* element a^d                                                               *)
(* (CBDANN7B_FACTOR_ANNIHILATED) gives cbd_annihilated k (a^d) md fe.        *)
(* ANN_LOWER_ARCH_ZERO is the zero clause of the rule along the pieces.      *)
(*                                                                           *)
(* 1. General lemmas without prefix: products over lists                     *)
(*    in a commutative ring (RING_MUL_ITLIST_APPEND, _REVERSE, _REPLICATE,   *)
(*    _FLAT, _MERGE, RING_PRODUCT_ITLIST_SWAP, RING_PRODUCT_FIBRES); real    *)
(*    diagonal matrices at an infinite place in GL2 of the adeles            *)
(*    (ARCH_GL_INCL_AT_REAL_DIAGONAL and its _FORM, _IDELE, _POW); the       *)
(*    place below a place (INFINITE_PLACES_BELOW_EXISTS, _UNIQUE) and the    *)
(*    [l:k] places above a place of a field without real places              *)
(*    (INFINITE_PLACES_ABOVE_HAS_SIZE, COMPLEX_EMBEDDINGS_CNJ_COMPOSE);      *)
(*    powers of diagonal matrices (GENERAL_LINEAR_GROUP_2_DIAGONAL_POW).     *)
(* 2. The designated partner at infinity by kind (cbd_ann_lower_partner).    *)
(* 3. The kernel predicate and the primes. 4. The wave rule in each kind.    *)
(* 5. The infinite places and the parts. 6. ANN_LOWER_ARCH_ZERO. 7. The      *)
(* kernel of a term. 8. The algebra of the orbit norm. 9. The sum over the   *)
(* terms. 10. The principal invariance for the power. 11. From the factor to *)
(* the annihilation. 12. The lower companion. 13. ANN_LOWER_ANNIHILATED.     *)
(*                                                                           *)
(* The file uses LS_K3_ACCEPTED (FLT/cbd_split_arch_accepted.ml);            *)
(* LS_K3_SCALE (FLT/cbd_split_arch.ml); LS_K3_WAVE                           *)
(* (FLT/cbd_split_arch_wave.ml). LS_SPLIT_ISO is a theorem of                *)
(* FLT/cbd_split_tensor.ml.                                                  *)
(* The principal invariance at C over R is ANN_HOROCYCLE_PRINCIPAL_REAL of   *)
(* FLT/cbd_ann_horocycle_real.ml, the zero step at C over R is               *)
(* CR_ARCH_PARTNER_WAVE_ZERO of FLT/cbd_real_wavezero.ml.                    *)
(*                                                                           *)
(* The file sets type_invention_error                                        *)
(* off before every needs line and on for its own text and puts the entry    *)
(* value back at the end; it pins the numeral priorities after the needs     *)
(* lines and restores the interface at the end; the type abbreviations       *)
(* ann7b_gl, ann7b_fn, ann7b_ff, ann7b_fs, ann7b_ka, ann7b_la are removed    *)
(* at the end.                                                               *)
(* ========================================================================= *)

let cbd_ann_lower_kernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "Library/symmetric_sums.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_algebra.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_wave.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := false;;
needs "FLT/orbscalar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspcosetsum.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_lower.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_companion.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_companion_kernel.ml";;
(* The horocycle kernel and the kernel statements: ANN_HOROCYCLE_VSUM,       *)
(* _FLAT, _DIAGONAL_LEFT (cbd_ann_kernel.ml), ANN_POWER_SUM_SPHERICAL        *)
(* (cbd_ann_finite.ml), ANN_POWER_SUM_KERNEL (cbd_ann_finite_kernel.ml),     *)
(* ANN_ARCH_WAVE_ACCEPTED, _LINEAR, _VALUES, ANN_WAVE_KERNEL                 *)
(* (cbd_ann_complex.ml).                                                     *)
type_invention_error := false;;
needs "FLT/cbd_ann_kernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_finite.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_finite_kernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_complex.ml";;
(* STF_PURE_REPLACE, STF_TEST_FN_CONTINUOUS_COMPACT.                         *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* The designated partner at the place C over R: CR_ARCH_PARTNER_VSUM        *)
(* (cbd_real_partner.ml), CR_ARCH_PARTNER_WAVE_KERNEL                        *)
(* (cbd_real_wavekernel.ml), CR_ARCH_PARTNER_WAVE_ZERO                       *)
(* (cbd_real_wavezero.ml); the principal invariance there,                   *)
(* ANN_HOROCYCLE_PRINCIPAL_REAL (cbd_ann_horocycle_real.ml).                 *)
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_wavekernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_wavezero.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_horocycle_real.ml";;
(* LS_SPLIT_ISO (at a split prime the completions above are the completion   *)
(* below).                                                                   *)
type_invention_error := false;;
needs "FLT/cbd_split_tensor.ml";;
(* LS_K3_SCALE.                                                              *)
type_invention_error := false;;
needs "FLT/cbd_split_arch.ml";;
(* LS_K3_WAVE.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_split_arch_wave.ml";;
(* LS_K3_ACCEPTED.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_split_arch_accepted.ml";;
type_invention_error := true;;

let cbd_ann_lower_kernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The conjuncts of a theorem as assumptions with the labels s1, s2, ..;     *)
(* the free variable of a goal with a given name.                            *)

let cbdann7b_label (s:string) : thm_tactic =
  fun th ->
    let cs = CONJUNCTS th in
    EVERY(map2 (fun i c -> LABEL_TAC (s ^ string_of_int i) c)
               (1--length cs) cs);;

(* The instance at the terms tms of the labelled assumption lab, a           *)
(* universally quantified implication, with its antecedent proved from the   *)
(* assumptions by rewriting, passed to ttac. (MP_TAC of the instance         *)
(* followed by ASM_REWRITE_TAC would rewrite the instance to T with the      *)
(* assumption itself.)                                                       *)

let cbdann7b_use (lab:string) (tms:term list) (ttac:thm_tactic) : tactic =
  fun (asl,w as gl) ->
    let th1 = ISPECL tms (assoc lab asl) in
    let ante = lhand(concl th1) in
    let pth =
      try EQT_ELIM(REWRITE_CONV (map snd asl) ante)
      with Failure _ ->
        failwith ("cbdann7b_use: antecedent of "^lab^" not proved") in
    ttac (MP th1 pth) gl;;

let cbdann7b_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("cbdann7b_fv: no free variable "^name);;

(* Abbreviations, for this file only (removed at the end), of the types of   *)
(* the matrices of GL2 of the adeles of a field on the type A, of the        *)
(* complex functions on them, of the finite factors of unit factorizations   *)
(* and of the archimedean factors over the fields on the types A and B.      *)

new_type_abbrev("ann7b_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("ann7b_fn",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`);;
new_type_abbrev("ann7b_ff",
 `:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`);;
new_type_abbrev("ann7b_fs",
 `:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`);;
new_type_abbrev("ann7b_ka",
 `:((A->complex)->complex)^2^2->complex`);;
new_type_abbrev("ann7b_la",
 `:((B->complex)->complex)^2^2->complex`);;
(* ========================================================================= *)
(* 1. GENERAL LEMMAS.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 1a. Products along lists in a commutative ring.                           *)
(* ------------------------------------------------------------------------- *)

let RING_MUL_ITLIST_APPEND = prove
 (`!(r:A ring) (c:K->A) l1 l2.
        (!x. c x IN ring_carrier r)
        ==> ITLIST (\x z. ring_mul r (c x) z) (APPEND l1 l2) (ring_1 r) =
            ring_mul r (ITLIST (\x z. ring_mul r (c x) z) l1 (ring_1 r))
                       (ITLIST (\x z. ring_mul r (c x) z) l2 (ring_1 r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ITLIST_APPEND] THEN
  MP_TAC(ISPECL [`r:A ring`; `c:K->A`; `l2:K list`; `ring_1(r:A ring)`]
    RING_MUL_ITLIST_SPLIT) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `c:K->A`; `l1:K list`;
    `ITLIST (\x z. ring_mul r ((c:K->A) x) z) l2 (ring_1(r:A ring))`]
    RING_MUL_ITLIST_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let RING_MUL_ITLIST_REVERSE = prove
 (`!(r:A ring) (c:K->A) l.
        (!x. c x IN ring_carrier r)
        ==> ITLIST (\x z. ring_mul r (c x) z) (REVERSE l) (ring_1 r) =
            ITLIST (\x z. ring_mul r (c x) z) l (ring_1 r)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[REVERSE] THEN
  ASM_SIMP_TAC[RING_MUL_ITLIST_APPEND] THEN REWRITE_TAC[ITLIST] THEN
  MP_TAC(ISPECL [`r:A ring`; `c:K->A`; `t:K list`; `ring_1(r:A ring)`]
    RING_MUL_ITLIST_SPLIT) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_REWRITE_TAC[]);;

let RING_MUL_ITLIST_REPLICATE = prove
 (`!(r:A ring) (c:K->A) q x.
        ITLIST (\x z. ring_mul r (c x) z) (REPLICATE q x) (ring_1 r) =
        ring_pow r (c x) q`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[REPLICATE; ITLIST; ring_pow]);;

let RING_MUL_ITLIST_FLAT = prove
 (`!(r:A ring) (c:K->A) (e:L->K) q l.
        (!x. c x IN ring_carrier r)
        ==> ITLIST (\x z. ring_mul r (c x) z)
              (ITLIST (\i acc. APPEND (REPLICATE q (e i)) acc) l [])
              (ring_1 r) =
            ITLIST (\i z. ring_mul r (ring_pow r (c (e i)) q) z) l
              (ring_1 r)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THEN
  ASM_SIMP_TAC[RING_MUL_ITLIST_APPEND; RING_MUL_ITLIST_REPLICATE]);;

let RING_PRODUCT_ITLIST_SWAP = prove
 (`!(r:A ring) (c:K->L->A) (s:K->bool) l.
        FINITE s /\ (!p i. p IN s ==> c p i IN ring_carrier r)
        ==> ring_product r s
              (\p. ITLIST (\i z. ring_mul r (c p i) z) l (ring_1 r)) =
            ITLIST (\i z. ring_mul r (ring_product r s (\p. c p i)) z) l
              (ring_1 r)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; RING_PRODUCT_1] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `\p:K. (c:K->L->A) p h`;
    `\p:K. ITLIST (\i z. ring_mul r ((c:K->L->A) p i) z) t
             (ring_1(r:A ring))`;
    `s:K->bool`] RING_PRODUCT_MUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `(c:K->L->A) p`; `t:L list`; `ring_1(r:A ring)`]
    RING_MUL_ITLIST_SPLIT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_1]; SIMP_TAC[]]);;

let RING_MUL_ITLIST_MERGE = prove
 (`!(r:A ring) (a:K->A) (b:K->A) l.
        (!i. a i IN ring_carrier r) /\ (!i. b i IN ring_carrier r)
        ==> ITLIST (\i z. ring_mul r (a i) z) l
              (ITLIST (\i z. ring_mul r (b i) z) l (ring_1 r)) =
            ITLIST (\i z. ring_mul r (ring_mul r (a i) (b i)) z) l
              (ring_1 r)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:K->A`; `t:K list`; `ring_1(r:A ring)`]
    RING_MUL_ITLIST_SPLIT) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:K->A`; `t:K list`; `ring_1(r:A ring)`]
    RING_MUL_ITLIST_SPLIT) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `a:K->A`; `t:K list`;
    `ring_mul r ((b:K->A) h)
       (ITLIST (\i z. ring_mul r (b i) z) t (ring_1(r:A ring)))`]
    RING_MUL_ITLIST_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `a:K->A`; `t:K list`;
    `ITLIST (\i z. ring_mul r ((b:K->A) i) z) t (ring_1(r:A ring))`]
    RING_MUL_ITLIST_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:A ring) x (ring_mul r pa (ring_mul r y pb)) =
    ring_mul r (ring_mul r x y) (ring_mul r pa pb)`) THEN
  ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* 1b. Diagonal matrices with REAL entries at one infinite place, as         *)
(* elements of GL2 of the adeles: at any place (real or not) they form a     *)
(* group under the multiplication of the entries. (The form of               *)
(* ANN_ARCH_TRANSLATION of FLT/cbd_ann_companion_kernel.ml, which is         *)
(* for complex entries at a place that is not real.)                         *)
(* ------------------------------------------------------------------------- *)

let ARCH_GL_INCL_AT_REAL_DIAGONAL_FORM = prove
 (`!(k:A ring) v r1 r2.
        v IN infinite_places k
        ==> arch_gl_incl_at k v
              (ring_mat2 (Cx r1) (Cx(&0)) (Cx(&0)) (Cx r2)) =
            ring_mat2
              (RESTRICTION (complex_embeddings k)
                 (\s. if (\x. norm(s x)) = v then Cx r1 else Cx(&1)),
               ring_1(finite_adele_ring(ring_of_integers k)))
              (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (RESTRICTION (complex_embeddings k)
                 (\s. if (\x. norm(s x)) = v then Cx r2 else Cx(&1)),
               ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
  SUBGOAL_THEN
   `!s. s IN complex_embeddings (k:A ring)
        ==> ((\x. norm(s x)) = (v:A->real) <=>
             s = infinite_place_embedding k v \/
             s = RESTRICTION (ring_carrier k)
                   (cnj o infinite_place_embedding k v))`
  (LABEL_TAC "pl") THENL
   [X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) v`;
                   `s:A->complex`] COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  SIMP_TAC[arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; ARITH_EQ; CNJ_CX; COND_ID] THEN
  REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING; PAIR_EQ;
              RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  USE_THEN "pl" (fun th -> FIRST_ASSUM(fun se ->
    REWRITE_TAC[MATCH_MP th se])) THEN
  ASM_CASES_TAC `s = infinite_place_embedding (k:A ring) v` THEN
  ASM_REWRITE_TAC[]);;

let ARCH_GL_INCL_AT_REAL_IDELE = prove
 (`!(k:A ring) v.
        v IN infinite_places k
        ==> (!r. ~(r = &0)
                 ==> ring_unit (adele_ring k)
                       (RESTRICTION (complex_embeddings k)
                          (\s. if (\x. norm(s x)) = v then Cx r else Cx(&1)),
                        ring_1(finite_adele_ring(ring_of_integers k)))) /\
            (!r1 r2.
                 ring_mul (adele_ring k)
                   (RESTRICTION (complex_embeddings k)
                      (\s. if (\x. norm(s x)) = v then Cx r1 else Cx(&1)),
                    ring_1(finite_adele_ring(ring_of_integers k)))
                   (RESTRICTION (complex_embeddings k)
                      (\s. if (\x. norm(s x)) = v then Cx r2 else Cx(&1)),
                    ring_1(finite_adele_ring(ring_of_integers k))) =
                 (RESTRICTION (complex_embeddings k)
                    (\s. if (\x. norm(s x)) = v then Cx(r1 * r2)
                         else Cx(&1)),
                  ring_1(finite_adele_ring(ring_of_integers k))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1] THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE] THEN CONJ_TAC THENL
     [REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_CNJ) THEN
      SUBGOAL_THEN
       `(\x. norm(RESTRICTION (ring_carrier (k:A ring))
                    (cnj o (s:A->complex)) x)) =
        (\x. norm(s x))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`k:A ring`; `s:A->complex`;
          `RESTRICTION (ring_carrier (k:A ring)) (cnj o (s:A->complex))`]
         COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN COND_CASES_TAC THEN
      REWRITE_TAC[CNJ_CX];
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING; PAIR_EQ;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN COND_CASES_TAC THEN
    REWRITE_TAC[CX_MUL; COMPLEX_MUL_LID]]);;

let ARCH_GL_INCL_AT_REAL_DIAGONAL = prove
 (`!(k:A ring) v.
        v IN infinite_places k
        ==> (!r1 r2.
                ~(r1 = &0) /\ ~(r2 = &0)
                ==> arch_gl_incl_at k v
                      (ring_mat2 (Cx r1) (Cx(&0)) (Cx(&0)) (Cx r2)) IN
                    group_carrier(general_linear_group(adele_ring k)) /\
                    (arch_gl_incl_at k v
                      (ring_mat2 (Cx r1) (Cx(&0)) (Cx(&0)) (Cx r2)))$1$2 =
                    ring_0(adele_ring k) /\
                    (arch_gl_incl_at k v
                      (ring_mat2 (Cx r1) (Cx(&0)) (Cx(&0)) (Cx r2)))$2$1 =
                    ring_0(adele_ring k)) /\
            arch_gl_incl_at k v
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) =
            ring_matrix_1 (adele_ring k) /\
            (!r1 r2 t1 t2.
                ~(r1 = &0) /\ ~(r2 = &0) /\ ~(t1 = &0) /\ ~(t2 = &0)
                ==> ring_matrix_mul (adele_ring k)
                      (arch_gl_incl_at k v
                        (ring_mat2 (Cx r1) (Cx(&0)) (Cx(&0)) (Cx r2)))
                      (arch_gl_incl_at k v
                        (ring_mat2 (Cx t1) (Cx(&0)) (Cx(&0)) (Cx t2))) =
                    arch_gl_incl_at k v
                      (ring_mat2 (Cx(r1 * t1)) (Cx(&0)) (Cx(&0))
                                 (Cx(r2 * t2))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP ARCH_GL_INCL_AT_REAL_DIAGONAL_FORM th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ARCH_GL_INCL_AT_REAL_IDELE) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING; COND_ID];
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MAT2_DIAGONAL_MUL o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;
(* ------------------------------------------------------------------------- *)
(* 1c. The infinite place below an infinite place of an extension            *)
(* (places_above of FLT/cuspspectral.ml): it exists and is unique.           *)
(* (INFINITE_PLACES_ABOVE_EXISTS of FLT/cbd_descent_casimir.ml is the        *)
(* other direction.)                                                         *)
(* ------------------------------------------------------------------------- *)

let INFINITE_PLACES_BELOW_EXISTS = prove
 (`!(k:A ring) (l:B ring) h w.
        ring_homomorphism (k,l) h /\ w IN infinite_places l
        ==> ?v. v IN infinite_places k /\ w IN places_above (k,l) h v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[places_above; IN_ELIM_THM; infinite_places; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `el:B->complex` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC
   `\x:A. norm(RESTRICTION (ring_carrier (k:A ring))
                 ((el:B->complex) o (h:A->B)) x)` THEN
  CONJ_TAC THENL
   [EXISTS_TAC
     `RESTRICTION (ring_carrier (k:A ring)) ((el:B->complex) o (h:A->B))` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `(el:B->complex) IN complex_embeddings l` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(el:B->complex) o (h:A->B)` THEN SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    CONJ_TAC THENL
     [EXISTS_TAC `el:B->complex` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RESTRICTION; o_THM]]]);;

let INFINITE_PLACES_BELOW_UNIQUE = prove
 (`!(k:A ring) (l:B ring) h v v' w.
        v IN infinite_places k /\ v' IN infinite_places k /\
        w IN places_above (k,l) h v /\ w IN places_above (k,l) h v'
        ==> v = v'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[places_above; IN_ELIM_THM; infinite_places; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `em1:A->complex` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `em2:A->complex` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT2) (ASSUME_TAC o CONJUNCT2))))
  THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(em1:A->complex) IN complex_embeddings k` THEN
  UNDISCH_TAC `(em2:A->complex) IN complex_embeddings k` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
  ASM_SIMP_TAC[]);;
(* Over a place of a number field without real places there are exactly      *)
(* [l:k] places of an extension l: the places above the place of an          *)
(* embedding gk are the absolute values of the [l:k] embeddings above gk     *)
(* (COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE), and two of these embeddings with the *)
(* same absolute value are equal, since gk is not real.                      *)

let COMPLEX_EMBEDDINGS_CNJ_COMPOSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (t:B->complex).
        ring_homomorphism (k,l) h
        ==> RESTRICTION (ring_carrier k)
              (RESTRICTION (ring_carrier l) (cnj o t) o h) =
            RESTRICTION (ring_carrier k)
              (cnj o RESTRICTION (ring_carrier k) (t o h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
  X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let INFINITE_PLACES_ABOVE_HAS_SIZE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->real).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        real_infinite_places k = {} /\ v IN infinite_places k
        ==> places_above (k,l) h v HAS_SIZE extension_degree (k,l) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY; infinite_places;
              IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nk") (CONJUNCTS_THEN2
   (LABEL_TAC "nl") (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2
     (LABEL_TAC "nr")
     (X_CHOOSE_THEN `gk:A->complex`
       (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "gk"))))))) THEN
  USE_THEN "gk" (LABEL_TAC "gx" o CONJUNCT2 o
    REWRITE_RULE[complex_embeddings; IN_ELIM_THM; EXTENSIONAL]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `gk:A->complex`]
    COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `places_above (k:A ring,l:B ring) h (\x. norm((gk:A->complex) x)) =
    IMAGE (\(t:B->complex) (y:B). norm(t y))
          {g | g IN complex_embeddings l /\
               RESTRICTION (ring_carrier k) (g o h) = gk}`
  SUBST1_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`t1:B->complex`; `t2:B->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `t2:B->complex`; `t1:B->complex`]
      COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `(gk:A->complex) IN real_embeddings k` MP_TAC THENL
     [REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t2:B->complex`]
        COMPLEX_EMBEDDINGS_CNJ_COMPOSE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ASM_REWRITE_TAC[NOT_IN_EMPTY]]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:B->real` THEN
  REWRITE_TAC[places_above; IN_IMAGE; IN_ELIM_THM; infinite_places] THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `t0:B->complex`
     (CONJUNCTS_THEN2 SUBST1_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `t0:B->complex` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[RESTRICTION; o_THM]]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "wv")) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B->complex`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "t0"))) THEN
  USE_THEN "t0" (LABEL_TAC "tx" o CONJUNCT2 o
    REWRITE_RULE[complex_embeddings; IN_ELIM_THM; EXTENSIONAL]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t0:B->complex`]
    COMPLEX_EMBEDDINGS_COMPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "gp")] THEN
  SUBGOAL_THEN
   `(\x:A. norm(RESTRICTION (ring_carrier k)
                  ((t0:B->complex) o (h:A->B)) x)) =
    (\x. norm((gk:A->complex) x))`
  (LABEL_TAC "ne") THENL
   [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THENL
     [USE_THEN "wv" (fun th -> FIRST_ASSUM(fun xin ->
        MP_TAC(MATCH_MP th xin))) THEN
      REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `gk:A->complex`;
    `RESTRICTION (ring_carrier (k:A ring)) ((t0:B->complex) o (h:A->B))`]
   COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "cb")) THENL
   [EXISTS_TAC `t0:B->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (ring_carrier (l:B ring)) (cnj o (t0:B->complex))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN X_GEN_TAC `y:B` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_NORM_CNJ];
    MATCH_MP_TAC COMPLEX_EMBEDDINGS_CNJ THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t0:B->complex`]
      COMPLEX_EMBEDDINGS_CNJ_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC COMPLEX_EMBEDDINGS_CNJ_CNJ THEN ASM_REWRITE_TAC[]]);;
(* ========================================================================= *)
(* 2. The designated partner at infinity, by kind.                           *)
(* ========================================================================= *)

(* The designated partner of a factor over l as a function of the factor:    *)
(* the split partner over a field k without real places, the real partner    *)
(* otherwise (cbd_arch_partner says that fa is this function of pa).         *)

let cbd_ann_lower_partner = new_definition
 `cbd_ann_lower_partner (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (pb:((B->complex)->complex)^2^2->complex) =
    if real_infinite_places k = {}
    then cbd_split_arch_partner (k,l) h sg pb
    else cbd_real_arch_partner (k,l) h sg pb`;;

let CBDANN7B_KIND_CASES = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        cbd_arch_kind (k,l) h
        ==> real_infinite_places k = {} /\
            (?iota. arch_algebra_embedding (k,l) h iota) \/
            ~(real_infinite_places k = {}) /\
            (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
            extension_degree (k,l) h = 2 /\ real_infinite_places l = {}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_kind] THEN
  ASM_CASES_TAC `real_infinite_places (k:A ring) = {}` THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let CBDANN7B_PARTNER_EQ = prove
 (`!(k:A ring) (l:B ring) h sg chis (pb:ann7b_la) (fb:ann7b_ka).
        cbd_arch_partner (k,l) h sg chis pb fb
        ==> fb = cbd_ann_lower_partner (k,l) h sg pb`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_ann_lower_partner] THEN
  MATCH_ACCEPT_TAC CBDANN7_ARCH_PARTNER_EQ);;

let CBDANN7B_PARTNER_ALGEBRA = prove
 (`!(k:A ring) (l:B ring) h sg (pb:ann7b_la).
        cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
        cbd_arch_kind (k,l) h /\ pb IN cbd_arch_accepted l
        ==> cbd_ann_lower_partner (k,l) h sg pb IN
            cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_lower_partner] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDANN7_PARTNER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `pb:ann7b_la` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The split partner is linear on the bi-invariant elements of the algebra   *)
(* (they are test factors, and the fibre integral is linear for every        *)
(* constant: LSKF_PARTNER_LINEAR of FLT/cbd_split_arch.ml).                  *)

let CBDANN7B_SPLIT_PARTNER_LINEAR = prove
 (`!(k:A ring) (l:B ring) h sg (pa:ann7b_la) (pb:ann7b_la) c1 c2.
        cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
        (?iota. arch_algebra_embedding (k,l) h iota) /\
        pa IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pa /\
        pb IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pb
        ==> cbd_split_arch_partner (k,l) h sg (\x. c1 * pa x + c2 * pb x) =
            (\x. c1 * cbd_split_arch_partner (k,l) h sg pa x +
                 c2 * cbd_split_arch_partner (k,l) h sg pb x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC LSKF_PARTNER_LINEAR THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cyc" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  CONJ_TAC THEN MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
  EXISTS_TAC `cbd_ktypes (l:B ring)` THEN ASM_REWRITE_TAC[]);;

(* The designated partner of a scalar multiple, in both kinds.               *)

let CBDANN7B_PARTNER_CMUL = prove
 (`!(k:A ring) (l:B ring) h sg (pb:ann7b_la) c.
        cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
        cbd_arch_kind (k,l) h /\
        pb IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pb
        ==> cbd_ann_lower_partner (k,l) h sg (\y. c * pb y) =
            (\x. c * cbd_ann_lower_partner (k,l) h sg pb x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_ann_lower_partner] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) o
    MATCH_MP CBDANN7B_KIND_CASES) THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `pb:ann7b_la`;
      `pb:ann7b_la`; `c:complex`; `Cx(&0)`] CBDANN7B_SPLIT_PARTNER_LINEAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `{0}`;
      `\i:num. (c:complex)`; `\i:num. (pb:ann7b_la)`]
     CR_ARCH_PARTNER_VSUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_SING]; ALL_TAC] THEN
    REWRITE_TAC[VSUM_SING]]);;
(* ========================================================================= *)
(* 3. The kernels of the pure tensors that are built from f by changing the  *)
(* archimedean factor and components at primes outside the bad set.          *)
(* ========================================================================= *)

(* The context (f a pure test function of the level ul with factorization    *)
(* fa, fs), data fa', fs' that STF_PURE_REPLACE accepts (fa' in the algebra  *)
(* and 0 where fa is; fs' p = fs p, or p outside s and fs' p spherical and   *)
(* 0 where fs p is), an operator t of the span of the translations, and:     *)
(* every pure tensor with the factor fa' and the components fs' has the      *)
(* horocycle kernel t applied to the kernel of f in the second variable.     *)
(* (The predicate cbd_ann_term_kernel of                                     *)
(* FLT/cbd_ann_companion_kernel.ml without its hypotheses on the real        *)
(* places and on accepted factors: the lower field may have a real place,    *)
(* and the designated partners there are not bi-invariant.)                  *)

let cbd_ann_lower_kernel = new_definition
 `cbd_ann_lower_kernel (k:A ring) ul s s1 (f:ann7b_fn) (fa:ann7b_ka)
     (fs:ann7b_fs) (fa':ann7b_ka) (fs':ann7b_fs)
     (t:ann7b_fn->ann7b_fn) <=>
    number_field k /\ cbd_level k s ul /\
    cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
    (?fq. is_unit_factorization k s1 f fa fq fs) /\
    fa' IN cbd_arch_algebra k (cbd_ktypes k) /\
    ((!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa x = Cx(&0))
     ==> (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> fa' x = Cx(&0))) /\
    (!p. p IN s1
         ==> fs' p = fs p \/
             ~(p IN s) /\ fs' p IN cbd_local_spherical k p /\
             ((!x. x IN group_carrier
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) p)))
                   ==> fs p x = Cx(&0))
              ==> (!x. x IN group_carrier
                              (general_linear_group
                                (fraction_ring
                                  (adic_completion_ring
                                     (ring_of_integers k) p)))
                       ==> fs' p x = Cx(&0)))) /\
    t IN ips_operator_span (cbd_ann_shifts k) /\
    (!f2 q2. cbd_pure_test_fn k (cbd_ktypes k) ul s1 f2 /\
             is_unit_factorization k s1 f2 fa' q2 fs'
             ==> !x y.
                    x IN group_carrier(general_linear_group(adele_ring k)) /\
                    y IN group_carrier(general_linear_group(adele_ring k))
                    ==> cbd_horocycle k f2 x y =
                        t (cbd_horocycle k f x) y)`;;

(* The conjuncts of the predicate as labelled assumptions lab1 to lab9.      *)

let cbdann7b_unfold (lab:string) : thm_tactic =
  fun th -> cbdann7b_label lab (GEN_REWRITE_RULE I [cbd_ann_lower_kernel] th);;

(* A pure tensor with the data of the predicate exists (STF_PURE_REPLACE).   *)

let CBDANN7B_TERM_EXISTS = prove
 (`!(k:A ring) ul s s1 (f:ann7b_fn) fa fs fa' fs' t.
      cbd_ann_lower_kernel k ul s s1 f fa fs fa' fs' t
      ==> ?f2 q2.
            cbd_pure_test_fn k (cbd_ktypes k) ul s1 f2 /\
            is_unit_factorization k s1 f2 fa' q2 fs'`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_unfold "h") THEN
  USE_THEN "h4" (X_CHOOSE_TAC `fq:ann7b_ff`) THEN
  W(fun gl ->
    let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "s"; v "ul"; v "s1"; v "f"; v "fa"; v "fq"; v "fs";
      v "fa'"; v "fs'"] STF_PURE_REPLACE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f3:ann7b_fn`
   (X_CHOOSE_THEN `q3:ann7b_ff`
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`f3:ann7b_fn`; `q3:ann7b_ff`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The base: the data of f itself, with the unit of the ring.                *)

let CBDANN7B_KERNEL_BASE = prove
 (`!(k:A ring) ul s s1 (f:ann7b_fn) fa fq fs.
      number_field k /\ cbd_level k s ul /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
      is_unit_factorization k s1 f fa fq fs /\
      fa IN cbd_arch_algebra k (cbd_ktypes k)
      ==> cbd_ann_lower_kernel k ul s s1 f fa fs fa fs
            (ring_1(cbd_ann_shift_ring k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_ann_lower_kernel] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `fq:ann7b_ff` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPEC `cbd_ann_shift_ring (k:A ring)` RING_1) THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING];
    MAP_EVERY X_GEN_TAC [`f2:ann7b_fn`; `q2:ann7b_ff`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")) THEN
    MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `y:ann7b_gl`] THEN STRIP_TAC THEN
    W(fun gl -> let v = cbdann7b_fv gl in
      MP_TAC(ISPECL
       [v "k"; `cbd_ktypes (k:A ring)`; `cbd_ktypes (k:A ring)`;
        v "ul"; v "ul"; v "s1"; v "f2"; v "f"; v "fa"; v "q2"; v "fq";
        v "fs"; v "fs"] CBDANN5_PURE_UNIQUE)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING; cbd_ann_shift] THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID]]);;
(* The operator of the power sum pw n at a prime p on the kernels: the sum   *)
(* of the translation by diag(pu,1)^-n at p and of N(p)^n times the          *)
(* translation by diag(1,pu)^-n at p (pu the chosen irreducible element).    *)

let cbd_ann_lower_prime_op = new_definition
 `cbd_ann_lower_prime_op (k:A ring) (p:A->bool) (n:num) =
    ring_add (cbd_ann_shift_ring k)
      (cbd_ann_shift k (cbd_ann_fin_elt k p (-- &n) (&0)))
      (\psi y.
         Cx(&(CARD(ring_carrier
                    (quotient_ring
                      (adic_completion_ring (ring_of_integers k) p)
                      (ideal_generated
                        (adic_completion_ring (ring_of_integers k) p)
                        {@wq. ring_irreducible
                                (adic_completion_ring (ring_of_integers k) p)
                                wq})))) pow n) *
         cbd_ann_shift k (cbd_ann_fin_elt k p (&0) (-- &n)) psi y)`;;

let CBDANN7B_PRIME_OP_IN_RING = prove
 (`!(k:A ring) p n.
      number_field k /\ prime_ideal (ring_of_integers k) p /\
      ~(p = {ring_0 k})
      ==> cbd_ann_lower_prime_op k p n IN
          ring_carrier(cbd_ann_shift_ring k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_lower_prime_op] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ANN_FINITE_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "el" o CONJUNCT1) THEN
  MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
  TRY(MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN REWRITE_TAC[ETA_AX]) THEN
  MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_REWRITE_TAC[]);;

(* One prime p outside the bad set: right convolution of the component with  *)
(* a power sum (ANN_POWER_SUM_KERNEL), on the kernels.                       *)

let CBDANN7B_PRIME_STEP = prove
 (`!(k:A ring) ul s s1 (f:ann7b_fn) fa fs fa' fs' t p n.
      cbd_ann_lower_kernel k ul s s1 f fa fs fa' fs' t /\
      prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
      p IN s1 /\ ~(p IN s) /\ fs' p IN cbd_local_spherical k p
      ==> cbd_ann_lower_kernel k ul s s1 f fa fs fa'
            (\q. if q = p
                 then hecke_convolution
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) p)))
                        (local_integral_set k p) complex_ring
                        (fs' p) (cbd_hecke_power_sum k p n)
                 else fs' q)
            (ring_mul (cbd_ann_shift_ring k)
               (cbd_ann_lower_prime_op k p n)
               t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ker") STRIP_ASSUME_TAC) THEN
  USE_THEN "ker" (cbdann7b_unfold "h") THEN
  USE_THEN "h3" (fun th ->
    let th' = GEN_REWRITE_RULE I [cbd_pure_test_fn] th in
    LABEL_TAC "fin" (CONJUNCT1 th') THEN
    LABEL_TAC "pr" (CONJUNCT1(CONJUNCT2 th'))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ANN_FINITE_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "el" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `cbd_ann_shift k (cbd_ann_fin_elt (k:A ring) p (-- &n) (&0)) IN
    ips_operator_span (cbd_ann_shifts k) /\
    cbd_ann_shift k (cbd_ann_fin_elt k p (&0) (-- &n)) IN
    ips_operator_span (cbd_ann_shifts k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_ann_lower_prime_op] THEN
  REWRITE_TAC[cbd_ann_lower_kernel] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q:A->bool = p` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN DISJ2_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[cbd_local_spherical] THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
        REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; GSYM cbd_local_spherical]
          THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `n:num`]
          ANN_POWER_SUM_SPHERICAL) THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_EQ_0_LEFT THEN
        REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP] THEN
        USE_THEN "h7" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
          (MP_TAC o CONJUNCT2 o CONJUNCT2)) THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN USE_THEN "h7" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[GSYM(CONJUNCT1(SPEC `k:A ring` CBDANN5B_SHIFT_RING))] THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN
      REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f2:ann7b_fn`; `q2:ann7b_ff`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")) THEN
  MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `y:ann7b_gl`] THEN STRIP_TAC THEN
  USE_THEN "ker" (X_CHOOSE_THEN `g0:ann7b_fn` (X_CHOOSE_THEN `q0:ann7b_ff`
    (CONJUNCTS_THEN2 (LABEL_TAC "p0") (LABEL_TAC "u0"))) o
    MATCH_MP CBDANN7B_TERM_EXISTS) THEN
  USE_THEN "h9" (fun th -> USE_THEN "p0" (fun p0 -> USE_THEN "u0"
    (fun u0 -> LABEL_TAC "k0" (MATCH_MP th (CONJ p0 u0))))) THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "p"; v "n"; v "s1"; v "g0"; v "fa'"; v "q0"; v "fs'";
      v "f2"; v "q2"; v "x"; v "y"] ANN_POWER_SUM_KERNEL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM cbd_ann_fin_elt] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (cbd_ann_fin_elt k p (-- &n) (&0)) (y:ann7b_gl) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k)
      (cbd_ann_fin_elt k p (&0) (-- &n)) y IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING; o_THM] THEN
  REWRITE_TAC[cbd_ann_shift] THEN ASM_SIMP_TAC[]);;
(* A list of power sums at one prime.                                        *)

let CBDANN7B_PRIME_LIST = prove
 (`!(k:A ring) ul s s1 (f:ann7b_fn) fa fs fa' fs' tz p.
      cbd_ann_lower_kernel k ul s s1 f fa fs fa' fs' tz /\
      prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
      p IN s1 /\ ~(p IN s) /\ fs' p IN cbd_local_spherical k p
      ==> !ns. cbd_ann_lower_kernel k ul s s1 f fa fs fa'
                 (\q. if q = p
                      then ITLIST
                             (\n z. hecke_convolution
                                      (general_linear_group
                                        (fraction_ring
                                          (adic_completion_ring
                                             (ring_of_integers k) p)))
                                      (local_integral_set k p) complex_ring
                                      z (cbd_hecke_power_sum k p n))
                             ns (fs' p)
                      else fs' q)
                 (ITLIST (\n z. ring_mul (cbd_ann_shift_ring k)
                                  (cbd_ann_lower_prime_op k p n) z) ns tz)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ker") STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ITLIST] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\q:A->bool. if q = p then (fs':ann7b_fs) p else fs' q) = fs'`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:A->bool` THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "ker" ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `ns:num list`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`p:A->bool`; `n:num`]
     (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CBDANN7B_PRIME_STEP) th))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
       (((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
      `local_integral_set (k:A ring) p`; `complex_ring`;
      `cbd_hecke_power_sum (k:A ring) p`; `ns:num list`;
      `(fs':ann7b_fs) p`]
     HECKE_CONVOLUTION_ITLIST_RIGHT_IN_HECKE_FUNCTIONS) THEN
    REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; GSYM cbd_local_spherical] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `m:num`]
      ANN_POWER_SUM_SPHERICAL) THEN
    USE_THEN "ker" (fun th -> REWRITE_TAC[CONJUNCT1
      (GEN_REWRITE_RULE I [cbd_ann_lower_kernel] th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `q:A->bool = p` THEN ASM_REWRITE_TAC[]);;

(* Lists of power sums at the primes of a finite set of primes outside the   *)
(* bad set.                                                                  *)

let CBDANN7B_PRIME_SET = prove
 (`!(k:A ring) ul s s1 (f:ann7b_fn) fa fs fa' fs' tz
    (ns:(A->bool)->num list).
      cbd_ann_lower_kernel k ul s s1 f fa fs fa' fs' tz
      ==> !w. FINITE w
              ==> (!p. p IN w
                       ==> prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k}) /\ p IN s1 /\ ~(p IN s) /\
                           fs' p IN cbd_local_spherical k p)
                  ==> cbd_ann_lower_kernel k ul s s1 f fa fs fa'
                        (\q. if q IN w
                             then ITLIST
                                    (\n z. hecke_convolution
                                             (general_linear_group
                                               (fraction_ring
                                                 (adic_completion_ring
                                                    (ring_of_integers k) q)))
                                             (local_integral_set k q)
                                             complex_ring
                                             z (cbd_hecke_power_sum k q n))
                                    (ns q) (fs' q)
                             else fs' q)
                        (ring_mul (cbd_ann_shift_ring k)
                           (ring_product (cbd_ann_shift_ring k) w
                              (\p. ITLIST
                                     (\n z. ring_mul (cbd_ann_shift_ring k)
                                              (cbd_ann_lower_prime_op k p n)
                                              z)
                                     (ns p)
                                     (ring_1(cbd_ann_shift_ring k))))
                           tz)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ker") THEN
  USE_THEN "ker" (cbdann7b_unfold "h") THEN
  SUBGOAL_THEN
   `(tz:ann7b_fn->ann7b_fn) IN ring_carrier(cbd_ann_shift_ring (k:A ring))`
  (LABEL_TAC "tz") THENL
   [REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN USE_THEN "h8" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; RING_PRODUCT_CLAUSES; ETA_AX] THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `w:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih")
    (CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "fw"))) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "gw")) THEN
  REMOVE_THEN "ih" (fun ih -> USE_THEN "gw" (fun gw ->
    LABEL_TAC "kw" (MP ih gw))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDANN7B_PRIME_OP_IN_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "po") THEN
  MP_TAC(ISPECL
   [`cbd_ann_shift_ring (k:A ring)`;
    `cbd_ann_lower_prime_op (k:A ring) p`;
    `(ns:(A->bool)->num list) p`;
    `ring_mul (cbd_ann_shift_ring (k:A ring))
       (ring_product (cbd_ann_shift_ring k) w
          (\p. ITLIST
                 (\n z. ring_mul (cbd_ann_shift_ring k)
                          (cbd_ann_lower_prime_op k p n) z)
                 ((ns:(A->bool)->num list) p)
                 (ring_1(cbd_ann_shift_ring k))))
       (tz:ann7b_fn->ann7b_fn)`] RING_MUL_ITLIST_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fp") (LABEL_TAC "sp")) THEN
  USE_THEN "kw" (fun th ->
    MP_TAC(SPEC `p:A->bool`
     (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CBDANN7B_PRIME_LIST) th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(ns:(A->bool)->num list) p`) THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_PRODUCT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[IN_INSERT] THEN
  ASM_CASES_TAC `q:A->bool = p` THEN ASM_REWRITE_TAC[]);;
(* ========================================================================= *)
(* 4. The archimedean pieces: what the two kinds of extensions give.         *)
(* ========================================================================= *)

(* The operator of the piece of i at a place w of l on the kernels over k    *)
(* (v the place of k below w, t = w(h a) = v a, e = 1 where the places       *)
(* split and e = 2 at the place C over R): the i-th power sum of             *)
(* x = t L(diag(t^-e,1) at v) and y = t^-1 L(diag(1,t^-e) at v).             *)

let cbd_ann_lower_place_op = new_definition
 `cbd_ann_lower_place_op (k:A ring) (v:A->real) (e:num) (t:real) (i:num) =
    ring_add (cbd_ann_shift_ring k)
      (ring_pow (cbd_ann_shift_ring k)
         (\psi y. Cx t *
                  cbd_ann_shift k
                    (arch_gl_incl_at k v
                      (ring_mat2 (Cx(inv t pow e)) (Cx(&0)) (Cx(&0)) (Cx(&1))))
                    psi y) i)
      (ring_pow (cbd_ann_shift_ring k)
         (\psi y. Cx(inv t) *
                  cbd_ann_shift k
                    (arch_gl_incl_at k v
                      (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(inv t pow e))))
                    psi y) i)`;;

(* What the proof uses of the kind of the extension at infinity, for the     *)
(* element a: a map vb from the infinite places of l to those of k below     *)
(* them and a number e with                                                  *)
(*  - e times the number of places above a place of k is the degree;         *)
(*  - the designated partner of the wave piece of i at w of a factor         *)
(*    vanishes on GL2 of the infinite adeles of k when that of the factor    *)
(*    does;                                                                  *)
(*  - the kernel of a tensor with the partner of the wave piece of i at w    *)
(*    is t^-i times the kernel of the tensor with the partner of the factor  *)
(*    translated by diag(1,t^-ei) at vb w, plus t^i times the kernel         *)
(*    translated by diag(t^-ei,1) at vb w, t = w(h a).                       *)

let cbd_ann_lower_wave_rule = new_definition
 `cbd_ann_lower_wave_rule (k:A ring,l:B ring) (h:A->B) (sg:B->B) (a:A)
     (vb:(B->real)->(A->real)) (e:num) <=>
    (!w. w IN infinite_places l
         ==> vb w IN infinite_places k /\ w IN places_above (k,l) h (vb w)) /\
    (!v. v IN infinite_places k
         ==> e * CARD(places_above (k,l) h v) = extension_degree (k,l) h) /\
    (!w i (pb:ann7b_la).
        w IN infinite_places l /\ pb IN cbd_arch_accepted l /\
        (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> cbd_ann_lower_partner (k,l) h sg pb x = Cx(&0))
        ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
                ==> cbd_ann_lower_partner (k,l) h sg
                      (cbd_arch_wave l w (&i * log(w(h a)))
                         (inv(sqrt(w(h a))) pow i) pb) x = Cx(&0)) /\
    (!w i (pb:ann7b_la) s (f:ann7b_fn) (f':ann7b_fn) fq fs x y.
        w IN infinite_places l /\ pb IN cbd_arch_accepted l /\
        is_unit_factorization k s f
          (cbd_ann_lower_partner (k,l) h sg pb) fq fs /\
        is_unit_factorization k s f'
          (cbd_ann_lower_partner (k,l) h sg
             (cbd_arch_wave l w (&i * log(w(h a)))
                (inv(sqrt(w(h a))) pow i) pb)) fq fs /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_horocycle k f' x y =
            Cx(inv(w(h a)) pow i) *
            cbd_horocycle k f x
              (ring_matrix_mul (adele_ring k)
                 (arch_gl_incl_at k (vb w)
                    (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0))
                               (Cx((inv(w(h a)) pow e) pow i)))) y) +
            Cx(w(h a) pow i) *
            cbd_horocycle k f x
              (ring_matrix_mul (adele_ring k)
                 (arch_gl_incl_at k (vb w)
                    (ring_mat2 (Cx((inv(w(h a)) pow e) pow i)) (Cx(&0))
                               (Cx(&0)) (Cx(&1)))) y))`;;

let cbdann7b_rule (lab:string) : thm_tactic =
  fun th ->
    cbdann7b_label lab (GEN_REWRITE_RULE I [cbd_ann_lower_wave_rule] th);;

let CBDANN7B_PLACE_BELOW = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        ring_homomorphism (k,l) h
        ==> ?vb. !w. w IN infinite_places l
                     ==> vb w IN infinite_places k /\
                         w IN places_above (k,l) h (vb w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
  REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INFINITE_PLACES_BELOW_EXISTS THEN ASM_REWRITE_TAC[]);;

let CBDANN7B_PLACE_POS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a v w.
        number_field k /\ a IN ring_carrier(ring_of_integers k) /\
        ~(a = ring_0 k) /\ v IN infinite_places k /\
        w IN places_above (k,l) h v
        ==> w(h a) = v a /\ &0 < w(h a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B->real)((h:A->B) a) = (v:A->real) a` SUBST1_TAC THENL
   [UNDISCH_TAC `(w:B->real) IN places_above (k:A ring,l:B ring) h v` THEN
    REWRITE_TAC[places_above; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN MATCH_MP_TAC INFINITE_PLACES_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]]);;

let CBDANN7B_REAL_WAVE_PARAMS = prove
 (`!t (i:num).
        &0 < t
        ==> (inv(sqrt t) pow i) pow 2 * exp(&i * log t) = &1 /\
            (inv(sqrt t) pow i) pow 2 * exp(--(&i * log t)) =
            (inv t pow 2) pow i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP (SPECL [`t:real`; `i:num`] REAL_EXP_LOG_SQRT_POW)
                         th]) THEN
  SUBGOAL_THEN `(inv(sqrt t) pow i) pow 2 = inv t pow i` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_POW] THEN
    SUBST1_TAC(ARITH_RULE `i * 2 = 2 * i`) THEN
    REWRITE_TAC[GSYM REAL_POW_POW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_POW_INV] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SQRT_POW_2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_MUL; REAL_POW_2] THEN
  ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_POW_ONE]);;
(* The rule where the infinite places split (k without real places): the     *)
(* partner of a wave piece is the wave piece of the partner (LS_K3_WAVE),    *)
(* then ANN_ARCH_WAVE_VALUES, _LINEAR and ANN_WAVE_KERNEL over k.            *)

let CBDANN7B_WAVE_RULE_SPLIT = prove
 (`!(k:A ring) (l:B ring) h sg a vb.
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      real_infinite_places k = {} /\
      (?iota. arch_algebra_embedding (k,l) h iota) /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      (!w. w IN infinite_places l
           ==> vb w IN infinite_places k /\ w IN places_above (k,l) h (vb w))
      ==> cbd_ann_lower_wave_rule (k,l) h sg a vb 1`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c1" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs)) THEN
  SUBGOAL_THEN
   `!(w:B->real) (i:num) (pb:ann7b_la).
        w IN infinite_places l /\ pb IN cbd_arch_accepted l
        ==> (vb:(B->real)->(A->real)) w IN infinite_places (k:A ring) /\
            &0 < inv(sqrt(w((h:A->B) a))) pow i /\
            exp(&i * log(w(h a))) = w(h a) pow i /\
            exp(--(&i * log(w(h a)))) = inv(w(h a)) pow i /\
            inv(sqrt(w(h a))) pow i * exp((&i * log(w(h a))) / &2) = &1 /\
            inv(sqrt(w(h a))) pow i * exp(--(&i * log(w(h a))) / &2) =
            inv(w(h a)) pow i /\
            cbd_split_arch_partner (k,l) h sg pb IN cbd_arch_accepted k /\
            cbd_split_arch_partner (k,l) h (sg:B->B)
              (cbd_arch_wave l w (&i * log(w(h a)))
                 (inv(sqrt(w(h a))) pow i) pb) =
            cbd_arch_wave k (vb w) (&i * log(w(h a)))
              (inv(sqrt(w(h a))) pow i)
              (cbd_split_arch_partner (k,l) h sg pb)`
  (LABEL_TAC "facts") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    cbdann7b_use "c7" [`w:B->real`] STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`;
      `(vb:(B->real)->(A->real)) w`; `w:B->real`] CBDANN7B_PLACE_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(SPECL [`(w:B->real)((h:A->B) a)`; `i:num`]
      REAL_EXP_LOG_SQRT_POW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LS_K3_ACCEPTED THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LS_K3_WAVE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_ann_lower_wave_rule; cbd_ann_lower_partner] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; REAL_POW_1] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`]
      INFINITE_PLACES_ABOVE_HAS_SIZE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[HAS_SIZE];
    MAP_EVERY X_GEN_TAC [`w:B->real`; `i:num`; `pb:ann7b_la`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "van"))) THEN
    cbdann7b_use "facts" [`w:B->real`; `i:num`; `pb:ann7b_la`]
      STRIP_ASSUME_TAC THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(vb:(B->real)->(A->real)) w`;
      `&i * log((w:B->real)((h:A->B) a))`;
      `inv(sqrt((w:B->real)((h:A->B) a))) pow i`;
      `cbd_split_arch_partner (k:A ring,l:B ring) h sg (pb:ann7b_la)`;
      `\x:((A->complex)->complex)^2^2. Cx(&0)`] ANN_ARCH_WAVE_VALUES) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(vb:(B->real)->(A->real)) w`;
      `&i * log((w:B->real)((h:A->B) a))`;
      `inv(sqrt((w:B->real)((h:A->B) a))) pow i`;
      `Cx(&0)`; `Cx(&0)`;
      `cbd_split_arch_partner (k:A ring,l:B ring) h sg (pb:ann7b_la)`;
      `cbd_split_arch_partner (k:A ring,l:B ring) h sg (pb:ann7b_la)`;
      `x:((A->complex)->complex)^2^2`] ANN_ARCH_WAVE_LINEAR) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    MAP_EVERY X_GEN_TAC
     [`w:B->real`; `i:num`; `pb:ann7b_la`; `s':(A->bool)->bool`;
      `f1:ann7b_fn`; `f2:ann7b_fn`; `fq:ann7b_ff`; `fs:ann7b_fs`;
      `x:ann7b_gl`; `y:ann7b_gl`] THEN
    DISCH_THEN(cbdann7b_label "u") THEN
    cbdann7b_use "facts" [`w:B->real`; `i:num`; `pb:ann7b_la`]
      (cbdann7b_label "e") THEN
    REMOVE_THEN "u4" (fun th -> USE_THEN "e8" (fun eq ->
      LABEL_TAC "u4" (REWRITE_RULE[eq] th))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(vb:(B->real)->(A->real)) w`;
      `&i * log((w:B->real)((h:A->B) a))`;
      `inv(sqrt((w:B->real)((h:A->B) a))) pow i`;
      `s':(A->bool)->bool`; `f1:ann7b_fn`;
      `cbd_split_arch_partner (k:A ring,l:B ring) h sg (pb:ann7b_la)`;
      `fq:ann7b_ff`; `fs:ann7b_fs`; `f2:ann7b_fn`;
      `x:ann7b_gl`; `y:ann7b_gl`] ANN_WAVE_KERNEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);;
(* The rule at the place C over R (k with one infinite place, real; l of     *)
(* degree 2 without real places): CR_ARCH_PARTNER_WAVE_ZERO and              *)
(* CR_ARCH_PARTNER_WAVE_KERNEL; there is one place of l.                     *)

let CBDANN7B_WAVE_RULE_REAL = prove
 (`!(k:A ring) (l:B ring) h sg a vb.
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      ~(real_infinite_places k = {}) /\
      (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
      extension_degree (k,l) h = 2 /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      (!w. w IN infinite_places l
           ==> vb w IN infinite_places k /\ w IN places_above (k,l) h (vb w))
      ==> cbd_ann_lower_wave_rule (k,l) h sg a vb 2`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c1" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs)) THEN
  SUBGOAL_THEN
   `!(w:B->real) (i:num) (pb:ann7b_la).
        w IN infinite_places l /\ pb IN cbd_arch_accepted l
        ==> &0 < inv(sqrt(w((h:A->B) a))) pow i /\
            exp(&i * log(w(h a))) = w(h a) pow i /\
            exp(--(&i * log(w(h a)))) = inv(w(h a)) pow i /\
            (inv(sqrt(w(h a))) pow i) pow 2 * exp(&i * log(w(h a))) = &1 /\
            (inv(sqrt(w(h a))) pow i) pow 2 * exp(--(&i * log(w(h a)))) =
            (inv(w(h a)) pow 2) pow i /\
            pb IN cbd_arch_algebra l (cbd_ktypes l) /\
            arch_bi_invariant l pb /\
            infinite_places (k:A ring) = {(vb:(B->real)->(A->real)) w} /\
            vb w IN real_infinite_places k`
  (LABEL_TAC "facts") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    cbdann7b_use "c8" [`w:B->real`] STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`;
      `(vb:(B->real)->(A->real)) w`; `w:B->real`] CBDANN7B_PLACE_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(SPECL [`(w:B->real)((h:A->B) a)`; `i:num`]
      CBDANN7B_REAL_WAVE_PARAMS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`(w:B->real)((h:A->B) a)`; `i:num`]
      REAL_EXP_LOG_SQRT_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th);
                  el 4 (CONJUNCTS th)]) THEN
    UNDISCH_TAC `(pb:ann7b_la) IN cbd_arch_accepted l` THEN
    REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th;
                                     CONJUNCT1(CONJUNCT2 th)]) THEN
    USE_THEN "c4" (X_CHOOSE_THEN `v:A->real` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `(vb:(B->real)->(A->real)) w IN infinite_places (k:A ring)` THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_ann_lower_wave_rule; cbd_ann_lower_partner] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `v':A->real` THEN
    USE_THEN "c4" (X_CHOOSE_THEN `v:A->real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPEC `l:B ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `el:B->complex`) THEN
    ABBREV_TAC `w0 = \x:B. norm((el:B->complex) x)` THEN
    SUBGOAL_THEN `(w0:B->real) IN infinite_places l` ASSUME_TAC THENL
     [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
      EXISTS_TAC `el:B->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`;
                   `w0:B->real`] CR_ARCH_QUADRATIC_PLACES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `places_above (k:A ring,l:B ring) h v = {w0}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(w:B->real) IN s /\ s SUBSET {w} ==> s = {w}`) THEN
      CONJ_TAC THENL
       [cbdann7b_use "c8" [`w0:B->real`] MP_TAC THEN
        UNDISCH_TAC `infinite_places (k:A ring) = {v}` THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th; IN_SING]) THEN
        MESON_TAC[];
        REWRITE_TAC[places_above; SUBSET; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      REWRITE_TAC[CARD_SING] THEN CONV_TAC NUM_REDUCE_CONV];
    MAP_EVERY X_GEN_TAC [`w:B->real`; `i:num`; `pb:ann7b_la`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "van"))) THEN
    cbdann7b_use "facts" [`w:B->real`; `i:num`; `pb:ann7b_la`]
      (cbdann7b_label "e") THEN
    MATCH_MP_TAC CR_ARCH_PARTNER_WAVE_ZERO THEN ASM_REWRITE_TAC[] THEN
    TRY(EXISTS_TAC `(vb:(B->real)->(A->real)) w` THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`w:B->real`; `i:num`; `pb:ann7b_la`; `s':(A->bool)->bool`;
    `f1:ann7b_fn`; `f2:ann7b_fn`; `fq:ann7b_ff`; `fs:ann7b_fs`;
    `x:ann7b_gl`; `y:ann7b_gl`] THEN
  DISCH_THEN(cbdann7b_label "u") THEN
  cbdann7b_use "facts" [`w:B->real`; `i:num`; `pb:ann7b_la`]
    (cbdann7b_label "e") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `(vb:(B->real)->(A->real)) w`; `w:B->real`;
    `&i * log((w:B->real)((h:A->B) a))`;
    `inv(sqrt((w:B->real)((h:A->B) a))) pow i`;
    `s':(A->bool)->bool`; `f1:ann7b_fn`; `fq:ann7b_ff`; `fs:ann7b_fs`;
    `f2:ann7b_fn`; `pb:ann7b_la`; `x:ann7b_gl`; `y:ann7b_gl`]
   (REWRITE_RULE[GSYM cbd_horocycle] CR_ARCH_PARTNER_WAVE_KERNEL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The rule holds in both kinds.                                             *)

let CBDANN7B_WAVE_RULE = prove
 (`!(k:A ring) (l:B ring) h sg a.
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      cbd_arch_kind (k,l) h /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
      ==> ?vb e. cbd_ann_lower_wave_rule (k,l) h sg a vb e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ACCEPT_TAC(el 2
      (CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th))));
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `vb:(B->real)->(A->real)` o
    MATCH_MP CBDANN7B_PLACE_BELOW) THEN
  EXISTS_TAC `vb:(B->real)->(A->real)` THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) o
    MATCH_MP CBDANN7B_KIND_CASES) THENL
   [EXISTS_TAC `1` THEN MATCH_MP_TAC CBDANN7B_WAVE_RULE_SPLIT;
    EXISTS_TAC `2` THEN MATCH_MP_TAC CBDANN7B_WAVE_RULE_REAL] THEN
  ASM_REWRITE_TAC[]);;
(* Powers of the real diagonal elements at a place.                          *)

let ARCH_GL_INCL_AT_REAL_DIAGONAL_POW = prove
 (`!(k:A ring) v r1 r2 n.
        v IN infinite_places k /\ ~(r1 = &0) /\ ~(r2 = &0)
        ==> group_pow (general_linear_group(adele_ring k))
              (arch_gl_incl_at k v
                 (ring_mat2 (Cx r1) (Cx(&0)) (Cx(&0)) (Cx r2))) n =
            arch_gl_incl_at k v
              (ring_mat2 (Cx(r1 pow n)) (Cx(&0)) (Cx(&0)) (Cx(r2 pow n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ARCH_GL_INCL_AT_REAL_DIAGONAL) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; real_pow;
                  CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_POW_EQ_0]);;

(* The operator of a place: it is in the ring, and its explicit form.        *)

let CBDANN7B_PLACE_OP = prove
 (`!(k:A ring) v e t i.
        v IN infinite_places k /\ &0 < t
        ==> cbd_ann_lower_place_op k v e t i IN
            ring_carrier(cbd_ann_shift_ring k) /\
            arch_gl_incl_at k v
              (ring_mat2 (Cx((inv t pow e) pow i)) (Cx(&0)) (Cx(&0))
                         (Cx(&1))) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            arch_gl_incl_at k v
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0))
                         (Cx((inv t pow e) pow i))) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            cbd_ann_lower_place_op k v e t i =
            (\psi y.
                Cx(t pow i) *
                cbd_ann_shift k
                  (arch_gl_incl_at k v
                     (ring_mat2 (Cx((inv t pow e) pow i)) (Cx(&0)) (Cx(&0))
                                (Cx(&1)))) psi y +
                Cx(inv t pow i) *
                cbd_ann_shift k
                  (arch_gl_incl_at k v
                     (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0))
                                (Cx((inv t pow e) pow i)))) psi y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(inv t pow e = &0) /\ ~((inv t pow e) pow i = &0) /\
                ~(&1 = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0; REAL_INV_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ARCH_GL_INCL_AT_REAL_DIAGONAL) THEN
  SUBGOAL_THEN
   `cbd_ann_shift k
      (arch_gl_incl_at (k:A ring) v
         (ring_mat2 (Cx(inv t pow e)) (Cx(&0)) (Cx(&0)) (Cx(&1)))) IN
    ips_operator_span (cbd_ann_shifts k) /\
    cbd_ann_shift k
      (arch_gl_incl_at k v
         (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(inv t pow e)))) IN
    ips_operator_span (cbd_ann_shifts k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_ann_lower_place_op] THEN
  ASM_SIMP_TAC[CBDANN5B_CMUL_POW; ETA_AX; CBDANN5B_SHIFT_POW;
               ARCH_GL_INCL_AT_REAL_DIAGONAL_POW] THEN
  REWRITE_TAC[REAL_POW_ONE; GSYM CX_POW] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
    MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_SIMP_TAC[];
    REWRITE_TAC[CBDANN5B_SHIFT_RING]]);;
(* ========================================================================= *)
(* 5. The archimedean chain on the kernels.                                  *)
(* ========================================================================= *)

(* One wave piece at one place of l.                                         *)

let CBDANN7B_PLACE_STEP = prove
 (`!(k:A ring) (l:B ring) h sg a vb e ul s s1 (f:ann7b_fn) fa fs
    (pb:ann7b_la) fs' tz w i.
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      cbd_arch_kind (k,l) h /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e /\
      cbd_ann_lower_kernel k ul s s1 f fa fs
        (cbd_ann_lower_partner (k,l) h sg pb) fs' tz /\
      pb IN cbd_arch_accepted l /\ w IN infinite_places l
      ==> cbd_arch_wave l w (&i * log(w(h a))) (inv(sqrt(w(h a))) pow i) pb
          IN cbd_arch_accepted l /\
          cbd_ann_lower_kernel k ul s s1 f fa fs
            (cbd_ann_lower_partner (k,l) h sg
               (cbd_arch_wave l w (&i * log(w(h a)))
                  (inv(sqrt(w(h a))) pow i) pb))
            fs'
            (ring_mul (cbd_ann_shift_ring k)
               (cbd_ann_lower_place_op k (vb w) e (w(h a)) i) tz)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c6" (cbdann7b_rule "r") THEN
  USE_THEN "c7" (cbdann7b_unfold "h") THEN
  USE_THEN "c1" (fun th ->
    LABEL_TAC "nl" (el 1
      (CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th)))) THEN
  cbdann7b_use "r1" [`w:B->real`]
    (CONJUNCTS_THEN2 (LABEL_TAC "vk") (LABEL_TAC "wa")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`;
    `(vb:(B->real)->(A->real)) w`; `w:B->real`] CBDANN7B_PLACE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tp" o CONJUNCT2) THEN
  MP_TAC(SPECL [`(w:B->real)((h:A->B) a)`; `i:num`]
    REAL_EXP_LOG_SQRT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "rp" o el 4 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`; `&i * log((w:B->real)((h:A->B) a))`;
    `inv(sqrt((w:B->real)((h:A->B) a))) pow i`; `pb:ann7b_la`]
   ANN_ARCH_WAVE_ACCEPTED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "wacc")] THEN
  USE_THEN "wacc" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(vb:(B->real)->(A->real)) w`; `e:num`;
    `(w:B->real)((h:A->B) a)`; `i:num`] CBDANN7B_PLACE_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun po ->
    let o1 = el 0 (CONJUNCTS po) and o4 = el 3 (CONJUNCTS po) in
    ASSUME_TAC(el 1 (CONJUNCTS po)) THEN ASSUME_TAC(el 2 (CONJUNCTS po)) THEN
    REWRITE_TAC[cbd_ann_lower_kernel] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN7B_PARTNER_ALGEBRA THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "wacc" MP_TAC THEN
      REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_TAC THEN
      USE_THEN "r3" (MATCH_MP_TAC o SPECL
        [`w:B->real`; `i:num`; `pb:ann7b_la`]) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "h6" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM(CONJUNCT1(SPEC `k:A ring` CBDANN5B_SHIFT_RING))] THEN
      MATCH_MP_TAC RING_MUL THEN
      REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC o1 THEN REWRITE_TAC[CBDANN5B_SHIFT_RING];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f2:ann7b_fn`; `q2:ann7b_ff`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")) THEN
    MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `y:ann7b_gl`] THEN STRIP_TAC THEN
    USE_THEN "c7" (X_CHOOSE_THEN `g0:ann7b_fn` (X_CHOOSE_THEN `q0:ann7b_ff`
      (CONJUNCTS_THEN2 (LABEL_TAC "p0") (LABEL_TAC "u0"))) o
      MATCH_MP CBDANN7B_TERM_EXISTS) THEN
    USE_THEN "u0" (fun u0 -> USE_THEN "u2" (fun u2 ->
      LABEL_TAC "v0"
        (MATCH_MP CBDANN5B_FACTORIZATION_FIN_SWAP (CONJ u0 u2)))) THEN
    USE_THEN "h9" (fun th -> USE_THEN "p0" (fun p0 -> USE_THEN "v0"
      (fun v0 -> LABEL_TAC "k0" (MATCH_MP th (CONJ p0 v0))))) THEN
    USE_THEN "r4" (MP_TAC o SPECL
     [`w:B->real`; `i:num`; `pb:ann7b_la`; `s1:(A->bool)->bool`;
      `g0:ann7b_fn`; `f2:ann7b_fn`; `q2:ann7b_ff`; `fs':ann7b_fs`;
      `x:ann7b_gl`; `y:ann7b_gl`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (arch_gl_incl_at k ((vb:(B->real)->(A->real)) w)
           (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0))
              (Cx((inv((w:B->real)((h:A->B) a)) pow e) pow i))))
        (y:ann7b_gl) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_matrix_mul (adele_ring k)
        (arch_gl_incl_at k (vb w)
           (ring_mat2 (Cx((inv(w(h a)) pow e) pow i)) (Cx(&0)) (Cx(&0))
              (Cx(&1))))
        y IN
      group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o4] THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING; o_THM] THEN
    REWRITE_TAC[cbd_ann_shift] THEN ASM_SIMP_TAC[] THEN
    CONV_TAC COMPLEX_RING));;
(* The wave pieces of i at the places of a list.                             *)

let CBDANN7B_PLACES_LIST = prove
 (`!(k:A ring) (l:B ring) h sg a vb e ul s s1 (f:ann7b_fn) fa fs
    (pb:ann7b_la) fs' tz i.
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      cbd_arch_kind (k,l) h /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e /\
      cbd_ann_lower_kernel k ul s s1 f fa fs
        (cbd_ann_lower_partner (k,l) h sg pb) fs' tz /\
      pb IN cbd_arch_accepted l
      ==> !ws. (!w. MEM w ws ==> w IN infinite_places l)
               ==> ITLIST (\w fb. cbd_arch_wave l w (&i * log(w(h a)))
                                    (inv(sqrt(w(h a))) pow i) fb) ws pb
                   IN cbd_arch_accepted l /\
                   cbd_ann_lower_kernel k ul s s1 f fa fs
                     (cbd_ann_lower_partner (k,l) h sg
                        (ITLIST (\w fb. cbd_arch_wave l w (&i * log(w(h a)))
                                          (inv(sqrt(w(h a))) pow i) fb)
                                ws pb))
                     fs'
                     (ITLIST (\w z. ring_mul (cbd_ann_shift_ring k)
                                      (cbd_ann_lower_place_op k (vb w) e
                                         (w(h a)) i) z) ws tz)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ITLIST; MEM] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w:B->real`; `ws:(B->real)list`] THEN
  DISCH_THEN(fun ih -> DISCH_THEN(fun mh ->
    ASSUME_TAC(REWRITE_RULE[] (SPEC `w:B->real` mh)) THEN
    MP_TAC ih THEN
    ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC mh THEN ASM_REWRITE_TAC[];
      STRIP_TAC])) THEN
  MATCH_MP_TAC CBDANN7B_PLACE_STEP THEN ASM_REWRITE_TAC[]);;

(* The pieces of the parts of a list (cbd_comp_wave of l and h a).           *)

let CBDANN7B_PARTS_LIST = prove
 (`!(k:A ring) (l:B ring) h sg a vb e ul s s1 (f:ann7b_fn) fa fs
    (pb:ann7b_la) fs' tz.
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      cbd_arch_kind (k,l) h /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e /\
      cbd_ann_lower_kernel k ul s s1 f fa fs
        (cbd_ann_lower_partner (k,l) h sg pb) fs' tz /\
      pb IN cbd_arch_accepted l
      ==> !ll. ITLIST (\i fb. cbd_comp_wave l (h a) i fb) ll pb
               IN cbd_arch_accepted l /\
               cbd_ann_lower_kernel k ul s s1 f fa fs
                 (cbd_ann_lower_partner (k,l) h sg
                    (ITLIST (\i fb. cbd_comp_wave l (h a) i fb) ll pb))
                 fs'
                 (ITLIST
                   (\i z. ring_mul (cbd_ann_shift_ring k)
                            (ring_product (cbd_ann_shift_ring k)
                               (infinite_places l)
                               (\w. cbd_ann_lower_place_op k (vb w) e
                                      (w(h a)) i))
                            z) ll tz)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c6" (cbdann7b_rule "r") THEN
  USE_THEN "c1" (fun th ->
    LABEL_TAC "nl" (el 1
      (CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th)))) THEN
  SUBGOAL_THEN `FINITE(infinite_places (l:B ring))` (LABEL_TAC "fl") THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(w:B->real) (i:num).
        w IN infinite_places l
        ==> cbd_ann_lower_place_op (k:A ring) ((vb:(B->real)->(A->real)) w) e
              (w((h:A->B) a)) i IN ring_carrier(cbd_ann_shift_ring k)`
  (LABEL_TAC "oc") THENL
   [REPEAT STRIP_TAC THEN
    cbdann7b_use "r1" [`w:B->real`] STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`;
      `(vb:(B->real)->(A->real)) w`; `w:B->real`] CBDANN7B_PLACE_POS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "c7" (fun th -> REWRITE_TAC[CONJUNCT1
        (GEN_REWRITE_RULE I [cbd_ann_lower_kernel] th)]);
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(vb:(B->real)->(A->real)) w`; `e:num`;
      `(w:B->real)((h:A->B) a)`; `i:num`] CBDANN7B_PLACE_OP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ITLIST] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `ll:num list`] THEN STRIP_TAC THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "l"; v "h"; v "sg"; v "a"; v "vb"; v "e"; v "ul"; v "s";
      v "s1"; v "f"; v "fa"; v "fs";
      `ITLIST (\i fb. cbd_comp_wave (l:B ring) ((h:A->B) a) i fb) ll
              (pb:ann7b_la)`;
      v "fs'";
      `ITLIST
        (\i z. ring_mul (cbd_ann_shift_ring (k:A ring))
                 (ring_product (cbd_ann_shift_ring k) (infinite_places l)
                    (\w. cbd_ann_lower_place_op k
                           ((vb:(B->real)->(A->real)) w) e
                           (w((h:A->B) a)) i))
                 z) ll (tz:ann7b_fn->ann7b_fn)`;
      v "i"] CBDANN7B_PLACES_LIST)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `list_of_set(infinite_places (l:B ring))`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MEM_LIST_OF_SET]; ALL_TAC] THEN
  REWRITE_TAC[GSYM cbd_comp_wave] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MUL_ITLIST_LIST_OF_SET THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_ann_lower_kernel]) THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING]);;
(* A scalar multiple of the archimedean factor.                              *)

let CBDANN7B_KERNEL_CMUL = prove
 (`!(k:A ring) ul s s1 (f:ann7b_fn) fa fs fa' fs' tz c.
      cbd_ann_lower_kernel k ul s s1 f fa fs fa' fs' tz
      ==> cbd_ann_lower_kernel k ul s s1 f fa fs (\x. Cx c * fa' x) fs'
            (\psi y. Cx c * tz psi y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ker") THEN
  USE_THEN "ker" (cbdann7b_unfold "h") THEN
  REWRITE_TAC[cbd_ann_lower_kernel] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN5_ARCH_ALGEBRA_CMUL THEN ASM_REWRITE_TAC[];
    USE_THEN "h6" (fun h6 -> DISCH_THEN(ASSUME_TAC o MATCH_MP h6)) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
    MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f2:ann7b_fn`; `q2:ann7b_ff`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")) THEN
  MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `y:ann7b_gl`] THEN STRIP_TAC THEN
  USE_THEN "ker" (X_CHOOSE_THEN `g0:ann7b_fn` (X_CHOOSE_THEN `q0:ann7b_ff`
    (CONJUNCTS_THEN2 (LABEL_TAC "p0") (LABEL_TAC "u0"))) o
    MATCH_MP CBDANN7B_TERM_EXISTS) THEN
  USE_THEN "u0" (fun u0 -> USE_THEN "u2" (fun u2 ->
    LABEL_TAC "v0"
      (MATCH_MP CBDANN5B_FACTORIZATION_FIN_SWAP (CONJ u0 u2)))) THEN
  USE_THEN "h9" (fun th -> USE_THEN "p0" (fun p0 -> USE_THEN "v0"
    (fun v0 -> LABEL_TAC "k0" (MATCH_MP th (CONJ p0 v0))))) THEN
  USE_THEN "p2" (LABEL_TAC "z2" o MATCH_MP CBDANN5_PURE_ZERO_OFF) THEN
  USE_THEN "p0" (LABEL_TAC "z0" o MATCH_MP CBDANN5_PURE_ZERO_OFF) THEN
  SUBGOAL_THEN `(f2:ann7b_fn) = (\pt. Cx c * (g0:ann7b_fn) pt)` SUBST1_TAC
  THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `pt:ann7b_gl` THEN
    ASM_CASES_TAC
     `(pt:ann7b_gl) IN group_carrier(general_linear_group(adele_ring k))`
    THENL
     [USE_THEN "u2" (MP_TAC o SPEC `pt:ann7b_gl` o last o CONJUNCTS o
        GEN_REWRITE_RULE I [is_unit_factorization]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "v0" (MP_TAC o SPEC `pt:ann7b_gl` o last o CONJUNCTS o
        GEN_REWRITE_RULE I [is_unit_factorization]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC];
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_horocycle (k:A ring) (\pt:ann7b_gl. Cx c * (g0:ann7b_fn) pt) x y =
    Cx c * cbd_horocycle k g0 x y`
  SUBST1_TAC THENL
   [REWRITE_TAC[cbd_horocycle; MEASURE_INTEGRAL_CX_LMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 6. The corner of vanishing partners: ANN_LOWER_ARCH_ZERO.                 *)
(* ========================================================================= *)

let CBDANN7B_WAVE_PIECE_ACCEPTED = prove
 (`!(k:A ring) (l:B ring) h sg a vb e (pb:ann7b_la) w i.
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e /\
      pb IN cbd_arch_accepted l /\ w IN infinite_places l
      ==> cbd_arch_wave l w (&i * log(w(h a))) (inv(sqrt(w(h a))) pow i) pb
          IN cbd_arch_accepted l`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c5" (cbdann7b_rule "r") THEN
  USE_THEN "c1" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs)) THEN
  cbdann7b_use "r1" [`w:B->real`] STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`;
    `(vb:(B->real)->(A->real)) w`; `w:B->real`] CBDANN7B_PLACE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`(w:B->real)((h:A->B) a)`; `i:num`]
    REAL_EXP_LOG_SQRT_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 4 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`; `&i * log((w:B->real)((h:A->B) a))`;
    `inv(sqrt((w:B->real)((h:A->B) a))) pow i`; `pb:ann7b_la`]
   ANN_ARCH_WAVE_ACCEPTED) THEN
  ASM_REWRITE_TAC[]);;
let CBDANN7B_ZERO_PLACES = prove
 (`!(k:A ring) (l:B ring) h sg a vb e (pb:ann7b_la) i.
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e /\
      pb IN cbd_arch_accepted l
      ==> !ws. (!w. MEM w ws ==> w IN infinite_places l)
               ==> ITLIST (\w fb. cbd_arch_wave l w (&i * log(w(h a)))
                                    (inv(sqrt(w(h a))) pow i) fb) ws pb
                   IN cbd_arch_accepted l /\
                   ((!x. x IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                         ==> cbd_ann_lower_partner (k,l) h sg pb x = Cx(&0))
                    ==> (!x. x IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                             ==> cbd_ann_lower_partner (k,l) h sg
                                   (ITLIST
                                     (\w fb. cbd_arch_wave l w
                                               (&i * log(w(h a)))
                                               (inv(sqrt(w(h a))) pow i) fb)
                                     ws pb) x = Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c5" (cbdann7b_rule "r") THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ITLIST; MEM] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w:B->real`; `ws:(B->real)list`] THEN
  DISCH_THEN(fun ih -> DISCH_THEN(fun mh ->
    ASSUME_TAC(REWRITE_RULE[] (SPEC `w:B->real` mh)) THEN
    MP_TAC ih THEN
    ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC mh THEN ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "acc") (LABEL_TAC "zer"))])) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN7B_WAVE_PIECE_ACCEPTED THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `sg:B->B`; `vb:(B->real)->(A->real)`; `e:num`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    USE_THEN "r3" (MATCH_MP_TAC o SPECL
     [`w:B->real`; `i:num`;
      `ITLIST (\w fb. cbd_arch_wave (l:B ring) w (&i * log(w((h:A->B) a)))
                        (inv(sqrt(w(h a))) pow i) fb) ws (pb:ann7b_la)`]) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "zer" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let CBDANN7B_ZERO_PARTS = prove
 (`!(k:A ring) (l:B ring) h sg a vb e (pb:ann7b_la).
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e /\
      pb IN cbd_arch_accepted l
      ==> !ll. ITLIST (\i fb. cbd_comp_wave l (h a) i fb) ll pb
               IN cbd_arch_accepted l /\
               ((!x. x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                     ==> cbd_ann_lower_partner (k,l) h sg pb x = Cx(&0))
                ==> (!x. x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                         ==> cbd_ann_lower_partner (k,l) h sg
                               (ITLIST (\i fb. cbd_comp_wave l (h a) i fb)
                                       ll pb) x = Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c1" (fun th ->
    LABEL_TAC "nl" (el 1
      (CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th)))) THEN
  SUBGOAL_THEN `FINITE(infinite_places (l:B ring))` (LABEL_TAC "fl") THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ITLIST] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `ll:num list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "acc") (LABEL_TAC "zer")) THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "l"; v "h"; v "sg"; v "a"; v "vb"; v "e";
      `ITLIST (\i fb. cbd_comp_wave (l:B ring) ((h:A->B) a) i fb) ll
              (pb:ann7b_la)`;
      v "i"] CBDANN7B_ZERO_PLACES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `list_of_set(infinite_places (l:B ring))`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MEM_LIST_OF_SET]; ALL_TAC] THEN
  REWRITE_TAC[GSYM cbd_comp_wave] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zs")) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "zs" MATCH_MP_TAC THEN USE_THEN "zer" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;
(* The statement ANN_LOWER_ARCH_ZERO: the designated partner of a term of    *)
(* the companion of pa vanishes on GL2 of the infinite adeles of k when the  *)
(* designated partner of pa does.                                            *)

let ANN_LOWER_ARCH_ZERO = prove
 (`!(k:A ring) (l:B ring) h sg a pa fa j faj.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     pa IN cbd_arch_accepted l /\ j < cbd_comp_card l (h a) /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k)
       (cbd_comp_arch l (h a) j pa) faj /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa x = Cx(&0))
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> faj x = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `a:A`]
    CBDANN7B_WAVE_RULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vb:(B->real)->(A->real)`
    (X_CHOOSE_THEN `e:num` (LABEL_TAC "rule"))) THEN
  USE_THEN "c9" (SUBST1_TAC o MATCH_MP CBDANN7B_PARTNER_EQ) THEN
  USE_THEN "c8" (fun c8 -> USE_THEN "c10" (fun c10 ->
    LABEL_TAC "pz"
      (REWRITE_RULE[MATCH_MP CBDANN7B_PARTNER_EQ c8] c10))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `a:A`;
    `vb:(B->real)->(A->real)`; `e:num`; `pa:ann7b_la`]
   CBDANN7B_ZERO_PARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `EL j (cbd_comp_list (l:B ring) ((h:A->B) a))`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zacc") (LABEL_TAC "zi")) THEN
  USE_THEN "zi" (fun zi -> USE_THEN "pz" (fun pz ->
    LABEL_TAC "zz" (MP zi pz))) THEN
  REWRITE_TAC[cbd_comp_arch] THEN
  W(fun (asl,w) ->
    let lam = rand(rator(lhand(rand(snd(dest_forall w))))) in
    let c = lhand(body lam) in
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `ITLIST (\i fb. cbd_comp_wave (l:B ring) ((h:A->B) a) i fb)
              (EL j (cbd_comp_list l (h a))) (pa:ann7b_la)`;
      c] CBDANN7B_PARTNER_CMUL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "zacc" MP_TAC THEN
    REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO]);;
(* ========================================================================= *)
(* 7. The kernel of a term of the lower companion.                           *)
(* ========================================================================= *)

(* The tensors over k with the partner of a composite of pieces at infinity  *)
(* (times a scalar) and lists of power sums at the primes of a.              *)

let CBDANN7B_TERM_DATA = prove
 (`!(k:A ring) (l:B ring) h sg a vb e u s Uk Ul M s1 (f:ann7b_fn)
    (pa:ann7b_la) psl fa fq fs c ll (ns:(A->bool)->num list).
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      cbd_arch_kind (k,l) h /\
      cbd_comparison_levels (k,l) h sg u s Uk Ul /\
      cbd_annihilator_pair (k,l) h s Uk Ul M a /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e /\
      cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
      is_unit_factorization k s1 f fa fq fs /\
      pa IN cbd_arch_accepted l /\
      (!Q. Q IN cbd_ann_primes l (h a)
           ==> psl Q IN cbd_local_spherical l Q) /\
      cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
      (!p. p IN cbd_ann_primes k a
           ==> p IN s1 /\
               cbd_local_partner (k,l) h sg p
                 (cbd_fibre_tensor (k,l) h p psl) (fs p))
      ==> ITLIST (\i fb. cbd_comp_wave l (h a) i fb) ll pa
          IN cbd_arch_accepted l /\
          cbd_ann_lower_kernel k Uk s s1 f fa fs
            (\x. Cx c *
                 cbd_ann_lower_partner (k,l) h sg
                   (ITLIST (\i fb. cbd_comp_wave l (h a) i fb) ll pa) x)
            (\q. if q IN cbd_ann_primes k a
                 then ITLIST
                        (\n z. hecke_convolution
                                 (general_linear_group
                                   (fraction_ring
                                     (adic_completion_ring
                                        (ring_of_integers k) q)))
                                 (local_integral_set k q) complex_ring
                                 z (cbd_hecke_power_sum k q n))
                        (ns q) (fs q)
                 else fs q)
            (\psi y.
               Cx c *
               ITLIST
                 (\i z. ring_mul (cbd_ann_shift_ring k)
                          (ring_product (cbd_ann_shift_ring k)
                             (infinite_places l)
                             (\w. cbd_ann_lower_place_op k (vb w) e
                                    (w(h a)) i))
                          z) ll
                 (ring_mul (cbd_ann_shift_ring k)
                    (ring_product (cbd_ann_shift_ring k)
                       (cbd_ann_primes k a)
                       (\p. ITLIST
                              (\n z. ring_mul (cbd_ann_shift_ring k)
                                       (cbd_ann_lower_prime_op k p n) z)
                              (ns p) (ring_1(cbd_ann_shift_ring k))))
                    (ring_1(cbd_ann_shift_ring k))) psi y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c11" (SUBST_ALL_TAC o MATCH_MP CBDANN7B_PARTNER_EQ) THEN
  USE_THEN "c5" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_annihilator_pair] th) in
    let e1 = CONJUNCTS(GEN_REWRITE_RULE I [cbd_annihilator_element]
                         (el 0 cs)) in
    LABEL_TAC "ao" (el 3 e1) THEN LABEL_TAC "anz" (el 4 e1) THEN
    X_CHOOSE_THEN `ml:B->bool` (fun th2 ->
      LABEL_TAC "hanz" (el 4 (CONJUNCTS
        (GEN_REWRITE_RULE I [cbd_annihilator_element] th2)))) (el 1 cs) THEN
    LABEL_TAC "unr" (el 2 cs)) THEN
  USE_THEN "c4" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_comparison_levels] th) in
    LABEL_TAC "lev" (el 0 cs) THEN LABEL_TAC "ram" (last cs)) THEN
  USE_THEN "c1" (fun th ->
    LABEL_TAC "nk" (el 0
      (CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th)))) THEN
  USE_THEN "c7" (fun th ->
    let th' = GEN_REWRITE_RULE I [cbd_pure_test_fn] th in
    LABEL_TAC "fin" (CONJUNCT1 th') THEN
    LABEL_TAC "pr" (CONJUNCT1(CONJUNCT2 th'))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `s:(A->bool)->bool`;
    `a:A`;
    `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`]
   CBDANN7_LOWER_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "lp")] THEN
  SUBGOAL_THEN
   `!p. p IN cbd_ann_primes (k:A ring) a
        ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
            p IN s1 /\ ~(p IN s) /\
            (fs:ann7b_fs) p IN cbd_local_spherical k p`
  (LABEL_TAC "good") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    cbdann7b_use "lp" [`p:A->bool`] MP_TAC THEN
    cbdann7b_use "c12" [`p:A->bool`] MP_TAC THEN
    REWRITE_TAC[cbd_local_partner] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(cbd_ann_primes (k:A ring) a)` (LABEL_TAC "fp") THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s1:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `pa:ann7b_la`]
    CBDANN7B_PARTNER_ALGEBRA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "c9" MP_TAC THEN
    REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "palg")] THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "Uk"; v "s"; v "s1"; v "f";
      `cbd_ann_lower_partner (k:A ring,l:B ring) h sg (pa:ann7b_la)`;
      v "fq"; v "fs"] CBDANN7B_KERNEL_BASE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "kb")] THEN
  USE_THEN "kb" (fun kb ->
    MP_TAC(SPEC `cbd_ann_primes (k:A ring) a`
     (SPEC `ns:(A->bool)->num list`
       (MATCH_MP CBDANN7B_PRIME_SET kb)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "kf") THEN
  W(fun (asl,w) ->
    let get lab = assoc lab asl in
    MP_TAC(SPEC `ll:num list`
     (MATCH_MP CBDANN7B_PARTS_LIST
       (end_itlist CONJ
         (map get ["c1"; "c2"; "c3"; "ao"; "anz"; "c6"; "kf"; "c9"]))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o SPEC `c:real` o MATCH_MP CBDANN7B_KERNEL_CMUL)) THEN
  ASM_REWRITE_TAC[]);;
(* What the bundles of hypotheses give for the lower field.                  *)

let CBDANN7B_LOWER_FACTS = prove
 (`!(k:A ring) (l:B ring) h sg a u s Uk Ul M
    (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex).
      cbd_cyclic_extension (k,l) h sg /\
      cbd_comparison_levels (k,l) h sg u s Uk Ul /\
      cbd_annihilator_pair (k,l) h s Uk Ul M a /\
      (!Q. Q IN cbd_ann_primes l (h a)
           ==> psl Q IN cbd_local_spherical l Q)
      ==> number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
          cbd_level k s Uk /\
          a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
          ~(h a = ring_0 l) /\
          cbd_annihilator_element k Uk M a /\
          (!p. p IN cbd_ann_primes k a
               ==> prime_ideal (ring_of_integers k) p /\
                   ~(p = {ring_0 k}) /\ a IN p /\ ~(p IN s) /\
                   (!Q. Q IN prime_fibre (k,l) h p
                        ==> ramification_index
                              (ring_of_integers k,ring_of_integers l) h Q =
                            1 /\
                            psl Q IN cbd_local_spherical l Q))`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c3" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_annihilator_pair] th) in
    let e1 = CONJUNCTS(GEN_REWRITE_RULE I [cbd_annihilator_element]
                         (el 0 cs)) in
    LABEL_TAC "ae" (el 0 cs) THEN
    LABEL_TAC "ao" (el 3 e1) THEN LABEL_TAC "anz" (el 4 e1) THEN
    X_CHOOSE_THEN `ml:B->bool` (fun th2 ->
      LABEL_TAC "hanz" (el 4 (CONJUNCTS
        (GEN_REWRITE_RULE I [cbd_annihilator_element] th2)))) (el 1 cs) THEN
    LABEL_TAC "unr" (el 2 cs)) THEN
  USE_THEN "c2" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_comparison_levels] th) in
    LABEL_TAC "lev" (el 0 cs) THEN LABEL_TAC "ram" (last cs)) THEN
  USE_THEN "c1" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `s:(A->bool)->bool`;
    `a:A`;
    `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`]
   CBDANN7_LOWER_PRIMES) THEN
  ASM_REWRITE_TAC[]);;
(* The j-th term ej of the lower companion: it is a pure test function, and  *)
(* its kernel is the coefficient of the j-th composition times the operator  *)
(* of the pieces applied to the kernel of f.                                 *)

let CBDANN7B_TERM_KERNEL = prove
 (`!(k:A ring) (l:B ring) h sg a vb e u s Uk Ul M s1 (f:ann7b_fn)
    (pa:ann7b_la) psl fa fq fs j (ej:ann7b_fn) fj fq' (dk:ann7b_fs).
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      cbd_arch_kind (k,l) h /\
      cbd_comparison_levels (k,l) h sg u s Uk Ul /\
      cbd_annihilator_pair (k,l) h s Uk Ul M a /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e /\
      cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
      is_unit_factorization k s1 f fa fq fs /\
      pa IN cbd_arch_accepted l /\
      (!Q. Q IN cbd_ann_primes l (h a)
           ==> psl Q IN cbd_local_spherical l Q) /\
      cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
      (!p. p IN cbd_ann_primes k a
           ==> p IN s1 /\
               cbd_local_partner (k,l) h sg p
                 (cbd_fibre_tensor (k,l) h p psl) (fs p)) /\
      j < cbd_comp_card l (h a) /\
      cbd_arch_partner (k,l) h sg (cbd_ktypes k)
        (cbd_comp_arch l (h a) j pa) fj /\
      (!p. p IN cbd_ann_primes k a
           ==> cbd_local_partner (k,l) h sg p
                 (cbd_fibre_tensor (k,l) h p
                    (\Q. hecke_convolution
                           (general_linear_group
                             (fraction_ring
                               (adic_completion_ring (ring_of_integers l) Q)))
                           (local_integral_set l Q) complex_ring
                           (psl Q) (cbd_comp_fin l (h a) j Q)))
                 (dk p)) /\
      (!pt. ~(pt IN group_carrier(general_linear_group(adele_ring k)))
           ==> ej pt = Cx(&0)) /\
      is_unit_factorization k s1 ej fj fq' (\p. if a IN p then dk p else fs p)
      ==> cbd_pure_test_fn k (cbd_ktypes k) Uk s1 ej /\
          !x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                y IN group_carrier(general_linear_group(adele_ring k))
                ==> cbd_horocycle k ej x y =
                    Cx(FST(ITLIST
                            (\i cs. (--(inv(product (infinite_places l)
                                              (\v. v (h a))) pow i) /
                                     &(i + SND cs) * FST cs,
                                     i + SND cs))
                            (EL j (cbd_comp_list l (h a))) (&1,0))) *
                    ITLIST
                      (\i z. ring_mul (cbd_ann_shift_ring k)
                               (ring_product (cbd_ann_shift_ring k)
                                  (infinite_places l)
                                  (\w. cbd_ann_lower_place_op k (vb w) e
                                         (w(h a)) i))
                               z)
                      (EL j (cbd_comp_list l (h a)))
                      (ring_mul (cbd_ann_shift_ring k)
                         (ring_product (cbd_ann_shift_ring k)
                            (cbd_ann_primes k a)
                            (\p. ITLIST
                                   (\n z. ring_mul (cbd_ann_shift_ring k)
                                            (cbd_ann_lower_prime_op k p n) z)
                                   (REVERSE
                                     (ITLIST
                                       (\i acc.
                                          APPEND
                                           (REPLICATE
                                             (CARD(prime_fibre (k,l) h p))
                                             (extension_degree (k,l) h DIV
                                              CARD(prime_fibre (k,l) h p) *
                                              i *
                                              num_of_int
                                               (dedekind_valuation
                                                 (ring_of_integers k,k) I p
                                                 a)))
                                           acc)
                                       (EL j (cbd_comp_list l (h a))) []))
                                   (ring_1(cbd_ann_shift_ring k))))
                         (ring_1(cbd_ann_shift_ring k)))
                      (cbd_horocycle k f x) y`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  W(fun (asl,w) ->
    let get lab = assoc lab asl in
    cbdann7b_label "lf" (MATCH_MP CBDANN7B_LOWER_FACTS
     (end_itlist CONJ (map get ["c1"; "c4"; "c5"; "c10"])))) THEN
  USE_THEN "c14" (MP_TAC o MATCH_MP CBDANN7B_PARTNER_EQ) THEN
  REWRITE_TAC[cbd_comp_arch] THEN
  W(fun (asl,w) ->
    let get lab = assoc lab asl in
    let lam = rand(rand(lhand w)) in
    let cc = lhand(body lam) in
    let cr = rand cc in
    let td = SPECL
      [cr; `EL j (cbd_comp_list (l:B ring) ((h:A->B) a))`;
       `\p:A->bool.
          REVERSE
           (ITLIST
             (\i acc.
                APPEND
                 (REPLICATE (CARD(prime_fibre (k:A ring,l:B ring) h p))
                   (extension_degree (k,l) h DIV
                    CARD(prime_fibre (k,l) h p) * i *
                    num_of_int
                     (dedekind_valuation (ring_of_integers k,k) I p (a:A))))
                 acc)
             (EL j (cbd_comp_list l (h a))) [])`]
      (MATCH_MP CBDANN7B_TERM_DATA
        (end_itlist CONJ (map get
          ["c1"; "c2"; "c3"; "c4"; "c5"; "c6"; "c7"; "c8"; "c9"; "c10";
           "c11"; "c12"]))) in
    CONJUNCTS_THEN2 (LABEL_TAC "zacc") (LABEL_TAC "kt") (BETA_RULE td) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `ITLIST (\i fb. cbd_comp_wave (l:B ring) ((h:A->B) a) i fb)
              (EL j (cbd_comp_list l (h a))) (pa:ann7b_la)`;
      cc] CBDANN7B_PARTNER_CMUL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "zacc" MP_TAC THEN
    REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  USE_THEN "kt" (cbdann7b_unfold "h") THEN
  USE_THEN "h3" (fun th ->
    LABEL_TAC "pr" (CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [cbd_pure_test_fn] th)))) THEN
  SUBGOAL_THEN
   `!p. p IN s1
        ==> (if (a:A) IN p then (dk:ann7b_fs) p else (fs:ann7b_fs) p) =
            (if p IN cbd_ann_primes (k:A ring) a
             then ITLIST
                   (\n z. hecke_convolution
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring (ring_of_integers k) p)))
                            (local_integral_set k p) complex_ring
                            z (cbd_hecke_power_sum k p n))
                   (REVERSE
                     (ITLIST
                       (\i acc.
                          APPEND
                           (REPLICATE (CARD(prime_fibre (k,l:B ring) h p))
                             (extension_degree (k,l) h DIV
                              CARD(prime_fibre (k,l) h p) * i *
                              num_of_int
                               (dedekind_valuation (ring_of_integers k,k) I p
                                  a)))
                           acc)
                       (EL j (cbd_comp_list l ((h:A->B) a))) []))
                   (fs p)
             else fs p)`
  (LABEL_TAC "comps") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    cbdann7b_use "pr" [`p:A->bool`] STRIP_ASSUME_TAC THEN
    ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes (k:A ring) a` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
    cbdann7b_use "lf9" [`p:A->bool`] STRIP_ASSUME_TAC THEN
    cbdann7b_use "c12" [`p:A->bool`] STRIP_ASSUME_TAC THEN
    cbdann7b_use "c15" [`p:A->bool`] STRIP_ASSUME_TAC THEN
    MATCH_MP_TAC CBDANN7_FIN_COMPONENT THEN
    MAP_EVERY EXISTS_TAC
     [`sg:B->B`;
      `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "c17" (fun th -> USE_THEN "comps" (fun cm ->
    LABEL_TAC "ue" (MATCH_MP
      (BETA_RULE(MATCH_MP CBDANN5_FACTORIZATION_COMPS_EQ_IMP th)) cm))) THEN
  USE_THEN "kt" (X_CHOOSE_THEN `f3:ann7b_fn` (X_CHOOSE_THEN `q3:ann7b_ff`
    (CONJUNCTS_THEN2 (LABEL_TAC "p3") (LABEL_TAC "u3"))) o
    MATCH_MP CBDANN7B_TERM_EXISTS) THEN
  USE_THEN "u3" (fun u3 -> USE_THEN "ue" (fun ue ->
    LABEL_TAC "v3"
      (MATCH_MP CBDANN5B_FACTORIZATION_FIN_SWAP (CONJ u3 ue)))) THEN
  USE_THEN "p3" (LABEL_TAC "z3" o MATCH_MP CBDANN5_PURE_ZERO_OFF) THEN
  SUBGOAL_THEN `(ej:ann7b_fn) = f3` SUBST_ALL_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `pt:ann7b_gl` THEN
    ASM_CASES_TAC
     `(pt:ann7b_gl) IN group_carrier(general_linear_group(adele_ring k))`
    THENL
     [USE_THEN "ue" (MP_TAC o SPEC `pt:ann7b_gl` o last o CONJUNCTS o
        GEN_REWRITE_RULE I [is_unit_factorization]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "v3" (MP_TAC o SPEC `pt:ann7b_gl` o last o CONJUNCTS o
        GEN_REWRITE_RULE I [is_unit_factorization]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "h9" (fun th -> USE_THEN "p3" (fun p3 -> USE_THEN "v3"
    (fun v3 -> MP_TAC(MATCH_MP th (CONJ p3 v3))))) THEN
  REWRITE_TAC[]);;
(* ========================================================================= *)
(* 8. The algebra: the operator of a term in the form of the orbit norm.     *)
(* ========================================================================= *)

(* A product over a disjoint union of fibres of a function that is constant  *)
(* on the fibres.                                                            *)

let RING_PRODUCT_FIBRES = prove
 (`!(r:C ring) (t:K->L->bool) (c:L->K) (gf:K->C) s.
        FINITE s /\ (!i. i IN s ==> FINITE(t i)) /\
        pairwise (\i j. DISJOINT (t i) (t j)) s /\
        (!i x. i IN s /\ x IN t i ==> c x = i) /\
        (!i. i IN s ==> gf i IN ring_carrier r)
        ==> ring_product r (UNIONS {t i | i IN s}) (\x. gf(c x)) =
            ring_product r s (\i. ring_pow r (gf i) (CARD(t i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:C ring`; `\x:L. (gf:K->C)(c x)`; `t:K->L->bool`; `s:K->bool`]
   RING_PRODUCT_UNIONS_PAIRWISE_DISJOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_product r ((t:K->L->bool) i) (\x. (gf:K->C) i)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_PRODUCT_CONST THEN ASM_SIMP_TAC[]]);;

(* In a cyclic extension of prime degree the number of primes above an       *)
(* unramified prime divides the degree (it is 1 or the degree: LS_SPLIT_ISO).*)

let CBDANN7B_FIBRE_CARD_DIV = prove
 (`!(k:A ring) (l:B ring) h sg p.
        cbd_cyclic_extension (k,l) h sg /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> extension_degree (k,l) h DIV CARD(prime_fibre (k,l) h p) *
            CARD(prime_fibre (k,l) h p) =
            extension_degree (k,l) h`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?w:B->bool. prime_fibre (k:A ring,l:B ring) h p = {w}` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `w:B->bool` SUBST1_TAC) THEN
    REWRITE_TAC[CARD_SING; DIV_1; MULT_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    LS_SPLIT_ISO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o CONJUNCT1) THEN
  SUBGOAL_THEN `~(extension_degree (k:A ring,l:B ring) h = 0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o el 4 o CONJUNCTS o
      GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
    MESON_TAC[PRIME_0];
    ASM_SIMP_TAC[DIV_REFL; MULT_CLAUSES]]);;

(* The operator of the power sum pw (i * m) at a prime is the i-th power     *)
(* sum of the translation by diag(pu,1)^-m and of N^m times the translation  *)
(* by diag(1,pu)^-m (the last lines of CBDANN5B_KERNEL_PRIME).               *)

let CBDANN7B_PRIME_OP_POWER = prove
 (`!(k:A ring) p i m.
        number_field k /\ prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0 k})
        ==> cbd_ann_lower_prime_op k p (i * m) =
            ring_add (cbd_ann_shift_ring k)
              (ring_pow (cbd_ann_shift_ring k)
                 (cbd_ann_shift k (cbd_ann_fin_elt k p (-- &m) (&0))) i)
              (ring_pow (cbd_ann_shift_ring k)
                 (\psi y.
                    Cx(&(CARD(ring_carrier
                               (quotient_ring
                                 (adic_completion_ring
                                    (ring_of_integers k) p)
                                 (ideal_generated
                                   (adic_completion_ring
                                      (ring_of_integers k) p)
                                   {@wq. ring_irreducible
                                           (adic_completion_ring
                                              (ring_of_integers k) p)
                                           wq})))) pow m) *
                    cbd_ann_shift k (cbd_ann_fin_elt k p (&0) (-- &m))
                      psi y) i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_lower_prime_op] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ANN_FINITE_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "el" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `cbd_ann_shift k (cbd_ann_fin_elt (k:A ring) p (-- &m) (&0)) IN
    ips_operator_span (cbd_ann_shifts k) /\
    cbd_ann_shift k (cbd_ann_fin_elt k p (&0) (-- &m)) IN
    ips_operator_span (cbd_ann_shifts k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CBDANN5B_SHIFT_POW; CBDANN5B_CMUL_POW;
               CBDANN5B_FIN_ELT_POW; ETA_AX] THEN
  SUBGOAL_THEN `-- &m * &i:int = -- &(i * m) /\ &0 * &i:int = &0`
   (fun th -> REWRITE_TAC[th])
  THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
      REWRITE_TAC[INT_MUL_LZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_POW; REAL_POW_POW] THEN
  SUBST1_TAC(ARITH_RULE `(m:num) * i = i * m`) THEN REFL_TAC);;
(* The element cbd_ann_shift_elt (the product of diag(pu^h_p,1)^-1 at the    *)
(* primes of a and of diag(|a|_v,1)^-1 at the infinite places) over a field  *)
(* that may have real places: it is diagonal, and its translation is the     *)
(* product of the translations at the primes and at the places.              *)

let CBDANN7B_SHIFT_ELT = prove
 (`!(k:A ring) a.
        number_field k /\ a IN ring_carrier(ring_of_integers k) /\
        ~(a = ring_0 k) /\ FINITE(cbd_ann_primes k a)
        ==> cbd_ann_shift_elt k a IN
            group_carrier(general_linear_group(adele_ring k)) /\
            (cbd_ann_shift_elt k a)$1$2 = ring_0(adele_ring k) /\
            (cbd_ann_shift_elt k a)$2$1 = ring_0(adele_ring k) /\
            (!p. p IN cbd_ann_primes k a
                 ==> cbd_ann_shift k
                       (cbd_ann_fin_elt k p
                          (-- &(num_of_int
                                 (dedekind_valuation
                                    (ring_of_integers k,k) I p a))) (&0)) IN
                     ring_carrier(cbd_ann_shift_ring k)) /\
            (!v. v IN infinite_places k
                 ==> &0 < v a /\
                     cbd_ann_shift k
                       (arch_gl_incl_at k v
                          (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0))
                                     (Cx(&1)))) IN
                     ring_carrier(cbd_ann_shift_ring k)) /\
            ring_mul (cbd_ann_shift_ring k)
              (ring_product (cbd_ann_shift_ring k) (cbd_ann_primes k a)
                 (\p. cbd_ann_shift k
                        (cbd_ann_fin_elt k p
                           (-- &(num_of_int
                                  (dedekind_valuation
                                     (ring_of_integers k,k) I p a))) (&0))))
              (ring_product (cbd_ann_shift_ring k) (infinite_places k)
                 (\v. cbd_ann_shift k
                        (arch_gl_incl_at k v
                           (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0))
                                      (Cx(&1)))))) =
            cbd_ann_shift k (cbd_ann_shift_elt k a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(infinite_places (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(GEN `p:A->bool` (ISPECL
   [`k:A ring`; `a:A`; `p:A->bool`;
    `-- &(num_of_int(dedekind_valuation
            (ring_of_integers (k:A ring),k) I p (a:A))):int`; `&0:int`]
   CBDANN5B_PRIME_ELT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pe") THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> &0 < v (a:A) /\
            arch_gl_incl_at k v
              (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0)) (Cx(&1))) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            (arch_gl_incl_at k v
              (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0)) (Cx(&1))))$1$2 =
            ring_0(adele_ring k) /\
            (arch_gl_incl_at k v
              (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0)) (Cx(&1))))$2$1 =
            ring_0(adele_ring k)`
  (LABEL_TAC "ve") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (v:A->real) a` ASSUME_TAC THENL
     [MATCH_MP_TAC INFINITE_PLACES_POS THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`inv((v:A->real) a)`; `&1`] o CONJUNCT1 o
      MATCH_MP ARCH_GL_INCL_AT_REAL_DIAGONAL) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[REAL_INV_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\p:A->bool.
       cbd_ann_fin_elt (k:A ring) p
         (-- &(num_of_int(dedekind_valuation
                 (ring_of_integers k,k) I p (a:A)))) (&0)`;
    `cbd_ann_primes (k:A ring) a`] CBDANN5B_PRODUCT_SHIFT_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\v:A->real.
       arch_gl_incl_at (k:A ring) v
         (ring_mat2 (Cx(inv(v (a:A)))) (Cx(&0)) (Cx(&0)) (Cx(&1)))`;
    `infinite_places (k:A ring)`] CBDANN5B_PRODUCT_SHIFT_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\p:A->bool.
       cbd_ann_fin_elt (k:A ring) p
         (-- &(num_of_int(dedekind_valuation
                 (ring_of_integers k,k) I p (a:A)))) (&0)`;
    `cbd_ann_primes (k:A ring) a`] CBDANN5B_DIAGONAL_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\v:A->real.
       arch_gl_incl_at (k:A ring) v
         (ring_mat2 (Cx(inv(v (a:A)))) (Cx(&0)) (Cx(&0)) (Cx(&1)))`;
    `infinite_places (k:A ring)`] CBDANN5B_DIAGONAL_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[cbd_ann_shift_elt] THEN
  ABBREV_TAC
   `dp:ann7b_gl =
    group_sum (general_linear_group(adele_ring (k:A ring)))
      (cbd_ann_primes k a)
      (\p. cbd_ann_fin_elt k p
             (-- &(num_of_int(dedekind_valuation
                     (ring_of_integers k,k) I p (a:A)))) (&0))` THEN
  ABBREV_TAC
   `dv:ann7b_gl =
    group_sum (general_linear_group(adele_ring (k:A ring)))
      (infinite_places k)
      (\v. arch_gl_incl_at k v
             (ring_mat2 (Cx(inv(v (a:A)))) (Cx(&0)) (Cx(&0)) (Cx(&1))))` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `dp:ann7b_gl`; `dv:ann7b_gl`]
    GENERAL_LINEAR_GROUP_2_DIAGONAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
    MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_SIMP_TAC[];
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
    MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_SIMP_TAC[];
    REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
    ASM_SIMP_TAC[CBDANN5B_SHIFT_COMPOSE] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_DIAGONAL_COMMUTE THEN
    ASM_REWRITE_TAC[]]);;
(* Products over the primes of h a and over the infinite places of l of      *)
(* functions of the prime, resp. the place, of k below.                      *)

let CBDANN7B_PRIME_FIBRE_PRODUCT = prove
 (`!(r:C ring) (k:A ring) (l:B ring) h a (gf:(A->bool)->C).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
        ~(h a = ring_0 l) /\ FINITE(cbd_ann_primes k a) /\
        (!p. p IN cbd_ann_primes k a ==> gf p IN ring_carrier r)
        ==> ring_product r (cbd_ann_primes l (h a))
              (\Q. gf {x | x IN ring_carrier(ring_of_integers k) /\
                          h x IN Q}) =
            ring_product r (cbd_ann_primes k a)
              (\p. ring_pow r (gf p) (CARD(prime_fibre (k,l) h p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
    CBDANN7_ANN_PRIMES_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pr")
    (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "dj"))) THEN
  REWRITE_TAC[GSYM SIMPLE_IMAGE] THEN
  SUBGOAL_THEN
   `!p Q. p IN cbd_ann_primes (k:A ring) a /\
          Q IN prime_fibre (k,l:B ring) h p
          ==> {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q} = p /\
              FINITE(prime_fibre (k,l) h p)`
  (LABEL_TAC "ff") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] CBDANN7_FIBRE_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN cbd_ann_primes (k:A ring) a
        ==> FINITE(prime_fibre (k,l:B ring) h p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      CBDANN7_PRIME_FIBRE_NONEMPTY) THEN
    ASM_SIMP_TAC[GSYM MEMBER_NOT_EMPTY] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i IN cbd_ann_primes (k:A ring) a /\
          x IN prime_fibre (k,l:B ring) h i
          ==> {x' | x' IN ring_carrier(ring_of_integers k) /\ h x' IN x} = i`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:C ring`; `prime_fibre (k:A ring,l:B ring) h`;
    `\Q:B->bool. {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                      (h:A->B) x IN Q}`;
    `gf:(A->bool)->C`; `cbd_ann_primes (k:A ring) a`]
   RING_PRODUCT_FIBRES) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[pairwise; DISJOINT]);;

let CBDANN7B_PLACE_FIBRE_PRODUCT = prove
 (`!(r:C ring) (k:A ring) (l:B ring) h vb (gf:(A->real)->C).
        number_field k /\ number_field l /\
        (!w. w IN infinite_places l
             ==> vb w IN infinite_places k /\
                 w IN places_above (k,l) h (vb w)) /\
        (!v. v IN infinite_places k ==> gf v IN ring_carrier r)
        ==> ring_product r (infinite_places l) (\w. gf (vb w)) =
            ring_product r (infinite_places k)
              (\v. ring_pow r (gf v) (CARD(places_above (k,l) h v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `infinite_places (l:B ring) =
    UNIONS {places_above (k:A ring,l) h v | v | v IN infinite_places k}`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
  THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B->real` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      EXISTS_TAC `places_above (k:A ring,l:B ring) h (vb (w:B->real))` THEN
      CONJ_TAC THENL
       [EXISTS_TAC `(vb:(B->real)->(A->real)) w` THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `t:(B->real)->bool`
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `v:A->real` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
         ASSUME_TAC)) THEN
      UNDISCH_TAC `(w:B->real) IN t` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[places_above; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w. w IN places_above (k:A ring,l:B ring) h v
          ==> w IN infinite_places l`
  (LABEL_TAC "sub") THENL
   [REWRITE_TAC[places_above; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> FINITE(places_above (k,l:B ring) h v)`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `infinite_places (l:B ring)` THEN
    ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
    REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN infinite_places (k:A ring) /\ y IN infinite_places k /\
          ~(x = y)
          ==> places_above (k,l:B ring) h x INTER places_above (k,l) h y = {}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    X_GEN_TAC `w:B->real` THEN STRIP_TAC THEN
    UNDISCH_TAC `~(x:A->real = y)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC INFINITE_PLACES_BELOW_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i IN infinite_places (k:A ring) /\
          x IN places_above (k,l:B ring) h i
          ==> (vb:(B->real)->(A->real)) x = i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC INFINITE_PLACES_BELOW_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `x:B->real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:C ring`; `places_above (k:A ring,l:B ring) h`;
    `vb:(B->real)->(A->real)`; `gf:(A->real)->C`;
    `infinite_places (k:A ring)`] RING_PRODUCT_FIBRES) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_INFINITE_PLACES; pairwise; DISJOINT]);;
(* The product of the first translations over the primes of h a and the      *)
(* infinite places of l is the translation by the d-th power of the element  *)
(* of a over k (d the degree): the norms of the translations.                *)

let CBDANN7B_NORM_SHIFT = prove
 (`!(k:A ring) (l:B ring) h sg a vb e.
      cbd_cyclic_extension (k,l) h sg /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      ~(h a = ring_0 l) /\ FINITE(cbd_ann_primes k a) /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e
      ==> ring_mul (cbd_ann_shift_ring k)
            (ring_product (cbd_ann_shift_ring k) (cbd_ann_primes l (h a))
               (\Q. (\p. cbd_ann_shift k
                           (cbd_ann_fin_elt k p
                             (-- &(extension_degree (k,l) h DIV
                                   CARD(prime_fibre (k,l) h p) *
                                   num_of_int
                                    (dedekind_valuation
                                      (ring_of_integers k,k) I p a)))
                             (&0)))
                    {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q}))
            (ring_product (cbd_ann_shift_ring k) (infinite_places l)
               (\w. (\v. cbd_ann_shift k
                           (arch_gl_incl_at k v
                              (ring_mat2 (Cx(inv(v a) pow e)) (Cx(&0))
                                         (Cx(&0)) (Cx(&1)))))
                    (vb w))) =
          cbd_ann_shift k
            (group_pow (general_linear_group(adele_ring k))
               (cbd_ann_shift_elt k a) (extension_degree (k,l) h))`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c6" (cbdann7b_rule "r") THEN
  USE_THEN "c1" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] CBDANN7B_SHIFT_ELT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(cbdann7b_label "s")] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
    CBDANN7_ANN_PRIMES_ABOVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pr" o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!p m. p IN cbd_ann_primes (k:A ring) a
          ==> cbd_ann_fin_elt k p m (&0) IN
              group_carrier(general_linear_group(adele_ring k)) /\
              cbd_ann_shift k (cbd_ann_fin_elt k p m (&0)) IN
              ring_carrier(cbd_ann_shift_ring k)`
  (LABEL_TAC "pe") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `p:A->bool`; `m:int`; `&0:int`]
      CBDANN5B_PRIME_ELT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
    MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v t. v IN infinite_places (k:A ring) /\ ~(t = &0)
          ==> arch_gl_incl_at k v
                (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx(&1))) IN
              group_carrier(general_linear_group(adele_ring k)) /\
              cbd_ann_shift k
                (arch_gl_incl_at k v
                   (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx(&1)))) IN
              ring_carrier(cbd_ann_shift_ring k)`
  (LABEL_TAC "ve") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t:real`; `&1`] o CONJUNCT1 o
      MATCH_MP ARCH_GL_INCL_AT_REAL_DIAGONAL) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
    MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`cbd_ann_shift_ring (k:A ring)`; `k:A ring`; `l:B ring`; `h:A->B`; `a:A`;
    `\p:A->bool. cbd_ann_shift (k:A ring)
                  (cbd_ann_fin_elt k p
                    (-- &(extension_degree (k,l:B ring) (h:A->B) DIV
                          CARD(prime_fibre (k,l) h p) *
                          num_of_int
                           (dedekind_valuation
                             (ring_of_integers k,k) I p (a:A))))
                    (&0))`] CBDANN7B_PRIME_FIBRE_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`cbd_ann_shift_ring (k:A ring)`; `k:A ring`; `l:B ring`; `h:A->B`;
    `vb:(B->real)->(A->real)`;
    `\v:A->real. cbd_ann_shift (k:A ring)
                  (arch_gl_incl_at k v
                     (ring_mat2 (Cx(inv(v (a:A)) pow e)) (Cx(&0))
                                (Cx(&0)) (Cx(&1))))`]
   CBDANN7B_PLACE_FIBRE_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "ve" (MP_TAC o SPECL
      [`v:A->real`; `inv((v:A->real) a) pow e`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_INV_EQ_0] THEN
      cbdann7b_use "s5" [`v:A->real`] (ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_product (cbd_ann_shift_ring (k:A ring)) (cbd_ann_primes k a)
      (\p. ring_pow (cbd_ann_shift_ring k)
             (cbd_ann_shift k
                (cbd_ann_fin_elt k p
                  (-- &(extension_degree (k,l:B ring) (h:A->B) DIV
                        CARD(prime_fibre (k,l) h p) *
                        num_of_int
                         (dedekind_valuation (ring_of_integers k,k) I p a)))
                  (&0)))
             (CARD(prime_fibre (k,l) h p))) =
    ring_pow (cbd_ann_shift_ring k)
      (ring_product (cbd_ann_shift_ring k) (cbd_ann_primes k a)
         (\p. cbd_ann_shift k
                (cbd_ann_fin_elt k p
                   (-- &(num_of_int
                          (dedekind_valuation
                             (ring_of_integers k,k) I p a))) (&0))))
      (extension_degree (k,l) h)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_product (cbd_ann_shift_ring (k:A ring)) (cbd_ann_primes k a)
        (\p. ring_pow (cbd_ann_shift_ring k)
               (cbd_ann_shift k
                  (cbd_ann_fin_elt k p
                     (-- &(num_of_int
                            (dedekind_valuation
                               (ring_of_integers k,k) I p a))) (&0)))
               (extension_degree (k,l:B ring) (h:A->B)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      cbdann7b_use "pr" [`p:A->bool`] STRIP_ASSUME_TAC THEN
      ASM_SIMP_TAC[CBDANN5B_SHIFT_POW; CBDANN5B_FIN_ELT_POW] THEN
      REWRITE_TAC[INT_MUL_LZERO] THEN AP_TERM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                     `p:A->bool`] CBDANN7B_FIBRE_CARD_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [GSYM th]) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
      MATCH_MP_TAC RING_PRODUCT_POW THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product (cbd_ann_shift_ring (k:A ring)) (infinite_places k)
      (\v. ring_pow (cbd_ann_shift_ring k)
             (cbd_ann_shift k
                (arch_gl_incl_at k v
                   (ring_mat2 (Cx(inv(v (a:A)) pow e)) (Cx(&0)) (Cx(&0))
                              (Cx(&1)))))
             (CARD(places_above (k,l:B ring) (h:A->B) v))) =
    ring_pow (cbd_ann_shift_ring k)
      (ring_product (cbd_ann_shift_ring k) (infinite_places k)
         (\v. cbd_ann_shift k
                (arch_gl_incl_at k v
                   (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0)) (Cx(&1))))))
      (extension_degree (k,l) h)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_product (cbd_ann_shift_ring (k:A ring)) (infinite_places k)
        (\v. ring_pow (cbd_ann_shift_ring k)
               (cbd_ann_shift k
                  (arch_gl_incl_at k v
                     (ring_mat2 (Cx(inv(v (a:A)))) (Cx(&0)) (Cx(&0))
                                (Cx(&1)))))
               (extension_degree (k,l:B ring) (h:A->B)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      cbdann7b_use "s5" [`v:A->real`] (ASSUME_TAC o CONJUNCT1) THEN
      SUBGOAL_THEN `~(inv((v:A->real) a) = &0) /\
                    ~(inv(v a) pow e = &0) /\ ~(&1 = &0)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[REAL_POW_EQ_0; REAL_INV_EQ_0; REAL_OF_NUM_EQ;
                    ARITH_EQ] THEN
        ASM_SIMP_TAC[REAL_LT_IMP_NZ];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CBDANN5B_SHIFT_POW; ARCH_GL_INCL_AT_REAL_DIAGONAL_POW] THEN
      REWRITE_TAC[REAL_POW_ONE; REAL_POW_POW] THEN
      cbdann7b_use "r2" [`v:A->real`] SUBST1_TAC THEN REFL_TAC;
      MATCH_MP_TAC RING_PRODUCT_POW THEN
      ASM_SIMP_TAC[FINITE_INFINITE_PLACES]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_PRODUCT] THEN
  ASM_SIMP_TAC[CBDANN5B_SHIFT_POW]);;
(* The operator of a term, part by part: a fold over the parts of the        *)
(* products of the factors at the places and of the powers at the primes     *)
(* (a general identity in a commutative ring).                               *)

let CBDANN7B_TERM_OP_FORM = prove
 (`!(r:C ring) (c:K->num->C) (ax:num->C) (gn:K->num) (ee:K->num->num)
    (s:K->bool) ll.
        FINITE s /\ (!p n. p IN s ==> c p n IN ring_carrier r) /\
        (!i. ax i IN ring_carrier r)
        ==> ITLIST (\i z. ring_mul r (ax i) z) ll
              (ring_mul r
                 (ring_product r s
                    (\p. ITLIST (\n z. ring_mul r (c p n) z)
                           (REVERSE
                             (ITLIST
                               (\i acc. APPEND (REPLICATE (gn p) (ee p i)) acc)
                               ll []))
                           (ring_1 r)))
                 (ring_1 r)) =
            ITLIST
              (\i z. ring_mul r
                       (ring_mul r (ax i)
                          (ring_product r s
                             (\p. ring_pow r (c p (ee p i)) (gn p))))
                       z) ll (ring_1 r)`,
  REPEAT STRIP_TAC THEN SIMP_TAC[RING_MUL_RID; RING_PRODUCT] THEN
  SUBGOAL_THEN
   `ring_product r s
      (\p:K. ITLIST (\n z. ring_mul r ((c:K->num->C) p n) z)
               (REVERSE
                 (ITLIST
                   (\i acc. APPEND (REPLICATE ((gn:K->num) p)
                                      ((ee:K->num->num) p i)) acc)
                   ll []))
               (ring_1 r)) =
    ITLIST
      (\i z. ring_mul r
               (ring_product r s (\p. ring_pow r (c p (ee p i)) (gn p))) z)
      ll (ring_1 r)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_product r s
        (\p:K. ITLIST
                 (\i z. ring_mul r
                          (ring_pow r ((c:K->num->C) p ((ee:K->num->num) p i))
                                      ((gn:K->num) p)) z)
                 ll (ring_1 r))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`r:C ring`; `(c:K->num->C) p`;
        `ITLIST (\i acc. APPEND (REPLICATE ((gn:K->num) p)
                                   ((ee:K->num->num) p i)) acc)
                (ll:num list) []`] RING_MUL_ITLIST_REVERSE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`r:C ring`; `(c:K->num->C) p`; `(ee:K->num->num) p`;
        `(gn:K->num) p`; `ll:num list`] RING_MUL_ITLIST_FLAT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`r:C ring`;
        `\(p:K) (i:num). ring_pow r ((c:K->num->C) p ((ee:K->num->num) p i))
                                    ((gn:K->num) p)`;
        `s:K->bool`; `ll:num list`] RING_PRODUCT_ITLIST_SWAP) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:C ring`; `ax:num->C`;
    `\i:num. ring_product r s
               (\p:K. ring_pow r ((c:K->num->C) p ((ee:K->num->num) p i))
                                 ((gn:K->num) p))`;
    `ll:num list`] RING_MUL_ITLIST_MERGE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_PRODUCT]);;

(* The sum over the terms is the sum over the compositions of the terms of   *)
(* Newton's recursion (CBDANN5B_SUM_FORM of                                  *)
(* FLT/cbd_ann_companion_kernel.ml for a list of the compositions            *)
(* that need not be that of the field of the ring).                          *)

let CBDANN7B_SUM_FORM = prove
 (`!(k:A ring) (cl:(num list)list) nn gam (pw:num->ann7b_fn->ann7b_fn) po.
        (!i. pw i IN ring_carrier(cbd_ann_shift_ring k)) /\
        (!i z. z IN ring_carrier(cbd_ann_shift_ring k)
               ==> po i z = ring_mul (cbd_ann_shift_ring k) (pw i) z) /\
        (!l. MEM l cl <=>
             l IN {l:num list | ALL (\i. 1 <= i) l /\
                                ITLIST (\i n. i + n) l 0 <= nn}) /\
        (!i j. i < j /\ j < LENGTH cl ==> ~(EL i cl = EL j cl))
        ==> (\f y. vsum {j | j < LENGTH cl}
                    (\j. Cx(FST(ITLIST
                                 (\i cs.
                                    (--(gam pow i) / &(i + SND cs) * FST cs,
                                     i + SND cs))
                                 (EL j cl) (&1,0))) *
                         ITLIST (\i z. po i z) (EL j cl)
                           (ring_1(cbd_ann_shift_ring k)) f y)) =
            ring_sum (cbd_ann_shift_ring k)
              {l:num list | ALL (\i. 1 <= i) l /\
                            ITLIST (\i n. i + n) l 0 <= nn}
              (\l. FST(ITLIST
                        (\i cs.
                           (ring_mul (cbd_ann_shift_ring k)
                              (ring_mul (cbd_ann_shift_ring k)
                                 (ring_inv (cbd_ann_shift_ring k)
                                    (ring_of_num (cbd_ann_shift_ring k)
                                       (i + SND cs)))
                                 (ring_neg (cbd_ann_shift_ring k)
                                    (ring_mul (cbd_ann_shift_ring k)
                                       (ring_pow (cbd_ann_shift_ring k)
                                          (\f a. Cx gam *
                                                 ring_1(cbd_ann_shift_ring k)
                                                   f a)
                                          i)
                                       (pw i))))
                              (FST cs),
                            i + SND cs))
                        l (ring_1(cbd_ann_shift_ring k),0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1")
    (CONJUNCTS_THEN2 (LABEL_TAC "h2") MP_TAC)) THEN
  ABBREV_TAC
   `co = {l:num list |
          ALL (\i. 1 <= i) l /\ ITLIST (\i n. i + n) l 0 <= nn}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l1") (LABEL_TAC "l2")) THEN
  SUBGOAL_THEN
   `!j. j < LENGTH (cl:(num list)list) ==> ALL (\i. 1 <= i) (EL j cl)`
  (LABEL_TAC "all") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`cl:(num list)list`; `j:num`] MEM_EL) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "co" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `co = IMAGE (\j. EL j (cl:(num list)list)) {j | j < LENGTH cl}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `l:num list` THEN
    USE_THEN "l1" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[MEM_EXISTS_EL] THEN MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~((x:num) < y) /\ ~(y < x) ==> x = y`) THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CBDANN5B_SHIFT_RING_SUM o
    rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL CBDANN5B_SHIFT_RING))] THEN
    W(fun gl -> let v = cbdann7b_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "gam"; v "pw"; v "po";
        `EL j (cl:(num list)list)`] CBDANN5B_TERM_FORM)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[CBDANN5B_SCALAR_IN_RING];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:ann7b_fn`; `y:ann7b_gl`] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "gam"; v "pw"; v "po";
      `EL j (cl:(num list)list)`] CBDANN5B_TERM_FORM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
  ASM_SIMP_TAC[CBDANN5B_SCALAR_MUL]);;
(* The i-th power sums of the translations at the primes of h a, taken at    *)
(* the primes of k below, multiply to the product over the primes of a of    *)
(* the powers of the operators of the power sums pw (f i h_p).               *)

let CBDANN7B_PRIME_NORM_OP = prove
 (`!(k:A ring) (l:B ring) h sg a i.
      cbd_cyclic_extension (k,l) h sg /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      ~(h a = ring_0 l) /\ FINITE(cbd_ann_primes k a)
      ==> ring_product (cbd_ann_shift_ring k) (cbd_ann_primes l (h a))
            (\Q. (\p. ring_add (cbd_ann_shift_ring k)
                        (ring_pow (cbd_ann_shift_ring k)
                           (cbd_ann_shift k
                              (cbd_ann_fin_elt k p
                                (-- &(extension_degree (k,l) h DIV
                                      CARD(prime_fibre (k,l) h p) *
                                      num_of_int
                                       (dedekind_valuation
                                         (ring_of_integers k,k) I p a)))
                                (&0))) i)
                        (ring_pow (cbd_ann_shift_ring k)
                           (\psi y.
                              Cx(&(CARD(ring_carrier
                                         (quotient_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)
                                           (ideal_generated
                                             (adic_completion_ring
                                                (ring_of_integers k) p)
                                             {@wq. ring_irreducible
                                                     (adic_completion_ring
                                                        (ring_of_integers k)
                                                        p) wq})))) pow
                                 (extension_degree (k,l) h DIV
                                  CARD(prime_fibre (k,l) h p) *
                                  num_of_int
                                   (dedekind_valuation
                                     (ring_of_integers k,k) I p a))) *
                              cbd_ann_shift k
                                (cbd_ann_fin_elt k p (&0)
                                  (-- &(extension_degree (k,l) h DIV
                                        CARD(prime_fibre (k,l) h p) *
                                        num_of_int
                                         (dedekind_valuation
                                           (ring_of_integers k,k) I p a))))
                                psi y) i))
                 {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q}) =
          ring_product (cbd_ann_shift_ring k) (cbd_ann_primes k a)
            (\p. ring_pow (cbd_ann_shift_ring k)
                   (cbd_ann_lower_prime_op k p
                      (extension_degree (k,l) h DIV
                       CARD(prime_fibre (k,l) h p) * i *
                       num_of_int
                        (dedekind_valuation (ring_of_integers k,k) I p a)))
                   (CARD(prime_fibre (k,l) h p)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c1" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
    CBDANN7_ANN_PRIMES_ABOVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pr" o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!p. p IN cbd_ann_primes (k:A ring) a
        ==> !i. cbd_ann_lower_prime_op k p
                  (extension_degree (k,l:B ring) (h:A->B) DIV
                   CARD(prime_fibre (k,l) h p) * i *
                   num_of_int
                    (dedekind_valuation (ring_of_integers k,k) I p a)) IN
                ring_carrier(cbd_ann_shift_ring k) /\
                ring_add (cbd_ann_shift_ring k)
                        (ring_pow (cbd_ann_shift_ring k)
                           (cbd_ann_shift k
                              (cbd_ann_fin_elt k p
                                (-- &(extension_degree (k,l) h DIV
                                      CARD(prime_fibre (k,l) h p) *
                                      num_of_int
                                       (dedekind_valuation
                                         (ring_of_integers k,k) I p a)))
                                (&0))) i)
                        (ring_pow (cbd_ann_shift_ring k)
                           (\psi y.
                              Cx(&(CARD(ring_carrier
                                         (quotient_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)
                                           (ideal_generated
                                             (adic_completion_ring
                                                (ring_of_integers k) p)
                                             {@wq. ring_irreducible
                                                     (adic_completion_ring
                                                        (ring_of_integers k)
                                                        p) wq})))) pow
                                 (extension_degree (k,l) h DIV
                                  CARD(prime_fibre (k,l) h p) *
                                  num_of_int
                                   (dedekind_valuation
                                     (ring_of_integers k,k) I p a))) *
                              cbd_ann_shift k
                                (cbd_ann_fin_elt k p (&0)
                                  (-- &(extension_degree (k,l) h DIV
                                        CARD(prime_fibre (k,l) h p) *
                                        num_of_int
                                         (dedekind_valuation
                                           (ring_of_integers k,k) I p a))))
                                psi y) i) =
                cbd_ann_lower_prime_op k p
                  (extension_degree (k,l) h DIV
                   CARD(prime_fibre (k,l) h p) * i *
                   num_of_int
                    (dedekind_valuation (ring_of_integers k,k) I p a))`
  (LABEL_TAC "po") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN
    cbdann7b_use "pr" [`p:A->bool`] STRIP_ASSUME_TAC THEN
    ASM_SIMP_TAC[CBDANN7B_PRIME_OP_IN_RING] THEN
    CONV_TAC SYM_CONV THEN
    SUBST1_TAC(SPECL
     [`extension_degree (k:A ring,l:B ring) h DIV
       CARD(prime_fibre (k,l) h p)`; `j:num`;
      `num_of_int(dedekind_valuation
         (ring_of_integers (k:A ring),k) I p (a:A))`]
     (ARITH_RULE `!f j z:num. f * j * z = j * (f * z)`)) THEN
    MATCH_MP_TAC CBDANN7B_PRIME_OP_POWER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let lam = rator(body(rand(lhand w))) in
    MP_TAC(ISPECL
     [`cbd_ann_shift_ring (k:A ring)`; `k:A ring`; `l:B ring`; `h:A->B`;
      `a:A`; lam] CBDANN7B_PRIME_FIBRE_PRODUCT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "po" (fun th -> FIRST_ASSUM(fun pin ->
      REWRITE_TAC[SPEC `i:num` (MATCH_MP th pin)]));
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  USE_THEN "po" (fun th -> FIRST_ASSUM(fun pin ->
    REWRITE_TAC[SPEC `i:num` (MATCH_MP th pin)])));;
(* The index set of the orbit norm: the primes of h a and the infinite       *)
(* places of l, with the translations of the primes and places of k below    *)
(* them: x = L(diag(pu,1)^-(f h_p) at p) resp. t L(diag(t^-e,1) at v),       *)
(* y = N^(f h_p) L(diag(1,pu)^-(f h_p) at p) resp. t^-1 L(diag(1,t^-e) at v).*)
(* The operator of the part i is the product over the index set of           *)
(* x^i + y^i, and gam times the product of the x is the translation by the   *)
(* d-th power of the element of a.                                           *)

let cbdann7b_ct_tm =
 `\Q:B->bool. {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                   (h:A->B) x IN Q}`;;

let cbdann7b_up_tm =
 `\p:A->bool.
     cbd_ann_shift (k:A ring)
       (cbd_ann_fin_elt k p
         (-- &(extension_degree (k,l:B ring) (h:A->B) DIV
               CARD(prime_fibre (k,l) h p) *
               num_of_int
                (dedekind_valuation (ring_of_integers k,k) I p (a:A))))
         (&0))`;;

let cbdann7b_vp_tm =
 `\p:A->bool.
     (\(psi:ann7b_fn) (y:ann7b_gl).
        Cx(&(CARD(ring_carrier
                   (quotient_ring
                     (adic_completion_ring (ring_of_integers (k:A ring)) p)
                     (ideal_generated
                       (adic_completion_ring (ring_of_integers k) p)
                       {@wq. ring_irreducible
                               (adic_completion_ring (ring_of_integers k) p)
                               wq})))) pow
           (extension_degree (k,l:B ring) (h:A->B) DIV
            CARD(prime_fibre (k,l) h p) *
            num_of_int
             (dedekind_valuation (ring_of_integers k,k) I p (a:A)))) *
        cbd_ann_shift k
          (cbd_ann_fin_elt k p (&0)
            (-- &(extension_degree (k,l) h DIV
                  CARD(prime_fibre (k,l) h p) *
                  num_of_int
                   (dedekind_valuation (ring_of_integers k,k) I p a))))
          psi y)`;;

let cbdann7b_xw_tm =
 `\w:B->real.
     (\(psi:ann7b_fn) (y:ann7b_gl).
        Cx(w((h:A->B) (a:A))) *
        cbd_ann_shift (k:A ring)
          (arch_gl_incl_at k ((vb:(B->real)->(A->real)) w)
             (ring_mat2 (Cx(inv(w(h a)) pow e)) (Cx(&0)) (Cx(&0)) (Cx(&1))))
          psi y)`;;

let cbdann7b_yw_tm =
 `\w:B->real.
     (\(psi:ann7b_fn) (y:ann7b_gl).
        Cx(inv(w((h:A->B) (a:A)))) *
        cbd_ann_shift (k:A ring)
          (arch_gl_incl_at k ((vb:(B->real)->(A->real)) w)
             (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(inv(w(h a)) pow e))))
          psi y)`;;

(* \Q. f (ct Q), as a term.                                                  *)

let cbdann7b_at_ct (f:term) =
  let q = `Q:B->bool` in
  mk_abs(q,mk_comb(f,mk_comb(cbdann7b_ct_tm,q)));;

let CBDANN7B_INDEX_FACTS = prove
 (`!(k:A ring) (l:B ring) h sg a vb e.
      cbd_cyclic_extension (k,l) h sg /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      ~(h a = ring_0 l) /\ FINITE(cbd_ann_primes k a) /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e
      ==> FINITE(cbd_ann_primes l (h a)) /\ FINITE(infinite_places l) /\
          (!Q m n. Q IN cbd_ann_primes l (h a)
                   ==> cbd_ann_fin_elt k
                         {x | x IN ring_carrier(ring_of_integers k) /\
                              h x IN Q} m n IN
                       group_carrier(general_linear_group(adele_ring k)) /\
                       (cbd_ann_fin_elt k
                         {x | x IN ring_carrier(ring_of_integers k) /\
                              h x IN Q} m n)$1$2 = ring_0(adele_ring k) /\
                       (cbd_ann_fin_elt k
                         {x | x IN ring_carrier(ring_of_integers k) /\
                              h x IN Q} m n)$2$1 = ring_0(adele_ring k)) /\
          (!w. w IN infinite_places l
               ==> vb w IN infinite_places k /\ w(h a) = vb w a /\
                   &0 < w(h a)) /\
          (!w t1 t2.
               w IN infinite_places l /\ ~(t1 = &0) /\ ~(t2 = &0)
               ==> arch_gl_incl_at k (vb w)
                     (ring_mat2 (Cx t1) (Cx(&0)) (Cx(&0)) (Cx t2)) IN
                   group_carrier(general_linear_group(adele_ring k)) /\
                   (arch_gl_incl_at k (vb w)
                     (ring_mat2 (Cx t1) (Cx(&0)) (Cx(&0)) (Cx t2)))$1$2 =
                   ring_0(adele_ring k) /\
                   (arch_gl_incl_at k (vb w)
                     (ring_mat2 (Cx t1) (Cx(&0)) (Cx(&0)) (Cx t2)))$2$1 =
                   ring_0(adele_ring k))`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c6" (cbdann7b_rule "r") THEN
  USE_THEN "c1" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
    CBDANN7_ANN_PRIMES_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pr")
    (CONJUNCTS_THEN2 (LABEL_TAC "pleq") (LABEL_TAC "dj"))) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` (LABEL_TAC "ak") THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "c2" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p Q. p IN cbd_ann_primes (k:A ring) a /\
          Q IN prime_fibre (k,l:B ring) h p
          ==> {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q} = p /\
              FINITE(prime_fibre (k,l) h p)`
  (LABEL_TAC "ff") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] CBDANN7_FIBRE_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN cbd_ann_primes (k:A ring) a
        ==> FINITE(prime_fibre (k,l:B ring) h p)`
  (LABEL_TAC "finf") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      CBDANN7_PRIME_FIBRE_NONEMPTY) THEN
    ASM_SIMP_TAC[GSYM MEMBER_NOT_EMPTY] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN cbd_ann_primes (l:B ring) ((h:A->B) a)
        ==> {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                 h x IN Q} IN cbd_ann_primes k a`
  (LABEL_TAC "ctq") THENL
   [USE_THEN "pleq" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pleq" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    ASM_SIMP_TAC[FINITE_INFINITE_PLACES];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN5B_PRIME_ELT THEN EXISTS_TAC `a:A` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    cbdann7b_use "r1" [`w:B->real`] STRIP_ASSUME_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDANN7B_PLACE_POS THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`] THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    cbdann7b_use "r1" [`w:B->real`]
     (MP_TAC o SPECL [`t1:real`; `t2:real`] o CONJUNCT1 o
      MATCH_MP ARCH_GL_INCL_AT_REAL_DIAGONAL o CONJUNCT1) THEN
    ASM_REWRITE_TAC[]]);;
let CBDANN7B_INDEX_FORM = prove
 (`!(k:A ring) (l:B ring) h sg a vb e.
      cbd_cyclic_extension (k,l) h sg /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      ~(h a = ring_0 l) /\ FINITE(cbd_ann_primes k a) /\
      cbd_ann_lower_wave_rule (k,l) h sg a vb e
      ==> ?sx (xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) ys.
            FINITE sx /\
            CARD sx =
            CARD(cbd_ann_primes l (h a)) + CARD(infinite_places l) /\
            (!W. W IN sx
                 ==> xs W IN ring_carrier(cbd_ann_shift_ring k) /\
                     ys W IN ring_carrier(cbd_ann_shift_ring k)) /\
            (!i. ring_mul (cbd_ann_shift_ring k)
                   (ring_product (cbd_ann_shift_ring k) (infinite_places l)
                      (\w. cbd_ann_lower_place_op k (vb w) e (w(h a)) i))
                   (ring_product (cbd_ann_shift_ring k) (cbd_ann_primes k a)
                      (\p. ring_pow (cbd_ann_shift_ring k)
                             (cbd_ann_lower_prime_op k p
                                (extension_degree (k,l) h DIV
                                 CARD(prime_fibre (k,l) h p) * i *
                                 num_of_int
                                  (dedekind_valuation
                                    (ring_of_integers k,k) I p a)))
                             (CARD(prime_fibre (k,l) h p)))) =
                 ring_product (cbd_ann_shift_ring k) sx
                   (\W. ring_add (cbd_ann_shift_ring k)
                          (ring_pow (cbd_ann_shift_ring k) (xs W) i)
                          (ring_pow (cbd_ann_shift_ring k) (ys W) i))) /\
            ring_mul (cbd_ann_shift_ring k)
              (\f y. Cx(inv(product (infinite_places l) (\w. w(h a)))) *
                     ring_1(cbd_ann_shift_ring k) f y)
              (ring_product (cbd_ann_shift_ring k) sx xs) =
            cbd_ann_shift k
              (group_pow (general_linear_group(adele_ring k))
                 (cbd_ann_shift_elt k a) (extension_degree (k,l) h))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    cbdann7b_label "c" th THEN
    cbdann7b_label "f" (MATCH_MP CBDANN7B_INDEX_FACTS th) THEN
    LABEL_TAC "ns" (BETA_RULE(MATCH_MP CBDANN7B_NORM_SHIFT th)) THEN
    LABEL_TAC "pn" (BETA_RULE(MATCH_MP CBDANN7B_PRIME_NORM_OP
      (end_itlist CONJ (butlast(CONJUNCTS th)))))) THEN
  MP_TAC(ISPECL [cbdann7b_at_ct cbdann7b_up_tm; cbdann7b_xw_tm]
    SUM_FUNCTION_EXISTS) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn`
   (CONJUNCTS_THEN2 (LABEL_TAC "xl") (LABEL_TAC "xr"))) THEN
  MP_TAC(ISPECL [cbdann7b_at_ct cbdann7b_vp_tm; cbdann7b_yw_tm]
    SUM_FUNCTION_EXISTS) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn`
   (CONJUNCTS_THEN2 (LABEL_TAC "yl") (LABEL_TAC "yr"))) THEN
  SUBGOAL_THEN
   `!w. w IN infinite_places (l:B ring)
        ==> ~(inv(w((h:A->B) (a:A))) pow e = &0) /\ ~(&1 = &0)`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    cbdann7b_use "f4" [`w:B->real`] STRIP_ASSUME_TAC THEN
    REWRITE_TAC[REAL_POW_EQ_0; REAL_INV_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!Q. Q IN cbd_ann_primes (l:B ring) ((h:A->B) a)
         ==> (xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) (INL Q) IN
             ips_operator_span (cbd_ann_shifts (k:A ring)) /\
             (ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) (INL Q) IN
             ips_operator_span (cbd_ann_shifts k)) /\
    (!w. w IN infinite_places l
         ==> xs (INR w) IN ips_operator_span (cbd_ann_shifts k) /\
             ys (INR w) IN ips_operator_span (cbd_ann_shifts k))`
  (CONJUNCTS_THEN2 (LABEL_TAC "spl") (LABEL_TAC "spr")) THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    CONJ_TAC THEN
    TRY(MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN REWRITE_TAC[ETA_AX]) THEN
    MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE INL (cbd_ann_primes (l:B ring) ((h:A->B) a)) UNION
     IMAGE INR (infinite_places l):((B->bool)+(B->real))->bool`;
    `xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn`;
    `ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn`] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
      MESON_TAC[sum_DISTINCT];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[sum_INJECTIVE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `W:(B->bool)+(B->real)` THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE;
                CONJUNCT1(SPEC_ALL CBDANN5B_SHIFT_RING)] THEN
    DISCH_THEN(DISJ_CASES_THEN (CHOOSE_THEN
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THENL
     [USE_THEN "spl" MATCH_MP_TAC; USE_THEN "spr" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL
     [`cbd_ann_shift_ring (k:A ring)`;
      `\Q:B->bool.
         ring_add (cbd_ann_shift_ring (k:A ring))
           (ring_pow (cbd_ann_shift_ring k)
              ((xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) (INL Q)) i)
           (ring_pow (cbd_ann_shift_ring k)
              ((ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) (INL Q)) i)`;
      `\w:B->real.
         ring_add (cbd_ann_shift_ring (k:A ring))
           (ring_pow (cbd_ann_shift_ring k)
              ((xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) (INR w)) i)
           (ring_pow (cbd_ann_shift_ring k)
              ((ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) (INR w)) i)`;
      `cbd_ann_primes (l:B ring) ((h:A->B) a)`; `infinite_places (l:B ring)`;
      `\W:(B->bool)+(B->real).
         ring_add (cbd_ann_shift_ring (k:A ring))
           (ring_pow (cbd_ann_shift_ring k)
              ((xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) W) i)
           (ring_pow (cbd_ann_shift_ring k)
              ((ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) W) i)`]
     RING_PRODUCT_SUM_TYPE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[cbd_ann_lower_place_op] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`cbd_ann_shift_ring (k:A ring)`;
    `\Q:B->bool. (xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) (INL Q)`;
    `\w:B->real. (xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) (INR w)`;
    `cbd_ann_primes (l:B ring) ((h:A->B) a)`; `infinite_places (l:B ring)`;
    `xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn`]
   RING_PRODUCT_SUM_TYPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "xl" (fun xl -> USE_THEN "xr" (fun xr ->
    REWRITE_TAC[xl; xr])) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\w:B->real. w((h:A->B) (a:A))`;
    `\w:B->real.
       arch_gl_incl_at (k:A ring) ((vb:(B->real)->(A->real)) w)
         (ring_mat2 (Cx(inv(w((h:A->B) (a:A))) pow e)) (Cx(&0)) (Cx(&0))
                    (Cx(&1)))`;
    `infinite_places (l:B ring)`] CBDANN5B_PRODUCT_SHIFT) THEN
  ANTS_TAC THENL
   [USE_THEN "f2" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    cbdann7b_use "nz" [`w:B->real`] STRIP_ASSUME_TAC THEN
    USE_THEN "f5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\w:B->real.
       arch_gl_incl_at (k:A ring) ((vb:(B->real)->(A->real)) w)
         (ring_mat2 (Cx(inv(w((h:A->B) (a:A))) pow e)) (Cx(&0)) (Cx(&0))
                    (Cx(&1)))`;
    `infinite_places (l:B ring)`] CBDANN5B_PRODUCT_SHIFT_1) THEN
  ANTS_TAC THENL
   [USE_THEN "f2" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    cbdann7b_use "nz" [`w:B->real`] STRIP_ASSUME_TAC THEN
    USE_THEN "f5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
  W(fun (asl,w) ->
    let lam = rand(rand(lhand w)) in
    let bb = rator(rator(rand(body(body lam)))) in
    let ns = snd(find (fun (lab,_) -> lab = "ns") asl) in
    let bb' = rand(lhand(concl ns)) in
    SUBGOAL_THEN (mk_eq(bb,bb')) SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `w:B->real` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      cbdann7b_use "f4" [`w:B->real`]
        (fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]);
      MP_TAC(ISPECL
       [`k:A ring`;
        `Cx(product (infinite_places (l:B ring)) (\w. w((h:A->B) (a:A))))`;
        bb'] CBDANN5B_SCALAR_MUL) THEN
      REWRITE_TAC[RING_PRODUCT] THEN DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (RING_RULE
       `ring_mul (r:C ring) s1 (ring_mul r x (ring_mul r s2 y)) =
        ring_mul r (ring_mul r s1 s2) (ring_mul r x y)`) o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CBDANN5B_SCALAR_IN_RING; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CBDANN5B_SCALAR_MUL_SCALAR; GSYM CX_MUL] THEN
  SUBGOAL_THEN
   `inv(product (infinite_places (l:B ring)) (\w. w((h:A->B) (a:A)))) *
    product (infinite_places l) (\w. w(h a)) = &1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC PRODUCT_POS_LT THEN
    USE_THEN "f2" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    cbdann7b_use "f4" [`w:B->real`] (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    ALL_TAC] THEN
  REWRITE_TAC[CBDANN5B_SCALAR_1] THEN
  SIMP_TAC[RING_MUL_LID; RING_MUL; RING_PRODUCT] THEN
  USE_THEN "ns" ACCEPT_TAC);;
(* ========================================================================= *)
(* 9. The sum over the terms: the factor 1 - L(D) of the orbit norm.         *)
(* ========================================================================= *)

(* The right side of the kernel formula of CBDANN7B_TERM_KERNEL as an        *)
(* operator applied to psi at y (the statement below is built from it, so    *)
(* that the two texts agree).                                                *)

let cbdann7b_term_op =
  let rhs = rand(snd(dest_imp(snd(strip_forall(rand(snd(dest_imp
              (snd(strip_forall(concl CBDANN7B_TERM_KERNEL)))))))))) in
  let cx = lhand rhs and app = rand rhs in
  let topj = rator(rator app) in
  let psi = `psi:ann7b_fn` and y = `y:ann7b_gl` in
  mk_binop `( * ):complex->complex->complex` cx
    (mk_comb(mk_comb(topj,psi),y));;

let cbdann7b_sum_lam =
  let psi = `psi:ann7b_fn` and y = `y:ann7b_gl` in
  let inner = mk_abs(`j:num`,cbdann7b_term_op) in
  let vs = mk_comb(mk_comb(`vsum:(num->bool)->(num->complex)->complex`,
                           `{j | j < cbd_comp_card (l:B ring) ((h:A->B) a)}`),
                   inner) in
  mk_abs(psi,mk_abs(y,vs));;

let cbdann7b_sum_factor_tm =
  let tm0 =
   `cbd_cyclic_extension (k:A ring,l:B ring) h sg /\
    a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
    ~(h a = ring_0 l) /\ FINITE(cbd_ann_primes k a) /\
    cbd_ann_lower_wave_rule (k,l) h sg a vb e
    ==> ?cof. cof IN ips_operator_span (cbd_ann_shifts k) /\
              (lamv:ann7b_fn->ann7b_fn) =
              ring_mul (cbd_ann_shift_ring k)
                (ring_sub (cbd_ann_shift_ring k)
                   (ring_1(cbd_ann_shift_ring k))
                   (cbd_ann_shift k
                      (group_pow (general_linear_group(adele_ring k))
                         (cbd_ann_shift_elt k a)
                         (extension_degree (k,l) h))))
                cof` in
  list_mk_forall
   ([`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `a:A`;
     `vb:(B->real)->(A->real)`; `e:num`],
    vsubst [cbdann7b_sum_lam,`lamv:ann7b_fn->ann7b_fn`] tm0);;

let CBDANN7B_SUM_FACTOR = prove
 (cbdann7b_sum_factor_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    cbdann7b_label "c" th THEN
    X_CHOOSE_THEN `sx:((B->bool)+(B->real))->bool`
     (X_CHOOSE_THEN `xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn`
       (X_CHOOSE_THEN `ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn`
         (cbdann7b_label "i")))
     (MATCH_MP CBDANN7B_INDEX_FORM th)) THEN
  USE_THEN "c1" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
    CBDANN7_ANN_PRIMES_ABOVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pr" o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!p n. p IN cbd_ann_primes (k:A ring) a
          ==> cbd_ann_lower_prime_op k p n IN
              ring_carrier(cbd_ann_shift_ring k)`
  (LABEL_TAC "poc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN7B_PRIME_OP_IN_RING THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let lam = lhand(snd(dest_conj(snd(dest_exists w)))) in
    let app = rand(body(rand(body(body lam)))) in
    let topj = rator(rator app) in
    let elj = `EL j (cbd_comp_list (l:B ring) ((h:A->B) a))` in
    let topll = subst [`ll:num list`,elj] topj in
    let tm = mk_forall(`ll:num list`,mk_eq(topll,
      `ITLIST
        (\i z. ring_mul (cbd_ann_shift_ring (k:A ring))
                 (ring_product (cbd_ann_shift_ring k)
                    (sx:((B->bool)+(B->real))->bool)
                    (\W. ring_add (cbd_ann_shift_ring k)
                           (ring_pow (cbd_ann_shift_ring k)
                              ((xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn)
                                 W) i)
                           (ring_pow (cbd_ann_shift_ring k)
                              ((ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn)
                                 W) i)))
                 z)
        ll (ring_1(cbd_ann_shift_ring k))`)) in
    SUBGOAL_THEN tm (fun th -> REWRITE_TAC[th])) THENL
   [X_GEN_TAC `ll:num list` THEN
    MP_TAC(ISPECL
     [`cbd_ann_shift_ring (k:A ring)`; `cbd_ann_lower_prime_op (k:A ring)`;
      `\i:num. ring_product (cbd_ann_shift_ring (k:A ring))
                 (infinite_places (l:B ring))
                 (\w. cbd_ann_lower_place_op k
                        ((vb:(B->real)->(A->real)) w) e
                        (w((h:A->B) (a:A))) i)`;
      `\p:A->bool. CARD(prime_fibre (k:A ring,l:B ring) (h:A->B) p)`;
      `\(p:A->bool) (i:num).
          extension_degree (k:A ring,l:B ring) (h:A->B) DIV
          CARD(prime_fibre (k,l) h p) * i *
          num_of_int(dedekind_valuation (ring_of_integers k,k) I p (a:A))`;
      `cbd_ann_primes (k:A ring) a`; `ll:num list`]
     CBDANN7B_TERM_OP_FORM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_PRODUCT]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`] ANN_COMP_LIST) THEN
  REWRITE_TAC[cbd_comp_card] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl1")
    (CONJUNCTS_THEN2 (LABEL_TAC "cl2") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_comp_list (l:B ring) ((h:A->B) a)`;
    `2 EXP (CARD(cbd_ann_primes (l:B ring) ((h:A->B) a)) +
            CARD(infinite_places l))`;
    `inv(product (infinite_places (l:B ring)) (\w. w((h:A->B) (a:A))))`;
    `\i:num. ring_product (cbd_ann_shift_ring (k:A ring))
               (sx:((B->bool)+(B->real))->bool)
               (\W. ring_add (cbd_ann_shift_ring k)
                      (ring_pow (cbd_ann_shift_ring k)
                         ((xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn)
                            W) i)
                      (ring_pow (cbd_ann_shift_ring k)
                         ((ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn)
                            W) i))`;
    `\(i:num) (z:ann7b_fn->ann7b_fn).
        ring_mul (cbd_ann_shift_ring (k:A ring))
          (ring_product (cbd_ann_shift_ring k)
             (sx:((B->bool)+(B->real))->bool)
             (\W. ring_add (cbd_ann_shift_ring k)
                    (ring_pow (cbd_ann_shift_ring k)
                       ((xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) W) i)
                    (ring_pow (cbd_ann_shift_ring k)
                       ((ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn) W) i)))
          z`] CBDANN7B_SUM_FORM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_PRODUCT]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`cbd_ann_shift_ring (k:A ring)`;
    `sx:((B->bool)+(B->real))->bool`;
    `xs:((B->bool)+(B->real))->ann7b_fn->ann7b_fn`;
    `ys:((B->bool)+(B->real))->ann7b_fn->ann7b_fn`;
    `\(f:ann7b_fn) (y:ann7b_gl).
        Cx(inv(product (infinite_places (l:B ring))
                 (\w. w((h:A->B) (a:A))))) *
        ring_1(cbd_ann_shift_ring (k:A ring)) f y`]
   RING_ORBIT_NORM_COMPOSITIONS_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CBDANN5B_SCALAR_IN_RING] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[cbd_ann_shift_ring] THEN
    MATCH_MP_TAC IPS_OPERATOR_RING_UNIT_OF_NUM THEN
    REWRITE_TAC[CBDANN5B_SHIFT_MONOID] THEN
    UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "i5" (fun i5 -> USE_THEN "i2" (fun i2 ->
    DISCH_THEN(X_CHOOSE_THEN `cof:ann7b_fn->ann7b_fn`
     (CONJUNCTS_THEN2 (LABEL_TAC "cof")
       (LABEL_TAC "on" o REWRITE_RULE[i5; i2]))))) THEN
  EXISTS_TAC `cof:ann7b_fn->ann7b_fn` THEN CONJ_TAC THENL
   [USE_THEN "cof" MP_TAC THEN REWRITE_TAC[CBDANN5B_SHIFT_RING];
    USE_THEN "on" ACCEPT_TAC]);;
(* ========================================================================= *)
(* 10. The principal invariance for the power of the element.                *)
(* ========================================================================= *)

(* The powers of a diagonal matrix of GL2 are diagonal.                      *)

let GENERAL_LINEAR_GROUP_2_DIAGONAL_POW = prove
 (`!(r:A ring) (mg:A^2^2) n.
        mg IN group_carrier(general_linear_group r) /\
        mg$1$2 = ring_0 r /\ mg$2$1 = ring_0 r
        ==> group_pow (general_linear_group r) mg n IN
            group_carrier(general_linear_group r) /\
            (group_pow (general_linear_group r) mg n)$1$2 = ring_0 r /\
            (group_pow (general_linear_group r) mg n)$2$1 = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[group_pow; GROUP_ID] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP);
                RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT];
    REWRITE_TAC[group_pow;
                CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_DIAGONAL_MUL THEN
    ASM_REWRITE_TAC[]]);;

(* The principal diagonal matrices diag(b,1) of the field in GL2 of the      *)
(* adeles: the one of 1 is the identity, and they multiply.                  *)

let CBDANN7B_PRINCIPAL_MAP_1 = prove
 (`!k:A ring.
        number_field k
        ==> ring_matrix_map (adele_map k)
              (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 k)) =
            ring_matrix_1 (adele_ring k)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  REWRITE_TAC[ring_homomorphism] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_1_MAT2]);;

let CBDANN7B_PRINCIPAL_MAP_MUL = prove
 (`!(k:A ring) a b.
        number_field k /\ a IN ring_carrier k /\ b IN ring_carrier k
        ==> ring_matrix_map (adele_map k)
              (ring_mat2 (ring_mul k a b) (ring_0 k) (ring_0 k) (ring_1 k)) =
            ring_matrix_mul (adele_ring k)
              (ring_matrix_map (adele_map k)
                 (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
              (ring_matrix_map (adele_map k)
                 (ring_mat2 b (ring_0 k) (ring_0 k) (ring_1 k)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_DIAGONAL_MUL; RING_1;
               RING_MUL_LID]);;
(* If the kernel of f is invariant under d0 diag(a,1) in the second argument *)
(* (d0 diagonal), then it is invariant under d0^n diag(a^n,1).               *)

let CBDANN7B_PRINCIPAL_POWER = prove
 (`!(k:A ring) (d0:ann7b_gl) a (f:ann7b_fn).
      number_field k /\ a IN ring_carrier k /\ ~(a = ring_0 k) /\
      d0 IN group_carrier(general_linear_group(adele_ring k)) /\
      d0$1$2 = ring_0(adele_ring k) /\ d0$2$1 = ring_0(adele_ring k) /\
      (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
             y IN group_carrier(general_linear_group(adele_ring k))
             ==> cbd_horocycle k f x
                   (ring_matrix_mul (adele_ring k) d0
                      (ring_matrix_mul (adele_ring k)
                         (ring_matrix_map (adele_map k)
                            (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
                         y)) =
                 cbd_horocycle k f x y)
      ==> !n x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                  y IN group_carrier(general_linear_group(adele_ring k))
                  ==> cbd_horocycle k f x
                        (ring_matrix_mul (adele_ring k)
                           (group_pow (general_linear_group(adele_ring k))
                              d0 n)
                           (ring_matrix_mul (adele_ring k)
                              (ring_matrix_map (adele_map k)
                                 (ring_mat2 (ring_pow k a n) (ring_0 k)
                                            (ring_0 k) (ring_1 k)))
                              y)) =
                      cbd_horocycle k f x y`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier (k:A ring) /\ ~(b = ring_0 k)
        ==> ring_matrix_map (adele_map k)
              (ring_mat2 b (ring_0 k) (ring_0 k) (ring_1 k)) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            (ring_matrix_map (adele_map k)
              (ring_mat2 b (ring_0 k) (ring_0 k) (ring_1 k)))$1$2 =
            ring_0(adele_ring k) /\
            (ring_matrix_map (adele_map k)
              (ring_mat2 b (ring_0 k) (ring_0 k) (ring_1 k)))$2$1 =
            ring_0(adele_ring k)`
  (LABEL_TAC "dg") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`] CBDANN5B_PRINCIPAL_ELT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow k (a:A) n IN ring_carrier k /\
        ~(ring_pow k a n = ring_0 k)`
  (LABEL_TAC "pw") THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0;
                              NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow (general_linear_group(adele_ring (k:A ring)))
          (d0:ann7b_gl) n IN
        group_carrier(general_linear_group(adele_ring k)) /\
        (group_pow (general_linear_group(adele_ring k)) d0 n)$1$2 =
        ring_0(adele_ring k) /\
        (group_pow (general_linear_group(adele_ring k)) d0 n)$2$1 =
        ring_0(adele_ring k)`
  (LABEL_TAC "pd") THENL
   [GEN_TAC THEN MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_DIAGONAL_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `y:ann7b_gl`] THEN STRIP_TAC THEN
    REWRITE_TAC[group_pow; ring_pow;
                CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    ASM_SIMP_TAC[CBDANN7B_PRINCIPAL_MAP_1; CBDANN5B_MUL_LID];
    POP_ASSUM(LABEL_TAC "ih")] THEN
  MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `y:ann7b_gl`] THEN STRIP_TAC THEN
  REWRITE_TAC[group_pow; ring_pow;
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  USE_THEN "pw" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  USE_THEN "pd" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  USE_THEN "dg" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "dg" (MP_TAC o SPEC `ring_pow k (a:A) n`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `ring_pow k (a:A) n`]
    CBDANN7B_PRINCIPAL_MAP_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) (d0:ann7b_gl)
         (group_pow (general_linear_group(adele_ring k)) d0 n))
      (ring_matrix_mul (adele_ring k)
         (ring_matrix_mul (adele_ring k)
            (ring_matrix_map (adele_map k)
               (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
            (ring_matrix_map (adele_map k)
               (ring_mat2 (ring_pow k a n) (ring_0 k) (ring_0 k)
                          (ring_1 k))))
         (y:ann7b_gl)) =
    ring_matrix_mul (adele_ring k) d0
      (ring_matrix_mul (adele_ring k)
         (ring_matrix_map (adele_map k)
            (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
         (ring_matrix_mul (adele_ring k)
            (group_pow (general_linear_group(adele_ring k)) d0 n)
            (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k)
                  (ring_mat2 (ring_pow k a n) (ring_0 k) (ring_0 k)
                             (ring_1 k)))
               y)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `group_pow (general_linear_group(adele_ring (k:A ring)))
         (d0:ann7b_gl) n`;
      `ring_matrix_map (adele_map (k:A ring))
         (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k))`;
      `ring_matrix_mul (adele_ring (k:A ring))
         (ring_matrix_map (adele_map k)
            (ring_mat2 (ring_pow k a n) (ring_0 k) (ring_0 k) (ring_1 k)))
         (y:ann7b_gl)`] CBDANN5B_DIAGONAL_SWAP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
      GENERAL_LINEAR_GROUP)))] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
    ALL_TAC] THEN
  USE_THEN "c7" (MP_TAC o SPECL
   [`x:ann7b_gl`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (group_pow (general_linear_group(adele_ring k)) (d0:ann7b_gl) n)
       (ring_matrix_mul (adele_ring k)
          (ring_matrix_map (adele_map k)
             (ring_mat2 (ring_pow k a n) (ring_0 k) (ring_0 k) (ring_1 k)))
          (y:ann7b_gl))`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
(* ========================================================================= *)
(* 11. From the factor to the annihilation.                                  *)
(* ========================================================================= *)

(* With H the horocycle kernel of f: if the kernel of f' is cof(H x)(y)      *)
(* minus cof(H x)(d0 y) for an operator cof of the span and a diagonal d0,   *)
(* and H x is invariant under d0 diag(a,1), then f' is annihilated for a:    *)
(* B x = (shift d0 o cof)(H x), and for the flat function                    *)
(* B' x y = -(W(x,y) cnj(cof(H y) x)). (The last proof of                    *)
(* FLT/cbd_ann_companion_kernel.ml                                           *)
(* with the element and the field element as parameters.)                    *)

let CBDANN7B_FACTOR_ANNIHILATED = prove
 (`!(k:A ring) (a:A) md (f:ann7b_fn) (f':ann7b_fn) (d0:ann7b_gl) cof.
      number_field k /\ a IN ring_carrier k /\ ~(a = ring_0 k) /\
      continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        f /\
      (?cpt. compact_in
               (general_linear_topology (adele_ring k) (adele_topology k))
               cpt /\
             !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
      continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        (spectrum_flat k md f) /\
      (?cpt. compact_in
               (general_linear_topology (adele_ring k) (adele_topology k))
               cpt /\
             !pt. ~(pt IN cpt) ==> spectrum_flat k md f pt = Cx(&0)) /\
      continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        f' /\
      (?cpt. compact_in
               (general_linear_topology (adele_ring k) (adele_topology k))
               cpt /\
             !pt. ~(pt IN cpt) ==> f' pt = Cx(&0)) /\
      d0 IN group_carrier(general_linear_group(adele_ring k)) /\
      d0$1$2 = ring_0(adele_ring k) /\ d0$2$1 = ring_0(adele_ring k) /\
      cof IN ips_operator_span (cbd_ann_shifts k) /\
      (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
             y IN group_carrier(general_linear_group(adele_ring k))
             ==> cbd_horocycle k f' x y =
                 cof (cbd_horocycle k f x) y -
                 cof (cbd_horocycle k f x)
                   (ring_matrix_mul (adele_ring k) d0 y)) /\
      (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
             y IN group_carrier(general_linear_group(adele_ring k))
             ==> cbd_horocycle k f x
                   (ring_matrix_mul (adele_ring k) d0
                      (ring_matrix_mul (adele_ring k)
                         (ring_matrix_map (adele_map k)
                            (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
                         y)) =
                 cbd_horocycle k f x y)
      ==> cbd_annihilated k a md f'`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "h") THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] CBDANN5B_PRINCIPAL_ELT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `dg:ann7b_gl =
    ring_matrix_map (adele_map (k:A ring))
      (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k))` THEN
  DISCH_THEN(cbdann7b_label "g") THEN
  SUBGOAL_THEN
   `!x z. x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
          z IN group_carrier(general_linear_group(adele_ring k))
          ==> cbd_horocycle k (f:ann7b_fn)
                (ring_matrix_mul (adele_ring k) dg x) z =
              cbd_horocycle k f x
                (ring_matrix_mul (adele_ring k)
                   (group_inv (general_linear_group(adele_ring k)) dg) z)`
  (LABEL_TAC "hl") THENL
   [MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `z:ann7b_gl`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:ann7b_fn`; `x:ann7b_gl`; `z:ann7b_gl`; `dg:ann7b_gl`]
     ANN_HOROCYCLE_DIAGONAL_LEFT) THEN
    ASM_REWRITE_TAC[REAL_DIV_1; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_annihilated] THEN CONJ_TAC THEN
  MATCH_MP_TAC CBDANN5B_ANNIHILATED_BY THENL
   [EXISTS_TAC
     `\x:ann7b_gl.
        (cbd_ann_shift (k:A ring) d0 o (cof:ann7b_fn->ann7b_fn))
        (cbd_horocycle k f x)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `f:ann7b_fn`;
        `cbd_ann_shift (k:A ring) d0 o (cof:ann7b_fn->ann7b_fn)`]
       CBDANN5B_SPAN_MOD_UNIPOTENT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CBDANN5B_SHIFT_COMPOSE_IN_SPAN THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `y:ann7b_gl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) (dg:ann7b_gl) y IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    REWRITE_TAC[o_THM; cbd_ann_shift] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:ann7b_fn`; `d0:ann7b_gl`; `dg:ann7b_gl`;
      `cof:ann7b_fn->ann7b_fn`] CBDANN5B_SPAN_PRINCIPAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPECL [`x:ann7b_gl`; `y:ann7b_gl`])] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "h14" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\(x:ann7b_gl) (y:ann7b_gl).
      --Cx(&1) *
      Cx(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x) rpow md) *
      Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow (--md)) *
      cnj((cof:ann7b_fn->ann7b_fn) (cbd_horocycle k f y) x)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:ann7b_gl` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN5B_MOD_UNIPOTENT_CMUL THEN
    MP_TAC(ISPECL
     [`k:A ring`; `md:real`; `f:ann7b_fn`; `cof:ann7b_fn->ann7b_fn`]
     CBDANN5B_SPAN_FLAT_MOD_UNIPOTENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `y:ann7b_gl`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `md:real`; `f':ann7b_fn`; `x:ann7b_gl`; `y:ann7b_gl`]
   ANN_HOROCYCLE_FLAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "h14" (MP_TAC o SPECL [`y:ann7b_gl`; `x:ann7b_gl`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "g6" (MP_TAC o SPEC `y:ann7b_gl`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:ann7b_fn`; `dg:ann7b_gl`; `cof:ann7b_fn->ann7b_fn`]
   CBDANN5B_SPAN_LEFT_PRINCIPAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`x:ann7b_gl`; `y:ann7b_gl`])] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(cof:ann7b_fn->ann7b_fn) (cbd_horocycle (k:A ring) f y)
      (ring_matrix_mul (adele_ring k)
         (group_inv (general_linear_group(adele_ring k)) dg) x) =
    cof (cbd_horocycle k f y) (ring_matrix_mul (adele_ring k) d0 x)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `dg:ann7b_gl`; `x:ann7b_gl`]
      CBDANN5B_MUL_INV_CANCEL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:ann7b_fn`; `d0:ann7b_gl`; `dg:ann7b_gl`;
      `cof:ann7b_fn->ann7b_fn`] CBDANN5B_SPAN_PRINCIPAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`y:ann7b_gl`;
      `ring_matrix_mul (adele_ring (k:A ring))
         (group_inv (general_linear_group(adele_ring k)) dg)
         (x:ann7b_gl)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[CNJ_SUB] THEN CONV_TAC COMPLEX_RING);;
(* ========================================================================= *)
(* 12. The lower companion: a test function with the factor formula.         *)
(* ========================================================================= *)

(* The conclusion of CBDANN7B_TERM_KERNEL for the family ej of the terms.    *)

let cbdann7b_terms_tm =
  let c = snd(dest_imp(snd(strip_forall(concl CBDANN7B_TERM_KERNEL)))) in
  let c' = subst [`(ej:num->ann7b_fn) j`,`ej:ann7b_fn`] c in
  mk_forall(`j:num`,
    mk_imp(`j < cbd_comp_card (l:B ring) ((h:A->B) a)`,c'));;

(* The lower companion fx is a test function, and its kernel is cof(H x)(y)  *)
(* minus cof(H x)(D y) for an operator cof of the span, H the kernel of f    *)
(* and D the d-th power of the element of a, d the degree.                   *)

let CBDANN7B_LOWER_FACTOR = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1 (pa:ann7b_la) pf psl fa fq fs
    ph (f:ann7b_fn) ph' (fx:ann7b_fn).
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      cbd_arch_kind (k,l) h /\
      cbd_comparison_levels (k,l) h sg u s Uk Ul /\
      cbd_annihilator_pair (k,l) h s Uk Ul M a /\
      cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
      cbd_lower_companion (k,l) h sg a s1 pa pf psl fa fq fs ph f ph' fx
      ==> cbd_test_fn k (cbd_ktypes k) Uk s1 fx /\
          ?cof. cof IN ips_operator_span (cbd_ann_shifts k) /\
                !x y. x IN group_carrier
                             (general_linear_group(adele_ring k)) /\
                      y IN group_carrier
                             (general_linear_group(adele_ring k))
                      ==> cbd_horocycle k fx x y =
                          cof (cbd_horocycle k f x) y -
                          cof (cbd_horocycle k f x)
                            (ring_matrix_mul (adele_ring k)
                               (group_pow
                                  (general_linear_group(adele_ring k))
                                  (cbd_ann_shift_elt k a)
                                  (extension_degree (k,l) h))
                               y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c7" (REPEAT_TCL CHOOSE_THEN (cbdann7b_label "w") o
    GEN_REWRITE_RULE I [cbd_lower_companion]) THEN
  USE_THEN "w1" (cbdann7b_label "t" o
    GEN_REWRITE_RULE I [cbd_companion_terms]) THEN
  SUBGOAL_THEN
   `!Q. Q IN cbd_ann_primes (l:B ring) ((h:A->B) a)
        ==> (psl:(B->bool)->
                 ((num->B->bool)#(num->B->bool)->bool)^2^2->complex) Q IN
            cbd_local_spherical l Q`
  (LABEL_TAC "sph") THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    cbdann7b_use "t3" [`Q:B->bool`] (ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "l"; v "h"; v "sg"; v "a"; v "u"; v "s"; v "Uk"; v "Ul";
      v "M"; v "psl"] CBDANN7B_LOWER_FACTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(cbdann7b_label "lf")] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `a:A`]
    CBDANN7B_WAVE_RULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vb:(B->real)->(A->real)`
    (X_CHOOSE_THEN `e:num` (LABEL_TAC "rule"))) THEN
  SUBGOAL_THEN `FINITE(cbd_ann_primes (k:A ring) a)` (LABEL_TAC "fp") THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s1:(A->bool)->bool` THEN
    CONJ_TAC THENL
     [USE_THEN "c6" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [cbd_pure_test_fn]);
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      cbdann7b_use "w4" [`p:A->bool`] (ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  SUBGOAL_THEN cbdann7b_terms_tm (LABEL_TAC "tk") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "w5" (fun th -> USE_THEN "jl" (fun jl ->
      MP_TAC(MATCH_MP th jl))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "j1")
     (CONJUNCTS_THEN2 (LABEL_TAC "j2") (CONJUNCTS_THEN2 (LABEL_TAC "j3")
       (X_CHOOSE_THEN `fq':ann7b_ff` (LABEL_TAC "j4"))))) THEN
    W(fun gl -> let v = cbdann7b_fv gl in
      MATCH_MP_TAC(ISPECL
       [v "k"; v "l"; v "h"; v "sg"; v "a"; v "vb"; v "e"; v "u"; v "s";
        v "Uk"; v "Ul"; v "M"; v "s1"; v "f"; v "pa"; v "psl"; v "fa";
        v "fq"; v "fs"; `j:num`; mk_comb(v "ej",`j:num`);
        mk_comb(v "faj",`j:num`); v "fq'"; mk_comb(v "dkj",`j:num`)]
       CBDANN7B_TERM_KERNEL)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[cbd_test_fn] THEN
    MAP_EVERY EXISTS_TAC
     [`cbd_comp_card (l:B ring) ((h:A->B) a)`; `ej:num->ann7b_fn`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl ->
        USE_THEN "tk" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th jl))));
      USE_THEN "w6" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `a:A`;
    `vb:(B->real)->(A->real)`; `e:num`] CBDANN7B_SUM_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cof:ann7b_fn->ann7b_fn`
   (CONJUNCTS_THEN2 (LABEL_TAC "cof") (LABEL_TAC "sf"))) THEN
  EXISTS_TAC `cof:ann7b_fn->ann7b_fn` THEN
  CONJ_TAC THENL [USE_THEN "cof" ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `y:ann7b_gl`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xg") (LABEL_TAC "yg")) THEN
  USE_THEN "w6" SUBST1_TAC THEN
  MP_TAC(REWRITE_RULE[COMPLEX_MUL_LID] (BETA_RULE(ISPECL
   [`k:A ring`; `cbd_comp_card (l:B ring) ((h:A->B) a)`; `\j:num. Cx(&1)`;
    `ej:num->ann7b_fn`; `x:ann7b_gl`; `y:ann7b_gl`] ANN_HOROCYCLE_VSUM))) THEN
  ANTS_TAC THENL
   [USE_THEN "lf1" (fun nk -> USE_THEN "xg" (fun xg -> USE_THEN "yg"
      (fun yg -> REWRITE_TAC[nk; xg; yg]))) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl ->
      USE_THEN "tk" (fun th ->
        ACCEPT_TAC(MATCH_MP CBDANN5_PURE_CC (CONJUNCT1(MATCH_MP th jl)))));
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "sf" (fun sf ->
    let tm = mk_comb(mk_comb(lhand(concl sf),
                             `cbd_horocycle (k:A ring) f x`),
                     `y:ann7b_gl`) in
    W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhand w,tm)) SUBST1_TAC)) THENL
   [CONV_TAC(RAND_CONV(RATOR_CONV BETA_CONV THENC BETA_CONV)) THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl ->
      USE_THEN "tk" (fun th ->
        MATCH_MP_TAC(CONJUNCT2(MATCH_MP th jl)))) THEN
    USE_THEN "xg" (fun xg -> USE_THEN "yg" (fun yg ->
      REWRITE_TAC[xg; yg]));
    ALL_TAC] THEN
  USE_THEN "sf" SUBST1_TAC THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING_SUB; CBDANN5B_SHIFT_RING; o_THM] THEN
  REWRITE_TAC[cbd_ann_shift] THEN
  USE_THEN "yg" (fun yg ->
    REWRITE_TAC[yg; MATCH_MP CBDANN5B_MUL_LID yg]));;
(* ========================================================================= *)
(* 13. The theorem.                                                          *)
(* ========================================================================= *)

(* What the hypotheses of the theorem give over k for the last step.         *)

let CBDANN7B_COMPANION_FACTS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1 (pa:ann7b_la) pf psl fa fq fs
    ph (f:ann7b_fn) ph' (fx:ann7b_fn).
      cbd_cyclic_extension (k,l) h sg /\
      cbd_comparison_levels (k,l) h sg u s Uk Ul /\
      cbd_annihilator_pair (k,l) h s Uk Ul M a /\
      cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
      cbd_lower_companion (k,l) h sg a s1 pa pf psl fa fq fs ph f ph' fx
      ==> number_field k /\ cbd_level k s Uk /\
          a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
          cbd_annihilator_element k Uk M a /\
          (!p. p IN s ==> ~(a IN p)) /\
          FINITE(cbd_ann_primes k a) /\
          is_unit_factorization k s1 f fa fq fs /\
          pa IN cbd_arch_accepted l /\
          cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c5" (REPEAT_TCL CHOOSE_THEN (cbdann7b_label "w") o
    GEN_REWRITE_RULE I [cbd_lower_companion]) THEN
  USE_THEN "w1" (cbdann7b_label "t" o
    GEN_REWRITE_RULE I [cbd_companion_terms]) THEN
  SUBGOAL_THEN
   `!Q. Q IN cbd_ann_primes (l:B ring) ((h:A->B) a)
        ==> (psl:(B->bool)->
                 ((num->B->bool)#(num->B->bool)->bool)^2^2->complex) Q IN
            cbd_local_spherical l Q`
  (LABEL_TAC "sph") THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    cbdann7b_use "t3" [`Q:B->bool`] (ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "l"; v "h"; v "sg"; v "a"; v "u"; v "s"; v "Uk"; v "Ul";
      v "M"; v "psl"] CBDANN7B_LOWER_FACTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(cbdann7b_label "lf")] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes (k:A ring) a`
    ASSUME_TAC THENL
     [REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "lf4" (fun th ->
        MP_TAC(SPEC `p:A->bool` (el 4 (CONJUNCTS
          (GEN_REWRITE_RULE I [cbd_level] th))))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    cbdann7b_use "lf9" [`p:A->bool`] (MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s1:(A->bool)->bool` THEN
    CONJ_TAC THENL
     [USE_THEN "c4" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [cbd_pure_test_fn]);
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      cbdann7b_use "w4" [`p:A->bool`] (ACCEPT_TAC o CONJUNCT1)]]);;
(* The kernel of f is invariant under D0 diag(a,1) in the second variable,   *)
(* D0 the element of a: where the places split by ANN_HOROCYCLE_PRINCIPAL    *)
(* (the factor fa is accepted: LS_K3_ACCEPTED), at the place C over R by     *)
(* ANN_HOROCYCLE_PRINCIPAL_REAL (its term has the element written out).      *)

let CBDANN7B_BASE_INVARIANCE = prove
 (`!(k:A ring) (l:B ring) h sg s Uk M a s1 (pa:ann7b_la) fa fq fs
    (f:ann7b_fn).
      cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
      cbd_arch_kind (k,l) h /\
      cbd_level k s Uk /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_annihilator_element k Uk M a /\
      (!p. p IN s ==> ~(a IN p)) /\
      cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
      is_unit_factorization k s1 f fa fq fs /\
      pa IN cbd_arch_accepted l /\
      cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa
      ==> !x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                y IN group_carrier(general_linear_group(adele_ring k))
                ==> cbd_horocycle k f x
                      (ring_matrix_mul (adele_ring k) (cbd_ann_shift_elt k a)
                         (ring_matrix_mul (adele_ring k)
                            (ring_matrix_map (adele_map k)
                               (ring_mat2 a (ring_0 k) (ring_0 k)
                                          (ring_1 k)))
                            y)) =
                    cbd_horocycle k f x y`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann7b_label "c") THEN
  USE_THEN "c1" (fun th ->
    LABEL_TAC "nk"
     (CONJUNCT1(GEN_REWRITE_RULE I [cbd_cyclic_extension] th))) THEN
  MAP_EVERY X_GEN_TAC [`x:ann7b_gl`; `y:ann7b_gl`] THEN STRIP_TAC THEN
  USE_THEN "c3" (DISJ_CASES_THEN
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) o
    MATCH_MP CBDANN7B_KIND_CASES) THENL
   [SUBGOAL_THEN `(fa:ann7b_ka) IN cbd_arch_accepted k` ASSUME_TAC THENL
     [USE_THEN "c12" (SUBST1_TAC o MATCH_MP CBDANN7B_PARTNER_EQ) THEN
      ASM_REWRITE_TAC[cbd_ann_lower_partner] THEN
      MATCH_MP_TAC LS_K3_ACCEPTED THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(fun gl -> let v = cbdann7b_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "a"; v "Uk"; v "s"; v "M"; v "s1"; v "f"; v "fa"; v "fq";
        v "fs"; v "x"; v "y"] CBDANN5B_HOROCYCLE_PRINCIPAL)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_ann_shift_elt; cbd_ann_fin_elt] THEN
    W(fun gl -> let v = cbdann7b_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "a"; v "Uk"; v "s"; v "M"; v "s1"; v "f"; v "x"; v "y"]
       ANN_HOROCYCLE_PRINCIPAL_REAL)) THEN
    ASM_REWRITE_TAC[]]);;

(* THE THEOREM (statement ANN_LOWER_ANNIHILATED). The first conjunct is      *)
(* ANN_LOWER_UPPER_ANNIHILATED of FLT/cbd_ann_lower.ml. For the              *)
(* second: the kernel of fe is cof(H x)(y) minus cof(H x)(D y) with          *)
(* D = D0^d (CBDANN7B_LOWER_FACTOR), H x is invariant under D diag(a^d,1)    *)
(* (CBDANN7B_BASE_INVARIANCE, CBDANN7B_PRINCIPAL_POWER), and                 *)
(* CBDANN7B_FACTOR_ANNIHILATED applies with the field element a^d.           *)

let ANN_LOWER_ANNIHILATED = prove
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
     ==> cbd_annihilated l (h a) md ph' /\
         cbd_annihilated k (ring_pow k a (extension_degree (k,l) h)) md
           fe`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    CONJ_TAC THENL
     [MATCH_ACCEPT_TAC(MATCH_MP ANN_LOWER_UPPER_ANNIHILATED th);
      cbdann7b_label "c" th]) THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
      v "a"; v "s1"; v "pa"; v "pf"; v "psl"; v "fa"; v "ff"; v "fs";
      v "ph"; v "f"; v "ph'"; v "fe"] CBDANN7B_LOWER_FACTOR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tf")
   (X_CHOOSE_THEN `cof:ann7b_fn->ann7b_fn`
     (CONJUNCTS_THEN2 (LABEL_TAC "cof") (LABEL_TAC "kf")))) THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
      v "a"; v "s1"; v "pa"; v "pf"; v "psl"; v "fa"; v "ff"; v "fs";
      v "ph"; v "f"; v "ph'"; v "fe"] CBDANN7B_COMPANION_FACTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(cbdann7b_label "cf")] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` (LABEL_TAC "ak") THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "cf3" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] CBDANN7B_SHIFT_ELT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1")
   (CONJUNCTS_THEN2 (LABEL_TAC "d2")
     (CONJUNCTS_THEN2 (LABEL_TAC "d3") (K ALL_TAC)))) THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "l"; v "h"; v "sg"; v "s"; v "Uk"; v "M"; v "a"; v "s1";
      v "pa"; v "fa"; v "ff"; v "fs"; v "f"] CBDANN7B_BASE_INVARIANCE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "e0")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ann_shift_elt (k:A ring) a`; `a:A`; `f:ann7b_fn`]
   CBDANN7B_PRINCIPAL_POWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "e1" o
    SPEC `extension_degree (k:A ring,l:B ring) h`) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `cbd_ann_shift_elt (k:A ring) a`;
    `extension_degree (k:A ring,l:B ring) h`]
   GENERAL_LINEAR_GROUP_2_DIAGONAL_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dd1")
   (CONJUNCTS_THEN2 (LABEL_TAC "dd2") (LABEL_TAC "dd3"))) THEN
  SUBGOAL_THEN
   `ring_pow k (a:A) (extension_degree (k,l:B ring) (h:A->B)) IN
    ring_carrier k /\
    ~(ring_pow k a (extension_degree (k,l) h) = ring_0 k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ad1") (LABEL_TAC "ad2")) THENL
   [USE_THEN "cf1" (fun nk -> USE_THEN "ak" (fun ak -> USE_THEN "cf4"
      (fun anz -> SIMP_TAC[nk; ak; anz; RING_POW; FIELD_POW_EQ_0;
                           NUMBER_FIELD_IMP_FIELD])));
    ALL_TAC] THEN
  USE_THEN "c8" (fun th ->
    let cc = MATCH_MP CBDANN5_PURE_CC th in
    LABEL_TAC "cc1" (CONJUNCT1 cc) THEN LABEL_TAC "cc2" (CONJUNCT2 cc)) THEN
  W(fun gl -> let v = cbdann7b_fv gl in
    MP_TAC(ISPECL [v "k"; v "s"; v "Uk"; v "s1"; v "md"; v "f"]
      CBDANN5B_FLAT_PURE_CC)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc1") (LABEL_TAC "fc2")) THEN
  USE_THEN "tf" (fun th ->
    let cc = MATCH_MP STF_TEST_FN_CONTINUOUS_COMPACT th in
    LABEL_TAC "gc1" (CONJUNCT1 cc) THEN LABEL_TAC "gc2" (CONJUNCT2 cc)) THEN
  MATCH_MP_TAC CBDANN7B_FACTOR_ANNIHILATED THEN
  MAP_EVERY EXISTS_TAC
   [`f:ann7b_fn`;
    `group_pow (general_linear_group(adele_ring (k:A ring)))
       (cbd_ann_shift_elt k a) (extension_degree (k,l:B ring) (h:A->B))`;
    `cof:ann7b_fn->ann7b_fn`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the type         *)
(* invention flag.                                                           *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "ann7b_gl";;
remove_type_abbrev "ann7b_fn";;
remove_type_abbrev "ann7b_ff";;
remove_type_abbrev "ann7b_fs";;
remove_type_abbrev "ann7b_ka";;
remove_type_abbrev "ann7b_la";;
the_interface := cbd_ann_lower_kernel_saved_interface;;
type_invention_error := cbd_ann_lower_kernel_saved_tie;;
