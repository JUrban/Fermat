(* ========================================================================= *)
(* Modularity lifting, the frame: THE RESIDUAL DATA OF THE CURVE WITH THE    *)
(* CLAUSE ON THE ORDER OF THE IMAGE, and the type of a lift from its clauses *)
(* on the indices of two chains of primes.                                   *)
(*                                                                           *)
(* The residual representation r of ML_RB_DATA (FLT/ml_frame_                *)
(* resdata.ml) is, on the Galois group, the base change to a finite field k  *)
(* of the representation on the p-torsion of the curve in a basis. So its    *)
(* image has the order of a subgroup of GL_2 of the field with p elements,   *)
(* which is p (p - 1)^2 (p + 1): the square of p does not divide it.         *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   PRIME_SQUARE_NOT_DIVIDES_GL2_ORDER   p^2 does not divide                *)
(*       (p^2 - 1) (p^2 - p) for a prime p;                                  *)
(*   GENERAL_LINEAR_GROUP_2_PRIME_FIELD_ORDER   so p^2 does not divide the   *)
(*       order of GL_2 of a field with p elements;                           *)
(*   MATRIX_ACTION_BASE_CHANGE_PRIME_FIELD_IMAGE   nor the order of the      *)
(*       image of a representation that is the base change of one over a     *)
(*       field with p elements (with MATRIX_ACTION_BASE_CHANGE_IMAGE_CARD of *)
(*       FLT/twprimes.ml; for p = 3 this is MATRIX_ACTION_BASE_CHANGE_       *)
(*       F3_IMAGE_NOT_9 there);                                              *)
(*   MLSE_IN_GALOIS_GROUP, ML_GALOIS_REP_LINE_AT_EQ   a line of a Galois     *)
(*       representation at a prime depends only on the values of the         *)
(*       representation on the Galois group (the statements and proofs of    *)
(*       FLT/ml_rt_chain2_strict_end.ml, letter for letter).                 *)
(* THE FRAME:                                                                *)
(*   ML_RB_IMAGE_PRIME_SQUARE   the clause on the image for a representation *)
(*       that is the base change of the p-torsion of a curve in a basis;     *)
(*   ML_RB_DATA_H               ML_RB_DATA with that clause as the last      *)
(*       conjunct of its conclusion: the same binders, the same antecedent;  *)
(*   ML_LIFT_TYPE_OF_CHAIN_CLAUSES   a lift with the clauses of the type     *)
(*       (Smin,{qi j | j < ni},{tl j | j < nl},zlp,cp) written on the        *)
(*       indices, the scalars of its lines over values zl j with             *)
(*       zlp (tl j) = zl j, has that type (ML_LIFT_TYPE_CHAIN of FLT/        *)
(*       ml_rt_types.ml at the indices 0).                                   *)
(* No new definitions.                                                       *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)

let ml_frame_resdata_h_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_RB_DATA, ML_RB_EC_REP; in its closure MATRIX_ACTION_BASE_CHANGE_IMAGE_
   CARD (FLT/twprimes.ml), HAS_SIZE_GENERAL_LINEAR_GROUP_2 (Library/
   matrix_groups.ml) *)
needs "FLT/ml_frame_resdata.ml";;
type_invention_error := false;;
(* ML_LIFT_TYPE_CHAIN; in its closure ml_lift_type (FLT/ml_rt_defs.ml),
   ml_galois_rep_line_at (FLT/ml_rt_type2.ml) *)
needs "FLT/ml_rt_types.ml";;
type_invention_error := true;;

let ml_frame_resdata_h_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* The order of GL_2 of a field with p elements.                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a prime p the number (p^2 - 1) (p^2 - p) = p (p - 1)^2 (p + 1) is not *)
(* divisible by p^2: p divides neither p - 1 nor p + 1.                      *)
(* ------------------------------------------------------------------------- *)

let PRIME_SQUARE_NOT_DIVIDES_GL2_ORDER = prove
 (`!p. prime p ==> ~(p EXP 2 divides (p EXP 2 - 1) * (p EXP 2 - p))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `?c. p = c + 1 /\ 1 <= c`
   (X_CHOOSE_THEN `c:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
  THENL
   [EXISTS_TAC `p - 1` THEN UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c + 1) EXP 2 = c * (c + 2) + 1 /\
    (c + 1) EXP 2 = (c + 1) * c + (c + 1)`
   (CONJUNCTS_THEN2 (LABEL_TAC "sq1") (LABEL_TAC "sq2"))
  THENL [CONJ_TAC THEN CONV_TAC NUM_RING; ALL_TAC] THEN
  SUBGOAL_THEN `(c + 1) EXP 2 - 1 = c * (c + 2)` SUBST1_TAC THENL
   [REMOVE_THEN "sq1" SUBST1_TAC THEN REWRITE_TAC[ADD_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `(c + 1) EXP 2 - (c + 1) = (c + 1) * c` SUBST1_TAC THENL
   [REMOVE_THEN "sq2" SUBST1_TAC THEN REWRITE_TAC[ADD_SUB]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2] THEN
  SUBGOAL_THEN
   `(c * (c + 2)) * ((c + 1) * c) = (c + 1) * (c * (c * (c + 2)))`
  SUBST1_TAC THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
  SIMP_TAC[DIVIDES_LMUL2_EQ; ADD_EQ_0; ARITH_EQ] THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DE_MORGAN_THM] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `1 <= c` THEN ARITH_TAC;
    REWRITE_TAC[ARITH_RULE `c + 2 = (c + 1) + 1`] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c + 1`; `c + 1`; `1`] DIVIDES_ADD_REVR) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; DIVIDES_ONE] THEN
    UNDISCH_TAC `1 <= c` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* So the square of p does not divide the order of GL_2 of a field with p    *)
(* elements (HAS_SIZE_GENERAL_LINEAR_GROUP_2).                               *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_2_PRIME_FIELD_ORDER = prove
 (`!(f:F ring) p.
        prime p /\ field f /\ ring_carrier f HAS_SIZE p
        ==> ~(p EXP 2 divides
              CARD(group_carrier(general_linear_group f:(F^2^2)group)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:F ring` HAS_SIZE_GENERAL_LINEAR_GROUP_2) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC PRIME_SQUARE_NOT_DIVIDES_GL2_ORDER THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* If r s = ring_matrix_map emb (r0 s) on a group, for a ring monomorphism   *)
(* emb from a field with p elements and a homomorphism r0 into GL_2 of that  *)
(* field, then the square of p does not divide the size of the image of the  *)
(* group under matrix_action k r: the size divides the order of GL_2         *)
(* (MATRIX_ACTION_BASE_CHANGE_IMAGE_CARD).                                   *)
(* ------------------------------------------------------------------------- *)

let MATRIX_ACTION_BASE_CHANGE_PRIME_FIELD_IMAGE = prove
 (`!(G:H group) (f:F ring) (k:K ring) (emb:F->K) (r0:H->F^2^2) (r:H->K^2^2)
    p.
        prime p /\ field f /\ ring_carrier f HAS_SIZE p /\
        ring_monomorphism(f,k) emb /\
        group_homomorphism(G,general_linear_group f) r0 /\
        (!s. s IN group_carrier G ==> r s = ring_matrix_map emb (r0 s))
        ==> ~(p EXP 2 divides
              CARD(IMAGE (matrix_action k r) (group_carrier G)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["pr"; "fld"; "siz"; "mono"; "hom"; "link"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`G:H group`; `f:F ring`; `k:K ring`; `emb:F->K`;
                 `r0:H->F^2^2`; `r:H->K^2^2`]
    MATRIX_ACTION_BASE_CHANGE_IMAGE_CARD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "siz" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE]);
      USE_THEN "mono" ACCEPT_TAC;
      USE_THEN "hom" ACCEPT_TAC;
      USE_THEN "link" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:F ring`; `p:num`]
    GENERAL_LINEAR_GROUP_2_PRIME_FIELD_ORDER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pr" ACCEPT_TAC; USE_THEN "fld" ACCEPT_TAC;
      USE_THEN "siz" ACCEPT_TAC];
    REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC
     `CARD(IMAGE (matrix_action (k:K ring) (r:H->K^2^2)) (group_carrier G))`
    THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE RESIDUAL DATA WITH THE CLAUSE ON THE ORDER OF THE IMAGE.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A representation r that is, on the Galois group, the base change along a  *)
(* ring monomorphism emb of the field with p elements of the representation  *)
(* on the p-torsion of a curve in a basis (P,Q): the square of p does not    *)
(* divide the order of the image of matrix_action k r. The antecedent is in  *)
(* the words of ML_RB_DATA: its first block, the monomorphism, and the last  *)
(* conjunct of its conclusion.                                               *)
(* ------------------------------------------------------------------------- *)

let ML_RB_IMAGE_PRIME_SQUARE = prove
 (`!(qb:A ring) (k:K ring) p (emb:int->K) A1 A2 A3 A4 A6
    (r:(A->A)->K^2^2).
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         ~(ec_disc (integer_ring,A1,A2,A3,A4,A6) = &0) /\
         ec_semistable_model (A1,A2,A3,A4,A6) /\
         ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p) /\
        ring_monomorphism (integer_mod_ring p,k) emb /\
        (?P Q. ec_torsion_basis
                 (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                  ring_of_int qb A4,ring_of_int qb A6) p (P,Q) /\
               (!t. t IN group_carrier
                          (galois_group (subfield_generated qb {},qb) I)
                    ==> r t =
                        ring_matrix_map emb
                          (ec_galois_rep
                            (qb,ring_of_int qb A1,ring_of_int qb A2,
                             ring_of_int qb A3,ring_of_int qb A4,
                             ring_of_int qb A6) p (P,Q) t)))
        ==> ~(p EXP 2 divides
              CARD(IMAGE (matrix_action k r)
                     (group_carrier
                        (galois_group (subfield_generated qb {},qb) I))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frame")
   (CONJUNCTS_THEN2 (LABEL_TAC "mono")
     (X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_THEN `Q:(A#A)option`
       (CONJUNCTS_THEN2 (LABEL_TAC "basis") (LABEL_TAC "link")))))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] ML_RB_EC_REP) THEN
  ANTS_TAC THENL
   [USE_THEN "frame" (fun fr -> USE_THEN "basis" (fun bs ->
      ACCEPT_TAC(end_itlist CONJ (CONJUNCTS fr @ [bs]))));
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  GEN_REWRITE_TAC LAND_CONV [residual_galois_rep] THEN
  DISCH_THEN(LABEL_TAC "hom0" o CONJUNCT1 o CONJUNCT2) THEN
  USE_THEN "frame" STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `integer_mod_ring p`; `k:K ring`; `emb:int->K`;
    `ec_galois_rep
      (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
       ring_of_int qb A4,ring_of_int qb A6) p
      ((P:(A#A)option),(Q:(A#A)option))`;
    `r:(A->A)->K^2^2`; `p:num`]
   MATRIX_ACTION_BASE_CHANGE_PRIME_FIELD_IMAGE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING];
    ASM_SIMP_TAC[HAS_SIZE; FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING;
                 PRIME_IMP_NZ];
    USE_THEN "mono" ACCEPT_TAC;
    USE_THEN "hom0" ACCEPT_TAC;
    USE_THEN "link" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* ML_RB_DATA_H: the statement of ML_RB_DATA (FLT/ml_frame_resdata.ml)       *)
(* with one more conjunct, the last, in its conclusion: for the residual     *)
(* representation r,                                                         *)
(*     ~(p EXP 2 divides                                                     *)
(*       CARD(IMAGE (matrix_action k r)                                      *)
(*              (group_carrier                                               *)
(*                 (galois_group (subfield_generated qb {},qb) I)))).        *)
(* The binders and the antecedent are those of ML_RB_DATA. By rules: the     *)
(* conjuncts of the conclusion of ML_RB_DATA are assumed, the new one comes  *)
(* from the last of them by ML_RB_IMAGE_PRIME_SQUARE.                        *)
(* ------------------------------------------------------------------------- *)

let ML_RB_DATA_H =
  let vs,bod = strip_forall(concl ML_RB_DATA) in
  let ante,ex = dest_imp bod in
  let rv,body = dest_exists ex in
  let aths = CONJUNCTS(ASSUME ante) and bths = CONJUNCTS(ASSUME body) in
  let mono = find (fun th ->
    let c = fst(strip_comb(concl th)) in
    is_const c && fst(dest_const c) = "ring_monomorphism") aths in
  let grp = end_itlist CONJ (fst(chop_list 6 aths)) in
  let hth = MATCH_MP ML_RB_IMAGE_PRIME_SQUARE
              (CONJ grp (CONJ mono (last bths))) in
  let nth = end_itlist CONJ (bths @ [hth]) in
  let eth = EXISTS (mk_exists(rv,concl nth),rv) nth in
  let th = GENL vs (DISCH ante
             (CHOOSE (rv,UNDISCH(SPECL vs ML_RB_DATA)) eth)) in
  if hyp th = [] && frees(concl th) = [] then th
  else failwith "ML_RB_DATA_H: hypotheses or free variables";;

(* ========================================================================= *)
(* A line of a Galois representation at a prime depends only on the values   *)
(* of the representation on the Galois group. The two statements and their   *)
(* proofs are those of FLT/ml_rt_chain2_strict_end.ml, letter for            *)
(* letter.                                                                   *)
(* ========================================================================= *)

let MLSE_IN_GALOIS_GROUP = prove
 (`(!(k:A ring) (l:B ring) (h:A->B) Q s.
        s IN group_carrier(decomposition_group(k,l) h Q)
        ==> s IN group_carrier(galois_group(k,l) h)) /\
   (!(k:A ring) (l:B ring) (h:A->B) b Q s.
        s IN group_carrier(inertia_group(k,l) h b Q)
        ==> s IN group_carrier(galois_group(k,l) h)) /\
   (!(k:A ring) (l:B ring) (h:A->B) v m t s.
        is_frobenius_at (k,l) h (v,m) t s
        ==> s IN group_carrier(galois_group(k,l) h))`,
  REWRITE_TAC[is_frobenius_at; decomposition_group; inertia_group] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let ML_GALOIS_REP_LINE_AT_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^2^2) r' t z.
        (!s. s IN group_carrier(galois_group(k,l) h) ==> r' s = r s) /\
        ml_galois_rep_line_at (k,l) h a r t z
        ==> ml_galois_rep_line_at (k,l) h a r' t z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_galois_rep_line_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "ln")) THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  USE_THEN "ln" (MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `P:R^2^2` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `(r':(B->B)->R^2^2) s = r s` SUBST1_TAC THENL
    [USE_THEN "eq" MATCH_MP_TAC THEN ASM_SMT_TAC[MLSE_IN_GALOIS_GROUP];
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]));;

(* ========================================================================= *)
(* THE TYPE OF A LIFT FROM ITS CLAUSES ON THE INDICES OF TWO CHAINS.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two chains of primes qi j, j < ni, and tl j, j < nl; residual scalars     *)
(* zl j of the lines by the index, and zlp by the prime, zlp (tl j) = zl j.  *)
(* A representation rho over a ring a with residue map pa that is adic,      *)
(* unramified outside Smin and the two chains, reduces to r, has cyclotomic  *)
(* determinant, is unipotent on inertia at the primes of Smin other than p,  *)
(* has at every tl j a line with a scalar over zl j, and satisfies the       *)
(* condition at p of the number cp, has the type                             *)
(*     (Smin,{qi j | j < ni},{tl j | j < nl},zlp,cp):                        *)
(* ML_LIFT_TYPE_CHAIN (FLT/ml_rt_types.ml) at the indices 0. The             *)
(* clauses are in the order and in the words in which the frame of the lift  *)
(* of a curve has them for its Tate module.                                  *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_OF_CHAIN_CLAUSES = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin (qi:num->num) ni
    (tl:num->num) nl (zl:num->K) (zlp:num->K) cp (a:B ring) pa rho.
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        (!q. prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = qi j)) /\
             (!j. 0 <= j /\ j < nl ==> ~(q = tl j))
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group a) rho q) /\
        (!f. f IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rho f) = r f) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho p /\
        (!q. q IN Smin /\ ~(q = p)
             ==> galois_rep_unipotent_on_inertia_at
                   (subfield_generated qb {},qb) I a rho q) /\
        (!j. 0 <= j /\ j < nl
             ==> ?z. z IN ring_carrier a /\ pa z = zl j /\
                     ml_galois_rep_line_at (subfield_generated qb {},qb) I
                       a rho (tl j) z) /\
        (!j. j < nl ==> zlp (tl j) = zl j) /\
        (cp = 0 ==> galois_rep_flat_at (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
        (cp = 1 ==> galois_rep_strict_ordinary_at
                      (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
        (cp = 2 ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I
                      a rho p)
        ==> ml_lift_type qb (k,r) p
              (Smin,{qi j | j | j < ni},{tl j | j | j < nl},zlp,cp)
              (a,pa) rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_0] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["ad"; "un"; "lf"; "dc"; "up"; "ln"; "zz"; "c0"; "c1"; "c2"]
        (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin:num->bool`;
    `qi:num->num`; `ni:num`; `0`; `tl:num->num`; `nl:num`; `0`;
    `zlp:num->K`; `cp:num`; `a:B ring`; `pa:B->K`; `rho:(A->A)->B^2^2`]
   ML_LIFT_TYPE_CHAIN) THEN
  REWRITE_TAC[LE_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ad" ACCEPT_TAC;
    USE_THEN "lf" ACCEPT_TAC;
    USE_THEN "un" ACCEPT_TAC;
    USE_THEN "dc" ACCEPT_TAC;
    USE_THEN "up" ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "zz" (fun th -> SUBST1_TAC(MATCH_MP th (ASSUME `j < nl`))) THEN
    USE_THEN "ln" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "c0" ACCEPT_TAC;
    USE_THEN "c1" ACCEPT_TAC;
    USE_THEN "c2" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_frame_resdata_h_saved_interface;;
type_invention_error := ml_frame_resdata_h_saved_tie;;
