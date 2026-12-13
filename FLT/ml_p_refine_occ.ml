(* ========================================================================= *)
(* REFINE, the second antecedent of the rung at p (COHCARRIER_RUNG_AT_P,     *)
(* FLT/cohrungp.ml), at the instance of the anemic Hecke algebras of         *)
(* the levels N and N * p0: LEMMAS FOR THE SIGN OF A POINT NEW AT p.         *)
(*                                                                           *)
(* The subject: at a point of the local Hecke algebra of level N * p0 whose  *)
(* newform f0 has p in its level, the sign a_p(f0) is the residue of U_p.    *)
(*                                                                           *)
(* The theorem from geometry is MG_G3_ODD_SELF of FLT/mg_ip_g3line.ml        *)
(* (an odd prime that divides the level once: a line whose quotient is       *)
(* unramified with Frobenius scalar a_p = 1 or -1).                          *)
(*                                                                           *)
(* The lemmas. The residual representation rbar has at a place over p AT     *)
(* MOST ONE scalar by which the Frobenius elements act on the quotient of a  *)
(* line with unramified quotient (MLRMI_LINE_SCALAR_UNIQUE: some inertia     *)
(* element acts nontrivially, MLRMI_INERTIA_NE_1, because the determinant is *)
(* cyclotomic and p is odd; the image of rbar(s) - 1 then lies in both       *)
(* lines). A representation produces such a line of rbar by                  *)
(* MLRMI_RESIDUAL_LINE: an adic representation over a discrete valuation     *)
(* ring b with a line, whose reduction has the Frobenius traces of rbar, is  *)
(* residually conjugate to rbar, and the line descends to the residue field  *)
(* kf of O.                                                                  *)
(*  (1) New side (MLRMI_POINT_NEW_LINE): the representation of that theorem  *)
(*      for the newform f0 of the point; its coefficients have the values    *)
(*      chp(T_l), whose residues are the values theta1(T_l) of the residual  *)
(*      system (HECKE_LOCAL_ALGEBRA_LOCAL_HOM_RESIDUE). The scalar is the    *)
(*      sign a_p(f0).                                                        *)
(*  (2) For the old side: two unit roots of X^2 - a X + d in an integral     *)
(*      domain are equal when d lies in a proper ideal                       *)
(*      (MLRMI_UNIT_ROOT_UNIQUE); the residue of an element atp of a corner  *)
(*      ring cr0 is pl c when atp - c lies in every maximal ideal of cr0     *)
(*      (MLRMI_CORNER_RESIDUE), and two residues c, ca of u at mm have pl c  *)
(*      = pl ca (MLRMI_RESIDUE_UNIQUE).                                      *)
(*                                                                           *)
(* Sections 1 and 2 hold the general lemmas (rings; lines of a residual      *)
(* representation at p); they do not mention the instance. No new constant.  *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface at its end.                                                 *)
(*                                                                           *)
(* The needs lines, with the reason for each, follow.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 12 theorems of this file are kept.   *)

let ml_p_refine_occ_saved_tie = !type_invention_error;;

(* The needs lines. The first line brings most of the files of the closure;  *)
(* they are read as in a fresh load of it.                                   *)

(* USED: MG_G3_ODD_SELF.                                                     *)
type_invention_error := false;;
needs "FLT/mg_ip_g3line.ml";;

(* Nothing of this file is cited by the text below.                          *)
type_invention_error := false;;
needs "FLT/ml_p_refine_trace.ml";;
needs "FLT/cohrungp.ml";;
needs "FLT/cohheckemf.ml";;
needs "FLT/iharacornergen.ml";;
needs "FLT/mf_genuslb.ml";;
needs "FLT/ml_p_refine_coh.ml";;

(* USED: MLRM_POINT_FACTS.                                                   *)
type_invention_error := false;;
needs "FLT/ml_p_refine_upper.ml";;

(* USED: MLRR_RESIDUAL_EQUIV, MLRR_SIGN_UNIQUE, MLRR_RESIDUE_MAP_COSET,      *)
(* MLRR_RING_HOMOMORPHISM_CORESTRICT.                                        *)
type_invention_error := false;;
needs "FLT/ml_p_refine_sign.ml";;

(* USED: nothing (the line stands for the order of the files).               *)
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;

(* USED: MLPT_LINE_MAP, MLPT_LINE_CONJUGATE, MLPT_LINE_VALUATION_DESCENT,    *)
(* MLPT_RESIDUE_MAP_EMBEDDING, MLPT_DET_CYCLOTOMIC, MLPT_GALOIS_UNION_MATRIX,*)
(* MLPT_FIELD_IMP_VALUATION_RING, MLPT_FIELD_HOMOMORPHISM_EQ_0,              *)
(* MLPT_LOCAL_HOMOMORPHISM_IMAGE_MAXIMAL, MLPT_VALUATION_LIES_OVER_EXISTS,   *)
(* MLPT_RING_HOMOMORPHISM_SUBRING_GENERATED_MONO.                            *)
type_invention_error := false;;
needs "FLT/ml_p_points.ml";;

(* USED: ML_DICT_P.                                                          *)
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;

(* USED: MLSQ_CORNER_EIGENVECTOR, MLSQ_EIGENCLASS_DESCENT,                   *)
(* MLSQ_HECKE_LOCAL_PROJECTION_IN_CARRIER, and the helpers mlsq_has,         *)
(* mlsq_label, mlsq_fv.                                                      *)
type_invention_error := false;;
needs "FLT/ml_p_sqsub.ml";;
type_invention_error := true;;

let ml_p_refine_occ_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* mlrmi_mp NAME th [a1; ..; an] is MP th (a1 /\ .. /\ an) with a check of   *)
(* every antecedent (the failure names the first one that differs).          *)
(* ------------------------------------------------------------------------- *)

let mlrmi_mp (s:string) (th:thm) (ants:thm list) : thm =
  let cs = conjuncts(lhand(concl th)) in
  let rec chk i l1 l2 =
    match l1,l2 with
      c::t1,h::t2 ->
        if aconv c (concl h) then chk (i + 1) t1 t2
        else failwith (s ^ ": antecedent " ^ string_of_int i)
    | [],[] -> ()
    | _ -> failwith (s ^ ": the number of antecedents") in
  chk 1 cs ants; MP th (end_itlist CONJ ants);;

(* ========================================================================= *)
(* Section 2. Lines of a residual representation at p.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An inertia element that acts nontrivially. Let rbar be a residual         *)
(* representation over a field kf in which p = 0, p an odd prime, with       *)
(* det rbar(Frob_q) = q at the primes q outside a finite set that do not     *)
(* divide M. Then some element s0 of the inertia group at a place over p     *)
(* has rbar(s0) <> 1: rbar is adic for the zero ideal of kf, its determinant *)
(* is cyclotomic (MLPT_DET_CYCLOTOMIC), and                                  *)
(* GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_NE_1 applies.                  *)
(* ------------------------------------------------------------------------- *)

let MLRMI_INERTIA_NE_1 = prove
 (`!(k:Q ring) (kf:K ring) (rbar:(Q->Q)->K^2^2) p sx M v m.
        qbar_setting k /\
        residual_galois_rep (subfield_generated k {},k) I kf rbar /\
        prime p /\ ~(p = 2) /\ ring_of_num kf p = ring_0 kf /\
        FINITE sx /\ ~(M = 0) /\
        (!q v' m' s.
             prime q /\ ~(q divides M) /\ ~(q IN sx) /\
             valuation_lies_over k (v',m') q /\
             is_frobenius_at (subfield_generated k {},k) I (v',m') q s
             ==> ring_matrix_det kf (rbar s) = ring_of_num kf q) /\
        valuation_lies_over k (v,m) p
        ==> ?s0. s0 IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                           (subring_generated k v) m) /\
                 ~(rbar s0 = ring_matrix_1 kf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  SUBGOAL_THEN
   `proper_ideal (kf:K ring) {ring_0 kf} /\ ring_ideal kf {ring_0 kf} /\
    local_ring kf /\ noetherian_ring kf`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROPER_IDEAL_0; RING_IDEAL_0; FIELD_IMP_NONTRIVIAL_RING;
                 FIELD_IMP_LOCAL_RING; FIELD_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `kf:K ring`; `{ring_0 (kf:K ring)}`; `rbar:(Q->Q)->K^2^2`;
    `p:num`; `sx:num->bool`; `M:num`] MLPT_DET_CYCLOTOMIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GALOIS_REP_ADIC_ZERO_IDEAL; IN_SING]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `kf:K ring`; `{ring_0 (kf:K ring)}`; `rbar:(Q->Q)->K^2^2`;
    `p:num`; `v:Q->bool`; `m:Q->bool`]
   GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_NE_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s0:Q->Q` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius scalar of an unramified quotient of a residual              *)
(* representation is unique. Let rbar have, at a place (v,m) over p, two     *)
(* lines (the first columns of P1 and P2) modulo which the inertia group     *)
(* acts trivially and every Frobenius element acts by z1, respectively z2.   *)
(* If some inertia element s0 has rbar(s0) <> 1, then z1 = z2: the image of  *)
(* rbar(s0) - 1 lies in both lines (MLRR_SIGN_UNIQUE of                      *)
(* FLT/ml_p_refine_sign.ml at rbar(s0) and rbar(f), f a Frobenius            *)
(* element).                                                                 *)
(* ------------------------------------------------------------------------- *)

let MLRMI_LINE_SCALAR_UNIQUE = prove
 (`!(k:Q ring) (kf:K ring) (rbar:(Q->Q)->K^2^2) p v m s0
    (P1:K^2^2) z1 (P2:K^2^2) z2.
        qbar_setting k /\
        residual_galois_rep (subfield_generated k {},k) I kf rbar /\
        prime p /\ valuation_lies_over k (v,m) p /\
        s0 IN group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m) /\
        ~(rbar s0 = ring_matrix_1 kf) /\
        ring_matrix kf P1 /\ ring_matrix kf P2 /\
        z1 IN ring_carrier kf /\ z2 IN ring_carrier kf /\
        (!sg x. sg IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m) /\
                ring_vector kf x
                ==> ((lambda i. ring_sub kf
                        (ring_matrix_vector_mul kf (rbar sg) x$i)
                        (x$i)):K^2) IN
                    ring_vector_line kf (lambda i. P1$i$1)) /\
        (!sg x. is_frobenius_at (subfield_generated k {},k) I (v,m) p sg /\
                ring_vector kf x
                ==> ((lambda i. ring_sub kf
                        (ring_matrix_vector_mul kf (rbar sg) x$i)
                        (ring_mul kf z1 (x$i))):K^2) IN
                    ring_vector_line kf (lambda i. P1$i$1)) /\
        (!sg x. sg IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m) /\
                ring_vector kf x
                ==> ((lambda i. ring_sub kf
                        (ring_matrix_vector_mul kf (rbar sg) x$i)
                        (x$i)):K^2) IN
                    ring_vector_line kf (lambda i. P2$i$1)) /\
        (!sg x. is_frobenius_at (subfield_generated k {},k) I (v,m) p sg /\
                ring_vector kf x
                ==> ((lambda i. ring_sub kf
                        (ring_matrix_vector_mul kf (rbar sg) x$i)
                        (ring_mul kf z2 (x$i))):K^2) IN
                    ring_vector_line kf (lambda i. P2$i$1))
        ==> z1 = z2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  MP_TAC(ISPECL [`k:Q ring`; `p:num`; `v:Q->bool`; `m:Q->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:Q->Q`) THEN
  MP_TAC(ISPECL [`k:Q ring`; `kf:K ring`; `rbar:(Q->Q)->K^2^2`;
                 `v:Q->bool`; `m:Q->bool`; `p:num`]
    MLPT_GALOIS_UNION_MATRIX) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `s0:Q->Q` th) THEN MP_TAC(SPEC `f:Q->Q` th)) THEN
  ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `(rbar:(Q->Q)->K^2^2) s0`; `(rbar:(Q->Q)->K^2^2) f`;
    `P1:K^2^2`; `z1:K`; `P2:K^2^2`; `z2:K`] MLRR_SIGN_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The line of the reduction descends to the residual representation. Let rb *)
(* be an adic representation over a ring b with a maximal ideal jb, with a   *)
(* line at the place (v,m) over p (the first column of Pb): stable under the *)
(* decomposition group, the inertia group trivial on the quotient, the       *)
(* Frobenius elements acting on the quotient by zb. Let rbar be an           *)
(* absolutely irreducible residual representation over a field kf, em : kf   *)
(* -> b / jb a ring homomorphism, and let the reductions of the traces and   *)
(* determinants of rb at the Frobenius elements outside a finite set sx be   *)
(* the images under em of those of rbar. If the residue of zb is em z0 and   *)
(* some inertia element s0 has rbar(s0) <> 1, then rbar has such a line over *)
(* kf with the scalar z0: the reduction of rb is conjugate to em o rbar      *)
(* (MLRR_RESIDUAL_EQUIV), the line is reduced (MLPT_LINE_MAP), transported   *)
(* (MLPT_LINE_CONJUGATE) and descends along em (MLPT_LINE_VALUATION_DESCENT; *)
(* a field is a valuation ring).                                             *)
(* ------------------------------------------------------------------------- *)

let MLRMI_RESIDUAL_LINE = prove
 (`!(k:Q ring) (kf:K ring) (rbar:(Q->Q)->K^2^2) (b:C ring) jb
    (rb:(Q->Q)->C^2^2) (em:K->C->bool) sx p v m (Pb:C^2^2) zb z0 s0.
        qbar_setting k /\
        residual_galois_rep (subfield_generated k {},k) I kf rbar /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
          rbar /\
        maximal_ideal b jb /\
        galois_rep_adic (subfield_generated k {},k) I b jb rb /\
        ring_homomorphism(kf,quotient_ring b jb) em /\
        FINITE sx /\
        (!l v' m' sg.
             prime l /\ ~(l IN sx) /\ valuation_lies_over k (v',m') l /\
             is_frobenius_at (subfield_generated k {},k) I (v',m') l sg
             ==> ring_coset b jb (ring_matrix_trace b (rb sg)) =
                 em(ring_matrix_trace kf (rbar sg)) /\
                 ring_coset b jb (ring_matrix_det b (rb sg)) =
                 em(ring_matrix_det kf (rbar sg))) /\
        s0 IN group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m) /\
        ~(rbar s0 = ring_matrix_1 kf) /\
        zb IN ring_carrier b /\ z0 IN ring_carrier kf /\
        em z0 = ring_coset b jb zb /\
        ring_matrix b Pb /\ ring_unit b (ring_matrix_det b Pb) /\
        (!sg. sg IN group_carrier
                     (decomposition_group(subfield_generated k {},k) I
                        (m INTER ring_carrier(ring_of_integers k)))
              ==> ring_matrix_vector_mul b (rb sg) (lambda i. Pb$i$1) IN
                  ring_vector_line b (lambda i. Pb$i$1)) /\
        (!sg x. sg IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m) /\
                ring_vector b x
                ==> ((lambda i. ring_sub b
                        (ring_matrix_vector_mul b (rb sg) x$i)
                        (x$i)):C^2) IN
                    ring_vector_line b (lambda i. Pb$i$1)) /\
        (!sg x. is_frobenius_at (subfield_generated k {},k) I (v,m) p sg /\
                ring_vector b x
                ==> ((lambda i. ring_sub b
                        (ring_matrix_vector_mul b (rb sg) x$i)
                        (ring_mul b zb (x$i))):C^2) IN
                    ring_vector_line b (lambda i. Pb$i$1))
        ==> ?P:K^2^2.
              ring_matrix kf P /\ ring_unit kf (ring_matrix_det kf P) /\
              (!sg. sg IN group_carrier
                           (decomposition_group(subfield_generated k {},k) I
                              (m INTER ring_carrier(ring_of_integers k)))
                    ==> ring_matrix_vector_mul kf (rbar sg)
                          (lambda i. P$i$1) IN
                        ring_vector_line kf (lambda i. P$i$1)) /\
              (!sg x. sg IN group_carrier
                             (inertia_group(subfield_generated k {},k) I
                                (subring_generated k v) m) /\
                      ring_vector kf x
                      ==> ((lambda i. ring_sub kf
                              (ring_matrix_vector_mul kf (rbar sg) x$i)
                              (x$i)):K^2) IN
                          ring_vector_line kf (lambda i. P$i$1)) /\
              (!sg x. is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p sg /\
                      ring_vector kf x
                      ==> ((lambda i. ring_sub kf
                              (ring_matrix_vector_mul kf (rbar sg) x$i)
                              (ring_mul kf z0 (x$i))):K^2) IN
                          ring_vector_line kf (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "trk" o check (fun th ->
    is_forall(concl th) && mlsq_has "ring_matrix_trace" (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [galois_rep_adic])
  THEN
  SUBGOAL_THEN
   `ring_homomorphism (b:C ring,quotient_ring b jb) (ring_coset b jb) /\
    field (quotient_ring (b:C ring) jb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; FIELD_QUOTIENT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier kf /\
        (em:K->C->bool) y = ring_0 (quotient_ring b jb)
        ==> y = ring_0 kf`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `quotient_ring (b:C ring) jb`; `em:K->C->bool`; `y:K`]
     MLPT_FIELD_HOMOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  (* 1 the reduction of rb is conjugate to em o rbar *)
  MP_TAC(ISPECL
   [`k:Q ring`; `b:C ring`; `jb:C->bool`; `rb:(Q->Q)->C^2^2`; `kf:K ring`;
    `rbar:(Q->Q)->K^2^2`; `em:K->C->bool`; `sx:num->bool`]
   MLRR_RESIDUAL_EQUIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "trk" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_equiv] THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:(C->bool)^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "cj"))) THEN
  (* 2 the line of rb modulo jb *)
  MP_TAC(ISPECL
   [`b:C ring`; `quotient_ring (b:C ring) jb`; `ring_coset (b:C ring) jb`;
    `rb:(Q->Q)->C^2^2`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:Q->Q)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:Q->Q)
         (subring_generated k v) m)`;
    `{s:Q->Q | is_frobenius_at (subfield_generated k {},k) I (v,m) p s}`;
    `zb:C`; `Pb:C^2^2`] MLPT_LINE_MAP) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:Q->Q` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:Q ring`; `b:C ring`; `rb:(Q->Q)->C^2^2`;
                   `v:Q->bool`; `m:Q->bool`; `p:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:Q->Q`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    STRIP_TAC] THEN
  (* 3 the residue of zb is em z0 *)
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=) `em:K->C->bool`)) (lhs(concl th)))) THEN
  SUBGOAL_THEN
   `(em:K->C->bool) z0 IN ring_carrier (quotient_ring b jb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 4 the line of em o rbar over b / jb *)
  MP_TAC(BETA_RULE(ISPECL
   [`quotient_ring (b:C ring) jb`; `cm:(C->bool)^2^2`;
    `\s:Q->Q. ring_matrix_map (ring_coset (b:C ring) jb)
               ((rb:(Q->Q)->C^2^2) s)`;
    `\s:Q->Q. ring_matrix_map (em:K->C->bool) ((rbar:(Q->Q)->K^2^2) s)`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:Q->Q)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:Q->Q)
         (subring_generated k v) m)`;
    `{s:Q->Q | is_frobenius_at (subfield_generated k {},k) I (v,m) p s}`;
    `(em:K->C->bool) z0`;
    `ring_matrix_map (ring_coset (b:C ring) jb) (Pb:C^2^2)`]
   MLPT_LINE_CONJUGATE)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:Q->Q` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:Q ring`; `b:C ring`; `rb:(Q->Q)->C^2^2`;
                   `v:Q->bool`; `m:Q->bool`; `p:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:Q->Q`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `b:C ring` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cj" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REMOVE_THEN "cj" (K ALL_TAC) THEN STRIP_TAC] THEN
  (* 5 the descent to kf *)
  SUBGOAL_THEN
   `valuation_ring (kf:K ring) /\
    integral_domain (quotient_ring (b:C ring) jb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MLPT_FIELD_IMP_VALUATION_RING;
      MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`kf:K ring`; `quotient_ring (b:C ring) jb`; `em:K->C->bool`;
    `rbar:(Q->Q)->K^2^2`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:Q->Q)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:Q->Q)
         (subring_generated k v) m)`;
    `{s:Q->Q | is_frobenius_at (subfield_generated k {},k) I (v,m) p s}`;
    `s0:Q->Q`; `z0:K`;
    `ring_matrix_mul (quotient_ring (b:C ring) jb) (cm:(C->bool)^2^2)
       (ring_matrix_map (ring_coset b jb) (Pb:C^2^2))`]
   MLPT_LINE_VALUATION_DESCENT)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:Q->Q` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:Q ring`; `kf:K ring`; `rbar:(Q->Q)->K^2^2`;
                   `v:Q->bool`; `m:Q->bool`; `p:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:Q->Q`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:K^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `P0:K^2^2` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 3. The new side: a point of the local Hecke algebra whose newform *)
(* has p in its level.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let chp be a homomorphism of the local Hecke algebra of gamma0_hecke_     *)
(* algebra L1 sp at theta1 into a complete discrete valuation ring Ap over O *)
(* (hAp : O -> Ap reflects units), jf : Ap -> Fr a field of fractions, and   *)
(* (M0,f0,e) the newform of the point with values in Fr: e (a_l(f0)) = jf    *)
(* (chp (T_l)) for the primes l outside sp. If p is odd and divides M0       *)
(* exactly once (the theorem on the ordinary line is for odd primes),        *)
(* the residual representation rbar (with the Frobenius traces theta1 (T_l)) *)
(* has at the place (v,m) over p a line with unramified quotient on which    *)
(* the Frobenius elements act by ep, the image in kf of the sign a_p(f0).    *)
(* The values of e lie in jf (Ap), so e comes from e' into Ap                *)
(* (MLRR_RING_HOMOMORPHISM_CORESTRICT); MG_G3_ODD_SELF at (M0, f0, e') gives *)
(* rb over b with its line; the residue of chp (T_l) is the image of theta1  *)
(* (T_l) (HECKE_LOCAL_ALGEBRA_LOCAL_HOM_RESIDUE at hh o chp); then           *)
(* MLRMI_RESIDUAL_LINE. An inertia element s0 with rbar(s0) <> 1 is a        *)
(* hypothesis (MLRMI_INERTIA_NE_1 gives one).                                *)
(* ------------------------------------------------------------------------- *)

let mlrmi_comp f h =
  mk_icomb(mk_icomb(`(o):(B1->C1)->(A1->B1)->A1->C1`,f),h);;

let MLRMI_POINT_NEW_LINE = prove
 (`!(k:Q ring) L1 sp (O:B ring) (kf:K ring) (pl:B->K) theta1
    (rbar:(Q->Q)->K^2^2) p (Ap:P ring) hAp chp (Fr:Fq ring) jf
    M0 (f0:complex->complex) e v m s0.
     qbar_setting k /\
     DVR O /\ residue_map (O,kf) pl /\
     adically_complete O (ring_kernel (O,kf) pl) /\
     prime p /\ ~(p = 2) /\ pl(ring_of_num O p) = ring_0 kf /\
     residual_galois_rep (subfield_generated k {},k) I kf rbar /\
     galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
       rbar /\
     FINITE sp /\ p IN sp /\ ~(L1 = 0) /\
     (!q. prime q /\ q divides L1 ==> q IN sp) /\
     (?bz. FINITE bz /\
           module_basis integer_ring
            (algebra_module (integer_ring,gamma0_hecke_algebra L1 sp)
               (ring_of_int (gamma0_hecke_algebra L1 sp))) bz) /\
     ring_homomorphism (gamma0_hecke_algebra L1 sp,kf) theta1 /\
     (!l v' m' sg.
          prime l /\ ~(l divides L1) /\ ~(l IN sp) /\
          valuation_lies_over k (v',m') l /\
          is_frobenius_at (subfield_generated k {},k) I (v',m') l sg
          ==> ring_matrix_trace kf (rbar sg) =
              theta1 (heckerest L1 (hecke l 2)) /\
              ring_matrix_det kf (rbar sg) = ring_of_num kf l) /\
     DVR Ap /\
     (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
           FINITE(ring_carrier(quotient_ring Ap mp))) /\
     ring_char Ap = 0 /\
     ring_homomorphism(O,Ap) hAp /\
     (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
     ring_homomorphism
      (hecke_local_algebra O (gamma0_hecke_algebra L1 sp) kf pl theta1,Ap)
      chp /\
     (!c. c IN ring_carrier O
          ==> chp(hecke_local_structure O (gamma0_hecke_algebra L1 sp)
                    kf pl theta1 c) = hAp c) /\
     field_of_fractions (Ap,Fr) jf /\
     M0 divides L1 /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     ring_monomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},Fr)
      e /\
     (!l. prime l /\ ~(l IN sp)
          ==> e(qcoefficient (&1) f0 l) =
              jf(chp(hecke_local_projection O
                      (gamma0_hecke_algebra L1 sp) kf pl theta1
                      (heckerest L1 (hecke l 2))))) /\
     p divides M0 /\ ~(p EXP 2 divides M0) /\
     valuation_lies_over k (v,m) p /\
     s0 IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (subring_generated k v) m) /\
     ~(rbar s0 = ring_matrix_1 kf)
     ==> ?(P:K^2^2) ep.
           ((qcoefficient (&1) f0 p = Cx(&1) /\ ep = ring_1 kf) \/
            (qcoefficient (&1) f0 p = --Cx(&1) /\
             ep = ring_neg kf (ring_1 kf))) /\
           ring_matrix kf P /\ ring_unit kf (ring_matrix_det kf P) /\
           (!sg. sg IN group_carrier
                        (decomposition_group(subfield_generated k {},k) I
                           (m INTER ring_carrier(ring_of_integers k)))
                 ==> ring_matrix_vector_mul kf (rbar sg) (lambda i. P$i$1) IN
                     ring_vector_line kf (lambda i. P$i$1)) /\
           (!sg x. sg IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
                   ring_vector kf x
                   ==> ((lambda i. ring_sub kf
                           (ring_matrix_vector_mul kf (rbar sg) x$i)
                           (x$i)):K^2) IN
                       ring_vector_line kf (lambda i. P$i$1)) /\
           (!sg x. is_frobenius_at (subfield_generated k {},k) I
                     (v,m) p sg /\
                   ring_vector kf x
                   ==> ((lambda i. ring_sub kf
                           (ring_matrix_vector_mul kf (rbar sg) x$i)
                           (ring_mul kf ep (x$i))):K^2) IN
                       ring_vector_line kf (lambda i. P$i$1))`
 ,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  mlsq_label "trk" (fun t -> is_forall t && mlsq_has "ring_matrix_trace" t)
  THEN
  mlsq_label "evl" (fun t -> is_forall t && mlsq_has "qcoefficient" t) THEN
  mlsq_label "chs" (fun t ->
    is_forall t && mlsq_has "hecke_local_structure" t) THEN
  mlsq_label "hrf" (fun t -> is_forall t && mlsq_has "ring_unit" t) THEN
  mlsq_label "spl" (fun t ->
    is_forall t && mlsq_has "prime" t &&
    not(mlsq_has "ring_matrix_trace" t) && not(mlsq_has "qcoefficient" t)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `mp:P->bool` STRIP_ASSUME_TAC o check (fun th ->
    is_exists(concl th) && mlsq_has "adically_complete" (concl th))) THEN
  (* 1 the facts of the point (MLRM_POINT_FACTS of
       FLT/ml_p_refine_upper.ml): rings, jf injective, p in mp *)
  MP_TAC(ISPECL
   [`O:B ring`; `kf:K ring`; `pl:B->K`; `p:num`; `Ap:P ring`; `hAp:B->P`;
    `mp:P->bool`; `Fr:Fq ring`; `jf:P->Fq`] MLRM_POINT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(fun th ->
    if not(can (find_term ((=) `jf:P->Fq`)) (concl th)) then NO_TAC else
    LABEL_TAC "jinj"
     (CONJUNCT2(GEN_REWRITE_RULE I [ring_monomorphism] th))) THEN
  (* 2 e is a homomorphism *)
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated complex_ring
       {qcoefficient (&1) (f0:complex->complex) l |
        prime l /\ ~(l divides M0) /\ ~(l IN sp)},Fr:Fq ring)
     (e:complex->Fq)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* 3 the values chp (T_l) lie in Ap *)
  SUBGOAL_THEN
   `!l. (chp (hecke_local_projection (O:B ring)
               (gamma0_hecke_algebra L1 sp) (kf:K ring) pl theta1
               (heckerest L1 (hecke l 2))):P) IN ring_carrier Ap`
  (LABEL_TAC "lam") THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `hecke_local_algebra (O:B ring) (gamma0_hecke_algebra L1 sp)
        (kf:K ring) pl theta1` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLSQ_HECKE_LOCAL_PROJECTION_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 4 e comes from a homomorphism e' into Ap *)
  MP_TAC(ISPECL
   [`complex_ring`; `Ap:P ring`; `Fr:Fq ring`;
    `{qcoefficient (&1) (f0:complex->complex) l |
      prime l /\ ~(l divides M0) /\ ~(l IN sp)}`;
    `e:complex->Fq`; `jf:P->Fq`] MLRR_RING_HOMOMORPHISM_CORESTRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) o CONJUNCT2) THEN
    EXISTS_TAC
     `(chp (hecke_local_projection (O:B ring)
             (gamma0_hecke_algebra L1 sp) (kf:K ring) pl theta1
             (heckerest L1 (hecke l 2))):P)` THEN
    CONJ_TAC THENL
     [USE_THEN "lam" MATCH_ACCEPT_TAC;
      USE_THEN "evl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':complex->P` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "e'j"))) THEN
  (* 5 the values of e' *)
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M0) /\ ~(l IN sp)
        ==> (e':complex->P) (qcoefficient (&1) (f0:complex->complex) l) =
            chp (hecke_local_projection (O:B ring)
                  (gamma0_hecke_algebra L1 sp) (kf:K ring) pl theta1
                  (heckerest L1 (hecke l 2)))`
  (LABEL_TAC "e'v") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (f0:complex->complex) l IN
      ring_carrier
       (subring_generated complex_ring
         {qcoefficient (&1) (f0:complex->complex) l |
          prime l /\ ~(l divides M0) /\ ~(l IN sp)})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM] THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "jinj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC
       `subring_generated complex_ring
         {qcoefficient (&1) (f0:complex->complex) l |
          prime l /\ ~(l divides M0) /\ ~(l IN sp)}` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "lam" MATCH_ACCEPT_TAC;
      USE_THEN "e'j" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "evl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* 6 e' on the ring of the coefficients away from sp DIFF {p} *)
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated complex_ring
       {qcoefficient (&1) (f0:complex->complex) q |
        prime q /\ ~(q divides M0) /\ ~(q IN sp DIFF {p})},Ap:P ring)
     (e':complex->P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ]
        MLPT_RING_HOMOMORPHISM_SUBRING_GENERATED_MONO)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(q IN sp DIFF {p:num})` THEN
    REWRITE_TAC[IN_DIFF; IN_SING] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* 7 the level M0 *)
  SUBGOAL_THEN `~(M0 = 0) /\ (!q. prime q /\ q divides M0 ==> q IN sp)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides L1` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      REPEAT STRIP_TAC THEN USE_THEN "spl" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `M0:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* 8 MG_G3_ODD_SELF: rb over b with its line, the sign eb *)
  MP_TAC(ISPECL [`k:Q ring`; `Ap:P ring`] MG_G3_ODD_SELF) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`M0:num`; `f0:complex->complex`; `p:num`; `sp:num->bool`;
    `mp:P->bool`; `e':complex->P`; `v:Q->bool`; `m:Q->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:P ring` (X_CHOOSE_THEN `hh:P->P`
   (X_CHOOSE_THEN `jb:P->bool` (X_CHOOSE_THEN `rb:(Q->Q)->P^2^2`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "trb" o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `rb:(Q->Q)->P^2^2`)) (concl th) &&
    mlsq_has "ring_matrix_trace" (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Pb:P^2^2` (X_CHOOSE_THEN `eb:P`
   (CONJUNCTS_THEN2 (LABEL_TAC "sign") STRIP_ASSUME_TAC)) o
   check (fun th ->
     is_exists(concl th) && mlsq_has "ring_vector_line" (concl th))) THEN
  (* 9 the ring b *)
  SUBGOAL_THEN `local_ring (b:P ring) /\ noetherian_ring b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (b:P ring)`) THEN REWRITE_TAC[DVR] THEN
    SIMP_TAC[PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL o
    check (fun th -> concl th = `maximal_ideal (b:P ring) jb`)) THEN
  SUBGOAL_THEN
   `ring_homomorphism (b:P ring,quotient_ring b jb) (ring_coset b jb) /\
    residue_map (b,quotient_ring b jb) (ring_coset b jb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET;
      MATCH_MP_TAC MLRR_RESIDUE_MAP_COSET] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 10 O -> Ap -> b is a homomorphism that reflects units *)
  SUBGOAL_THEN
   `ring_homomorphism (O:B ring,b:P ring) ((hh:P->P) o (hAp:B->P)) /\
    (!c. c IN ring_carrier O /\
         ring_unit b (((hh:P->P) o (hAp:B->P)) c)
         ==> ring_unit O c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `Ap:P ring` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:B` THEN REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
      USE_THEN "hrf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `hh:P->P`)) (concl th) &&
        mlsq_has "ring_unit" (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* 11 the embedding em of kf into b / jb *)
  MP_TAC(ISPECL
   [`O:B ring`; `kf:K ring`; `pl:B->K`; `b:P ring`; `jb:P->bool`;
    `(hh:P->P) o (hAp:B->P)`] MLPT_RESIDUE_MAP_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `em:K->P->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "emh") (LABEL_TAC "emi")))) THEN
  (* 12 the residue of chp (T_l) in b / jb is em (theta1 (T_l)) *)
  W(fun gl ->
    MP_TAC(ISPECL
     [`O:B ring`; `gamma0_hecke_algebra L1 sp`; `kf:K ring`; `pl:B->K`;
      mlsq_fv gl "theta1"; `b:P ring`; `quotient_ring (b:P ring) jb`;
      `ring_coset (b:P ring) jb`; `(hh:P->P) o (hAp:B->P)`;
      `em:K->P->bool`; mlrmi_comp `hh:P->P` (mlsq_fv gl "chp")]
     HECKE_LOCAL_ALGEBRA_LOCAL_HOM_RESIDUE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `Ap:P ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[o_THM] THEN X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN USE_THEN "chs" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "res" o CONJUNCT2)] THEN
  (* 13 the sign ep over kf, with em ep = eb modulo jb *)
  SUBGOAL_THEN `(eb:P) IN ring_carrier b` ASSUME_TAC THENL
   [USE_THEN "sign" (DISJ_CASES_THEN (SUBST1_TAC o CONJUNCT2)) THEN
    SIMP_TAC[RING_1; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ep. ep IN ring_carrier kf /\
         (em:K->P->bool) ep = ring_coset b jb (eb:P) /\
         ((qcoefficient (&1) (f0:complex->complex) p = Cx(&1) /\
           ep = ring_1 kf) \/
          (qcoefficient (&1) f0 p = --Cx(&1) /\ ep = ring_neg kf (ring_1 kf)))`
  (X_CHOOSE_THEN `ep:K` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "signk")))) THENL
   [USE_THEN "sign" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_1 kf:K` THEN
      ASM_REWRITE_TAC[RING_1;
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(kf,quotient_ring b jb) (em:K->P->bool)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(b:P ring,quotient_ring b jb)
            (ring_coset b jb)`)];
      EXISTS_TAC `ring_neg kf (ring_1 kf):K` THEN
      ASM_SIMP_TAC[RING_NEG; RING_1;
        MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
         `ring_homomorphism(kf,quotient_ring b jb) (em:K->P->bool)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(kf,quotient_ring b jb) (em:K->P->bool)`);
        MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
         `ring_homomorphism(b:P ring,quotient_ring b jb)
            (ring_coset b jb)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(b:P ring,quotient_ring b jb)
            (ring_coset b jb)`)]];
    ALL_TAC] THEN
  (* 14 the line of rbar *)
  MP_TAC(ISPECL
   [`k:Q ring`; `kf:K ring`; `rbar:(Q->Q)->K^2^2`; `b:P ring`; `jb:P->bool`;
    `rb:(Q->Q)->P^2^2`; `em:K->P->bool`; `sp:num->bool`; `p:num`;
    `v:Q->bool`; `m:Q->bool`; `Pb:P^2^2`; `eb:P`; `ep:K`; `s0:Q->Q`]
   MLRMI_RESIDUAL_LINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `v':Q->bool`; `m':Q->bool`; `sg:Q->Q`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l divides L1) /\ ~(l divides M0)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `~p /\ (q ==> p) ==> ~p /\ ~q`) THEN CONJ_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(l IN (sp:num->bool))` THEN
        REWRITE_TAC[] THEN USE_THEN "spl" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
        EXISTS_TAC `M0:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "trb" (MP_TAC o SPECL
     [`l:num`; `v':Q->bool`; `m':Q->bool`; `sg:Q->Q`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    USE_THEN "trk" (MP_TAC o SPECL
     [`l:num`; `v':Q->bool`; `m':Q->bool`; `sg:Q->Q`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    REWRITE_TAC[
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
       `ring_homomorphism(kf,quotient_ring b jb) (em:K->P->bool)`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
       `ring_homomorphism(b:P ring,quotient_ring b jb) (ring_coset b jb)`)]
    THEN
    USE_THEN "e'v" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "res" (MP_TAC o SPEC `heckerest L1 (hecke l 2)`) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:K^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`P0:K^2^2`; `ep:K`] THEN
  USE_THEN "signk" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag for invented type variables are restored.      *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_refine_occ_saved_interface;;
type_invention_error := ml_p_refine_occ_saved_tie;;
