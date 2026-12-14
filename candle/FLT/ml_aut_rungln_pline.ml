(* ========================================================================= *)
(* Modularity lifting: THE LINE AT p OF THE LOWER POINT OF THE RUNG AT p.    *)
(*                                                                           *)
(* The rung at the residue characteristic p between the corners of the       *)
(* levels N and N p (FLT/ml_aut_rungln_tside_p.ml: ML_RUNG_LN_TSIDE_P)       *)
(* asks, in its own words, for a line at p of the point of the level N: a    *)
(* matrix Plow over the coefficient ring l whose first column spans a line   *)
(* stable under the decomposition group at the place (Vq p, M p), with the   *)
(* inertia group trivial modulo it and EVERY Frobenius element acting modulo *)
(* it by alpha = piTi (sT a), and for alpha^2 - 1 <> 0. Here a is the        *)
(* element of the local Hecke algebra Th of the level N with a a + p = tq a  *)
(* on the localized module Mo and with nonzero residue, tq acting on Mo as   *)
(* T_p. This file proves these six clauses and takes them off the rung.      *)
(*                                                                           *)
(* MAIN STATEMENTS                                                           *)
(*  ML_EIGENCLASS_GOOD_LINE: O a complete discrete                           *)
(*    valuation ring of characteristic 0 with finite residue field kf of     *)
(*    characteristic p, N prime to p, zc a nonzero parabolic class of level  *)
(*    N over O that is an eigenclass of the T_l, l outside the finite set    *)
(*    sp, with scalars c l, and of T_p with the scalar tp; rho' an adic      *)
(*    representation over O with trace c l and determinant l at the          *)
(*    Frobenius elements outside sp, with cyclotomic determinant, flat at p, *)
(*    reducing to an absolutely irreducible rbar that is ordinary at p. Then *)
(*    rho' has a line at every place over p modulo which the inertia group   *)
(*    is trivial and every Frobenius element acts by one unit al of O; al is *)
(*    a root of X^2 - tp X + p and al^2 <> 1.                                *)
(*  MLRLQ_POINT_EIGENCLASS: at a corner realization of the level N with an   *)
(*    image ring (Ti, sT, eI) and a point piTi whose eigenspace in Mo is not *)
(*    0: a nonzero parabolic class zc on which every Hecke operator that an  *)
(*    element t of Th induces on the corner acts by the scalar piTi (sT t).  *)
(*  ML_RUNG_LN_LOWER_LINE_P: the six clauses, from hypotheses of the rung at *)
(*    p on the level N alone.                                                *)
(*  ML_RUNG_LN_TSIDE_P_LINE: ML_RUNG_LN_TSIDE_P without these six            *)
(*    antecedents and without the variable Plow.                             *)
(*                                                                           *)
(* How the proofs go. The eigenspace of piTi holds x <> 0 with t x =         *)
(* piTi (sT t) x for t in Th (MLRLQ_POINT_EIGENVECTOR); zc is its image in   *)
(* the corner. The class zc has a newform f0 of a level M0 dividing N and an *)
(* embedding em of its coefficients into O with em (a_l) = c l and em (a_p)  *)
(* = tp (ML_DICT_P of FLT/ml_aut_point.ml at the set sp DIFF {p});           *)
(* ML_NEWFORM_GOOD_LINE (FLT/ml_p_points.ml) gives the line and al. For      *)
(* the rung: alpha is a root of X^2 - piTi (sT tq) X + p with nonzero        *)
(* residue, al is a unit root of the same polynomial, and p is not a unit    *)
(* of l: alpha = al (MLRLQ_UNIT_ROOT_UNIQUE).                                *)
(*                                                                           *)
(* The statements of the last two theorems are made by code from the terms   *)
(* of FLT/ml_aut_rungln_tside_p.ml. The file defines no constant, pins       *)
(* the numeral priorities after its needs line and restores the interface at *)
(* its end.                                                                  *)
(* ========================================================================= *)

let ml_aut_rungln_pline_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_RUNG_LN_TSIDE_P with the terms of its statement (mlrlp_build),         *)
(* MLRLP_UNIT_ROOT, MLRLP_POINT_TRACES; in its closure the rung of line type *)
(* (FLT/ml_aut_rungln_tside.ml: the blocks of hypotheses, the tools,         *)
(* MLRLNT_POINT_QUADRATIC), FLT/ml_aut_rungln.ml (MLRLN_LEVEL_TAC),          *)
(* ML_T1_CORNER_RANK_LN, ML_DICT_P, ML_NEWFORM_GOOD_LINE.                    *)
needs "FLT/ml_aut_rungln_tside_p.ml";;
(* MG_ES0_OF_G1_LEVEL and MG_PA_FLAT: the Galois representations at the      *)
(* points of the Hecke algebras and their flatness at p, on which            *)
(* ML_RUNG_LN_TSIDE_P rests.                                                 *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;
type_invention_error := false;;
needs "FLT/mg_pa_flat.ml";;

let ml_aut_rungln_pline_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* Helpers for long goals: a constant occurs in a term; label the            *)
(* assumption picked by a test.                                              *)

let mlrlq_has c tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = c)) tm;;

let mlrlq_label s p =
  FIRST_X_ASSUM(LABEL_TAC s o check (fun th -> p (concl th)));;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The reduction of a representation in the quotient form. Let pa be a       *)
(* residue map of the local ring a onto the field kf and rho a               *)
(* representation over a that reduces to rbar under pa. If rbar is           *)
(* absolutely irreducible and ordinary at p, so is the reduction of rho      *)
(* modulo the kernel of pa, as a representation over the quotient ring.      *)
(* ------------------------------------------------------------------------- *)

let MLRLQ_RESIDUAL_QUOTIENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (kf:K ring) (pa:R->K)
    (rbar:(B->B)->K^2^2) (rho:(B->B)->R^2^2) p.
        residue_map (a,kf) pa /\ field kf /\ local_ring a /\
        group_homomorphism(galois_group(k,l) h,general_linear_group kf)
          rbar /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) rho /\
        (!s. s IN group_carrier(galois_group(k,l) h)
             ==> ring_matrix_map pa (rho s) = rbar s) /\
        galois_rep_absolutely_irreducible (k,l) h kf rbar /\
        galois_rep_ordinary_at (k,l) h kf rbar p
        ==> galois_rep_absolutely_irreducible (k,l) h
              (quotient_ring a (ring_kernel (a,kf) pa))
              (\sg. ring_matrix_map (ring_coset a (ring_kernel (a,kf) pa))
                      (rho sg)) /\
            galois_rep_ordinary_at (k,l) h
              (quotient_ring a (ring_kernel (a,kf) pa))
              (\sg. ring_matrix_map (ring_coset a (ring_kernel (a,kf) pa))
                      (rho sg)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `j = ring_kernel (a:R ring,kf:K ring) pa` THEN
  SUBGOAL_THEN `maximal_ideal (a:R ring) j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `field(quotient_ring (a:R ring) j)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:R ring`; `kf:K ring`; `pa:R->K`; `a:R ring`; `j:R->bool`;
    `\x:R. x`] MLPT_RESIDUE_MAP_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN SIMP_TAC[];
    REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:K->R->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(k:A ring,l:B ring) h,
      general_linear_group(quotient_ring (a:R ring) j))
     (\s. ring_matrix_map (e:K->R->bool) ((rbar:(B->B)->K^2^2) s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(k:A ring,l:B ring) h,
      general_linear_group(quotient_ring (a:R ring) j))
     (\sg. ring_matrix_map (ring_coset a j) ((rho:(B->B)->R^2^2) sg))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_equiv (k:A ring,l:B ring) h (quotient_ring (a:R ring) j)
      (\s. ring_matrix_map (e:K->R->bool) ((rbar:(B->B)->K^2^2) s))
      (\sg. ring_matrix_map (ring_coset a j) ((rho:(B->B)->R^2^2) sg))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_OF_EQ THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`a:R ring`; `ring_coset (a:R ring) j`; `e:K->R->bool`; `pa:R->K`;
      `(rho:(B->B)->R^2^2) s`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_EQUIV THEN
    EXISTS_TAC
     `\s:B->B. ring_matrix_map (e:K->R->bool) ((rbar:(B->B)->K^2^2) s)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE THEN
    EXISTS_TAC `kf:K ring` THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_EQUIV THEN
    EXISTS_TAC
     `\s:B->B. ring_matrix_map (e:K->R->bool) ((rbar:(B->B)->K^2^2) s)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_BASE_CHANGE THEN
    EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The point of a flat representation. Let r be an adic representation over  *)
(* a ring a for the kernel of pa : a -> kf, with cyclotomic determinant and  *)
(* flat at p, and f : a -> b a homomorphism over kf (pb o f = pa on a, pb    *)
(* onto the finite ring kf). Then f o r has cyclotomic determinant and is    *)
(* flat at p for the kernel of pb, in the setting of an algebraic closure of *)
(* the rationals.                                                            *)
(* ------------------------------------------------------------------------- *)

let MLRLQ_POINT_REP_FLAT = prove
 (`!(k:Q ring) (a:R ring) (kf:K ring) (pa:R->K) (b:S ring) (pb:S->K)
    (f:R->S) (r:(Q->Q)->R^N^N) p.
        qbar_setting k /\ prime p /\
        ring_homomorphism(a,kf) pa /\ ring_epimorphism(b,kf) pb /\
        FINITE(ring_carrier kf) /\
        ring_homomorphism(a,b) f /\
        (!t. t IN ring_carrier a ==> pb(f t) = pa t) /\
        galois_rep_adic (subfield_generated k {},k) I a
          (ring_kernel (a,kf) pa) r /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I a
          (ring_kernel (a,kf) pa) r p /\
        galois_rep_flat_at (subfield_generated k {},k) I a
          (ring_kernel (a,kf) pa) r p
        ==> galois_rep_det_cyclotomic (subfield_generated k {},k) I b
              (ring_kernel (b,kf) pb) (\s. ring_matrix_map f (r s)) p /\
            galois_rep_flat_at (subfield_generated k {},k) I b
              (ring_kernel (b,kf) pb) (\s. ring_matrix_map f (r s)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:Q->Q),
      general_linear_group (a:R ring)) (r:(Q->Q)->R^N^N)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_adic (subfield_generated k {},k) (I:Q->Q) (a:R ring)
        (ring_kernel (a,kf:K ring) pa) (r:(Q->Q)->R^N^N)` THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:R->S) (ring_kernel (a:R ring,kf:K ring) pa) SUBSET
    ring_kernel (b:S ring,kf) pb`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:R` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`a:R ring`; `ring_kernel (a:R ring,kf:K ring) pa`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_FLAT_AT_BASE_CHANGE THEN
  MAP_EVERY EXISTS_TAC
   [`a:R ring`; `ring_kernel (a:R ring,kf:K ring) pa`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`b:S ring`; `kf:K ring`; `pb:S->K`]
      FIRST_RING_EPIMORPHISM_THEOREM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:Q ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `s:Q->Q` THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated k {},k) (I:Q->Q)` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The unit root of a quadratic polynomial over a local ring. Let pl be the  *)
(* residue map of l and c a non-unit of l. If x is a root of X^2 - t X + c   *)
(* with nonzero residue and y is a unit root of it, then y = x: one has      *)
(* (x - y) (x y - c) = 0, and x y - c is a unit.                             *)
(* ------------------------------------------------------------------------- *)

let MLRLQ_ROOT_CANCEL = RING_RULE
 `!(r:A ring) x y t c w.
      x IN ring_carrier r /\ y IN ring_carrier r /\ t IN ring_carrier r /\
      c IN ring_carrier r /\ w IN ring_carrier r /\
      ring_add r (ring_mul r x x) c = ring_mul r t x /\
      ring_add r (ring_sub r (ring_mul r y y) (ring_mul r t y)) c =
      ring_0 r /\
      ring_mul r (ring_sub r (ring_mul r x y) c) w = ring_1 r
      ==> y = x`;;

let MLRLQ_UNIT_ROOT_UNIQUE = prove
 (`!(l:L ring) (k:K ring) (pl:L->K) x y t c.
        residue_map (l,k) pl /\
        x IN ring_carrier l /\ ~(pl x = ring_0 k) /\ ring_unit l y /\
        t IN ring_carrier l /\ c IN ring_carrier l /\ ~ring_unit l c /\
        ring_add l (ring_mul l x x) c = ring_mul l t x /\
        ring_add l (ring_sub l (ring_mul l y y) (ring_mul l t y)) c =
        ring_0 l
        ==> y = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:L) IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,k) (pl:L->K) /\ integral_domain k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `residue_map (l,k) (pl:L->K)` THEN
      SIMP_TAC[residue_map; ring_epimorphism];
      ASM_MESON_TAC[RESIDUE_MAP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pl:L->K) x IN ring_carrier k /\ pl y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `y:L`]
    RESIDUE_MAP_UNIT) THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `c:L`]
    RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit l (ring_sub l (ring_mul l x y) c:L)` MP_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`] RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_SUB; RING_MUL]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_MUL th;
      RING_MUL]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:L` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC MLRLQ_ROOT_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`l:L ring`; `t:L`; `c:L`; `w:L`] THEN
  ASM_REWRITE_TAC[]);;

(* x^2 <> 1 in the form of the clause of the rung. *)

let MLRLQ_SQ_NE_1 = prove
 (`!(r:A ring) x.
        x IN ring_carrier r /\ ~(ring_pow r x 2 = ring_1 r)
        ==> ~(ring_sub r (ring_pow r x 2) (ring_1 r) = ring_0 r)`,
  SIMP_TAC[RING_SUB_EQ_0; RING_POW; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* An eigenvector of a point of a quotient ring. A ring a acts on G by s,    *)
(* its image b under f by s' with s' (f t) y = s t y; h makes a an algebra   *)
(* over l, and pt is a point of b over l (pt o f o h is the identity). If    *)
(* the part of G killed by the kernel of pt is not 0, it holds some x <> 0,  *)
(* and every t of a acts on x as the scalar pt (f t).                        *)
(* ------------------------------------------------------------------------- *)

let MLRLQ_POINT_EIGENVECTOR = prove
 (`!(l:L ring) (a:T ring) (h:L->T) (G:X group) (s:T->X->X) (b:Z ring)
    (f:T->Z) (s':Z->X->X) (pt:Z->L).
        ring_homomorphism (l,a) h /\ module a (G,s) /\
        ring_epimorphism (a,b) f /\
        (!t y. t IN ring_carrier a /\ y IN group_carrier G
               ==> s' (f t) y = s t y) /\
        ring_homomorphism (b,l) pt /\
        (!c. c IN ring_carrier l ==> pt (f (h c)) = c) /\
        ~({x | x IN group_carrier G /\
               (!z. z IN ring_kernel (b,l) pt ==> s' z x = group_id G)} =
          {group_id G})
        ==> ?x. x IN group_carrier G /\ ~(x = group_id G) /\
                (!t. t IN ring_carrier a
                     ==> pt (f t) IN ring_carrier l /\
                         s t x = s (h (pt (f t))) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["hh",0; "mod",1; "epi",2; "tie",3; "pth",4; "pst",5; "ne",6]) THEN
  USE_THEN "epi" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [ring_epimorphism] th) in
    LABEL_TAC "fh" (el 0 cs) THEN LABEL_TAC "fs" (el 1 cs)) THEN
  USE_THEN "hh" (LABEL_TAC "hin" o MATCH_MP MLRLN_HOM_IN) THEN
  USE_THEN "fh" (LABEL_TAC "fin" o MATCH_MP MLRLN_HOM_IN) THEN
  USE_THEN "pth" (LABEL_TAC "pin" o MATCH_MP MLRLN_HOM_IN) THEN
  (* the zero vector is killed by the kernel of pt *)
  SUBGOAL_THEN
   `!z. z IN ring_kernel (b,l) (pt:Z->L)
        ==> (s':Z->X->X) z (group_id G) = group_id G`
  (LABEL_TAC "z0") THENL
   [X_GEN_TAC `z:Z` THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?z0:T. z0 IN ring_carrier a /\ (f:T->Z) z0 = z`
    (X_CHOOSE_THEN `z0:T`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THENL
     [USE_THEN "fs" MP_TAC THEN
      UNDISCH_TAC `(z:Z) IN ring_carrier b` THEN SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "tie" (fun th -> ASM_SIMP_TAC[th; GROUP_ID]) THEN
    USE_THEN "mod" (fun th ->
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* a nonzero vector of the part *)
  SUBGOAL_THEN
   `?x:X. x IN group_carrier G /\
          (!z. z IN ring_kernel (b,l) (pt:Z->L)
               ==> (s':Z->X->X) z x = group_id G) /\
          ~(x = group_id G)`
  MP_TAC THENL
   [REMOVE_THEN "ne" MP_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_FORALL_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:X` MP_TAC) THEN
    ASM_CASES_TAC `x:X = group_id G` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN
      USE_THEN "z0" (fun th -> REWRITE_TAC[GROUP_ID; th]);
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `x:X` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:X` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "kx") ASSUME_TAC))) THEN
  EXISTS_TAC `x:X` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:T` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(pt:Z->L) ((f:T->Z) t) IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "pin" MATCH_MP_TAC THEN USE_THEN "fin" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = (pt:Z->L) ((f:T->Z) t)` THEN
  SUBGOAL_THEN
   `(h:L->T) c IN ring_carrier a /\ (f:T->Z) t IN ring_carrier b /\
    f (h c) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "hin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "fin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN USE_THEN "fin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* t - h c acts as 0 on x: its image lies in the kernel of pt *)
  SUBGOAL_THEN
   `(s:T->X->X) (ring_sub a t ((h:L->T) c)) x = group_id G`
  MP_TAC THENL
   [USE_THEN "tie" (fun th ->
      MP_TAC(SPECL [`ring_sub a t ((h:L->T) c)`; `x:X`] th)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "kx" MATCH_MP_TAC THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "fin" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB];
      USE_THEN "fh" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
      USE_THEN "pth" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
      USE_THEN "pst" (fun th -> ASM_SIMP_TAC[th; RING_SUB_REFL])];
    ALL_TAC] THEN
  USE_THEN "mod" (fun th -> ASM_SIMP_TAC
   [MATCH_MP MODULE_SUB_SMUL th; MATCH_MP MODULE_SMUL th;
    GROUP_DIV_EQ_ID]));;

(* ========================================================================= *)
(* Section 2. THE LINE AT p OF A REPRESENTATION WITH THE FROBENIUS TRACES OF *)
(* A PARABOLIC EIGENCLASS OF A LEVEL PRIME TO p.                             *)
(* ========================================================================= *)

let mlrlq_goodline_tm =
 `!(k:A ring) N (sp:num->bool) (O:B ring) (kf:K ring) (pl:B->K)
   (rbar:(A->A)->K^2^2) p (zc:int^2^2->B) (c:num->B) tp
   (rho':(A->A)->B^2^2) v m.
    qbar_setting k /\
    DVR O /\ residue_map (O,kf) pl /\
    adically_complete O (ring_kernel (O,kf) pl) /\
    FINITE(ring_carrier kf) /\ ring_char O = 0 /\
    prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
    group_homomorphism
     (galois_group (subfield_generated k {},k) I,general_linear_group kf)
     rbar /\
    galois_rep_absolutely_irreducible (subfield_generated k {},k) I
      kf rbar /\
    galois_rep_ordinary_at (subfield_generated k {},k) I kf rbar p /\
    FINITE sp /\ p IN sp /\
    ~(N = 0) /\ ~(p divides N) /\ (!q. prime q /\ q divides N ==> q IN sp) /\
    zc IN period_parabolic_homs
           (cohcarrier_gamma_h N
             (group_carrier(unit_group(integer_mod_ring N))))
           (ring_module O) /\
    ~(zc = group_id(FST(cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module O)))) /\
    (!l. prime l /\ ~(l IN sp)
         ==> c l IN ring_carrier O /\
             cohcarrier_hecke_t N
               (group_carrier(unit_group(integer_mod_ring N))) l
               (ring_module O) zc =
             SND(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N)))
                  (ring_module O)) (c l) zc) /\
    tp IN ring_carrier O /\
    cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) p
      (ring_module O) zc =
    SND(cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N)))
         (ring_module O)) tp zc /\
    galois_rep_adic (subfield_generated k {},k) I O
      (ring_kernel (O,kf) pl) rho' /\
    (!l v' m' sg.
        prime l /\ ~(l divides N) /\ ~(l IN sp) /\
        valuation_lies_over k (v',m') l /\
        is_frobenius_at (subfield_generated k {},k) I (v',m') l sg
        ==> ring_matrix_trace O (rho' sg) = c l /\
            ring_matrix_det O (rho' sg) = ring_of_num O l) /\
    galois_rep_det_cyclotomic (subfield_generated k {},k) I O
      (ring_kernel (O,kf) pl) rho' p /\
    galois_rep_flat_at (subfield_generated k {},k) I O
      (ring_kernel (O,kf) pl) rho' p /\
    (!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
         ==> ring_matrix_map pl (rho' sg) = rbar sg) /\
    valuation_lies_over k (v,m) p
    ==> ?(P0:B^2^2) al.
          ring_matrix O P0 /\ ring_unit O (ring_matrix_det O P0) /\
          (!sg. sg IN group_carrier
                     (decomposition_group
                        (subfield_generated k {},k) I
                        (m INTER ring_carrier(ring_of_integers k)))
               ==> ring_matrix_vector_mul O (rho' sg) (lambda i. P0$i$1) IN
                   ring_vector_line O (lambda i. P0$i$1)) /\
          (!sg x. sg IN group_carrier
                       (inertia_group
                          (subfield_generated k {},k) I
                          (ring_of_integers k)
                          (m INTER ring_carrier(ring_of_integers k))) /\
                 ring_vector O x
                 ==> ((lambda i. ring_sub O
                         (ring_matrix_vector_mul O (rho' sg) x$i)
                         (x$i)):B^2) IN
                     ring_vector_line O (lambda i. P0$i$1)) /\
          (!sg x. is_frobenius_at (subfield_generated k {},k) I (v,m) p sg /\
                 ring_vector O x
                 ==> ((lambda i. ring_sub O
                         (ring_matrix_vector_mul O (rho' sg) x$i)
                         (ring_mul O al (x$i))):B^2) IN
                     ring_vector_line O (lambda i. P0$i$1)) /\
          ring_unit O al /\
          ring_add O (ring_sub O (ring_mul O al al) (ring_mul O tp al))
            (ring_of_num O p) = ring_0 O /\
          ~(ring_pow O al 2 = ring_1 O)`;;

(* The ring O, its maximal ideal (the kernel of pl) and its residue field;   *)
(* then the newform (M0, f0) of the class zc with the embedding em of its    *)
(* coefficients a_l, l outside sp DIFF {p}: ML_DICT_P at the eigenvalues     *)
(* ev l = c l for l <> p, ev p = tp.                                         *)

let mlrlq_gl_tac_1 : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  mlrlq_label "hl" (fun t -> is_forall t &&
    mlrlq_has "cohcarrier_hecke_t" t) THEN
  mlrlq_label "hp" (fun t -> is_eq t && mlrlq_has "cohcarrier_hecke_t" t) THEN
  mlrlq_label "tr" (mlrlq_has "ring_matrix_trace") THEN
  mlrlq_label "red" (mlrlq_has "ring_matrix_map") THEN
  mlrlq_label "primes" (fun t -> is_forall t && mlrlq_has "prime" t &&
    not(mlrlq_has "cohcarrier_hecke_t" t) &&
    not(mlrlq_has "ring_matrix_trace" t)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN `PID (O:B ring) /\ local_ring O` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (O:B ring)`) THEN REWRITE_TAC[DVR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `noetherian_ring (O:B ring) /\ integral_domain O`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal (O:B ring) (ring_kernel (O,kf:K ring) pl)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  SUBGOAL_THEN `ring_of_num (O:B ring) p IN ring_kernel (O,kf:K ring) pl`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [residue_map]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier
            (quotient_ring (O:B ring) (ring_kernel (O,kf:K ring) pl)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`]
      FIRST_RING_EPIMORPHISM_THEOREM) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[residue_map]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides N ==> q IN sp DIFF {p}`
  (LABEL_TAC "spn") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    REWRITE_TAC[IN_DIFF; IN_SING] THEN CONJ_TAC THENL
     [USE_THEN "primes" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~(p divides N)` THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `ev:num->B = \l. if l = p then tp else c l` THEN
  SUBGOAL_THEN
   `(ev:num->B) p = tp /\ (!l. ~(l = p) ==> ev l = (c:num->B) l)`
  (CONJUNCTS_THEN2 (LABEL_TAC "evp") (LABEL_TAC "evl")) THENL
   [EXPAND_TAC "ev" THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `(sp:num->bool) DIFF {p}`; `O:B ring`; `zc:int^2^2->B`;
    `ev:num->B`] ML_DICT_P) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN
    ASM_CASES_TAC `l:num = p` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_DIFF; IN_SING] THEN STRIP_TAC THEN
      USE_THEN "evl" (fun th ->
        SUBST1_TAC(MATCH_MP th (ASSUME `~(l:num = p)`))) THEN
      USE_THEN "hl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
   (X_CHOOSE_THEN `em:complex->B` STRIP_ASSUME_TAC))) THEN
  mlrlq_label "emv" (fun t -> is_forall t && mlrlq_has "qcoefficient" t) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(M0 = 0) /\ ~(p divides M0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides N` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      DISCH_TAC THEN UNDISCH_TAC `~(p divides N)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `M0:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides M0 ==> q IN sp` ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "primes" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(em:complex->B) (qcoefficient (&1) f0 p) = tp`
  (LABEL_TAC "emp") THENL
   [USE_THEN "emv" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_DIFF; IN_SING]; ALL_TAC] THEN
    USE_THEN "evp" (fun th -> REWRITE_TAC[th]);
    ALL_TAC];;

(* rho' is a homomorphism; its reduction modulo the kernel of pl is          *)
(* absolutely irreducible and ordinary at p, as rbar is; its Frobenius       *)
(* traces are the coefficients of f0; ML_NEWFORM_GOOD_LINE                   *)
(* gives the line and al; the inertia group in the form of                   *)
(* the rung (QBAR_INERTIA_GROUP_SUBRING_EQ).                                 *)

let mlrlq_gl_tac_2 : tactic =
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:A->A),
      general_linear_group (O:B ring)) (rho':(A->A)->B^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_adic (subfield_generated k {},k) (I:A->A) (O:B ring)
        (ring_kernel (O,kf:K ring) pl) (rho':(A->A)->B^2^2)` THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `O:B ring`;
    `kf:K ring`; `pl:B->K`; `rbar:(A->A)->K^2^2`; `rho':(A->A)->B^2^2`;
    `p:num`] MLRLQ_RESIDUAL_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!q v' m' sg.
        prime q /\ ~(q divides M0) /\ ~(q IN sp) /\
        valuation_lies_over (k:A ring) (v',m') q /\
        is_frobenius_at (subfield_generated k {},k) I (v',m') q sg
        ==> ring_matrix_trace O ((rho':(A->A)->B^2^2) sg) =
            (em:complex->B) (qcoefficient (&1) f0 q) /\
            ring_matrix_det O (rho' sg) = ring_of_num O q`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `v':A->bool`; `m':A->bool`; `s:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(q:num = p) /\ ~(q divides N)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~((p:num) IN sp)` THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `~((q:num) IN sp)` THEN
        REWRITE_TAC[] THEN USE_THEN "primes" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "tr" (MP_TAC o SPECL
     [`q:num`; `v':A->bool`; `m':A->bool`; `s:A->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "emv" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_DIFF; IN_SING]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "evl" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M0:num`; `f0:complex->complex`; `p:num`; `sp:num->bool`;
    `O:B ring`; `ring_kernel (O:B ring,kf:K ring) pl`; `em:complex->B`;
    `v:A->bool`; `m:A->bool`; `rho':(A->A)->B^2^2`]
   ML_NEWFORM_GOOD_LINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B^2^2` (X_CHOOSE_THEN `al:B`
    STRIP_ASSUME_TAC)) THEN
  USE_THEN "emp" SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC [`P:B^2^2`; `al:B`] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    UNDISCH_TAC `valuation_lies_over (k:A ring) (v,m) p` THEN
    SIMP_TAC[valuation_lies_over];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* THE LINE AT p FROM A PARABOLIC EIGENCLASS OF THE LEVEL N (see the head of *)
(* the file).                                                                *)
(* ------------------------------------------------------------------------- *)

let ML_EIGENCLASS_GOOD_LINE = prove
 (mlrlq_goodline_tm,
  mlrlq_gl_tac_1 THEN mlrlq_gl_tac_2);;

(* ========================================================================= *)
(* Section 3. THE EIGENCLASS OF A POINT OF THE IMAGE RING. In the letters of *)
(* ML_T1_CORNER_RANK_LN (FLT/ml_aut_cornermult_ln.ml): the level N, the      *)
(* corner realization (eT, n, es, ms, i0, pik, e) of the localized module    *)
(* Mo, the image ring (Ti, sT, eI) of the local Hecke algebra Th, a point    *)
(* piTi of it over O. The hypotheses are seventeen of the antecedents of     *)
(* that theorem (N <> 0, the primes of N in sp, O, pl, theta; Mo a module    *)
(* over Th; the splitting, the corner, e, the T_l on the corner; sT, eI,     *)
(* piTi) and its first conclusion: the part of Mo killed by the kernel of    *)
(* piTi is not 0. Then there is a parabolic class zc <> 0 of level N over O  *)
(* with T_l zc = piTi (sT (T_l)) zc for the primes l outside sp, and with    *)
(* T_q zc = piTi (sT t) zc whenever an element t of Th acts on the corner as *)
(* T_q (any q). zc is the image under e of an eigenvector of the point       *)
(* (MLRLQ_POINT_EIGENVECTOR).                                                *)
(* ========================================================================= *)

let mlrlq_class_tm =
  let vs,bod = strip_forall(concl ML_T1_CORNER_RANK_LN) in
  let ants = conjuncts(lhand bod) and rk0 = hd(conjuncts(rand bod)) in
  if length vs <> 22 || length ants <> 47
  then failwith "mlrlq_class_tm: the rank theorem" else
  let hyps =
    map (fun i -> el i ants)
        [2; 3; 4; 6; 7; 8; 23; 27; 28; 29; 32; 33; 35; 42; 44; 45; 46] @
    [rk0] in
  let tyo = hd(snd(dest_type(type_of(mlrsqt_var vs "O")))) in
  let zc = mk_var("zc",mk_fun_ty `:int^2^2` tyo) in
  let h1 = mlrln_s_h1 "N" and tn = mlrln_s_tn "N" in
  let pj l =
    "piTi (sT (" ^ mlrln_s_pj "N" "theta" ^ " (mlt1_ttl N sp " ^ l ^ ")))" in
  let con = mlrk_parse_ctx (zc :: vs)
   ("zc IN " ^ mlrln_s_par "N" ^ " /\\ " ^
    "~(zc = group_id (FST " ^ h1 ^ ")) /\\ " ^
    "(!l1. prime l1 /\\ ~(l1 IN sp) ==> " ^ pj "l1" ^
    " IN ring_carrier O /\\ " ^ tn "l1" ^ " zc = SND " ^ h1 ^ " (" ^
    pj "l1" ^ ") zc) /\\ " ^
    "(!q t. t IN ring_carrier " ^ mlrln_s_th "N" "theta" ^ " /\\ " ^
    "(!x. x IN group_carrier " ^ mlrln_s_mo "N" "thetabar" ^
    " ==> e (eT t x) = " ^ tn "q" ^ " (e x)) ==> " ^
    "piTi (sT t) IN ring_carrier O /\\ " ^ tn "q" ^ " zc = SND " ^ h1 ^
    " (piTi (sT t)) zc)") in
  let fvs = subtract (freesl (hyps @ [con])) [zc] in
  let vars = filter (fun v -> mem v fvs) vs in
  list_mk_forall(vars,mk_imp(list_mk_conj hyps,mk_exists(zc,con)));;

let mlrlq_class_labs =
  ["n0"; "primes"; "dvro"; "res"; "adic"; "theta"; "modT"; "split"; "i0n";
   "pikh"; "cpar"; "eiso"; "etl"; "sepi"; "seI"; "pthom"; "ptstr"; "rk0"];;

let MLRLQ_POINT_EIGENCLASS = prove
 (mlrlq_class_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(MLHK_LABELS mlrlq_class_labs) THEN
  MLRLN_LEVEL_TAC "" "N" THEN
  (* an eigenvector x0 of the point; every t of Th acts on e x0 as the       *)
  (* scalar piTi (sT t)                                                      *)
  MLRK_USE ["homHT"; "modT"; "sepi"; "seI"; "pthom"; "ptstr"; "rk0"]
   (fun ths -> MP_TAC(MATCH_MP MLRLQ_POINT_EIGENVECTOR
      (end_itlist CONJ ths))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "x0"
   (MLHK_LABELS ["x0in"; "x0ne"; "x0eig"])) THEN
  MLRK_CTX_TAC
   ["!t. t IN ring_carrier " ^ mlrln_s_th "N" "theta" ^
    " ==> piTi (sT t) IN ring_carrier O /\\ " ^
    "e (eT t x0) = SND " ^ mlrln_s_h1 "N" ^ " (piTi (sT t)) (e x0)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "key")) THENL
   [MLRK_X_GEN_TAC "t" THEN DISCH_THEN(LABEL_TAC "tin") THEN
    MLRK_USE ["x0eig"; "tin"; "e0lin"; "x0in"] (fun ths ->
      let c1,e1 = CONJ_PAIR(MATCH_MP (el 0 ths) (el 1 ths)) in
      let lin = MATCH_MP (el 2 ths) (CONJ c1 (el 3 ths)) in
      let etm = rator(lhand(concl lin)) in
      REWRITE_TAC[c1] THEN ACCEPT_TAC(TRANS (AP_TERM etm e1) lin));
    ALL_TAC] THEN
  MLRK_CTX_TAC ["e x0"] (fun tms -> EXISTS_TAC (hd tms)) THEN
  REPEAT CONJ_TAC THENL
   [MLRK_USE ["cpar"; "e0in"; "x0in"] (fun ths ->
      ACCEPT_TAC(MATCH_MP (REWRITE_RULE[SUBSET] (el 0 ths))
                          (MATCH_MP (el 1 ths) (el 2 ths))));
    DISCH_THEN(LABEL_TAC "ez") THEN
    USE_THEN "x0ne" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "e0inj" MATCH_MP_TAC THEN
    MLRK_USE ["x0in"; "ez"; "e0id"] (fun ths ->
      REWRITE_TAC(GROUP_ID :: ths));
    MLRK_X_GEN_TAC "l1" THEN DISCH_THEN(LABEL_TAC "lo") THEN
    MLRK_USE ["lo"; "primes"; "homPJ"; "key"; "etl"; "x0in"] (fun ths ->
      let lo = el 0 ths in
      let ttl = MATCH_MP MLT1_TTL lo in
      let car = MATCH_MP MLRLL_TTL_CARRIER (CONJ (el 1 ths) lo) in
      let pin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                 (CONJ (el 2 ths) car) in
      let k1,k2 = CONJ_PAIR(MATCH_MP (el 3 ths) pin) in
      let et = MATCH_MP (el 4 ths)
                (CONJ (CONJUNCT1 lo) (CONJ (CONJUNCT2 lo) (el 5 ths))) in
      REWRITE_TAC[ttl] THEN ACCEPT_TAC(CONJ k1 (TRANS (SYM et) k2)));
    MLRK_X_GEN_TAC "q" THEN MLRK_X_GEN_TAC "t" THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tin") (LABEL_TAC "tact")) THEN
    MLRK_USE ["key"; "tin"; "tact"; "x0in"] (fun ths ->
      let k1,k2 = CONJ_PAIR(MATCH_MP (el 0 ths) (el 1 ths)) in
      let ac = MATCH_MP (el 2 ths) (el 3 ths) in
      ACCEPT_TAC(CONJ k1 (TRANS (SYM ac) k2)))]);;

(* ========================================================================= *)
(* Section 4. THE LINE AT p OF THE LOWER POINT OF THE RUNG AT p. The         *)
(* statement, in the letters of ML_RUNG_LN_TSIDE_P:                          *)
(* the hypotheses are hypotheses of that theorem                             *)
(* (the terms are taken from mlrlp_build of its file), in this order:        *)
(*   the setting: qbar_setting qb, sp finite, p in sp, k finite;             *)
(*   the 47 antecedents of ML_T1_CORNER_RANK_LN at the level N;              *)
(*   p does not divide N;                                                    *)
(*   five clauses on rT over Th: adic; its residue is r; trace T_q and       *)
(*   determinant q at the Frobenius elements outside sp; the cyclotomic      *)
(*   determinant; flat at p when p does not divide N;                        *)
(*   the point pl o piTi o sT o projection = theta; the places Vq, M;        *)
(*   r is a homomorphism, absolutely irreducible, ordinary at p;             *)
(*   a and tq are in Th, tq acts on Mo as T_p, a a + p = tq a on Mo;         *)
(* and one more, which that theorem has as three hypotheses (the residue of  *)
(* a is thetabar' (INL p); p is in LT'; thetabar' is not 0 on LT'):          *)
(*   the residue of a is not 0.                                              *)
(* The conclusion: ?Plow. the five clauses on the line at p of the lower     *)
(* point g |-> ring_matrix_map piTi (ring_matrix_map sT (rT g)) with the     *)
(* scalar piTi (sT a), and (piTi (sT a))^2 - 1 <> 0: the hypotheses 10 to 15 *)
(* of the list of that theorem that are special to p.                        *)
(* ========================================================================= *)

let mlrlq_build
      ((outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt)) as parts) =
  let outerp,hyps4,h2,wit,cls,ul,stm4 = mlrlp_build parts in
  let bp i j = mlrlp_at_p (el j (el i blocks)) in
  let nz = mk_neg(mk_eq(lhs(bp 10 4),`ring_0 (k:K ring)`)) in
  let hyps = mlrlnt_uniq
    (map (bp 0) (0--3) @ map (bp 1) (0--46) @ [bp 3 1] @
     map (bp 5) [0; 1; 2; 4; 7] @
     [bp 7 0; el 3 h2; el 6 h2; el 8 h2; el 9 h2] @ map (bp 10) (0--3)) in
  if exists (fun h -> not(exists (aconv h) hyps4)) hyps
  then failwith "mlrlq_build: a hypothesis that the rung has not" else
  let plow = `Plow:L^2^2` in
  let cls6 = map (fun i -> el i h2) (10--15) in
  let fvs = subtract (freesl (hyps @ [nz] @ cls6)) [plow] in
  let vars = filter (fun v -> mem v fvs) outer in
  if subtract fvs vars <> [] then failwith "mlrlq_build: free variables" else
  vars,hyps @ [nz],h2,cls6,plow,
  list_mk_forall(vars,
    mk_imp(list_mk_conj (hyps @ [nz]),
           mk_exists(plow,list_mk_conj cls6)));;

(* ------------------------------------------------------------------------- *)
(* THE DERIVATION, by rules as in FLT/ml_aut_rungln_tside_p.ml: every        *)
(* cited theorem at the letters, its antecedents found, up to alpha, among   *)
(* the hypotheses and the facts derived so far. First part: the facts of the *)
(* level N (the local algebra, the point pt = piTi o sT of Th over l), the   *)
(* representation of the point (adic, reducing to r, traces and determinants *)
(* at the Frobenius elements outside sp, cyclotomic determinant, flat at p), *)
(* the eigenclass zc of the point with T_p zc = piTi (sT tq) zc. Result: the *)
(* pool, these theorems, the variable zc with its clauses.                   *)
(* ------------------------------------------------------------------------- *)

let mlrlq_facts
      (outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt))
      (pool0:thm list) =
  let ov = mlrsqt_var outer in
  let l = ov "l" and k = ov "k" and pl = ov "pl" and qb = ov "qb"
  and p = ov "p" and nn = ov "N" and sp = ov "sp" in
  let tq = el (length outer - 2) outer in
  let use = mlrsqt_use outer and useb = mlrsqt_use_beta outer in
  let hy i j = mlrsqt_from_pool pool0 (mlrlp_at_p (el j (el i blocks))) in
  let th = mlrsqt_th_n and pt = mlrsqt_pt_n in
  let st = ov "sT" and piti = ov "piTi" and rt = ov "rT" in
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting] (hy 0 0)) in
  let coeff = CONJUNCTS(use pool0 ["l",l; "k",k; "pl",pl]
                MLRSQT_COEFF_FACTS) in
  let pool = coeff @ qbs @ pool0 in
  let ring = CONJUNCTS(use pool ["O",l] ML_T1_RING) in
  let res = hy 1 6 in
  let sth = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM (hy 1 42) in
  let adic = hy 5 0 in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM adic in
  let gg = fst(dest_pair(rand(rator(concl hom)))) in
  let k0,idm =
    let kq = rand(rator(gg)) in fst(dest_pair kq),rand gg in
  let kid = MATCH_MP MLRSQT_KERNEL_IDEAL (el 0 ring)
  and kidl = MATCH_MP MLRSQT_KERNEL_IDEAL res in
  let jt = rand(concl kid) and jl = rand(concl kidl) in
  let comp = REWRITE_RULE[o_DEF]
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ sth (hy 1 45))) in
  let ptl = rand(concl comp) in
  let pc = CONJUNCTS(useb (comp :: pool) ["O",l; "piT",ptl]
             MLT1B_POINT_CLAUSES) in
  let pk = useb (comp :: el 0 pc :: pool)
    ["a",th; "rs",pt; "pt",ptl] MLRSQT_POINT_KERNEL in
  let mm = GSYM(ISPECL [piti; st] MLRLNT_MATRIX_MAP_MAP) in
  (* the representation of the point *)
  let ad0 = REWRITE_RULE[mm] (mlrsqt_mp [adic; comp; kid; kidl; pk]
    (ISPECL [k0; qb; idm; th; jt; l; jl; ptl; rt]
      GALOIS_REP_ADIC_BASE_CHANGE)) in
  let red0 = REWRITE_RULE[mm] (mlrlnt_under (hy 5 1) (fun f ha rf ->
    let m = MP (ISPECL [gg; th; rt; f] MLRLNT_REP_MATRIX) (CONJ hom ha) in
    TRANS (MP (BETA_RULE(ISPECL [th; ptl; pt; pl; mk_comb(rt,f)]
                 MLRLNT_MATRIX_MAP_TIE)) (CONJ (el 0 pc) m)) rf)) in
  let lam0 = mlrlp_lam_of (concl(hy 5 2)) in
  let tr0 = REWRITE_RULE[mm] (mlrsqt_mp [comp; hom; hy 5 2]
    (BETA_RULE(ISPECL [qb; th; l; ptl; rt; sp; nn; lam0]
      MLRLP_POINT_TRACES))) in
  let pth = CONJUNCT1(REWRITE_RULE[ring_epimorphism]
              (CONJUNCT1(REWRITE_RULE[residue_map] (el 0 ring))))
  and epl = CONJUNCT1(REWRITE_RULE[residue_map] res) in
  let flat = MP (hy 5 7) (hy 3 1) in
  let df = CONJUNCTS(REWRITE_RULE[mm]
    (mlrsqt_mp ([pth; epl; comp; el 0 pc; adic; hy 5 4; flat] @ pool)
      (BETA_RULE(ISPECL [qb; th; k; pt; l; pl; ptl; rt; p]
        MLRLQ_POINT_REP_FLAT)))) in
  (* the eigenclass of the point; T_p on it *)
  let rk = CONJUNCTS(use pool ["O",l] ML_T1_CORNER_RANK_LN) in
  let exz = use (el 0 rk :: pool) ["O",l] MLRLQ_POINT_EIGENCLASS in
  let zv,zb = dest_exists(concl exz) in
  let zc = mk_var("zc",type_of zv) in
  let zths = CONJUNCTS(ASSUME(vsubst [zc,zv] zb)) in
  let tpc = CONJUNCTS(mlrsqt_mp pool (SPECL [p; tq] (el 3 zths))) in
  pool,(comp,pc),(ad0,red0,tr0,df,lam0),(exz,zc,zths,tpc);;

(* Second part: ML_EIGENCLASS_GOOD_LINE at the lower point, the class zc,    *)
(* the scalars piTi (sT (T_l)) and tp = piTi (sT tq), the place (Vq p, M p): *)
(* the matrix Plow and a unit root al0 of X^2 - tp X + p. The scalar alpha = *)
(* piTi (sT a) is a root of the same polynomial (MLRLNT_POINT_QUADRATIC)     *)
(* with nonzero residue, and p is not a unit of l: alpha = al0. The six      *)
(* clauses are compared with the text; the witnesses are chosen.             *)

let mlrlq_prove
      ((outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt)) as parts) =
  let vars,hyps,h2,cls6,plow,stm = mlrlq_build parts in
  let hyp_tm = list_mk_conj hyps in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let pool,(comp,pc),(ad0,red0,tr0,df,lam0),(exz,zc,zths,tpc) =
    mlrlq_facts parts pool0 in
  let ov = mlrsqt_var outer in
  let l = ov "l" and k = ov "k" and pl = ov "pl" and qb = ov "qb"
  and p = ov "p" in
  let tq = el (length outer - 2) outer and av = last outer in
  let hy i j = mlrsqt_from_pool pool0 (mlrlp_at_p (el j (el i blocks))) in
  let st = ov "sT" and piti = ov "piTi" and rt = ov "rT" in
  let res = hy 1 6 and pp = hy 1 16 and pnu = hy 1 18 in
  (* the line of the lower point *)
  let gv = `g:A->A` in
  let rho0 = mk_abs(gv,list_mk_icomb "ring_matrix_map"
    [piti; list_mk_icomb "ring_matrix_map" [st; mk_comb(rt,gv)]]) in
  let lamc = let q,b = dest_abs lam0 in
             mk_abs(q,mk_comb(piti,mk_comb(st,b))) in
  let tpt = mk_comb(piti,mk_comb(st,tq)) in
  let place = MP (SPEC p (mlrsqt_from_pool pool0 (el 3 h2))) pp in
  let l1 = BETA_RULE(ISPECL
    [qb; ov "N"; ov "sp"; l; k; pl; ov "r"; p; zc; lamc; tpt; rho0;
     mk_comb(ov "Vq",p); mk_comb(ov "M",p)]
    ML_EIGENCLASS_GOOD_LINE) in
  let lex = mlrsqt_mp
    ([ad0; red0; tr0; place] @ df @ tpc @ zths @ pool) l1 in
  let p0,ex1 = dest_exists(concl lex) in
  let a0,lb = dest_exists ex1 in
  let alv = variant (frees(concl lex) @ vars) (mk_var("al0",type_of a0)) in
  let lbody = vsubst [plow,p0; alv,a0] lb in
  let lths = CONJUNCTS(ASSUME lbody) in
  if length lths <> 8 then failwith "mlrlq_prove: eight clauses" else
  (* alpha = piTi (sT a) is the unit root *)
  let ain = hy 10 0 in
  let c49 = BETA_RULE(MP (SPEC av (MATCH_MP MLRLN_HOM_IN comp)) ain) in
  let alt' = rand(rator(concl c49)) in
  let nz = SUBS [SYM(MP (SPEC av (el 0 pc)) ain)]
                (mlrsqt_from_pool pool0 (last hyps)) in
  let quadp = mlrsqt_use outer pool
    ["a",mlrsqt_th_n; "b",ov "Ti"; "f",st; "pt",piti; "G",mlrsqt_mo_n;
     "s",ov "eT"; "x",av; "tq",tq; "q",p] MLRLNT_POINT_QUADRATIC in
  let pnum = rand(rand(concl pnu)) in
  let eqa = mlrsqt_mp
    [res; c49; nz; el 5 lths; el 0 tpc; ISPECL [l; p] RING_OF_NUM; pnu;
     quadp; el 6 lths]
    (ISPECL [l; k; pl; alt'; alv; tpt; pnum] MLRLQ_UNIT_ROOT_UNIQUE) in
  let s16 = SUBS [eqa] (el 4 lths) and ne1 = SUBS [eqa] (el 7 lths) in
  let s17 = MP (ISPECL [l; alt'] MLRLQ_SQ_NE_1) (CONJ c49 ne1) in
  let all_ths = [el 0 lths; el 1 lths; el 2 lths; el 3 lths; s16; s17] in
  do_list (fun (i,(c,t)) ->
    if not(aconv c (concl t)) then
      print_string ("@@MLRLQ clause " ^ string_of_int (i) ^ " differs@@\n"))
    (zip (12--17) (zip cls6 all_ths));
  if not(forall2 (fun c t -> aconv c (concl t)) cls6 all_ths)
  then failwith "mlrlq_prove: the clauses" else
  (* the witnesses *)
  let body = list_mk_conj cls6 in
  let all = end_itlist CONJ all_ths in
  let th1 = EXISTS (mk_exists(plow,body),plow)
                   (EQ_MP (ALPHA (concl all) body) all) in
  let th2 = CHOOSE (alv,ASSUME(mk_exists(alv,lbody))) th1 in
  let th3 = CHOOSE (plow,lex) th2 in
  let th4 = CHOOSE (zc,exz) th3 in
  let th5 = GENL vars (DISCH hyp_tm th4) in
  if hyp th5 = [] && aconv (concl th5) stm then th5
  else failwith "mlrlq_prove: the statement";;

(* ------------------------------------------------------------------------- *)
(* THE LINE AT p OF THE LOWER POINT, WITH THE SCALAR piTi (sT a), AND        *)
(* (piTi (sT a))^2 - 1 <> 0.                                                 *)
(* ------------------------------------------------------------------------- *)

let ML_RUNG_LN_LOWER_LINE_P = mlrlq_prove mlrlnt_parts;;

(* ========================================================================= *)
(* Section 5. THE RUNG AT p WITHOUT THE SIX ANTECEDENTS ON THE LOWER POINT.  *)
(* The statement of ML_RUNG_LN_TSIDE_P without its hypotheses 10 to 15 of    *)
(* the list special to p and without the variable Plow.                      *)
(* The proof: the                                                            *)
(* hypotheses of ML_RUNG_LN_LOWER_LINE_P are among the others (the residue   *)
(* of a is thetabar' (INL p), which is not 0 because p is in LT'); the       *)
(* matrix Plow is chosen; ML_RUNG_LN_TSIDE_P.                                *)
(* ========================================================================= *)

let mlrlq_line_build
      ((outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt)) as parts) =
  let outerp,hyps4,h2,wit,cls,ul,stm4 = mlrlp_build parts in
  let vars,hyps,_,cls6,plow,stm = mlrlq_build parts in
  let hyps' = filter (fun h -> not(exists (aconv h) cls6)) hyps4 in
  let outer' = filter (fun v -> not(v = plow)) outerp in
  let stm' =
    list_mk_forall(outer',
      mk_imp(list_mk_conj hyps',list_mk_exists(wit,list_mk_conj cls))) in
  if length hyps' + 6 <> length hyps4 || length outer' + 1 <> length outerp
  then failwith "mlrlq_line_build: six hypotheses, one variable" else
  if frees stm' <> [] then failwith "mlrlq_line_build: free variables" else
  outer',hyps',stm';;

let mlrlq_line_prove (rung:thm) (lower:thm)
      ((outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt)) as parts) =
  let outerp,hyps4,h2,wit,cls,ul,stm4 = mlrlp_build parts in
  if not(aconv stm4 (concl rung))
  then failwith "mlrlq_line_prove: the rung" else
  let vars,hyps,_,cls6,plow,stm = mlrlq_build parts in
  if not(aconv stm (concl lower))
  then failwith "mlrlq_line_prove: the lower line" else
  let outer',hyps',stm' = mlrlq_line_build parts in
  let clean = list_mk_conj hyps' in
  let poolc = CONJUNCTS(ASSUME clean) in
  let hy i j = mlrsqt_from_pool poolc (mlrlp_at_p (el j (el i blocks))) in
  let p = mlrsqt_var outer "p" in
  (* the residue of a is not 0 *)
  let ltc = CONJUNCTS(MP (SPEC p (hy 2 22))
                         (mlrsqt_from_pool poolc (el 4 h2))) in
  let nz = SUBS [SYM(hy 10 4)] (el 3 ltc) in
  (* the six clauses at a matrix Plow *)
  let low = MP (SPECL vars lower)
               (mlrsqt_from_pool (nz :: poolc) (list_mk_conj hyps)) in
  let lbody = list_mk_conj cls6 in
  if not(aconv (concl low) (mk_exists(plow,lbody)))
  then failwith "mlrlq_line_prove: the six clauses" else
  let lths = CONJUNCTS(ASSUME lbody) in
  (* the rung *)
  let r1 = SPECL outerp rung in
  let r2 = MP r1 (mlrsqt_from_pool (lths @ poolc) (lhand(concl r1))) in
  let r3 = CHOOSE (plow,low) r2 in
  let r4 = GENL outer' (DISCH clean r3) in
  if hyp r4 = [] && aconv (concl r4) stm' then r4
  else failwith "mlrlq_line_prove: the statement";;

let ML_RUNG_LN_TSIDE_P_LINE =
  mlrlq_line_prove ML_RUNG_LN_TSIDE_P ML_RUNG_LN_LOWER_LINE_P mlrlnt_parts;;

the_interface := ml_aut_rungln_pline_saved_interface;;
type_invention_error := ml_aut_rungln_pline_saved_tie;;
