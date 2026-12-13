(* ========================================================================= *)
(* MODULARITY LIFTING ON RINGS OF TRACES: THE COMMON PART OF THE CHANGES OF  *)
(* LEVEL.                                                                    *)
(*                                                                           *)
(* A change of level has a lower level (a Hecke ring Th1 with its lift rhoT1 *)
(* and its module Mo1, a point piT1 with a pairing) and an upper level (Th0, *)
(* rhoT0, Mo0, a point piT0), of two types of lifts, linked by maps between  *)
(* the modules. If the lower level is free, a complete intersection, and     *)
(* every lift of the lower type over the dual numbers has the traces of a    *)
(* point of Th1, the same holds at the upper level. The three changes of     *)
(* level (a prime without a condition, a prime with a line, the condition at *)
(* p) differ in one inequality of lengths of cotangent modules; everything   *)
(* else is here.                                                             *)
(*                                                                           *)
(* The definition:                                                           *)
(*   ml_rung_cover qb (k,r) p ty (l,pl) (Th1,hT1,rhoT1) (Th0,hT0,rhoT0)      *)
(*                 (R0,hR,pR) rhoR th u                                      *)
(*       a cover of the two levels: a finite local l-algebra R0, noetherian  *)
(*       and complete, with a lift rhoR of the type ty that it is generated  *)
(*       by, and homomorphisms th to Th1 and u to Th0 over l that carry rhoR *)
(*       to conjugates of rhoT1 and rhoT0.                                   *)
(*                                                                           *)
(* The theorems:                                                             *)
(*   RING_HOMOMORPHISMS_EQ_OF_GENERATORS, DUAL_NUMBERS_QUOTIENT_LOCAL_       *)
(*   ALGEBRA    general lemmas on rings.                                     *)
(*   ML_LIFT_TYPE_DET_FROBENIUS, ML_LIFT_TYPE_DET_INERTIA    the determinant *)
(*       of a lift of a type at a Frobenius element at a prime q other than  *)
(*       p is q, and it is 1 on the inertia groups at q.                     *)
(*   ML_LIFT_TYPE_HOMOMORPHISM, ML_LIFT_TYPE_RESIDUAL_TRACE    a lift of a   *)
(*       type is a homomorphism into GL_2 that reduces to r, and its traces  *)
(*       reduce to the traces of r.                                          *)
(*   QBAR_INERTIA_TAME_DATA    the inertia group at a place over q, a        *)
(*       Frobenius element and generators modulo powers of p, with the two   *)
(*       relations of tame inertia.                                          *)
(*   GALOIS_REP_EQUIV_TRACE_MAP, RING_HOMOMORPHISM_ONTO_OF_TRACES    general *)
(*       lemmas: a ring homomorphism that carries a representation to a      *)
(*       conjugate of another carries traces to traces; a homomorphism over  *)
(*       l whose image holds the traces that generate its target is onto.    *)
(*   ML_RUNG_COVER_TRACES, ML_RUNG_COVER_POINTS_EQ    the two maps of a      *)
(*       cover carry traces to traces, and the two points agree on it.       *)
(*   ML_RUNG_COVER_OF_PAIR    the trace algebra of the upper Hecke ring and  *)
(*       of a ring with a lift of the upper type over the lower Hecke ring   *)
(*       is a cover.                                                         *)
(*   ML_RT_RUNG_LOWER    the cotangent module of the lower level has finite  *)
(*       length, and its length is that of the congruence module.            *)
(*   ML_RUNG_COVER_FRAME, ML_RUNG_COVER_TAME    at a cover, the hypotheses   *)
(*       on the rings and on the groups of the inequalities of lengths of    *)
(*       FLT/rungbound_insert.ml and rungbound_line.ml, in their words.      *)
(*   ML_RUNG_COVER_POINT    a homomorphism of a cover to the dual numbers    *)
(*       over a quotient of l above the lower point: the lift along it has   *)
(*       the upper type; if it has the lower type, the homomorphism kills    *)
(*       the kernel of th.                                                   *)
(*   ML_RT_RUNG_CORE    at a cover with the inequality of lengths (the       *)
(*       constant of the link an element of l): u is an isomorphism, the     *)
(*       upper module is free, the upper Hecke ring is a complete            *)
(*       intersection.                                                       *)
(*   ML_RT_RUNG    the change of level, from the inequality of lengths at    *)
(*       every cover (on two types of rings) and the upper type of the lower *)
(*       lift.                                                               *)
(*                                                                           *)
(* The tactics mlrc_frame_tac, mlrc_coeff_tac, mlrc_lower_tac,               *)
(* mlrc_upper_tac and mlrc_cover_tac put the clauses of a block of a change  *)
(* of level into the assumptions under fixed labels.                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 18 theorems of this file are kept.  *)

let ml_rt_rung_common_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ml_lift_type, ml_hecke_datum, ml_hecke_point, ml_hecke_pairing,
   ml_rung_link, ml_rt_universal, ml_ci_over; ML_LIFT_TYPE_PAIR_LINES,
   ML_LIFT_TYPE_BASE_CHANGE; in its closure FLT/tracelifts.ml
   (trace_pair_algebra), tracelifts_line.ml, galrep.ml, artinlocal.ml *)
needs "FLT/ml_rt_types.ml";;
type_invention_error := false;;
(* ISOMORPHISM_AND_FREE_OF_LENGTH_LE_LEVEL_CHANGE_RANK_LE; in its closure
   FLT/numcrit.ml (LENGTH_COTANGENT_MUL_EQ_LENGTH_QUOTIENT_OF_FREE) *)
needs "FLT/ml_rt_numcrit_le.ml";;
type_invention_error := false;;
(* QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ_SUBRING,
   QBAR_INERTIA_TAME_GENERATOR_POW_SUBRING *)
needs "FLT/tamepowers.ml";;
type_invention_error := false;;
(* GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS *)
needs "FLT/datumfrob.ml";;
type_invention_error := true;;

let ml_rt_rung_common_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS ON RINGS.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two ring homomorphisms that agree on a set which generates the ring are   *)
(* equal on the ring.                                                        *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISMS_EQ_OF_GENERATORS = prove
 (`!(r:A ring) (r':B ring) s (f:A->B) f2.
        ring_homomorphism (r,r') f /\ ring_homomorphism (r,r') f2 /\
        ring_carrier (subring_generated r s) = ring_carrier r /\
        (!x. x IN ring_carrier r /\ x IN s ==> f x = f2 x)
        ==> !x. x IN ring_carrier r ==> f x = f2 x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["hf"; "hf2"; "gen"; "eq"]) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `s:A->bool`; `f:A->B`; `f2:A->B`]
    MLXB_RING_HOMOMORPHISMS_EQ_SUBRING_GENERATED) THEN
  USE_THEN "gen" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    USE_THEN "hf" ACCEPT_TAC;
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    USE_THEN "hf2" ACCEPT_TAC;
    USE_THEN "eq" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The dual numbers over the quotient of a noetherian local ring l with      *)
(* finite residue field k by a power of its maximal ideal: with the residue  *)
(* map through the first component they are a local ring with residue field  *)
(* k, a finite algebra over l, and a finite set.                             *)
(* ------------------------------------------------------------------------- *)

let DUAL_NUMBERS_QUOTIENT_LOCAL_ALGEBRA = prove
 (`!(k:K ring) (l:L ring) n (pl:L->K).
        residue_map (l,k) pl /\ noetherian_ring l /\ FINITE(ring_carrier k)
        ==> residue_map
             (dual_numbers_ring
                (quotient_ring l
                   (ideal_pow l (ring_kernel (l,k) pl) (SUC n))),k)
             (ring_quotient_lift l
                (ideal_pow l (ring_kernel (l,k) pl) (SUC n)) pl o FST) /\
            finite_algebra
             (l,dual_numbers_ring
                  (quotient_ring l
                     (ideal_pow l (ring_kernel (l,k) pl) (SUC n))))
             (\x. ring_coset l (ideal_pow l (ring_kernel (l,k) pl) (SUC n)) x,
                  ring_0 (quotient_ring l
                            (ideal_pow l (ring_kernel (l,k) pl) (SUC n)))) /\
            FINITE
             (ring_carrier
               (dual_numbers_ring
                  (quotient_ring l
                     (ideal_pow l (ring_kernel (l,k) pl) (SUC n))))) /\
            (!c. c IN ring_carrier l
                 ==> ring_quotient_lift l
                       (ideal_pow l (ring_kernel (l,k) pl) (SUC n)) pl
                       (ring_coset l
                          (ideal_pow l (ring_kernel (l,k) pl) (SUC n)) c) =
                     pl c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["resl"; "noe"; "fink"]) THEN
  SUBGOAL_THEN `ring_homomorphism (l:L ring,k:K ring) pl` (LABEL_TAC "hpl")
  THENL
   [USE_THEN "resl" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier
      (quotient_ring (l:L ring)
         (ideal_pow l (ring_kernel (l,k:K ring) pl) (SUC n))))`
  (LABEL_TAC "finq") THENL
   [MATCH_MP_TAC RESIDUE_MAP_FINITE_QUOTIENT_IDEAL_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `j = ideal_pow (l:L ring) (ring_kernel (l,k:K ring) pl) (SUC n)` THEN
  SUBGOAL_THEN
   `ring_ideal (l:L ring) j /\ j SUBSET ring_kernel (l,k:K ring) pl`
  (CONJUNCTS_THEN2 (LABEL_TAC "idj") (LABEL_TAC "subj")) THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    TRANS_TAC SUBSET_TRANS
     `ideal_pow (l:L ring) (ring_kernel (l,k:K ring) pl) 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_RING_KERNEL] THEN
      ARITH_TAC;
      ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_RING_KERNEL; SUBSET_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `j:L->bool`; `pl:L->K`]
    RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:L` THEN DISCH_TAC THEN
    USE_THEN "subj" (MP_TAC o SPEC `x:L` o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hq") (LABEL_TAC "vq"))] THEN
  SUBGOAL_THEN
   `residue_map (quotient_ring (l:L ring) j,k:K ring)
      (ring_quotient_lift l j pl)`
  (LABEL_TAC "resq") THENL
   [MATCH_MP_TAC(ISPECL
     [`l:L ring`; `quotient_ring (l:L ring) j`; `k:K ring`; `pl:L->K`;
      `ring_quotient_lift (l:L ring) j (pl:L->K)`; `ring_coset (l:L ring) j`]
     RESIDUE_MAP_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (l:L ring,dual_numbers_ring (quotient_ring l j))
      (\x. ring_coset l j x,ring_0 (quotient_ring l j))`
  (LABEL_TAC "hD") THENL
   [SUBGOAL_THEN
     `(\x:L. ring_coset l j x,ring_0 (quotient_ring l j)) =
      (\y. y,ring_0 (quotient_ring (l:L ring) j)) o ring_coset l j`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring (l:L ring) j` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET;
                 RING_HOMOMORPHISM_DUAL_NUMBERS_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(dual_numbers_ring (quotient_ring (l:L ring) j)))`
  (LABEL_TAC "finD") THENL
   [REWRITE_TAC[DUAL_NUMBERS_RING] THEN MATCH_MP_TAC FINITE_CROSS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[finite_algebra] THEN
    CONJ_TAC THENL [USE_THEN "hD" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN USE_THEN "hD" ACCEPT_TAC;
      REWRITE_TAC[algebra_module; FST; RING_ADDITIVE_GROUP] THEN
      USE_THEN "finD" ACCEPT_TAC];
    USE_THEN "finD" ACCEPT_TAC;
    USE_THEN "vq" ACCEPT_TAC] THEN
  USE_THEN "resq" (STRIP_ASSUME_TAC o
    REWRITE_RULE[RESIDUE_MAP_EQ_FIELD; ring_epimorphism]) THEN
  REWRITE_TAC[RESIDUE_MAP_EQ_FIELD; ring_epimorphism] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring (l:L ring) j` THEN
    ASM_REWRITE_TAC[dual_numbers_ring] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST THEN
    REWRITE_TAC[MODULE_RING_MODULE];
    REWRITE_TAC[DUAL_NUMBERS_RING; IMAGE_o; IMAGE_FST_CROSS;
                RING_CARRIER_NONEMPTY] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; dual_numbers_ring;
                TRIVIAL_EXTENSION_RING_MODULE; IN_CROSS; FST; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:L->bool`; `v:L->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring (l:L ring) j`;
      `ring_module (quotient_ring (l:L ring) j)`; `u:L->bool`; `v:L->bool`]
     RING_UNIT_TRIVIAL_EXTENSION) THEN
    REWRITE_TAC[MODULE_RING_MODULE] THEN
    REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE DETERMINANT OF A LIFT OF A TYPE AT A PRIME OTHER THAN p.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The determinant of a lift of a type is cyclotomic at p. So at a Frobenius *)
(* element f at a place over a prime q other than p the determinant of the   *)
(* residual representation is q in k, and over a noetherian ring the         *)
(* determinant of the lift at f is q; on the inertia group at such a place   *)
(* the determinant of the lift is 1 (GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS of  *)
(* FLT/datumfrob.ml, GALOIS_REP_DET_CYCLOTOMIC_INERTIA of FLT/               *)
(* galrep.ml).                                                               *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_DET_FROBENIUS = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho q v m f.
        qbar_setting qb /\ prime p /\ residue_map (a,k) pa /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho /\
        prime q /\ ~(q = p) /\ valuation_lies_over qb (v,m) q /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
        ==> ring_matrix_det k (r f) = ring_of_num k q /\
            (noetherian_ring a
             ==> ring_matrix_det a (rho f) = ring_of_num a q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pp"; "resa"; "ty"; "pq"; "qp"; "pl0"; "fr"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "ty" (mlxb_label_conjuncts
    ["ad"; "lf"; "un"; "dc"; "rest"] o GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "ad" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN `ring_homomorphism (a:B ring,k:K ring) pa` (LABEL_TAC "hpa")
  THENL
   [USE_THEN "resa" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  USE_THEN "resa" (LABEL_TAC "fk" o MATCH_MP RESIDUE_MAP_FIELD) THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier
      (galois_group (subfield_generated (qb:A ring) {},qb) I)`
  (LABEL_TAC "fin") THENL
   [USE_THEN "fr" (ACCEPT_TAC o MATCH_MP MLRF_FROBENIUS_IN_GALOIS_GROUP);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?z. z IN ring_carrier (qb:A ring) /\ ring_order qb z = p EXP n`
  (LABEL_TAC "roots") THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP n`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "lf" (fun th -> SUBST1_TAC(SYM(MATCH_MP th (ASSUME
     `(f:A->A) IN group_carrier
        (galois_group (subfield_generated (qb:A ring) {},qb) I)`)))) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `{ring_0 (k:K ring)}`;
      `\g:A->A. ring_matrix_map (pa:B->K) ((rho:(A->A)->B^2^2) g)`;
      `p:num`; `q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]
     GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_IMP_LOCAL_RING; FIELD_IMP_NOETHERIAN_RING;
                 PROPER_IDEAL_0; FIELD_IMP_NONTRIVIAL_RING] THEN
    MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`a:B ring`; `ring_kernel (a:B ring,k:K ring) pa`] THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM;
                IN_SING] THEN
    SIMP_TAC[];
    DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS THEN
    MAP_EVERY EXISTS_TAC
     [`qb:A ring`; `ring_kernel (a:B ring,k:K ring) pa`; `p:num`;
      `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "resa" (ACCEPT_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING);
      USE_THEN "resa" (ACCEPT_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL o
        MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL)]]);;

let ML_LIFT_TYPE_DET_INERTIA = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho q v m s.
        qbar_setting qb /\ prime p /\ residue_map (a,k) pa /\
        noetherian_ring a /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho /\
        prime q /\ ~(q = p) /\ valuation_lies_over qb (v,m) q /\
        s IN group_carrier
              (inertia_group (subfield_generated qb {},qb) I
                 (subring_generated qb v) m)
        ==> ring_matrix_det a (rho s) = ring_1 a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pp"; "resa"; "noe"; "ty"; "pq"; "qp"; "pl0"; "sin"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "ty" (mlxb_label_conjuncts
    ["ad"; "lf"; "un"; "dc"; "rest"] o GEN_REWRITE_RULE I [ml_lift_type]) THEN
  MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_INERTIA THEN
  MAP_EVERY EXISTS_TAC
   [`qb:A ring`; `ring_kernel (a:B ring,k:K ring) pa`; `p:num`; `q:num`;
    `v:A->bool`; `m:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "resa" (ACCEPT_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING);
    USE_THEN "resa" (ACCEPT_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL o
      MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL)]);;

(* ------------------------------------------------------------------------- *)
(* A lift of a type is a homomorphism into GL_2 that reduces to r; its       *)
(* traces reduce to the traces of r.                                         *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_HOMOMORPHISM = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho.
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho
        ==> group_homomorphism
             (galois_group (subfield_generated qb {},qb) I,
              general_linear_group a) rho /\
            (!g. g IN group_carrier
                        (galois_group (subfield_generated qb {},qb) I)
                 ==> ring_matrix a (rho g)) /\
            (!g. g IN group_carrier
                        (galois_group (subfield_generated qb {},qb) I)
                 ==> ring_matrix_map pa (rho g) = r g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["ad"; "lf"; "rest"] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "ad" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "hr" ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    USE_THEN "lf" ACCEPT_TAC]);;

let ML_LIFT_TYPE_RESIDUAL_TRACE = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho.
        ring_homomorphism (a,k) pa /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho
        ==> !g. g IN group_carrier
                       (galois_group (subfield_generated qb {},qb) I)
                ==> pa (ring_matrix_trace a (rho g)) =
                    ring_matrix_trace k (r g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hpa")
   (mlxb_label_conjuncts ["hr"; "mat"; "lf"] o
    MATCH_MP ML_LIFT_TYPE_HOMOMORPHISM)) THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  USE_THEN "lf" (fun th -> SUBST1_TAC(SYM(MATCH_MP th (ASSUME
   `(g:A->A) IN group_carrier
      (galois_group (subfield_generated (qb:A ring) {},qb) I)`)))) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_TRACE_MAP THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* THE INERTIA GROUP AT A PLACE OVER q WITH ITS TAME RELATIONS.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Over an algebraic closure of Q, at a place (v,m) over a prime q, with a   *)
(* Frobenius element f and a prime p other than q: the inertia group is a    *)
(* subgroup of the Galois group; f s f^-1 s^-q is a p^i-th power in it for   *)
(* every s in it and every i; and it has elements gm n that generate it      *)
(* modulo p^(n+1)-th powers (QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ_SUBRING and  *)
(* QBAR_INERTIA_TAME_GENERATOR_POW_SUBRING of FLT/tamepowers.ml).            *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_TAME_DATA = prove
 (`!(qb:A ring) p q v m f.
        qbar_setting qb /\ prime p /\ prime q /\ ~(q = p) /\
        valuation_lies_over qb (v,m) q /\
        f IN group_carrier
               (decomposition_group(subfield_generated qb {},qb) I
                  (m INTER ring_carrier(ring_of_integers qb))) /\
        (!x. x IN ring_carrier(ring_of_integers qb)
             ==> ring_sub qb (f x) (ring_pow qb x q) IN m)
        ==> ?gm.
             group_carrier
               (inertia_group (subfield_generated qb {},qb) I
                  (subring_generated qb v) m) subgroup_of
             galois_group (subfield_generated qb {},qb) I /\
             f IN group_carrier
                    (galois_group (subfield_generated qb {},qb) I) /\
             (!n. gm n IN
                  group_carrier
                    (inertia_group (subfield_generated qb {},qb) I
                       (subring_generated qb v) m)) /\
             (!i s. s IN group_carrier
                           (inertia_group (subfield_generated qb {},qb) I
                              (subring_generated qb v) m)
                    ==> ?w. w IN group_carrier
                                   (inertia_group
                                      (subfield_generated qb {},qb) I
                                      (subring_generated qb v) m) /\
                            group_pow
                              (galois_group (subfield_generated qb {},qb) I)
                              w (p EXP i) =
                            group_mul
                              (galois_group (subfield_generated qb {},qb) I)
                              (group_mul
                                 (galois_group
                                    (subfield_generated qb {},qb) I)
                                 (group_mul
                                    (galois_group
                                       (subfield_generated qb {},qb) I) f s)
                                 (group_inv
                                    (galois_group
                                       (subfield_generated qb {},qb) I) f))
                              (group_inv
                                 (galois_group
                                    (subfield_generated qb {},qb) I)
                                 (group_pow
                                    (galois_group
                                       (subfield_generated qb {},qb) I)
                                    s q))) /\
             (!n s. s IN group_carrier
                           (inertia_group (subfield_generated qb {},qb) I
                              (subring_generated qb v) m)
                    ==> ?j x w.
                          x IN group_carrier
                                 (inertia_group
                                    (subfield_generated qb {},qb) I
                                    (subring_generated qb v) m) /\
                          w IN group_carrier
                                 (inertia_group
                                    (subfield_generated qb {},qb) I
                                    (subring_generated qb v) m) /\
                          s = group_mul
                                (galois_group
                                   (subfield_generated qb {},qb) I)
                                (group_mul
                                   (galois_group
                                      (subfield_generated qb {},qb) I)
                                   (group_pow
                                      (galois_group
                                         (subfield_generated qb {},qb) I)
                                      (gm n) j)
                                   (group_pow
                                      (galois_group
                                         (subfield_generated qb {},qb) I)
                                      x (p EXP (SUC n))))
                                (group_pow
                                   (galois_group
                                      (subfield_generated qb {},qb) I)
                                   w (p EXP (SUC n))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pp"; "pq"; "qp"; "pl0"; "fd"; "ff"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "qp" (LABEL_TAC "pneq" o GSYM) THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `p:num`]
   QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ_SUBRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "hdiv")] THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`]
    QBAR_INERTIA_TAME_GENERATOR_POW_SUBRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm0:num->A->A` (LABEL_TAC "hgen")) THEN
  EXISTS_TAC `\n. (gm0:num->A->A) (SUC n)` THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
    USE_THEN "fd" MP_TAC THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    GEN_TAC THEN
    USE_THEN "hgen" (ACCEPT_TAC o CONJUNCT1 o SPEC `SUC n`);
    USE_THEN "hdiv" ACCEPT_TAC;
    X_GEN_TAC `n:num` THEN
    USE_THEN "hgen" (ACCEPT_TAC o CONJUNCT2 o SPEC `SUC n`)]);;

(* ========================================================================= *)
(* COVERS OF THE TWO LEVELS.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A cover of a lower level (Th1,hT1,rhoT1) and an upper level               *)
(* (Th0,hT0,rhoT0): a finite local l-algebra R0 with residue map pR onto k,  *)
(* noetherian and complete, with a lift rhoR of the type ty, generated by    *)
(* the image of l and the traces of rhoR, and with homomorphisms th to Th1   *)
(* and u to Th0 over l that carry rhoR to conjugates of rhoT1 and of rhoT0.  *)
(* The trace algebra of rhoT0 and of a lift over a ring above Th1 is one     *)
(* (ML_RUNG_COVER_OF_PAIR).                                                  *)
(* ------------------------------------------------------------------------- *)

let ml_rung_cover = new_definition
 `ml_rung_cover (qb:A ring) (k:K ring,r:(A->A)->K^2^2) (p:num)
                (ty:(num->bool)#(num->bool)#(num->bool)#(num->K)#num)
                (l:L ring,pl:L->K)
                (Th1:C ring,hT1:L->C,rhoT1:(A->A)->C^2^2)
                (Th0:T ring,hT0:L->T,rhoT0:(A->A)->T^2^2)
                (R0:E ring,hR:L->E,pR:E->K) (rhoR:(A->A)->E^2^2)
                (th:E->C) (u:E->T) <=>
        residue_map (R0,k) pR /\ finite_algebra (l,R0) hR /\
        (!c. c IN ring_carrier l ==> pR (hR c) = pl c) /\
        noetherian_ring R0 /\
        adically_complete R0 (ring_kernel (R0,k) pR) /\
        ml_lift_type qb (k,r) p ty (R0,pR) rhoR /\
        ring_carrier
         (subring_generated R0
           (IMAGE hR (ring_carrier l) UNION
            {ring_matrix_trace R0 (rhoR g) |
             g IN group_carrier
                    (galois_group (subfield_generated qb {},qb) I)})) =
        ring_carrier R0 /\
        ring_homomorphism (R0,Th1) th /\
        (!c. c IN ring_carrier l ==> th (hR c) = hT1 c) /\
        galois_rep_equiv (subfield_generated qb {},qb) I Th1 rhoT1
          (\s. ring_matrix_map th (rhoR s)) /\
        ring_homomorphism (R0,Th0) u /\
        (!c. c IN ring_carrier l ==> u (hR c) = hT0 c) /\
        galois_rep_equiv (subfield_generated qb {},qb) I Th0 rhoT0
          (\s. ring_matrix_map u (rhoR s))`;;

(* ------------------------------------------------------------------------- *)
(* If a ring homomorphism f carries a representation rho to a conjugate of   *)
(* rho', it carries the traces of rho to the traces of rho'.                 *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_EQUIV_TRACE_MAP = prove
 (`!(k0:A ring) (k1:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (rho:(B->B)->R^N^N) (rho':(B->B)->S^N^N).
        ring_homomorphism (a,b) f /\
        group_homomorphism (galois_group(k0,k1) h,general_linear_group a)
          rho /\
        group_homomorphism (galois_group(k0,k1) h,general_linear_group b)
          rho' /\
        galois_rep_equiv (k0,k1) h b rho' (\s. ring_matrix_map f (rho s))
        ==> !g. g IN group_carrier(galois_group(k0,k1) h)
                ==> f (ring_matrix_trace a (rho g)) =
                    ring_matrix_trace b (rho' g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["hf"; "hr"; "hr'"; "eqv"]) THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `k1:B ring`; `h:A->B`; `b:S ring`; `rho':(B->B)->S^N^N`;
    `\s:B->B. ring_matrix_map (f:R->S) ((rho:(B->B)->R^N^N) s)`; `g:B->B`]
   GALOIS_REP_EQUIV_CHARPOLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_TRACE_MAP THEN
  USE_THEN "hf" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
  EXISTS_TAC `galois_group(k0:A ring,k1:B ring) h` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tools. The clauses of the blocks of a change of level as assumptions with *)
(* fixed labels: the frame, the coefficient ring, the lower level (datum and *)
(* the first four clauses of the point), the upper level, a cover. The       *)
(* clauses of the pairings stay folded: they are read by rewriting where     *)
(* they are needed.                                                          *)
(* ------------------------------------------------------------------------- *)

let mlrc_first (n:int) (ls:string list) : thm_tactic =
  fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
                      (zip ls (fst(chop_list n (CONJUNCTS th))));;

let mlrc_frame_tac : thm_tactic =
  mlxb_label_conjuncts
   ["qs"; "pp"; "pn2"; "fk"; "fink"; "chk"; "res"; "irr"; "odd"];;

let mlrc_coeff_tac : thm_tactic =
  fun th ->
    mlxb_label_conjuncts ["resl"; "noe"; "cpl"; "pid"; "nfl"] th THEN
    USE_THEN "resl" (LABEL_TAC "locl" o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING)
    THEN
    USE_THEN "resl" (LABEL_TAC "maxl" o MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL)
    THEN
    USE_THEN "resl" (LABEL_TAC "hpl" o CONJUNCT1 o CONJUNCT1 o
      REWRITE_RULE[residue_map; ring_epimorphism]);;

let mlrc_lower_tac : thm_tactic =
  fun th ->
    CONJUNCTS_THEN2 (LABEL_TAC "d1") (LABEL_TAC "pr1") th THEN
    USE_THEN "d1" (mlxb_label_conjuncts
      ["resT1"; "hhT1"; "vT1"; "finT1"; "tT1"; "frs1"; "genT1"; "mod1";
       "nz1"; "basl1"] o
      REWRITE_RULE[ETA_AX] o GEN_REWRITE_RULE I [ml_hecke_datum]) THEN
    USE_THEN "pr1" (mlrc_first 4 ["hpi1"; "spi1"; "rpi1"; "cong1"] o
      GEN_REWRITE_RULE I [ml_hecke_pairing]) THEN
    USE_THEN "tT1" (mlxb_label_conjuncts ["hr1"; "mat1"; "lf1"] o
      MATCH_MP ML_LIFT_TYPE_HOMOMORPHISM);;

let mlrc_upper_tac : thm_tactic =
  fun th ->
    CONJUNCTS_THEN2 (LABEL_TAC "d0") (LABEL_TAC "pt0") th THEN
    USE_THEN "d0" (mlxb_label_conjuncts
      ["resT0"; "hhT0"; "vT0"; "finT0"; "tT0"; "frs0"; "genT0"; "mod0";
       "nz0"; "basl0"] o
      REWRITE_RULE[ETA_AX] o GEN_REWRITE_RULE I [ml_hecke_datum]) THEN
    USE_THEN "pt0" (mlrc_first 4 ["hpi0"; "spi0"; "rpi0"; "cong0"] o
      GEN_REWRITE_RULE I [ml_hecke_point]) THEN
    USE_THEN "tT0" (mlxb_label_conjuncts ["hr0"; "mat0"; "lf0"] o
      MATCH_MP ML_LIFT_TYPE_HOMOMORPHISM);;

let mlrc_cover_tac : thm_tactic =
  fun th ->
    (mlxb_label_conjuncts
      ["resR"; "faR"; "vR"; "noeR"; "cplR"; "tyR"; "genR"; "hth"; "vth";
       "eqth"; "hu"; "vu"; "equ"] o GEN_REWRITE_RULE I [ml_rung_cover]) th
    THEN
    USE_THEN "tyR" (mlxb_label_conjuncts ["hrR"; "matR"; "lfR"] o
      MATCH_MP ML_LIFT_TYPE_HOMOMORPHISM) THEN
    USE_THEN "faR" (LABEL_TAC "hhR" o CONJUNCT1 o
      GEN_REWRITE_RULE I [finite_algebra]) THEN
    USE_THEN "resR" (LABEL_TAC "hpR" o CONJUNCT1 o CONJUNCT1 o
      REWRITE_RULE[residue_map; ring_epimorphism]);;

(* the traces of th at a cover: from the labels hth, hrR, hr1, eqth *)
let mlrc_trth_tac : tactic =
  USE_THEN "hth" (fun a -> USE_THEN "hrR" (fun b -> USE_THEN "hr1" (fun c ->
    USE_THEN "eqth" (fun d ->
      LABEL_TAC "trth"
       (MATCH_MP GALOIS_REP_EQUIV_TRACE_MAP (CONJ a (CONJ b (CONJ c d))))))));;

(* the traces of u at a cover: from the labels hu, hrR, hr0, equ *)
let mlrc_tru_tac : tactic =
  USE_THEN "hu" (fun a -> USE_THEN "hrR" (fun b -> USE_THEN "hr0" (fun c ->
    USE_THEN "equ" (fun d ->
      LABEL_TAC "tru"
       (MATCH_MP GALOIS_REP_EQUIV_TRACE_MAP (CONJ a (CONJ b (CONJ c d))))))));;

(* ------------------------------------------------------------------------- *)
(* THE COVER MADE OF A PAIR. Let rhoT0 be a lift of the type over the finite *)
(* local l-algebra Th0, and rho2 a lift of the same type over a finite local *)
(* l-algebra b2 with a homomorphism th2 of b2 to Th1 over l that carries     *)
(* rho2 to a conjugate of rhoT1. Then the trace algebra of the two lifts     *)
(* with its lift (ML_LIFT_TYPE_PAIR_LINES), its first projection and th2     *)
(* after its second projection is a cover.                                   *)
(* ------------------------------------------------------------------------- *)

let ML_RUNG_COVER_OF_PAIR = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin0 ins0 lin0 zl0 cp0
    (l:L ring) pl (Th1:C ring) hT1 rhoT1 (Th0:T ring) hT0 pT0 rhoT0
    (b2:U ring) h2 p2 rho2 th2.
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        residue_map (l,k) pl /\ noetherian_ring l /\
        adically_complete l (ring_kernel (l,k) pl) /\
        (!t. t IN lin0
             ==> prime t /\
                 !v m f. valuation_lies_over qb (v,m) t /\
                         is_frobenius_at (subfield_generated qb {},qb) I
                           (v,m) t f
                         ==> ~(ring_matrix_det k (r f) =
                               ring_mul k (zl0 t) (zl0 t))) /\
        (cp0 = 0 \/ cp0 = 1 \/ cp0 = 2) /\
        residue_map (Th0,k) pT0 /\ finite_algebra (l,Th0) hT0 /\
        (!c. c IN ring_carrier l ==> pT0 (hT0 c) = pl c) /\
        ml_lift_type qb (k,r) p (Smin0,ins0,lin0,zl0,cp0) (Th0,pT0) rhoT0 /\
        residue_map (b2,k) p2 /\ finite_algebra (l,b2) h2 /\
        (!c. c IN ring_carrier l ==> p2 (h2 c) = pl c) /\
        ml_lift_type qb (k,r) p (Smin0,ins0,lin0,zl0,cp0) (b2,p2) rho2 /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group Th1) rhoT1 /\
        ring_homomorphism (b2,Th1) th2 /\
        (!c. c IN ring_carrier l ==> th2 (h2 c) = hT1 c) /\
        galois_rep_equiv (subfield_generated qb {},qb) I Th1 rhoT1
          (\s. ring_matrix_map th2 (rho2 s))
        ==> ?rho. ml_rung_cover qb (k,r) p (Smin0,ins0,lin0,zl0,cp0) (l,pl)
                    (Th1,hT1,rhoT1) (Th0,hT0,rhoT0)
                    (trace_pair_algebra l
                       (galois_group (subfield_generated qb {},qb) I)
                       (Th0,hT0,rhoT0) (b2,h2,rho2),
                     (\c. hT0 c,h2 c),pT0 o FST)
                    rho (th2 o SND) FST /\
                  galois_rep_equiv (subfield_generated qb {},qb) I b2 rho2
                    (\s. ring_matrix_map SND (rho s)) /\
                  !g. g IN group_carrier
                             (galois_group (subfield_generated qb {},qb) I)
                      ==> ring_matrix_trace
                           (trace_pair_algebra l
                              (galois_group (subfield_generated qb {},qb) I)
                              (Th0,hT0,rhoT0) (b2,h2,rho2)) (rho g) =
                          (ring_matrix_trace Th0 (rhoT0 g),
                           ring_matrix_trace b2 (rho2 g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "resl"; "noe"; "cpl"; "lines"; "cpc"; "res0"; "fa0"; "v0";
    "t0"; "res2"; "fa2"; "v2"; "t2"; "hr1"; "hth2"; "vth2"; "eq2"]) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin0:num->bool`;
    `ins0:num->bool`; `lin0:num->bool`; `zl0:num->K`; `cp0:num`;
    `l:L ring`; `pl:L->K`; `Th0:T ring`; `hT0:L->T`; `pT0:T->K`;
    `rhoT0:(A->A)->T^2^2`; `b2:U ring`; `h2:L->U`; `p2:U->K`;
    `rho2:(A->A)->U^2^2`] ML_LIFT_TYPE_PAIR_LINES) THEN
  ANTS_TAC THENL
   [USE_THEN "frame" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:(A->A)->(T#U)^2^2`
   (mlxb_label_conjuncts ["tr"; "eqa"; "eqb"; "trr"])) THEN
  EXISTS_TAC `rho:(A->A)->(T#U)^2^2` THEN
  SUBGOAL_THEN
   `ring_homomorphism (Th0:T ring,k:K ring) pT0 /\
    ring_homomorphism (b2:U ring,k) p2`
  (CONJUNCTS_THEN2 (LABEL_TAC "hp0") (LABEL_TAC "hp2")) THENL
   [USE_THEN "res0" MP_TAC THEN USE_THEN "res2" MP_TAC THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group (subfield_generated (qb:A ring) {},qb) I)
        ==> (pT0:T->K) (ring_matrix_trace Th0 ((rhoT0:(A->A)->T^2^2) g)) =
            (p2:U->K) (ring_matrix_trace b2 ((rho2:(A->A)->U^2^2) g))`
  (LABEL_TAC "trq") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin0:num->bool`;
      `ins0:num->bool`; `lin0:num->bool`; `zl0:num->K`; `cp0:num`;
      `Th0:T ring`; `pT0:T->K`; `rhoT0:(A->A)->T^2^2`]
     ML_LIFT_TYPE_RESIDUAL_TRACE) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin0:num->bool`;
      `ins0:num->bool`; `lin0:num->bool`; `zl0:num->K`; `cp0:num`;
      `b2:U ring`; `p2:U->K`; `rho2:(A->A)->U^2^2`]
     ML_LIFT_TYPE_RESIDUAL_TRACE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 -> ASM_SIMP_TAC[th1; th2]));
    ALL_TAC] THEN
  USE_THEN "t2" (mlxb_label_conjuncts ["hr2"; "mat2"; "lf2"] o
    MATCH_MP ML_LIFT_TYPE_HOMOMORPHISM) THEN
  USE_THEN "tr" (mlxb_label_conjuncts ["hrP"; "matP"; "lfP"] o
    MATCH_MP ML_LIFT_TYPE_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `k:K ring`; `pl:L->K`; `Th0:T ring`; `hT0:L->T`; `pT0:T->K`;
    `rhoT0:(A->A)->T^2^2`; `b2:U ring`; `h2:L->U`; `p2:U->K`;
    `rho2:(A->A)->U^2^2`] TRACE_PAIR_ALGEBRA_RING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `Th0:T ring`; `hT0:L->T`; `rhoT0:(A->A)->T^2^2`; `b2:U ring`;
    `h2:L->U`; `rho2:(A->A)->U^2^2`] TRACE_PAIR_ALGEBRA_PROJECTIONS) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `Th0:T ring`; `hT0:L->T`; `rhoT0:(A->A)->T^2^2`; `b2:U ring`;
    `h2:L->U`; `rho2:(A->A)->U^2^2`; `rho:(A->A)->(T#U)^2^2`]
   TRACE_PAIR_ALGEBRA_GENERATED) THEN
  ANTS_TAC THENL [USE_THEN "trr" ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `RP = trace_pair_algebra (l:L ring)
           (galois_group (subfield_generated (qb:A ring) {},qb) I)
           (Th0:T ring,hT0:L->T,rhoT0:(A->A)->T^2^2)
           (b2:U ring,h2:L->U,rho2:(A->A)->U^2^2)` THEN
  DISCH_THEN(LABEL_TAC "genn") THEN
  DISCH_THEN(fun th -> LABEL_TAC "hf1" (CONJUNCT1 th) THEN
                       LABEL_TAC "hf2" (CONJUNCT1(CONJUNCT2 th))) THEN
  DISCH_THEN(mlxb_label_conjuncts ["pcar"; "pfa"; "pna"; "pres"; "pcpl"]) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[ml_rung_cover] THEN
  ASM_REWRITE_TAC[o_THM; FST; SND] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `b2:U ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_EQUIV_TRANS THEN
  EXISTS_TAC
   `\s:A->A. ring_matrix_map (th2:U->C) ((rho2:(A->A)->U^2^2) s)` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "hr1" ACCEPT_TAC; USE_THEN "eq2" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_EQUIV_TRANS THEN
  EXISTS_TAC
   `\s:A->A. ring_matrix_map (th2:U->C)
               (ring_matrix_map (SND:T#U->U)
                  ((rho:(A->A)->(T#U)^2^2) s))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `b2:U ring` THEN ASM_REWRITE_TAC[ETA_AX];
    MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `b2:U ring`; `Th1:C ring`; `th2:U->C`; `rho2:(A->A)->U^2^2`;
      `\s:A->A. ring_matrix_map (SND:T#U->U) ((rho:(A->A)->(T#U)^2^2) s)`]
     GALOIS_REP_EQUIV_BASE_CHANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN DISCH_THEN ACCEPT_TAC;
    MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `RP:(T#U) ring`; `b2:U ring`; `Th1:C ring`; `SND:T#U->U`;
      `th2:U->C`; `rho:(A->A)->(T#U)^2^2`]
     GALOIS_REP_EQUIV_BASE_CHANGE_COMPOSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The two points agree on a cover: both composites are homomorphisms to l   *)
(* that are the identity on l and that carry the trace of rhoR at g to the   *)
(* common trace of the two points at g; the cover is generated by the image  *)
(* of l and these traces.                                                    *)
(* ------------------------------------------------------------------------- *)

let ML_RUNG_COVER_POINTS_EQ = prove
 (`!B0 B1 Fr0 Fr1 Mo0 Mo1 R0 Smin0 Smin1 Th0 Th1 cp0 cp1 eT0 eT1 hR hT0 hT1
  ins0 ins1 k l lin0 lin1 p pR pT0 pT1 piT0 piT1 pl qb r rhoR rhoT0 rhoT1
  th u zl0 zl1.
    (ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin1,ins1,lin1,zl1,cp1) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(pT1:C->K)) (rhoT1:(A->A)->C^2^2) Fr1
        ((Mo1:Y group),(eT1:C->Y->Y)) /\
     ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) (B1:Y->Y->L) piT1) /\
    (ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin0,ins0,lin0,zl0,cp0) ((l:L ring),(pl:L->K))
        ((Th0:T ring),(hT0:L->T),(pT0:T->K)) (rhoT0:(A->A)->T^2^2) Fr0
        ((Mo0:X group),(eT0:T->X->X)) /\
     ml_hecke_point k (l,pl) (Th0,hT0,pT0) (Mo0,eT0) (B0:X->X->L) piT0) /\
    (!gg. gg IN group_carrier
                 (galois_group (subfield_generated (qb:A ring) {},qb) I)
          ==> ring_matrix_trace (l:L ring)
                (ring_matrix_map (piT0:T->L) ((rhoT0:(A->A)->T^2^2) gg)) =
              ring_matrix_trace l
                (ring_matrix_map (piT1:C->L) ((rhoT1:(A->A)->C^2^2) gg))) /\
    (ml_rung_cover (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin0,ins0,lin0,zl0,cp0) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(rhoT1:(A->A)->C^2^2))
        ((Th0:T ring),(hT0:L->T),(rhoT0:(A->A)->T^2^2))
        ((R0:E ring),(hR:L->E),(pR:E->K)) (rhoR:(A->A)->E^2^2)
        (th:E->C) (u:E->T))
    ==> !y. y IN ring_carrier R0 ==> piT1 (th y) = piT0 (u y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["lower"; "upper"; "traces"; "cov"]) THEN
  USE_THEN "lower" mlrc_lower_tac THEN USE_THEN "upper" mlrc_upper_tac THEN
  USE_THEN "cov" mlrc_cover_tac THEN mlrc_trth_tac THEN mlrc_tru_tac THEN
  MP_TAC(ISPECL
   [`R0:E ring`; `l:L ring`;
    `IMAGE (hR:L->E) (ring_carrier l) UNION
     {ring_matrix_trace R0 ((rhoR:(A->A)->E^2^2) g) |
      g IN group_carrier
             (galois_group (subfield_generated (qb:A ring) {},qb) I)}`;
    `(piT1:C->L) o (th:E->C)`; `(piT0:T->L) o (u:E->T)`]
   RING_HOMOMORPHISMS_EQ_OF_GENERATORS) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `Th1:C ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `Th0:T ring` THEN
    ASM_REWRITE_TAC[];
    USE_THEN "genR" ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:E` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN MP_TAC)) THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:L`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "gin") SUBST1_TAC)) THEN
  USE_THEN "gin" (fun gin ->
    USE_THEN "trth" (fun th -> REWRITE_TAC[MATCH_MP th gin]) THEN
    USE_THEN "tru" (fun th -> REWRITE_TAC[MATCH_MP th gin])) THEN
  MP_TAC(ISPECL
   [`Th1:C ring`; `l:L ring`; `piT1:C->L`; `(rhoT1:(A->A)->C^2^2) g`]
   RING_MATRIX_TRACE_MAP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`Th0:T ring`; `l:L ring`; `piT0:T->L`; `(rhoT0:(A->A)->T^2^2) g`]
   RING_MATRIX_TRACE_MAP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "traces" MATCH_MP_TAC THEN
  USE_THEN "gin" ACCEPT_TAC);;

(* ========================================================================= *)
(* THE LOWER LEVEL.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* At a lower level that is free and a complete intersection, the cotangent  *)
(* module of the Hecke ring at its point has finite length, and the rank of  *)
(* the eigenspace times that length is the length of the congruence module   *)
(* (LENGTH_COTANGENT_MUL_EQ_LENGTH_QUOTIENT_OF_FREE of FLT/numcrit.ml        *)
(* at the Hecke ring itself with the identity).                              *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG_LOWER = prove
 (`!B1 Fr1 Mo1 Smin1 Th1 cp1 eT1 hT1 ins1 k l lin1 p pT1 piT1 pl qb r rhoT1
  zl1.
    (residue_map ((l:L ring),(k:K ring)) (pl:L->K) /\ noetherian_ring l /\
     adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
    (ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin1,ins1,lin1,zl1,cp1) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(pT1:C->K)) (rhoT1:(A->A)->C^2^2) Fr1
        ((Mo1:Y group),(eT1:C->Y->Y)) /\
     ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) (B1:Y->Y->L) piT1) /\
    ((?b. FINITE b /\ module_basis (Th1:C ring) ((Mo1:Y group),eT1) b) /\
     ml_ci_over (l:L ring) (Th1,(hT1:L->C)))
    ==> finite_length_module l (cotangent_module l (Th1,hT1) piT1) /\
        module_dimension l
          (subgroup_generated Mo1
             {x | x IN group_carrier Mo1 /\
                  !a. a IN ring_kernel(Th1,l) piT1
                      ==> eT1 a x = group_id Mo1},
           \c. eT1 (hT1 c)) *
        module_length l (cotangent_module l (Th1,hT1) piT1) =
        module_length l
          (quotient_module (Mo1,\c. eT1 (hT1 c))
             (group_setmul Mo1
                {x | x IN group_carrier Mo1 /\
                     !a. a IN ring_kernel(Th1,l) piT1
                         ==> eT1 a x = group_id Mo1}
                {x | x IN group_carrier Mo1 /\
                     !a. a IN {a | a IN ring_carrier Th1 /\
                                   !b. b IN ring_kernel(Th1,l) piT1
                                       ==> ring_mul Th1 a b =
                                           ring_0 Th1}
                         ==> eT1 a x = group_id Mo1}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["coeff"; "lower"; "free1"]) THEN
  USE_THEN "coeff" mlrc_coeff_tac THEN USE_THEN "lower" mlrc_lower_tac THEN
  USE_THEN "free1" (CONJUNCTS_THEN2 (LABEL_TAC "bas1")
    (LABEL_TAC "ci1" o GEN_REWRITE_RULE I [ml_ci_over])) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `ring_kernel (l:L ring,k:K ring) pl`; `Th1:C ring`;
    `hT1:L->C`; `piT1:C->L`; `Th1:C ring`; `hT1:L->C`; `piT1:C->L`;
    `\x:C. x`; `Mo1:Y group`; `eT1:C->Y->Y`]
   LENGTH_COTANGENT_MUL_EQ_LENGTH_QUOTIENT_OF_FREE) THEN
  REWRITE_TAC[algebra_module; ETA_AX] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_ISOMORPHISM_ID]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism f of an l-algebra R0 to a ring Th that is generated by the *)
(* image of l and the traces of a representation rhoT at a set Fr of         *)
(* elements of a group is onto, when it is a homomorphism over l and carries *)
(* the traces of a representation rhoR over R0 to the traces of rhoT.        *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_ONTO_OF_TRACES = prove
 (`!(l:L ring) (R0:E ring) (hR:L->E) (rhoR:H->E^2^2) (Th:T ring) (hT:L->T)
    (rhoT:H->T^2^2) (Fr:H->bool) (G:H group) (f:E->T).
        ring_homomorphism (l,R0) hR /\ ring_homomorphism (R0,Th) f /\
        (!c. c IN ring_carrier l ==> f (hR c) = hT c) /\
        Fr SUBSET group_carrier G /\
        (!g. g IN group_carrier G ==> ring_matrix Th (rhoT g)) /\
        (!g. g IN group_carrier G
             ==> f (ring_matrix_trace R0 (rhoR g)) =
                 ring_matrix_trace Th (rhoT g)) /\
        ring_carrier
         (subring_generated Th
           (IMAGE hT (ring_carrier l) UNION
            {ring_add Th ((rhoT gg)$1$1) ((rhoT gg)$2$2) | gg IN Fr})) =
        ring_carrier Th
        ==> IMAGE f (ring_carrier R0) = ring_carrier Th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["hhR"; "hf"; "vf"; "frs"; "mat"; "trf"; "gen"]) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_ONTO_OF_GENERATORS THEN
  EXISTS_TAC
   `IMAGE (hT:L->T) (ring_carrier l) UNION
    {ring_add Th (((rhoT:H->T^2^2) gg)$1$1) ((rhoT gg)$2$2) | gg IN Fr}` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC;
              IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:L` THEN DISCH_TAC THEN EXISTS_TAC `(hR:L->E) c` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `gg:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(gg:H) IN group_carrier G` (LABEL_TAC "gin") THENL
     [USE_THEN "frs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_matrix_trace R0 ((rhoR:H->E^2^2) gg)` THEN
    REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER] THEN
    USE_THEN "gin" (fun gin ->
      USE_THEN "trf" (fun th -> REWRITE_TAC[MATCH_MP th gin]) THEN
      USE_THEN "mat" (fun th ->
        MP_TAC(MATCH_MP RING_MATRIX_TRACE_DET_2 (MATCH_MP th gin)))) THEN
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* A COVER AND THE INEQUALITIES OF LENGTHS.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* At a cover of a lower level that is free and a complete intersection: the *)
(* hypotheses on the rings of the inequalities of lengths                    *)
(* LENGTH_COTANGENT_LE_ADD_INSERT_REP, _LINE_REP and _ORDINARY_LINE_REP, in  *)
(* their words (the ring is the cover, its target the lower Hecke ring with  *)
(* its point, the group the whole Galois group with rhoR), the residue       *)
(* characteristic, and the finite length of the lower cotangent module. The  *)
(* map th is onto: its image holds l and the traces that generate Th1.       *)
(* ------------------------------------------------------------------------- *)

let ML_RUNG_COVER_FRAME = prove
 (`!B1 Fr1 Mo1 R0 Smin0 Smin1 Th0 Th1 cp0 cp1 eT1 hR hT0 hT1 ins0 ins1 k l
  lin0 lin1 p pR pT1 piT1 pl qb r rhoR rhoT0 rhoT1 th u zl0 zl1.
    (qbar_setting (qb:A ring) /\ prime p /\ ~(p = 2) /\
     field (k:K ring) /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     residual_galois_rep (subfield_generated qb {},qb) I k
       (r:(A->A)->K^2^2) /\
     galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k r /\
     galois_rep_odd (subfield_generated qb {},qb) I k r) /\
    (residue_map ((l:L ring),(k:K ring)) (pl:L->K) /\ noetherian_ring l /\
     adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
    (ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin1,ins1,lin1,zl1,cp1) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(pT1:C->K)) (rhoT1:(A->A)->C^2^2) Fr1
        ((Mo1:Y group),(eT1:C->Y->Y)) /\
     ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) (B1:Y->Y->L) piT1) /\
    ((?b. FINITE b /\ module_basis (Th1:C ring) ((Mo1:Y group),eT1) b) /\
     ml_ci_over (l:L ring) (Th1,(hT1:L->C))) /\
    (ml_rung_cover (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin0,ins0,lin0,zl0,cp0) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(rhoT1:(A->A)->C^2^2))
        ((Th0:T ring),(hT0:L->T),(rhoT0:(A->A)->T^2^2))
        ((R0:E ring),(hR:L->E),(pR:E->K)) (rhoR:(A->A)->E^2^2)
        (th:E->C) (u:E->T))
    ==> PID l /\ local_ring l /\ ~field l /\
        maximal_ideal l (ring_kernel (l,k) pl) /\
        noetherian_ring R0 /\ ring_homomorphism (l,R0) hR /\
        ring_homomorphism (l,Th1) hT1 /\
        ring_homomorphism (R0,Th1) th /\
        IMAGE th (ring_carrier R0) = ring_carrier Th1 /\
        (!c. c IN ring_carrier l ==> th (hR c) = hT1 c) /\
        ring_homomorphism (Th1,l) piT1 /\
        (!c. c IN ring_carrier l ==> piT1 (hT1 c) = c) /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group R0) rhoR /\
        ring_of_num l p IN ring_kernel (l,k) pl /\
        finite_length_module l (cotangent_module l (Th1,hT1) piT1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "lower"; "free1"; "cov"]) THEN
  USE_THEN "frame" mlrc_frame_tac THEN USE_THEN "coeff" mlrc_coeff_tac THEN
  USE_THEN "lower" mlrc_lower_tac THEN USE_THEN "cov" mlrc_cover_tac THEN
  mlrc_trth_tac THEN
  USE_THEN "coeff" (fun c -> USE_THEN "lower" (fun lo ->
    USE_THEN "free1" (fun f -> LABEL_TAC "fin1"
      (CONJUNCT1(MATCH_MP ML_RT_RUNG_LOWER (CONJ c (CONJ lo f))))))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC(ISPECL
     [`l:L ring`; `R0:E ring`; `hR:L->E`; `rhoR:(A->A)->E^2^2`;
      `Th1:C ring`; `hT1:L->C`; `rhoT1:(A->A)->C^2^2`; `Fr1:(A->A)->bool`;
      `galois_group (subfield_generated (qb:A ring) {},qb) I`; `th:E->C`]
     RING_HOMOMORPHISM_ONTO_OF_TRACES) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    USE_THEN "hpl" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    USE_THEN "chk" (fun th -> REWRITE_TAC[SYM th; RING_OF_NUM_CHAR])]);;

(* ------------------------------------------------------------------------- *)
(* A POINT OF A COVER IN THE DUAL NUMBERS. Let ps be a homomorphism of a     *)
(* cover into the dual numbers D over l / m^(n+1) whose first component is   *)
(* the lower point after th, modulo m^(n+1), and whose second component      *)
(* vanishes on the image of l. Then ps is a homomorphism of l-algebras over  *)
(* the residue maps (the cover is generated by the image of l and the traces *)
(* of rhoR), so the lift along ps has the upper type over D                  *)
(* (ML_LIFT_TYPE_BASE_CHANGE). If that lift has the lower type, the          *)
(* universality at the lower level gives a homomorphism x of Th1 to D over l *)
(* with the same traces; then ps = x o th on the cover, and ps kills the     *)
(* kernel of th.                                                             *)
(* ------------------------------------------------------------------------- *)

let ML_RUNG_COVER_POINT = prove
 (`!B1 Fr1 Mo1 R0 Smin0 Smin1 Th0 Th1 cp0 cp1 eT1 hR hT0 hT1 ins0 ins1 k l
  lin0 lin1 n p pR pT1 piT1 pl ps qb r rhoR rhoT0 rhoT1 th u zl0 zl1.
    (qbar_setting (qb:A ring) /\ prime p /\ ~(p = 2) /\
     field (k:K ring) /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     residual_galois_rep (subfield_generated qb {},qb) I k
       (r:(A->A)->K^2^2) /\
     galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k r /\
     galois_rep_odd (subfield_generated qb {},qb) I k r) /\
    (residue_map ((l:L ring),(k:K ring)) (pl:L->K) /\ noetherian_ring l /\
     adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
    (ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin1,ins1,lin1,zl1,cp1) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(pT1:C->K)) (rhoT1:(A->A)->C^2^2) Fr1
        ((Mo1:Y group),(eT1:C->Y->Y)) /\
     ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) (B1:Y->Y->L) piT1) /\
    (ml_rung_cover (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin0,ins0,lin0,zl0,cp0) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(rhoT1:(A->A)->C^2^2))
        ((Th0:T ring),(hT0:L->T),(rhoT0:(A->A)->T^2^2))
        ((R0:E ring),(hR:L->E),(pR:E->K)) (rhoR:(A->A)->E^2^2)
        (th:E->C) (u:E->T)) /\
    (ring_homomorphism
       ((R0:E ring),
        dual_numbers_ring
          (quotient_ring (l:L ring)
             (ideal_pow l (ring_kernel (l,(k:K ring)) (pl:L->K)) (SUC n))))
       ps /\
     (!y. y IN ring_carrier R0
          ==> FST(ps y) =
              ring_coset l (ideal_pow l (ring_kernel (l,k) pl) (SUC n))
                ((piT1:C->L) ((th:E->C) y))) /\
     (!c. c IN ring_carrier l
          ==> SND(ps((hR:L->E) c)) =
              ring_0 (quotient_ring l
                        (ideal_pow l (ring_kernel (l,k) pl) (SUC n)))))
    ==> residue_map
         (dual_numbers_ring
            (quotient_ring l
               (ideal_pow l (ring_kernel (l,k) pl) (SUC n))),k)
         (ring_quotient_lift l
            (ideal_pow l (ring_kernel (l,k) pl) (SUC n)) pl o FST) /\
        FINITE
         (ring_carrier
           (dual_numbers_ring
              (quotient_ring l
                 (ideal_pow l (ring_kernel (l,k) pl) (SUC n))))) /\
        ml_lift_type qb (k,r) p (Smin0,ins0,lin0,zl0,cp0)
          (dual_numbers_ring
             (quotient_ring l
                (ideal_pow l (ring_kernel (l,k) pl) (SUC n))),
           ring_quotient_lift l
             (ideal_pow l (ring_kernel (l,k) pl) (SUC n)) pl o FST)
          (\s. ring_matrix_map ps (rhoR s)) /\
        (ml_rt_universal qb (k,r) p (Smin1,ins1,lin1,zl1,cp1) (l,pl)
           (Th1,hT1) rhoT1 (:(L->bool)#(L->bool)) /\
         ml_lift_type qb (k,r) p (Smin1,ins1,lin1,zl1,cp1)
           (dual_numbers_ring
              (quotient_ring l
                 (ideal_pow l (ring_kernel (l,k) pl) (SUC n))),
            ring_quotient_lift l
              (ideal_pow l (ring_kernel (l,k) pl) (SUC n)) pl o FST)
           (\s. ring_matrix_map ps (rhoR s))
         ==> !y. y IN ring_carrier R0 /\ th y = ring_0 Th1
                 ==> ps y =
                     ring_0
                      (dual_numbers_ring
                         (quotient_ring l
                            (ideal_pow l (ring_kernel (l,k) pl)
                               (SUC n)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "lower"; "cov"; "hps"; "fps"; "sps"]) THEN
  USE_THEN "frame" mlrc_frame_tac THEN USE_THEN "coeff" mlrc_coeff_tac THEN
  USE_THEN "lower" mlrc_lower_tac THEN USE_THEN "cov" mlrc_cover_tac THEN
  mlrc_trth_tac THEN
  MP_TAC(ISPECL [`k:K ring`; `l:L ring`; `n:num`; `pl:L->K`]
    DUAL_NUMBERS_QUOTIENT_LOCAL_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `j = ideal_pow (l:L ring) (ring_kernel (l,k:K ring) pl) (SUC n)` THEN
  DISCH_THEN(mlxb_label_conjuncts ["resD"; "faD"; "finD"; "vq"]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (R0:E ring) ==> (pT1:C->K) ((th:E->C) y) = pR y`
  (LABEL_TAC "resth") THENL
   [MP_TAC(ISPECL
     [`R0:E ring`; `k:K ring`;
      `IMAGE (hR:L->E) (ring_carrier l) UNION
       {ring_matrix_trace R0 ((rhoR:(A->A)->E^2^2) g) |
        g IN group_carrier
               (galois_group (subfield_generated (qb:A ring) {},qb) I)}`;
      `(pT1:C->K) o (th:E->C)`; `pR:E->K`]
     RING_HOMOMORPHISMS_EQ_OF_GENERATORS) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `Th1:C ring` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "resT1" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
      USE_THEN "hpR" ACCEPT_TAC;
      USE_THEN "genR" ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:E` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN MP_TAC)) THENL
     [DISCH_THEN(X_CHOOSE_THEN `c:L`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "gin") SUBST1_TAC)) THEN
    USE_THEN "gin" (fun gin ->
      USE_THEN "trth" (fun th -> REWRITE_TAC[MATCH_MP th gin]) THEN
      USE_THEN "resT1" (fun rs -> USE_THEN "tT1" (fun ty ->
        REWRITE_TAC[MATCH_MP (MATCH_MP ML_LIFT_TYPE_RESIDUAL_TRACE
          (CONJ (CONJUNCT1(CONJUNCT1(REWRITE_RULE
                   [residue_map; ring_epimorphism] rs))) ty)) gin])) THEN
      USE_THEN "hpR" (fun hp -> USE_THEN "tyR" (fun ty ->
        REWRITE_TAC[MATCH_MP (MATCH_MP ML_LIFT_TYPE_RESIDUAL_TRACE
          (CONJ hp ty)) gin])));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier l
         ==> (ps:E->(L->bool)#(L->bool)) ((hR:L->E) c) =
             ring_coset l j c,ring_0 (quotient_ring l j)) /\
    (!y. y IN ring_carrier (R0:E ring)
         ==> ring_quotient_lift l j (pl:L->K) (FST(ps y)) = pR y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "psl") (LABEL_TAC "psres")) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(hR:L->E) c IN ring_carrier R0` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN
      REWRITE_TAC[PAIR_EQ] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `y:E` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(th:E->C) y IN ring_carrier Th1` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R0:E ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(piT1:C->L) ((th:E->C) y) IN ring_carrier l`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `Th1:C ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin0:num->bool`;
    `ins0:num->bool`; `lin0:num->bool`; `zl0:num->K`; `cp0:num`;
    `R0:E ring`; `pR:E->K`; `dual_numbers_ring (quotient_ring (l:L ring) j)`;
    `ring_quotient_lift (l:L ring) j (pl:L->K) o
     (FST:(L->bool)#(L->bool)->(L->bool))`;
    `ps:E->(L->bool)#(L->bool)`; `rhoR:(A->A)->E^2^2`]
   ML_LIFT_TYPE_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; DISCH_THEN(LABEL_TAC "ty0D")] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "resD" ACCEPT_TAC;
    USE_THEN "finD" ACCEPT_TAC;
    USE_THEN "ty0D" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "univ") (LABEL_TAC "ty1D")) THEN
  USE_THEN "univ" (MP_TAC o ISPECL
    [`dual_numbers_ring (quotient_ring (l:L ring) j)`;
     `\x:L. ring_coset l j x,ring_0 (quotient_ring (l:L ring) j)`;
     `ring_quotient_lift (l:L ring) j (pl:L->K) o
      (FST:(L->bool)#(L->bool)->(L->bool))`;
     `\s:A->A. ring_matrix_map (ps:E->(L->bool)#(L->bool))
                 ((rhoR:(A->A)->E^2^2) s)`] o
    GEN_REWRITE_RULE I [ml_rt_universal]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM; FST]; REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:C->(L->bool)#(L->bool)`
   (mlxb_label_conjuncts ["hx"; "vx"; "trx"])) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (R0:E ring)
        ==> (ps:E->(L->bool)#(L->bool)) y = x ((th:E->C) y)`
  (LABEL_TAC "fact") THENL
   [MP_TAC(ISPECL
     [`R0:E ring`; `dual_numbers_ring (quotient_ring (l:L ring) j)`;
      `IMAGE (hR:L->E) (ring_carrier l) UNION
       {ring_matrix_trace R0 ((rhoR:(A->A)->E^2^2) g) |
        g IN group_carrier
               (galois_group (subfield_generated (qb:A ring) {},qb) I)}`;
      `ps:E->(L->bool)#(L->bool)`;
      `(x:C->(L->bool)#(L->bool)) o (th:E->C)`]
     RING_HOMOMORPHISMS_EQ_OF_GENERATORS) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "hps" ACCEPT_TAC;
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `Th1:C ring` THEN ASM_REWRITE_TAC[];
      USE_THEN "genR" ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `z:E` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN MP_TAC)) THENL
     [DISCH_THEN(X_CHOOSE_THEN `c:L`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "gin") SUBST1_TAC)) THEN
    USE_THEN "gin" (fun gin ->
      USE_THEN "trth" (fun th -> REWRITE_TAC[MATCH_MP th gin]) THEN
      USE_THEN "trx" (fun th -> MP_TAC(MATCH_MP th gin))) THEN
    MP_TAC(ISPECL
     [`R0:E ring`; `dual_numbers_ring (quotient_ring (l:L ring) j)`;
      `ps:E->(L->bool)#(L->bool)`; `(rhoR:(A->A)->E^2^2) g`]
     RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`Th1:C ring`; `dual_numbers_ring (quotient_ring (l:L ring) j)`;
      `x:C->(L->bool)#(L->bool)`; `(rhoT1:(A->A)->C^2^2) g`]
     RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  X_GEN_TAC `y:E` THEN STRIP_TAC THEN
  USE_THEN "fact" (fun th -> USE_THEN "hx" (fun hx ->
    ASM_SIMP_TAC[th; MATCH_MP RING_HOMOMORPHISM_0 hx])));;

(* ------------------------------------------------------------------------- *)
(* THE GROUP DATA AT A PRIME q. Let q be a prime other than p at which the   *)
(* lower type asks nothing, (Vr,Mr) a place over q and f a Frobenius element *)
(* there. At a cover: the hypotheses on the inertia group of the             *)
(* inequalities of lengths LENGTH_COTANGENT_LE_ADD_INSERT_REP and            *)
(* LENGTH_COTANGENT_LE_ADD_LINE_REP, in their words and order. The           *)
(* determinant of rhoR is 1 on inertia and q at f (cyclotomic determinant);  *)
(* the lower lift is unramified at q, so the image of rhoR under the lower   *)
(* point after th, a conjugate of the image of rhoT1, is trivial on inertia; *)
(* its trace at f is the trace of the lower point at f.                      *)
(* ------------------------------------------------------------------------- *)

let ML_RUNG_COVER_TAME = prove
 (`!B1 Fr1 Mo1 Mr R0 Smin0 Smin1 Th0 Th1 Vr cp0 cp1 eT1 f hR hT0 hT1 ins0
  ins1 k l lin0 lin1 p pR pT1 piT1 pl q qb r rhoR rhoT0 rhoT1 th u zl0 zl1.
    (qbar_setting (qb:A ring) /\ prime p /\ ~(p = 2) /\
     field (k:K ring) /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     residual_galois_rep (subfield_generated qb {},qb) I k
       (r:(A->A)->K^2^2) /\
     galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k r /\
     galois_rep_odd (subfield_generated qb {},qb) I k r) /\
    (residue_map ((l:L ring),(k:K ring)) (pl:L->K) /\ noetherian_ring l /\
     adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
    (prime q /\ ~(q = p) /\ ~(q IN Smin1) /\ ~(q IN ins1) /\
     ~(q IN lin1)) /\
    (valuation_lies_over qb (Vr,Mr) q /\
     f IN group_carrier
            (decomposition_group(subfield_generated qb {},qb) I
               (Mr INTER ring_carrier(ring_of_integers qb))) /\
     (!x. x IN ring_carrier(ring_of_integers qb)
          ==> ring_sub qb (f x) (ring_pow qb x q) IN Mr)) /\
    (ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin1,ins1,lin1,zl1,cp1) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(pT1:C->K)) (rhoT1:(A->A)->C^2^2) Fr1
        ((Mo1:Y group),(eT1:C->Y->Y)) /\
     ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) (B1:Y->Y->L) piT1) /\
    (ml_rung_cover (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin0,ins0,lin0,zl0,cp0) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(rhoT1:(A->A)->C^2^2))
        ((Th0:T ring),(hT0:L->T),(rhoT0:(A->A)->T^2^2))
        ((R0:E ring),(hR:L->E),(pR:E->K)) (rhoR:(A->A)->E^2^2)
        (th:E->C) (u:E->T))
    ==> ?gm.
         group_carrier
           (inertia_group (subfield_generated qb {},qb) I
              (subring_generated qb Vr) Mr) subgroup_of
         galois_group (subfield_generated qb {},qb) I /\
         (!s. s IN group_carrier
                     (inertia_group (subfield_generated qb {},qb) I
                        (subring_generated qb Vr) Mr)
              ==> ring_matrix_det R0 (rhoR s) = ring_1 R0) /\
         (!s. s IN group_carrier
                     (inertia_group (subfield_generated qb {},qb) I
                        (subring_generated qb Vr) Mr)
              ==> ring_matrix_map (piT1 o th) (rhoR s) =
                  ring_matrix_1 l) /\
         f IN group_carrier
                (galois_group (subfield_generated qb {},qb) I) /\
         (!n. gm n IN
              group_carrier
                (inertia_group (subfield_generated qb {},qb) I
                   (subring_generated qb Vr) Mr)) /\
         prime p /\ prime q /\ ~(p = q) /\
         ring_of_num l p IN ring_kernel (l,k) pl /\
         (!i s. s IN group_carrier
                       (inertia_group (subfield_generated qb {},qb) I
                          (subring_generated qb Vr) Mr)
                ==> ?w. w IN group_carrier
                               (inertia_group
                                  (subfield_generated qb {},qb) I
                                  (subring_generated qb Vr) Mr) /\
                        group_pow
                          (galois_group (subfield_generated qb {},qb) I)
                          w (p EXP i) =
                        group_mul
                          (galois_group (subfield_generated qb {},qb) I)
                          (group_mul
                             (galois_group
                                (subfield_generated qb {},qb) I)
                             (group_mul
                                (galois_group
                                   (subfield_generated qb {},qb) I) f s)
                             (group_inv
                                (galois_group
                                   (subfield_generated qb {},qb) I) f))
                          (group_inv
                             (galois_group
                                (subfield_generated qb {},qb) I)
                             (group_pow
                                (galois_group
                                   (subfield_generated qb {},qb) I)
                                s q))) /\
         (!n s. s IN group_carrier
                       (inertia_group (subfield_generated qb {},qb) I
                          (subring_generated qb Vr) Mr)
                ==> ?j x w.
                      x IN group_carrier
                             (inertia_group
                                (subfield_generated qb {},qb) I
                                (subring_generated qb Vr) Mr) /\
                      w IN group_carrier
                             (inertia_group
                                (subfield_generated qb {},qb) I
                                (subring_generated qb Vr) Mr) /\
                      s = group_mul
                            (galois_group
                               (subfield_generated qb {},qb) I)
                            (group_mul
                               (galois_group
                                  (subfield_generated qb {},qb) I)
                               (group_pow
                                  (galois_group
                                     (subfield_generated qb {},qb) I)
                                  (gm n) j)
                               (group_pow
                                  (galois_group
                                     (subfield_generated qb {},qb) I)
                                  x (p EXP (SUC n))))
                            (group_pow
                               (galois_group
                                  (subfield_generated qb {},qb) I)
                               w (p EXP (SUC n)))) /\
         ring_matrix_trace l (ring_matrix_map (piT1 o th) (rhoR f)) =
         ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 f)) /\
         ring_matrix_det l (ring_matrix_map (piT1 o th) (rhoR f)) =
         ring_of_num l q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "qcl"; "frob"; "lower"; "cov"]) THEN
  USE_THEN "frame" mlrc_frame_tac THEN USE_THEN "coeff" mlrc_coeff_tac THEN
  USE_THEN "qcl" (mlxb_label_conjuncts ["pq"; "qp"; "qs1"; "qi1"; "ql1"]) THEN
  USE_THEN "frob" (mlxb_label_conjuncts ["pl0"; "fd"; "ff"]) THEN
  USE_THEN "lower" mlrc_lower_tac THEN USE_THEN "cov" mlrc_cover_tac THEN
  mlrc_trth_tac THEN
  USE_THEN "qp" (LABEL_TAC "pneq" o GSYM) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `p:num`; `q:num`; `Vr:A->bool`; `Mr:A->bool`; `f:A->A`]
   QBAR_INERTIA_TAME_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:num->A->A`
   (mlxb_label_conjuncts ["isg"; "fin"; "gmi"; "tame1"; "tame2"])) THEN
  EXISTS_TAC `gm:num->A->A` THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier
              (inertia_group (subfield_generated (qb:A ring) {},qb) I
                 (subring_generated qb Vr) Mr)
        ==> ring_matrix_det (R0:E ring) ((rhoR:(A->A)->E^2^2) s) =
            ring_1 R0`
  (LABEL_TAC "det1") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin0:num->bool`;
      `ins0:num->bool`; `lin0:num->bool`; `zl0:num->K`; `cp0:num`;
      `R0:E ring`; `pR:E->K`; `rhoR:(A->A)->E^2^2`; `q:num`; `Vr:A->bool`;
      `Mr:A->bool`; `s:A->A`] ML_LIFT_TYPE_DET_INERTIA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier
              (inertia_group (subfield_generated (qb:A ring) {},qb) I
                 (subring_generated qb Vr) Mr)
        ==> ring_matrix_map ((piT1:C->L) o (th:E->C))
              ((rhoR:(A->A)->E^2^2) s) =
            ring_matrix_1 (l:L ring)`
  (LABEL_TAC "triv") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb) I
        (general_linear_group (Th1:C ring)) (rhoT1:(A->A)->C^2^2) q`
    ASSUME_TAC THENL
     [USE_THEN "tT1" (MATCH_MP_TAC o el 2 o CONJUNCTS o
        GEN_REWRITE_RULE I [ml_lift_type]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `Th1:C ring`; `rhoT1:(A->A)->C^2^2`;
      `\s:A->A. ring_matrix_map (th:E->C) ((rhoR:(A->A)->E^2^2) s)`;
      `q:num`] GALOIS_REP_UNRAMIFIED_AT_EQUIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`Vr:A->bool`; `Mr:A->bool`; `s:A->A`] o
      GEN_REWRITE_RULE I [galois_rep_unramified_at]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[GENERAL_LINEAR_GROUP]] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) IN group_carrier
        (galois_group (subfield_generated (qb:A ring) {},qb) I)`
    ASSUME_TAC THENL
     [USE_THEN "isg" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R0:E ring`; `th:E->C`; `piT1:C->L`; `(piT1:C->L) o (th:E->C)`;
      `(rhoR:(A->A)->E^2^2) s`] MLXB_MATRIX_MAP_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (R0:E ring,l:L ring) ((piT1:C->L) o (th:E->C))`
  (LABEL_TAC "hcomp") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `Th1:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_frobenius_at (subfield_generated (qb:A ring) {},qb) I (Vr,Mr) q
      (f:A->A)`
  (LABEL_TAC "isf") THENL
   [USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `q:num`; `Vr:A->bool`; `Mr:A->bool`; `q:num`; `f:A->A`]
     IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace l
      (ring_matrix_map ((piT1:C->L) o (th:E->C)) ((rhoR:(A->A)->E^2^2) f)) =
    ring_matrix_trace l (ring_matrix_map piT1 ((rhoT1:(A->A)->C^2^2) f))`
  (LABEL_TAC "trf") THENL
   [MP_TAC(ISPECL
     [`R0:E ring`; `l:L ring`; `(piT1:C->L) o (th:E->C)`;
      `(rhoR:(A->A)->E^2^2) f`] RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`Th1:C ring`; `l:L ring`; `piT1:C->L`; `(rhoT1:(A->A)->C^2^2) f`]
     RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    USE_THEN "trth" MATCH_MP_TAC THEN USE_THEN "fin" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det l
      (ring_matrix_map ((piT1:C->L) o (th:E->C)) ((rhoR:(A->A)->E^2^2) f)) =
    ring_of_num l q`
  (LABEL_TAC "dtf") THENL
   [MP_TAC(ISPECL
     [`R0:E ring`; `l:L ring`; `(piT1:C->L) o (th:E->C)`;
      `(rhoR:(A->A)->E^2^2) f`] RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin0:num->bool`;
      `ins0:num->bool`; `lin0:num->bool`; `zl0:num->K`; `cp0:num`;
      `R0:E ring`; `pR:E->K`; `rhoR:(A->A)->E^2^2`; `q:num`; `Vr:A->bool`;
      `Mr:A->bool`; `f:A->A`] ML_LIFT_TYPE_DET_FROBENIUS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "noeR" (fun nth ->
      SUBST1_TAC(MP (CONJUNCT2 th) nth))) THEN
    USE_THEN "hcomp" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (l:L ring) p IN ring_kernel (l,k:K ring) pl`
  (LABEL_TAC "pm") THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    USE_THEN "hpl" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    USE_THEN "chk" (fun th -> REWRITE_TAC[SYM th; RING_OF_NUM_CHAR]);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* THE CHANGE OF LEVEL.                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* THE CORE. At a cover for which the length of the cotangent module at the  *)
(* lower point after th is at most the length of the lower cotangent module  *)
(* plus the length of l modulo the constant of the link: the map u of the    *)
(* cover to the upper Hecke ring is an isomorphism, the upper module is free *)
(* over the upper Hecke ring, and the upper Hecke ring is a complete         *)
(* intersection over l (ISOMORPHISM_AND_FREE_OF_LENGTH_LE_LEVEL_CHANGE_      *)
(* RANK_LE of FLT/ml_rt_numcrit_le.ml: its ring r0 is the lower Hecke        *)
(* ring, whose equality of lengths is ML_RT_RUNG_LOWER; its ring r is the    *)
(* cover, with the point piT1 o th = piT0 o u).                              *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG_CORE = prove
 (`!B0 B1 Fr0 Fr1 Mo0 Mo1 R0 Smin0 Smin1 Th0 Th1 cp0 cp1 cst dl eT0 eT1 hR
  hT0 hT1 im ins0 ins1 jm k l lin0 lin1 p pR pT0 pT1 piT0 piT1 pl qb r
  rhoR rhoT0 rhoT1 th u zl0 zl1.
    (qbar_setting (qb:A ring) /\ prime p /\ ~(p = 2) /\
     field (k:K ring) /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     residual_galois_rep (subfield_generated qb {},qb) I k
       (r:(A->A)->K^2^2) /\
     galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k r /\
     galois_rep_odd (subfield_generated qb {},qb) I k r) /\
    (residue_map ((l:L ring),(k:K ring)) (pl:L->K) /\ noetherian_ring l /\
     adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
    (ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin1,ins1,lin1,zl1,cp1) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(pT1:C->K)) (rhoT1:(A->A)->C^2^2) Fr1
        ((Mo1:Y group),(eT1:C->Y->Y)) /\
     ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) (B1:Y->Y->L) piT1) /\
    (ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin0,ins0,lin0,zl0,cp0) ((l:L ring),(pl:L->K))
        ((Th0:T ring),(hT0:L->T),(pT0:T->K)) (rhoT0:(A->A)->T^2^2) Fr0
        ((Mo0:X group),(eT0:T->X->X)) /\
     ml_hecke_point k (l,pl) (Th0,hT0,pT0) (Mo0,eT0) (B0:X->X->L) piT0) /\
    (ml_rung_link (l:L ring) ((Th1:C ring),(hT1:L->C),(piT1:C->L))
        ((Mo1:Y group),(eT1:C->Y->Y)) (B1:Y->Y->L)
        ((Th0:T ring),(hT0:L->T),(piT0:T->L))
        ((Mo0:X group),(eT0:T->X->X)) (B0:X->X->L) im jm dl (cst:L)) /\
    ((cst:L) IN ring_carrier (l:L ring)) /\
    (!gg. gg IN group_carrier
                 (galois_group (subfield_generated (qb:A ring) {},qb) I)
          ==> ring_matrix_trace (l:L ring)
                (ring_matrix_map (piT0:T->L) ((rhoT0:(A->A)->T^2^2) gg)) =
              ring_matrix_trace l
                (ring_matrix_map (piT1:C->L) ((rhoT1:(A->A)->C^2^2) gg))) /\
    ((?b. FINITE b /\ module_basis (Th1:C ring) ((Mo1:Y group),eT1) b) /\
     ml_ci_over (l:L ring) (Th1,(hT1:L->C))) /\
    (ml_rung_cover (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin0,ins0,lin0,zl0,cp0) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(rhoT1:(A->A)->C^2^2))
        ((Th0:T ring),(hT0:L->T),(rhoT0:(A->A)->T^2^2))
        ((R0:E ring),(hR:L->E),(pR:E->K)) (rhoR:(A->A)->E^2^2)
        (th:E->C) (u:E->T)) /\
    (finite_length_module (l:L ring)
       (cotangent_module l ((R0:E ring),(hR:L->E))
          ((piT1:C->L) o (th:E->C))) /\
     module_length l (cotangent_module l (R0,hR) (piT1 o th)) <=
     module_length l (cotangent_module l ((Th1:C ring),(hT1:L->C)) piT1) +
     module_length l
       (quotient_module (ring_module l) (ideal_generated l {(cst:L)})))
    ==> ring_isomorphism (R0,Th0) u /\
        (?b. FINITE b /\ module_basis Th0 (Mo0,eT0) b) /\
        ml_ci_over l (Th0,hT0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "lower"; "upper"; "link"; "cstin"; "traces"; "free1";
    "cov"; "bound"]) THEN
  USE_THEN "frame" mlrc_frame_tac THEN USE_THEN "coeff" mlrc_coeff_tac THEN
  USE_THEN "lower" mlrc_lower_tac THEN USE_THEN "upper" mlrc_upper_tac THEN
  USE_THEN "cov" mlrc_cover_tac THEN mlrc_trth_tac THEN mlrc_tru_tac THEN
  USE_THEN "link" (mlxb_label_conjuncts
    ["him"; "hjm"; "adj"; "dlin"; "jmim"; "idl"; "cst0"; "eig"] o
    REWRITE_RULE[ETA_AX] o GEN_REWRITE_RULE I [ml_rung_link]) THEN
  USE_THEN "bound" (CONJUNCTS_THEN2 (LABEL_TAC "bfin") (LABEL_TAC "ble0")) THEN
  USE_THEN "coeff" (fun c -> USE_THEN "lower" (fun lo ->
    USE_THEN "free1" (fun f -> LABEL_TAC "f4"
      (CONJUNCT2(MATCH_MP ML_RT_RUNG_LOWER (CONJ c (CONJ lo f))))))) THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier
            (quotient_ring (l:L ring) (ring_kernel (l,k:K ring) pl)))`
  (LABEL_TAC "finq") THENL
   [MATCH_MP_TAC MLXB_RESIDUE_FINITE_QUOTIENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "resR" (LABEL_TAC "locR" o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
  USE_THEN "resT0" (LABEL_TAC "locT0" o
    MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
  USE_THEN "resR" (fun rs -> USE_THEN "cplR" (fun cp ->
    LABEL_TAC "cplN"
     (REWRITE_RULE[CONJUNCT2(REWRITE_RULE[residue_map] rs)] cp))) THEN
  SUBGOAL_THEN
   `ring_homomorphism (R0:E ring,l:L ring) ((piT1:C->L) o (th:E->C)) /\
    (!c. c IN ring_carrier l ==> ((piT1:C->L) o (th:E->C)) (hR c) = c)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hcomp") (LABEL_TAC "scomp")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `Th1:C ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier (R0:E ring)
        ==> (piT0:T->L) ((u:E->T) a) = ((piT1:C->L) o (th:E->C)) a`
  (LABEL_TAC "ptsF") THENL
   [REWRITE_TAC[o_THM] THEN X_GEN_TAC `a:E` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "lower" (fun lo -> USE_THEN "upper" (fun up ->
      USE_THEN "traces" (fun tr -> USE_THEN "cov" (fun cv ->
        MATCH_MP_TAC(MATCH_MP ML_RUNG_COVER_POINTS_EQ
          (CONJ lo (CONJ up (CONJ tr cv)))))))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (u:E->T) (ring_carrier R0) = ring_carrier Th0`
  (LABEL_TAC "ontou") THENL
   [MATCH_MP_TAC(ISPECL
     [`l:L ring`; `R0:E ring`; `hR:L->E`; `rhoR:(A->A)->E^2^2`;
      `Th0:T ring`; `hT0:L->T`; `rhoT0:(A->A)->T^2^2`; `Fr0:(A->A)->bool`;
      `galois_group (subfield_generated (qb:A ring) {},qb) I`; `u:E->T`]
     RING_HOMOMORPHISM_ONTO_OF_TRACES) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((piT1:C->L) dl = ring_0 l)` (LABEL_TAC "dl0") THENL
   [DISCH_THEN(fun th -> USE_THEN "idl" (MP_TAC o REWRITE_RULE[th])) THEN
    REWRITE_TAC[IDEAL_GENERATED_0] THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[IDEAL_GENERATED_EQ_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "idl" (fun th -> USE_THEN "ble0" (fun b ->
    LABEL_TAC "ble" (REWRITE_RULE[GSYM th] b))) THEN
  MP_TAC(ISPECL [`l:L ring`; `Th1:C ring`; `hT1:L->C`]
    FINITE_FREE_ALGEBRA_TORSION_FREE) THEN
  REWRITE_TAC[algebra_module; ETA_AX] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "pid" MP_TAC THEN
    SIMP_TAC[PID; integral_domain];
    DISCH_THEN(LABEL_TAC "tors" o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `ring_kernel (l:L ring,k:K ring) pl`; `Th1:C ring`;
    `hT1:L->C`; `piT1:C->L`; `Mo1:Y group`; `eT1:C->Y->Y`; `B1:Y->Y->L`;
    `Th1:C ring`; `hT1:L->C`; `piT1:C->L`; `R0:E ring`; `hR:L->E`;
    `(piT1:C->L) o (th:E->C)`; `Th0:T ring`; `hT0:L->T`; `piT0:T->L`;
    `u:E->T`; `Mo0:X group`; `eT0:T->X->X`; `B0:X->X->L`; `im:Y->X`;
    `jm:X->Y`; `dl:C`]
   ISOMORPHISM_AND_FREE_OF_LENGTH_LE_LEVEL_CHANGE_RANK_LE) THEN
  REWRITE_TAC[algebra_module; ETA_AX] THEN
  ANTS_TAC THENL
   [USE_THEN "pr1" (fun th -> REWRITE_TAC[REWRITE_RULE[ETA_AX]
      (GEN_REWRITE_RULE I [ml_hecke_pairing] th)]) THEN
    USE_THEN "pt0" (fun th -> REWRITE_TAC[REWRITE_RULE[ETA_AX]
      (GEN_REWRITE_RULE I [ml_hecke_point] th)]) THEN
    ASM_REWRITE_TAC[LE_REFL];
    DISCH_THEN(fun th -> REWRITE_TAC[ml_ci_over; th])]);;

(* the core at a cover: from the blocks under the labels frame, coeff,
   lower, upper, link, cstin, traces, free1 and the cover and the inequality
   of lengths under the two given labels *)
let mlrc_core_tac (cov:string) (bnd:string) (ttac:thm_tactic) : tactic =
  USE_THEN "frame" (fun a -> USE_THEN "coeff" (fun b ->
  USE_THEN "lower" (fun c -> USE_THEN "upper" (fun d ->
  USE_THEN "link" (fun e -> USE_THEN "cstin" (fun f ->
  USE_THEN "traces" (fun g -> USE_THEN "free1" (fun h ->
  USE_THEN cov (fun i -> USE_THEN bnd (fun j ->
    ttac (MATCH_MP ML_RT_RUNG_CORE
           (end_itlist CONJ [a;b;c;d;e;f;g;h;i;j]))))))))))));;

(* ------------------------------------------------------------------------- *)
(* THE CHANGE OF LEVEL. Let the lower level be free and a complete           *)
(* intersection, let the lower lift have the upper type, and let the         *)
(* inequality of lengths hold at every cover (on the types of pairs T#C and  *)
(* T#(B#C)). Then the upper module is free, the upper Hecke ring is a        *)
(* complete intersection, and every lift of the upper type over a finite     *)
(* local l-algebra on the type B has the traces of a point of the upper      *)
(* Hecke ring. The core at the trace algebra of the two Hecke rings, and,    *)
(* for a lift rho over a, at the trace algebra of the upper Hecke ring and   *)
(* the trace algebra of rho and the lower lift: the inverse of its           *)
(* isomorphism to the upper Hecke ring, followed by the projections to a,    *)
(* is the point.                                                             *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG = prove
 (`!B0 B1 Fr0 Fr1 Mo0 Mo1 Smin0 Smin1 Th0 Th1 cp0 cp1 cst dl eT0 eT1 hT0 hT1
  im ins0 ins1 jm k l lin0 lin1 p pT0 pT1 piT0 piT1 pl qb r rhoT0 rhoT1
  zl0 zl1.
    (qbar_setting (qb:A ring) /\ prime p /\ ~(p = 2) /\
     field (k:K ring) /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     residual_galois_rep (subfield_generated qb {},qb) I k
       (r:(A->A)->K^2^2) /\
     galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k r /\
     galois_rep_odd (subfield_generated qb {},qb) I k r) /\
    (residue_map ((l:L ring),(k:K ring)) (pl:L->K) /\ noetherian_ring l /\
     adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
    (!t. t IN (lin0:num->bool)
         ==> prime t /\
             !v m f. valuation_lies_over (qb:A ring) (v,m) t /\
                     is_frobenius_at (subfield_generated qb {},qb) I (v,m) t f
                     ==> ~(ring_matrix_det (k:K ring)
                             ((r:(A->A)->K^2^2) f) =
                           ring_mul k ((zl0:num->K) t) (zl0 t))) /\
    (ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin1,ins1,lin1,zl1,cp1) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(pT1:C->K)) (rhoT1:(A->A)->C^2^2) Fr1
        ((Mo1:Y group),(eT1:C->Y->Y)) /\
     ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) (B1:Y->Y->L) piT1) /\
    (ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (Smin0,ins0,lin0,zl0,cp0) ((l:L ring),(pl:L->K))
        ((Th0:T ring),(hT0:L->T),(pT0:T->K)) (rhoT0:(A->A)->T^2^2) Fr0
        ((Mo0:X group),(eT0:T->X->X)) /\
     ml_hecke_point k (l,pl) (Th0,hT0,pT0) (Mo0,eT0) (B0:X->X->L) piT0) /\
    (ml_rung_link (l:L ring) ((Th1:C ring),(hT1:L->C),(piT1:C->L))
        ((Mo1:Y group),(eT1:C->Y->Y)) (B1:Y->Y->L)
        ((Th0:T ring),(hT0:L->T),(piT0:T->L))
        ((Mo0:X group),(eT0:T->X->X)) (B0:X->X->L) im jm dl (cst:L)) /\
    ((cst:L) IN ring_carrier (l:L ring)) /\
    (!gg. gg IN group_carrier
                 (galois_group (subfield_generated (qb:A ring) {},qb) I)
          ==> ring_matrix_trace (l:L ring)
                (ring_matrix_map (piT0:T->L) ((rhoT0:(A->A)->T^2^2) gg)) =
              ring_matrix_trace l
                (ring_matrix_map (piT1:C->L) ((rhoT1:(A->A)->C^2^2) gg))) /\
    ((?b. FINITE b /\ module_basis (Th1:C ring) ((Mo1:Y group),eT1) b) /\
     ml_ci_over (l:L ring) (Th1,(hT1:L->C))) /\
    (cp0 = 0 \/ cp0 = 1 \/ cp0 = 2) /\
    (ml_lift_type qb (k,r) p (Smin0,ins0,lin0,zl0,cp0) (Th1,pT1) rhoT1) /\
    (!(R0:(T#C) ring) hR pR rhoR th u.
        ml_rung_cover qb (k,r) p (Smin0,ins0,lin0,zl0,cp0) (l,pl)
          (Th1,hT1,rhoT1) (Th0,hT0,rhoT0) (R0,hR,pR) rhoR th u
        ==> finite_length_module l
              (cotangent_module l (R0,hR) (piT1 o th)) /\
            module_length l (cotangent_module l (R0,hR) (piT1 o th)) <=
            module_length l (cotangent_module l (Th1,hT1) piT1) +
            module_length l
              (quotient_module (ring_module l)
                 (ideal_generated l {cst}))) /\
    (!(R0:(T#(B#C)) ring) hR pR rhoR th u.
        ml_rung_cover qb (k,r) p (Smin0,ins0,lin0,zl0,cp0) (l,pl)
          (Th1,hT1,rhoT1) (Th0,hT0,rhoT0) (R0,hR,pR) rhoR th u
        ==> finite_length_module l
              (cotangent_module l (R0,hR) (piT1 o th)) /\
            module_length l (cotangent_module l (R0,hR) (piT1 o th)) <=
            module_length l (cotangent_module l (Th1,hT1) piT1) +
            module_length l
              (quotient_module (ring_module l)
                 (ideal_generated l {cst})))
    ==> (?b. FINITE b /\ module_basis Th0 (Mo0,eT0) b) /\
        ml_ci_over l (Th0,hT0) /\
        ml_rt_universal qb (k,r) p (Smin0,ins0,lin0,zl0,cp0) (l,pl)
          (Th0,hT0) rhoT0 (:B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "lines"; "lower"; "upper"; "link"; "cstin"; "traces";
    "free1"; "cpc"; "ty10"; "bd1"; "bd2"]) THEN
  USE_THEN "frame" mlrc_frame_tac THEN USE_THEN "coeff" mlrc_coeff_tac THEN
  USE_THEN "lower" mlrc_lower_tac THEN USE_THEN "upper" mlrc_upper_tac THEN
  SUBGOAL_THEN
   `finite_algebra (l:L ring,Th1:C ring) hT1 /\
    finite_algebra (l,Th0:T ring) hT0`
  (CONJUNCTS_THEN2 (LABEL_TAC "fa1") (LABEL_TAC "fa0")) THENL
   [ASM_REWRITE_TAC[finite_algebra; algebra_module; ETA_AX] THEN CONJ_TAC THENL
     [USE_THEN "finT1" (X_CHOOSE_THEN `sT:C->bool` MP_TAC);
      USE_THEN "finT0" (X_CHOOSE_THEN `sT:T->bool` MP_TAC)] THEN
    REWRITE_TAC[MODULE_BASIS_IMP_FINITELY_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin0:num->bool`;
      `ins0:num->bool`; `lin0:num->bool`; `zl0:num->K`; `cp0:num`;
      `l:L ring`; `pl:L->K`; `Th1:C ring`; `hT1:L->C`;
      `rhoT1:(A->A)->C^2^2`; `Th0:T ring`; `hT0:L->T`; `pT0:T->K`;
      `rhoT0:(A->A)->T^2^2`; `Th1:C ring`; `hT1:L->C`; `pT1:C->K`;
      `rhoT1:(A->A)->C^2^2`; `\x:C. x`] ML_RUNG_COVER_OF_PAIR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; RING_MATRIX_MAP_ID; ETA_AX] THEN
      MATCH_MP_TAC GALOIS_REP_EQUIV_REFL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rhoA:(A->A)->(T#C)^2^2`
     (mlxb_label_conjuncts ["covA"; "eqA"; "trA"])) THEN
    USE_THEN "covA" (fun cv -> USE_THEN "bd1" (fun bd ->
      LABEL_TAC "bndA" (MATCH_MP bd cv))) THEN
    mlrc_core_tac "covA" "bndA" (ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  REWRITE_TAC[ml_rt_universal] THEN
  MAP_EVERY X_GEN_TAC
   [`a:B ring`; `ha:L->B`; `pa:B->K`; `rho:(A->A)->B^2^2`] THEN
  DISCH_THEN(mlxb_label_conjuncts ["resa"; "faa"; "va"; "ta"]) THEN
  USE_THEN "resa" (LABEL_TAC "hpa" o CONJUNCT1 o CONJUNCT1 o
    REWRITE_RULE[residue_map; ring_epimorphism]) THEN
  USE_THEN "resT1" (LABEL_TAC "hpT1" o CONJUNCT1 o CONJUNCT1 o
    REWRITE_RULE[residue_map; ring_epimorphism]) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin0:num->bool`;
    `ins0:num->bool`; `lin0:num->bool`; `zl0:num->K`; `cp0:num`;
    `l:L ring`; `pl:L->K`; `a:B ring`; `ha:L->B`; `pa:B->K`;
    `rho:(A->A)->B^2^2`; `Th1:C ring`; `hT1:L->C`; `pT1:C->K`;
    `rhoT1:(A->A)->C^2^2`] ML_LIFT_TYPE_PAIR_LINES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho1:(A->A)->(B#C)^2^2`
   (mlxb_label_conjuncts ["t1"; "eq1a"; "eq1b"; "tr1"])) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group (subfield_generated (qb:A ring) {},qb) I)
        ==> (pa:B->K) (ring_matrix_trace a ((rho:(A->A)->B^2^2) g)) =
            (pT1:C->K) (ring_matrix_trace Th1 ((rhoT1:(A->A)->C^2^2) g))`
  (LABEL_TAC "trq1") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "hpa" (fun h -> USE_THEN "ta" (fun ty ->
      MP_TAC(MATCH_MP ML_LIFT_TYPE_RESIDUAL_TRACE (CONJ h ty)))) THEN
    USE_THEN "hpT1" (fun h -> USE_THEN "ty10" (fun ty ->
      MP_TAC(MATCH_MP ML_LIFT_TYPE_RESIDUAL_TRACE (CONJ h ty)))) THEN
    DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 -> ASM_SIMP_TAC[th1; th2]));
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `k:K ring`; `pl:L->K`; `a:B ring`; `ha:L->B`; `pa:B->K`;
    `rho:(A->A)->B^2^2`; `Th1:C ring`; `hT1:L->C`; `pT1:C->K`;
    `rhoT1:(A->A)->C^2^2`] TRACE_PAIR_ALGEBRA_RING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `a:B ring`; `ha:L->B`; `rho:(A->A)->B^2^2`; `Th1:C ring`; `hT1:L->C`;
    `rhoT1:(A->A)->C^2^2`] TRACE_PAIR_ALGEBRA_PROJECTIONS) THEN
  ABBREV_TAC
   `R1 = trace_pair_algebra (l:L ring)
           (galois_group (subfield_generated (qb:A ring) {},qb) I)
           (a:B ring,ha:L->B,rho:(A->A)->B^2^2)
           (Th1:C ring,hT1:L->C,rhoT1:(A->A)->C^2^2)` THEN
  DISCH_THEN(fun th -> LABEL_TAC "h1f" (CONJUNCT1 th) THEN
                       LABEL_TAC "h1s" (CONJUNCT1(CONJUNCT2 th))) THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["p1car"; "p1fa"; "p1na"; "p1res"; "p1cpl"]) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin0:num->bool`;
    `ins0:num->bool`; `lin0:num->bool`; `zl0:num->K`; `cp0:num`;
    `l:L ring`; `pl:L->K`; `Th1:C ring`; `hT1:L->C`; `rhoT1:(A->A)->C^2^2`;
    `Th0:T ring`; `hT0:L->T`; `pT0:T->K`; `rhoT0:(A->A)->T^2^2`;
    `R1:(B#C) ring`; `\c:L. (ha:L->B) c,(hT1:L->C) c`;
    `(pa:B->K) o (FST:B#C->B)`; `rho1:(A->A)->(B#C)^2^2`; `SND:B#C->C`]
   ML_RUNG_COVER_OF_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM; FST; SND]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rhoB:(A->A)->(T#(B#C))^2^2`
   (mlxb_label_conjuncts ["covB"; "eqB"; "trB"])) THEN
  USE_THEN "covB" (fun cv -> USE_THEN "bd2" (fun bd ->
    LABEL_TAC "bndB" (MATCH_MP bd cv))) THEN
  USE_THEN "covB" (LABEL_TAC "hhB" o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_algebra] o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [ml_rung_cover]) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `Th0:T ring`; `hT0:L->T`; `rhoT0:(A->A)->T^2^2`; `R1:(B#C) ring`;
    `\c:L. (ha:L->B) c,(hT1:L->C) c`; `rho1:(A->A)->(B#C)^2^2`]
   TRACE_PAIR_ALGEBRA_PROJECTIONS) THEN
  ABBREV_TAC
   `RB = trace_pair_algebra (l:L ring)
           (galois_group (subfield_generated (qb:A ring) {},qb) I)
           (Th0:T ring,hT0:L->T,rhoT0:(A->A)->T^2^2)
           (R1:(B#C) ring,(\c:L. (ha:L->B) c,(hT1:L->C) c),
            rho1:(A->A)->(B#C)^2^2)` THEN
  DISCH_THEN(LABEL_TAC "hBs" o CONJUNCT1 o CONJUNCT2) THEN
  mlrc_core_tac "covB" "bndB" (MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `v:T->T#(B#C)` THEN
  DISCH_THEN(mlxb_label_conjuncts ["hs"; "hv"; "vs"; "sv"]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (Th0:T ring,a:B ring)
      (\y. FST (SND ((v:T->T#(B#C)) y)))`
  (LABEL_TAC "hx") THENL
   [SUBGOAL_THEN
     `(\y:T. FST (SND ((v:T->T#(B#C)) y))) =
      (FST:B#C->B) o (SND:T#(B#C)->B#C) o v`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `R1:(B#C) ring` THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "h1f" ACCEPT_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `RB:(T#(B#C)) ring` THEN
    CONJ_TAC THENL [USE_THEN "hv" ACCEPT_TAC; USE_THEN "hBs" ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `\y:T. FST (SND ((v:T->T#(B#C)) y))` THEN
  CONJ_TAC THENL [USE_THEN "hx" ACCEPT_TAC; REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:L` THEN DISCH_THEN(LABEL_TAC "cin") THEN
    USE_THEN "vs" (MP_TAC o
      SPEC `((hT0:L->T) c,((ha:L->B) c,(hT1:L->C) c))`) THEN
    REWRITE_TAC[FST] THEN ANTS_TAC THENL
     [USE_THEN "hhB" (fun th -> USE_THEN "cin" (fun ci ->
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ th ci)))) THEN
      REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST; SND]];
    X_GEN_TAC `f:A->A` THEN DISCH_THEN(LABEL_TAC "fin") THEN
    MP_TAC(ISPECL
     [`Th0:T ring`; `a:B ring`; `(\y:T. FST (SND ((v:T->T#(B#C)) y)))`;
      `(rhoT0:(A->A)->T^2^2) f`] RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
    USE_THEN "vs" (MP_TAC o SPEC
     `ring_matrix_trace RB ((rhoB:(A->A)->(T#(B#C))^2^2) f)`) THEN
    REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER] THEN
    USE_THEN "fin" (fun fi ->
      USE_THEN "trB" (fun th -> REWRITE_TAC[MATCH_MP th fi]) THEN
      USE_THEN "tr1" (fun th -> REWRITE_TAC[MATCH_MP th fi])) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FST; SND]]);;

the_interface := ml_rt_rung_common_saved_interface;;
type_invention_error := ml_rt_rung_common_saved_tie;;
