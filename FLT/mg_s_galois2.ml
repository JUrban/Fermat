(* ========================================================================= *)
(* The Galois side of the weight one form of Langlands and Tunnell at the    *)
(* primes other than 3.                                                      *)
(*                                                                           *)
(* Let rb be a representation of the Galois group of the rationals onto      *)
(* GL2(F_3) with cyclotomic determinant whose traces at the Frobenius        *)
(* elements are those of a semistable elliptic curve, psi a homomorphic      *)
(* section of the reduction GL2(Z[sqrt -2]) -> GL2(F_3) (lt_red), and        *)
(* mgs_red2 the reduction of Z[sqrt -2] modulo sqrt -2. The data             *)
(* mgs_lt_data k w rb psi iota N1 f1 N b h of FLT/mg_s_defs.ml hold          *)
(* such rb and psi. This file proves:                                        *)
(*                                                                           *)
(*   MG_S_INERTIA_Q   on an inertia group at a prime q <> 3 the trace of rb  *)
(*                    is 2; if q divides the level N, some element of an     *)
(*                    inertia group at q has psi(rb) of trace -1.            *)
(*   MG_S_R2          sg |-> mgs_red2(psi(rb sg)) is a residual              *)
(*                    representation over F_2, absolutely irreducible.       *)
(*   MG_S_TH2         in characteristic 2 the system l |-> FST(b l) is not   *)
(*                    Eisenstein, and it is not 0 at some prime r0 >= 5,     *)
(*                    r0 = 3 mod 4, outside a given finite set.              *)
(*   MG_S_EPS_GALOIS  the quadratic character modulo an odd prime q of the   *)
(*                    cyclotomic character: its value at a Frobenius element *)
(*                    at l <> q is that of l, and it is -1 somewhere on an   *)
(*                    inertia group at q.                                    *)
(*                                                                           *)
(* Method. The characteristic polynomial of rb at every element is that of   *)
(* the representation on the 3-torsion of the curve, since Frobenius         *)
(* elements are dense (EC_GALOIS_CHARPOLY_EQ_OF_FROBENIUS_TRACE_UNCOND of    *)
(* Elliptic/ecdensity.ml), which is unipotent on inertia at q <> 3           *)
(* (EC_GALOIS_REP_UNIPOTENT_ON_INERTIA of Elliptic/ecgalcond.ml); so rb has  *)
(* trace 2 and determinant 1 there, and psi of such an element other than 1  *)
(* has trace -1 (LT_SECTION_TRACE_EXPLICIT of FLT/ltlift.ml). The            *)
(* reduction modulo sqrt -2 of the explicit lift lt_lift_of takes the values *)
(* 1, S, T, T S at four elements, which span the 2 x 2 matrices over F_2;    *)
(* absolute irreducibility passes to psi, which has the same traces. The     *)
(* statements on primes are Frobenius density: for the first the theorem     *)
(* GALOIS_REP_FROBENIUS_CONG_1_NONUNIPOTENT of FLT/galrepfrob.ml, for        *)
(* r0 an element of the Galois group with cyclotomic character 7 modulo 12   *)
(* whose image under rb has order 3 or 6.                                    *)
(* ========================================================================= *)

let mg_s_galois2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
needs "FLT/ltcond.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Library/sl2z.ml";;
type_invention_error := false;;
needs "Multivariate/mellin.ml";;
type_invention_error := false;;
needs "FLT/mf_modular_bridge.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckemaxthree.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_modular_defs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/dsresidualrep.ml";;
type_invention_error := false;;
needs "FLT/gl2_projective_line.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Elliptic/tategood.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "Algebra/powseries.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/complexconj.ml";;
type_invention_error := false;;
needs "FLT/galrepfrob.ml";;
type_invention_error := false;;
needs "Elliptic/ecdensity.ml";;
type_invention_error := false;;
needs "Elliptic/ecgalcond.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_absval.ml";;
type_invention_error := false;;
needs "FLT/localfield_qbarp.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_cyclo.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/localfield_l2g.ml";;
type_invention_error := false;;
needs "FLT/mg_s_defs.ml";;
type_invention_error := mg_s_galois2_saved_tie;;

let mg_s_galois2_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. The representation rb on the inertia groups at a prime other than 3.   *)
(* ========================================================================= *)

let MGSG_INERTIA_IN_GALOIS = prove
 (`!(k:A ring) v m sg.
        sg IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> sg IN group_carrier(galois_group(subfield_generated k {},k) I)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(s:(A->A)->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
  REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]);;

let MGSG_RB_IN_GL = prove
 (`!(k:A ring) (rb:(A->A)->int^2^2) sg.
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rb /\
        sg IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> rb sg IN group_carrier(general_linear_group(integer_mod_ring 3))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[residual_galois_rep; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The characteristic polynomial of rb on inertia at q <> 3 is that of 1.    *)
let MGSG_RB_INERTIA_CHARPOLY = prove
 (`!(k:A ring) w (rb:(A->A)->int^2^2) q v m sg.
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rb /\
        (!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
              ==> ring_matrix_det (integer_mod_ring 3) (rb sg) =
                  cyclotomic_character k 3 sg) /\
        (!l v m sg.
            prime l /\ ec_good_prime_for w l /\ ~(l = 3) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
            ==> ring_matrix_trace (integer_mod_ring 3) (rb sg) =
                ring_of_int (integer_mod_ring 3) (ec_ap w l)) /\
        prime q /\ ~(q = 3) /\ valuation_lies_over k (v,m) q /\
        sg IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> ring_matrix_charpoly (integer_mod_ring 3) (rb sg) =
            ring_matrix_charpoly (integer_mod_ring 3)
              (ring_matrix_1 (integer_mod_ring 3):int^2^2)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `rb:(A->A)->int^2^2`; `q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
  REWRITE_TAC[qbar_setting; ec_semistable_model; residual_galois_rep;
              ec_good_prime_for; ec_ap] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `3`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[RING_OF_INT; DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  SUBGOAL_THEN
   `(sg:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MGSG_INERTIA_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`; `P:(A#A)option`; `Q:(A#A)option`;
                 `rb:(A->A)->int^2^2`]
    EC_GALOIS_CHARPOLY_EQ_OF_FROBENIUS_TRACE_UNCOND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRIME_3] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v':A->bool`; `m':A->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `sg:A->A`)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`; `P:(A#A)option`; `Q:(A#A)option`; `q:num`]
    EC_GALOIS_REP_UNIPOTENT_ON_INERTIA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRIME_3] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let MGSG_Z2_CARRIER_CASES = prove
 (`!a. a IN ring_carrier(integer_mod_ring 2) <=> a = &0 \/ a = &1`,
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN INT_ARITH_TAC);;

(* So rb has trace 2 and determinant 1 on inertia at q <> 3.                 *)
let MGSG_RB_INERTIA_TRACE_DET = prove
 (`!(k:A ring) w (rb:(A->A)->int^2^2) q v m sg.
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rb /\
        (!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
              ==> ring_matrix_det (integer_mod_ring 3) (rb sg) =
                  cyclotomic_character k 3 sg) /\
        (!l v m sg.
            prime l /\ ec_good_prime_for w l /\ ~(l = 3) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
            ==> ring_matrix_trace (integer_mod_ring 3) (rb sg) =
                ring_of_int (integer_mod_ring 3) (ec_ap w l)) /\
        prime q /\ ~(q = 3) /\ valuation_lies_over k (v,m) q /\
        sg IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> ring_matrix_trace (integer_mod_ring 3) (rb sg) = &2 /\
            ring_matrix_det (integer_mod_ring 3) (rb sg) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`; `q:num`;
    `v:A->bool`; `m:A->bool`; `sg:A->A`] MGSG_RB_INERTIA_CHARPOLY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring 3) ((rb:(A->A)->int^2^2) sg)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `rb:(A->A)->int^2^2`; `sg:A->A`]
      MGSG_RB_IN_GL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MGSG_INERTIA_IN_GALOIS THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_EQ_2; RING_MATRIX_1] THEN
  REWRITE_TAC[RING_MATRIX_DET_1; RING_MATRIX_1_MAT2] THEN
  SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_0; RING_1] THEN
  REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[]);;

(* A section of the reduction has trace -1 at the elements other than 1 of   *)
(* trace 2 and determinant 1 (the elements of order 3).                      *)
let MGSG_PSI_TRACE_UNIPOTENT = prove
 (`!(psi:int^2^2->(int#int)^2^2) x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!y. y IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi y) = y) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_trace (integer_mod_ring 3) x = &2 /\
        ring_matrix_det (integer_mod_ring 3) x = &1 /\
        ~(x = ring_matrix_1 (integer_mod_ring 3))
        ==> ring_matrix_trace (zsqrtd_ring(--(&2))) (psi x) =
            (--(&1):int,&0:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
    LT_SECTION_TRACE_EXPLICIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~((x:int^2^2) = ring_mat2 (&2) (&0) (&0) (&2))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_matrix_trace (integer_mod_ring 3) (x:int^2^2) = &2` THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_TRACE_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM LT_GL2_F3_ID] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let MGSG_PRIME_DIVIDES_N1 = prove
 (`!N1 N q. N1 divides N /\
            (!p. prime p /\ p divides N DIV N1 ==> p = 3) /\
            prime q /\ ~(q = 3) /\ q divides N
            ==> q divides N1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(q:num) divides (N DIV N1) * N1` MP_TAC THENL
   [SUBGOAL_THEN `(N DIV N1) * N1 = N` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inertia at a prime q <> 3 of the level.                                   *)
(* ------------------------------------------------------------------------- *)

let MG_S_INERTIA_Q = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h q.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\ prime q /\ ~(q = 3) /\ q
       divides N
     ==> (!v m sg.
             valuation_lies_over k (v,m) q /\
             sg IN group_carrier
                    (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> ring_matrix_trace (integer_mod_ring 3) (rb sg) =
                 ring_of_num (integer_mod_ring 3) 2) /\
         (?v m sg.
             valuation_lies_over k (v,m) q /\
             sg IN group_carrier
                    (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m) /\
             ring_matrix_trace (zsqrtd_ring(--(&2))) (psi(rb sg)) =
             (--(&1):int,&0:int))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_lt_data] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`; `q:num`;
      `v:A->bool`; `m:A->bool`; `sg:A->A`] MGSG_RB_INERTIA_TRACE_DET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[INTEGER_MOD_RING_OF_NUM] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:num) divides N1` ASSUME_TAC THENL
   [MATCH_MP_TAC MGSG_PRIME_DIVIDES_N1 THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "galois_rep_unramified_at"))
     (concl th))) THEN
  ASM_REWRITE_TAC[galois_rep_unramified_at; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:A->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:A->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `sg:A->A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`; `q:num`;
    `v:A->bool`; `m:A->bool`; `sg:A->A`] MGSG_RB_INERTIA_TRACE_DET) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC MGSG_PSI_TRACE_UNIPOTENT THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MGSG_RB_IN_GL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MGSG_INERTIA_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC
     `~((rb:(A->A)->int^2^2) sg =
        group_id(general_linear_group(integer_mod_ring 3)))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP]]);;

(* ========================================================================= *)
(* 2. The representation modulo sqrt -2.                                     *)
(* ========================================================================= *)

let MGSG_RED2_HOMOMORPHISM = prove
 (`ring_homomorphism(zsqrtd_ring(--(&2)),integer_mod_ring 2) mgs_red2`,
  REWRITE_TAC[ring_homomorphism; ZSQRTD_RING; INTEGER_MOD_RING; SUBSET;
              FORALL_IN_IMAGE; IN_UNIV; FORALL_PAIR_THM; mgs_red2; FST; SND;
              INTEGER_MOD_RING_CARRIER_REM_EQ; INT_REM_REM] THEN
  REWRITE_TAC[INT_REM_ZERO] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REM_DOWN_CONV) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let MGSG_R2_RESIDUAL = prove
 (`!(k:A ring) (rb:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2).
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rb /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi
        ==> residual_galois_rep (subfield_generated k {},k) I
              (integer_mod_ring 2)
              (\sg. ring_matrix_map mgs_red2 (psi(rb sg)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[residual_galois_rep] THEN STRIP_TAC THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_2] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group(integer_mod_ring 3),
      general_linear_group(integer_mod_ring 2))
     (\x:int^2^2. ring_matrix_map mgs_red2
                    ((psi:int^2^2->(int#int)^2^2) x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `zsqrtd_ring(--(&2))` THEN
    ASM_REWRITE_TAC[MGSG_RED2_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\sg:A->A. ring_matrix_map mgs_red2
          ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) sg))) =
      (\x:int^2^2. ring_matrix_map mgs_red2 (psi x)) o rb`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
      `general_linear_group(integer_mod_ring 2):(int^2^2)group`;
      `rb:(A->A)->int^2^2`;
      `\x:int^2^2. ring_matrix_map mgs_red2
                     ((psi:int^2^2->(int#int)^2^2) x)`]
     GALOIS_REP_FINITE_LEVEL_COMPOSE) THEN
    ASM_REWRITE_TAC[]]);;

(* The explicit lift at the reductions of its two generators.                *)
let MGSG_LIFT_OF_GENERATORS = prove
 (`lt_lift_of (ring_matrix_map lt_red lt_slift) = lt_slift /\
   lt_lift_of (ring_matrix_map lt_red lt_tlift) = lt_tlift /\
   ring_matrix_map lt_red lt_slift IN
   group_carrier(general_linear_group(integer_mod_ring 3)) /\
   ring_matrix_map lt_red lt_tlift IN
   group_carrier(general_linear_group(integer_mod_ring 3))`,
  MATCH_MP_TAC(TAUT
   `(c /\ d) /\ (c /\ d ==> a /\ b) ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LT_RED_GL THEN
    MP_TAC LT_LIFT_CLOSURE_SUBSET_GL THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LT_LIFT_CLOSURE_GENS];
    STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC LT_RED_INJ_LIFT_CLOSURE THEN
    ASM_SIMP_TAC[LT_LIFT_OF; LT_LIFT_CLOSURE_GENS]]);;

let MGSG_R2_GENERATORS = prove
 (`!(k:A ring) (rb:(A->A)->int^2^2).
        IMAGE rb (group_carrier(galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3))
        ==> ?gs gt.
              gs IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
              gt IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
              ring_matrix_map mgs_red2 (lt_lift_of (rb gs)) =
              ring_mat2 (&1) (&1) (&1) (&0) /\
              ring_matrix_map mgs_red2 (lt_lift_of (rb gt)) =
              ring_mat2 (&1) (&1) (&0) (&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC MGSG_LIFT_OF_GENERATORS THEN REWRITE_TAC[GSYM th; IN_IMAGE]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `gs:A->A`
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))
     (X_CHOOSE_THEN `gt:A->A`
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC [`gs:A->A`; `gt:A->A`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[lt_slift; lt_tlift; RING_MATRIX_MAP_MAT2; mgs_red2; FST;
              RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The explicit lift modulo sqrt -2 is absolutely irreducible: its values at *)
(* 1, gs, gt and gt o gs span the 2 x 2 matrices over F_2.                   *)
let MGSG_R2_LIFT_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (rb:(A->A)->int^2^2).
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rb /\
        IMAGE rb (group_carrier(galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3))
        ==> galois_rep_absolutely_irreducible (subfield_generated k {},k) I
              (integer_mod_ring 2)
              (\sg. ring_matrix_map mgs_red2 (lt_lift_of (rb sg)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `rb:(A->A)->int^2^2`; `lt_lift_of`]
    MGSG_R2_RESIDUAL) THEN
  ASM_REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM] THEN
  REWRITE_TAC[residual_galois_rep] THEN
  DISCH_THEN(LABEL_TAC "hom" o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MGSG_R2_GENERATORS) THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:A->A` (X_CHOOSE_THEN `gt:A->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_matrix_map mgs_red2 (lt_lift_of ((rb:(A->A)->int^2^2) I)) =
    ring_mat2 (&1) (&0) (&0) (&1)`
  ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; CONJUNCT2 GENERAL_LINEAR_GROUP;
                RING_MATRIX_1_MAT2; INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map mgs_red2
      (lt_lift_of ((rb:(A->A)->int^2^2) ((gt:A->A) o (gs:A->A)))) =
    ring_mat2 (&0) (&1) (&1) (&0)`
  ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o SPECL [`gt:A->A`; `gs:A->A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP;
                    CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; MGSG_Z2_CARRIER_CASES] THEN
    REWRITE_TAC[INTEGER_MOD_RING; RING_MAT2_EQ] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(I:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I) /\
    (gt:A->A) o gs IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPEC `galois_group(subfield_generated (k:A ring) {},k) I`
        GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) {},k) I`;
                     `gt:A->A`; `gs:A->A`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((I:A->A) = gs) /\ ~((I:A->A) = gt) /\ ~((I:A->A) = gt o gs) /\
    ~((gs:A->A) = gt) /\ ~((gs:A->A) = gt o gs) /\ ~((gt:A->A) = gt o gs)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `\sg:A->A. ring_matrix_map mgs_red2
                  (lt_lift_of ((rb:(A->A)->int^2^2) sg))`) THEN
    ASM_REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_absolutely_irreducible] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring 2`;
    `galois_group(subfield_generated (k:A ring) {},k) I`;
    `\sg:A->A. ring_matrix_map mgs_red2
                 (lt_lift_of ((rb:(A->A)->int^2^2) sg))`]
   ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV;
      USE_THEN "hom" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`m11:int`; `m12:int`; `m21:int`; `m22:int`] THEN
  DISCH_THEN(LABEL_TAC "car") THEN
  EXISTS_TAC `{(I:A->A), gs, gt, gt o gs}` THEN
  EXISTS_TAC
   `\g:A->A. if g = (gt:A->A) o (gs:A->A) then (m11 + m21 + m22) rem &2
             else if g = gt then (m12 + m21) rem &2
             else if g = gs then (m11 + m22) rem &2
             else (m12 + m21 + m22) rem &2` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM];
    REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2; RING_MAT2_COMPONENT] THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN
    SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; INTEGER_MOD_RING;
                    INTEGER_MOD_RING_CARRIER_REM] THEN
    REMOVE_THEN "car" MP_TAC THEN
    REWRITE_TAC[MGSG_Z2_CARRIER_CASES; IMP_CONJ] THEN
    REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The representation modulo sqrt -2 of the data of Langlands and Tunnell.   *)
(* ------------------------------------------------------------------------- *)

let MG_S_R2 = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h.
     mgs_lt_data k w rb psi iota N1 f1 N b h
     ==> residual_galois_rep (subfield_generated k {},k) I (integer_mod_ring 2)
           (\sg. ring_matrix_map mgs_red2 (psi(rb sg))) /\
         galois_rep_absolutely_irreducible (subfield_generated k {},k) I
           (integer_mod_ring 2)
           (\sg. ring_matrix_map mgs_red2 (psi(rb sg)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_lt_data] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `rb:(A->A)->int^2^2`;
                 `psi:int^2^2->(int#int)^2^2`] MGSG_R2_RESIDUAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "res2")] THEN
  CONJ_TAC THENL [USE_THEN "res2" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_TRACE THEN
  EXISTS_TAC
   `\sg:A->A. ring_matrix_map mgs_red2
                (lt_lift_of ((rb:(A->A)->int^2^2) sg))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_2];
    MP_TAC(ISPECL [`k:A ring`; `rb:(A->A)->int^2^2`; `lt_lift_of`]
      MGSG_R2_RESIDUAL) THEN
    ASM_REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM] THEN
    SIMP_TAC[residual_galois_rep];
    USE_THEN "res2" MP_TAC THEN SIMP_TAC[residual_galois_rep];
    MATCH_MP_TAC MGSG_R2_LIFT_ABSOLUTELY_IRREDUCIBLE THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`zsqrtd_ring(--(&2))`; `integer_mod_ring 2`; `mgs_red2`;
      `lt_lift_of ((rb:(A->A)->int^2^2) g)`] RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL
     [`zsqrtd_ring(--(&2))`; `integer_mod_ring 2`; `mgs_red2`;
      `(psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) g)`]
     RING_MATRIX_TRACE_MAP) THEN
    REWRITE_TAC[MGSG_RED2_HOMOMORPHISM; RING_MATRIX_ZSQRTD_RING] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LT_SECTION_TRACE_LIFT_OF THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MGSG_RB_IN_GL THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 3. The system modulo 2 of the form: l |-> FST(b l).                       *)
(* ========================================================================= *)

let MGSG_THETA_INT_INL = prove
 (`!(kf:K ring) (c:num->int) l.
        ml_theta_int kf c (INL l) = ring_of_int kf (c l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_theta_int] THEN
  SUBGOAL_THEN `?l':num. (INL l:num+int) = INL l'`
   (fun th -> REWRITE_TAC[th; OUTL]) THEN
  MESON_TAC[]);;

(* At a Frobenius element at p not dividing 3 N the trace modulo sqrt -2 is  *)
(* the first coordinate of b p modulo 2.                                     *)
let MGSG_TH2_FROBENIUS = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h p v m sg.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\
        prime p /\ ~(p divides 3 * N) /\ valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p sg
        ==> ring_matrix_trace (integer_mod_ring 2)
              (ring_matrix_map mgs_red2 (psi(rb sg))) =
            FST(b p) rem &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_lt_data] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`zsqrtd_ring(--(&2))`; `integer_mod_ring 2`; `mgs_red2`;
    `(psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) sg)`]
   RING_MATRIX_TRACE_MAP) THEN
  REWRITE_TAC[MGSG_RED2_HOMOMORPHISM; RING_MATRIX_ZSQRTD_RING] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[mgs_red2] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

let MGSG_TH2_NON_EISENSTEIN = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h (kf:K ring) sp.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\ field kf /\
        ring_char kf = 2 /\ FINITE sp
        ==> ml_non_eisenstein kf sp (ml_theta_int kf (\l. FST(b l)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ml_non_eisenstein; MGSG_THETA_INT_INL] THEN
  X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MG_S_R2) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [mgs_lt_data]) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring 2`;
    `\sg:A->A. ring_matrix_map mgs_red2
       ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) sg))`;
    `2 * m0`; `sp UNION {p:num | p divides 3 * N}`]
   GALOIS_REP_FROBENIUS_CONG_1_NONUNIPOTENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; MULT_EQ_0; ARITH_EQ;
                 FINITE_UNION; FINITE_DIVISORS];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
     STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(p == 1) (mod (2 * m0))` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (kf:K ring) (p + 1) = ring_0 kf` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_2; EVEN_ADD; ARITH_EVEN] THEN
    REWRITE_TAC[NOT_EVEN; ODD_MOD] THEN
    MP_TAC(SPECL [`p:num`; `1`; `2 * m0`; `2`] CONG_DIVIDES_MODULUS) THEN
    ASM_REWRITE_TAC[MATCH_MP DIVIDES_RMUL (SPEC `2` DIVIDES_REFL)] THEN
    REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_OF_INT_EQ_0; GSYM INT_REM_EQ_0] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
    `f1:complex->complex`; `N:num`; `b:num->int#int`;
    `h:complex->complex`; `p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]
   MGSG_TH2_FROBENIUS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Finite lemmas on GL2(F_3) and GL2(F_2), by cases.                         *)
(* ------------------------------------------------------------------------- *)

(* An element x of SL2(F_3) or its product with (1 2; 0 1) has nonzero trace *)
(* and is not 1 or -1 (it has order 3 or 6).                                 *)
let MGSG_F3_ORDER_3_6 = prove
 (`!x:int^2^2.
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3) x = &1
        ==> ~(ring_matrix_trace (integer_mod_ring 3) x = &0) /\
            ~(x = ring_mat2 (&1) (&0) (&0) (&1)) /\
            ~(x = ring_mat2 (&2) (&0) (&0) (&2)) \/
            ring_matrix_det (integer_mod_ring 3)
              (ring_matrix_mul (integer_mod_ring 3) x
                 (ring_mat2 (&1) (&2) (&0) (&1))) = &1 /\
            ~(ring_matrix_trace (integer_mod_ring 3)
               (ring_matrix_mul (integer_mod_ring 3) x
                  (ring_mat2 (&1) (&2) (&0) (&1))) = &0) /\
            ~(ring_matrix_mul (integer_mod_ring 3) x
                (ring_mat2 (&1) (&2) (&0) (&1)) =
              ring_mat2 (&1) (&0) (&0) (&1)) /\
            ~(ring_matrix_mul (integer_mod_ring 3) x
                (ring_mat2 (&1) (&2) (&0) (&1)) =
              ring_mat2 (&2) (&0) (&0) (&2))`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[LT_Z3_CARRIER_CASES; IMP_CONJ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2;
           LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[LT_Z3_UNIT_CASES; RING_MAT2_EQ; ring_sub; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let MGSG_Z2_UNIT_CASES = prove
 (`!a. ring_unit (integer_mod_ring 2) a <=> a = &1`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_unit]) THEN
    REWRITE_TAC[MGSG_Z2_CARRIER_CASES] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ACCEPT_TAC) THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[ring_unit; INTEGER_MOD_RING; INT_MUL_LZERO; INT_REM_ZERO] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_unit; MGSG_Z2_CARRIER_CASES] THEN
    EXISTS_TAC `&1:int` THEN REWRITE_TAC[INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* An element of GL2(F_2) of trace 0 has square 1, so its powers have        *)
(* trace 0.                                                                  *)
let MGSG_F2_TRACE_ZERO_SQUARE = prove
 (`!y:int^2^2.
        y IN group_carrier(general_linear_group(integer_mod_ring 2)) /\
        ring_matrix_trace (integer_mod_ring 2) y = &0
        ==> ring_matrix_mul (integer_mod_ring 2) y y =
            ring_matrix_1 (integer_mod_ring 2)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[MGSG_Z2_CARRIER_CASES; IMP_CONJ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2;
           RING_MATRIX_MUL_MAT2; MGSG_Z2_CARRIER_CASES] THEN
  REWRITE_TAC[MGSG_Z2_UNIT_CASES; RING_MATRIX_1_MAT2; RING_MAT2_EQ; ring_sub;
              INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let MGSG_F2_TRACE_ZERO_POW = prove
 (`!(y:int^2^2) j.
        y IN group_carrier(general_linear_group(integer_mod_ring 2)) /\
        ring_matrix_trace (integer_mod_ring 2) y = &0
        ==> ring_matrix_trace (integer_mod_ring 2)
              (group_pow (general_linear_group(integer_mod_ring 2)) y j) =
            &0`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. ring_matrix_trace (integer_mod_ring 2)
          (group_pow (general_linear_group(integer_mod_ring 2))
                     (y:int^2^2) j) = &0 /\
        ring_matrix_trace (integer_mod_ring 2)
          (group_pow (general_linear_group(integer_mod_ring 2))
                     y (SUC j)) = &0`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[group_pow] THEN ASM_SIMP_TAC[GROUP_MUL_RID] THEN
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
    SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_1] THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_pow (general_linear_group(integer_mod_ring 2))
              (y:int^2^2) (SUC(SUC j)) =
    group_pow (general_linear_group(integer_mod_ring 2)) y j`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[group_pow] THEN
  MP_TAC(ISPECL
   [`general_linear_group(integer_mod_ring 2):(int^2^2)group`;
    `y:int^2^2`; `y:int^2^2`;
    `group_pow (general_linear_group(integer_mod_ring 2))
               (y:int^2^2) j`] GROUP_MUL_ASSOC) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(integer_mod_ring 2)) (y:int^2^2) y =
    group_id (general_linear_group(integer_mod_ring 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC MGSG_F2_TRACE_ZERO_SQUARE THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_POW]]);;

(* A section of the reduction, modulo sqrt -2, has trace 1 at the elements   *)
(* of order 3 or 6.                                                          *)
let MGSG_PSI_TRACE_ODD = prove
 (`!(psi:int^2^2->(int#int)^2^2) x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!y. y IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi y) = y) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3) x = &1 /\
        ~(ring_matrix_trace (integer_mod_ring 3) x = &0) /\
        ~(x = ring_mat2 (&1) (&0) (&0) (&1)) /\
        ~(x = ring_mat2 (&2) (&0) (&0) (&2))
        ==> ring_matrix_trace (integer_mod_ring 2)
              (ring_matrix_map mgs_red2 (psi x)) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`zsqrtd_ring(--(&2))`; `integer_mod_ring 2`; `mgs_red2`;
    `(psi:int^2^2->(int#int)^2^2) x`] RING_MATRIX_TRACE_MAP) THEN
  REWRITE_TAC[MGSG_RED2_HOMOMORPHISM; RING_MATRIX_ZSQRTD_RING] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
    LT_SECTION_TRACE_EXPLICIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[mgs_red2; FST] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* An element of the Galois group with cyclotomic character 3 modulo 4 at    *)
(* which the representation modulo sqrt -2 has trace 1.                      *)
(* ------------------------------------------------------------------------- *)

let MGSG_Z4_CARRIER_CASES = prove
 (`!a. a IN ring_carrier(integer_mod_ring 4) <=>
       a = &0 \/ a = &1 \/ a = &2 \/ a = &3`,
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN INT_ARITH_TAC);;

let MGSG_Z4_UNIT_SQUARE = prove
 (`!c. ring_unit (integer_mod_ring 4) c
       ==> ring_mul (integer_mod_ring 4) c c = &1`,
  GEN_TAC THEN REWRITE_TAC[ring_unit; MGSG_Z4_CARRIER_CASES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c")
   (X_CHOOSE_THEN `b:int` (CONJUNCTS_THEN2 (LABEL_TAC "b") MP_TAC))) THEN
  REMOVE_THEN "b" MP_TAC THEN REMOVE_THEN "c" MP_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let MGSG_TH2_ELEMENT = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h.
        mgs_lt_data k w rb psi iota N1 f1 N b h
        ==> ?s. s IN group_carrier
                      (galois_group(subfield_generated k {},k) I) /\
                cyclotomic_character k 4 s = &3 /\
                ring_matrix_trace (integer_mod_ring 2)
                  (ring_matrix_map mgs_red2 (psi(rb s))) = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_lt_data] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `12`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `4`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z4:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `4`; `z4:A`] CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(LABEL_TAC "h4") THEN
  MP_TAC(ISPECL [`k:A ring`; `12`; `z:A`]
    CYCLOTOMIC_CHARACTER_EPIMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; ARITH_EQ]; ALL_TAC] THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_ALT; group_image; SUBSET; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `&7:int` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit;
                IN_INTEGER_MOD_RING_CARRIER] THEN
    CONJ_TAC THENL
     [CONV_TAC INT_REDUCE_CONV;
      EXISTS_TAC `&7:int` THEN REWRITE_TAC[INTEGER_MOD_RING] THEN
      CONV_TAC INT_REDUCE_CONV];
    DISCH_THEN(X_CHOOSE_THEN `g0:A->A`
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))] THEN
  SUBGOAL_THEN `ring_automorphism (k:A ring) g0` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cyclotomic_character (k:A ring) 3 g0 = &1 /\
    cyclotomic_character k 4 g0 = &3`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `3`; `12`; `z:A`; `g0:A->A`]
        CYCLOTOMIC_CHARACTER_DIVIDES);
      MP_TAC(ISPECL [`k:A ring`; `4`; `12`; `z:A`; `g0:A->A`]
        CYCLOTOMIC_CHARACTER_DIVIDES)] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    (ANTS_TAC THENL
      [CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
       DISCH_THEN SUBST1_TAC]) THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      general_linear_group(integer_mod_ring 3)) (rb:(A->A)->int^2^2)`
   (LABEL_TAC "rbh") THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [residual_galois_rep]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (&1) (&1) (&0) (&1) IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  MP_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[LT_Z3_UNIT_CASES; LT_Z3_CARRIER_CASES; ring_sub;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:A->A`
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(g1:A->A) o g1 IN
    group_carrier(galois_group(subfield_generated k {},k) I) /\
    (rb:(A->A)->int^2^2) (g1 o g1) = ring_mat2 (&1) (&2) (&0) (&1) /\
    cyclotomic_character k 4 (g1 o g1) = &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) {},k) I`;
                     `g1:A->A`; `g1:A->A`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      USE_THEN "rbh" (MP_TAC o SPECL [`g1:A->A`; `g1:A->A`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP;
                      CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
      DISCH_THEN SUBST1_TAC THEN
      CONV_TAC(LAND_CONV LT_Z3_MAT2_MUL_CONV) THEN REFL_TAC;
      USE_THEN "h4" (MP_TAC o SPECL [`g1:A->A`; `g1:A->A`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; CONJUNCT2 UNIT_GROUP] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC MGSG_Z4_UNIT_SQUARE THEN
      USE_THEN "h4" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rb:(A->A)->int^2^2) g0 IN
    group_carrier(general_linear_group(integer_mod_ring 3)) /\
    ring_matrix_det (integer_mod_ring 3) (rb g0) = &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MGSG_RB_IN_GL THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `(rb:(A->A)->int^2^2) g0` MGSG_F3_ORDER_3_6) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [EXISTS_TAC `g0:A->A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MGSG_PSI_TRACE_ODD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(g0:A->A) o (g1 o g1)` THEN
  SUBGOAL_THEN
   `(rb:(A->A)->int^2^2) (g0 o (g1 o g1)) =
    ring_matrix_mul (integer_mod_ring 3) (rb g0)
      (ring_mat2 (&1) (&2) (&0) (&1))`
   (LABEL_TAC "rbs") THENL
   [USE_THEN "rbh" (MP_TAC o SPECL [`g0:A->A`; `(g1:A->A) o g1`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; CONJUNCT2 GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g0:A->A) o (g1 o g1) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) {},k) I`;
                   `g0:A->A`; `(g1:A->A) o g1`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "h4" (MP_TAC o SPECL [`g0:A->A`; `(g1:A->A) o g1`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; CONJUNCT2 UNIT_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV;
    MATCH_MP_TAC MGSG_PSI_TRACE_ODD THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rbs" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MGSG_RB_IN_GL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The prime r0 = 3 mod 4: Frobenius density at the element above.           *)
(* ------------------------------------------------------------------------- *)

let MGSG_HOMOMORPHISM_CONJUGATION_POW = prove
 (`!(G:A group) (H:B group) (f:A->B) c x j.
        group_homomorphism(G,H) f /\
        c IN group_carrier G /\ x IN group_carrier G
        ==> f(group_conjugation G c (group_pow G x j)) =
            group_conjugation H (f c) (group_pow H (f x) j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_conjugation] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_INV th;
                 MATCH_MP GROUP_HOMOMORPHISM_POW th;
                 GROUP_MUL; GROUP_INV; GROUP_POW]));;

let MGSG_MOD4_LEMMA = prove
 (`!p j. prime p /\ ~(p = 2) /\ (&(p MOD 4) pow j) rem &4 = &3
         ==> (p == 3) (mod 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ODD p` MP_TAC THENL [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `4`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) MP_TAC) THEN
  REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH] THEN
  UNDISCH_TAC `(&(p MOD 4) pow j) rem &4 = &3` THEN
  SPEC_TAC(`p MOD 4`,`r:num`) THEN GEN_TAC THEN
  DISCH_THEN(fun pw -> DISCH_THEN(fun lt ->
    MP_TAC pw THEN
    MP_TAC(MATCH_MP (ARITH_RULE
     `r < 4 ==> r = 0 \/ r = 1 \/ r = 2 \/ r = 3`) lt))) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[INT_POW_ONE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let MGSG_TH2_R0 = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h sp.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\ FINITE sp
        ==> ?r0. prime r0 /\ 5 <= r0 /\ ~(r0 IN sp) /\ (r0 == 3) (mod 4) /\
                 ~(FST(b r0) rem &2 = &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MGSG_TH2_ELEMENT) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP MG_S_R2) THEN
  REWRITE_TAC[residual_galois_rep] THEN
  DISCH_THEN(LABEL_TAC "r2h" o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [mgs_lt_data]) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `4`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z4:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `4`; `z4:A`] CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(LABEL_TAC "h4") THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      general_linear_group(integer_mod_ring 3)) (rb:(A->A)->int^2^2)`
   (LABEL_TAC "rbh") THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [residual_galois_rep]);
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `(z4:A) INSERT s0`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `s:A->A`;
                 `(2 INSERT sp) UNION {p:num | p divides 3 * N}`]
    FROBENIUS_DENSITY_GALOIS_GROUP_UNCOND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_INSERT; FINITE_DIVISORS; MULT_EQ_0;
                 ARITH_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_INSERT; IN_ELIM_THM; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
   (X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `j:num`
     STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated (k:A ring) {},k) I
        (v,m) p (f:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `u:A->A =
    group_conjugation
      (galois_group(subfield_generated (k:A ring) {},k) I) c
      (group_pow (galois_group(subfield_generated k {},k) I) f j)` THEN
  SUBGOAL_THEN
   `(u:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rb:(A->A)->int^2^2) s = rb u` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
      `rb:(A->A)->int^2^2`; `s0:A->bool`; `s:A->A`; `u:A->A`]
     GALOIS_REP_FIXED_SET_AGREE) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(s0:A->bool) SUBSET e` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 IN group_carrier(unit_group(integer_mod_ring 4))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit;
                IN_INTEGER_MOD_RING_CARRIER] THEN
    CONJ_TAC THENL
     [CONV_TAC INT_REDUCE_CONV;
      EXISTS_TAC `&3:int` THEN REWRITE_TAC[INTEGER_MOD_RING] THEN
      CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism (k:A ring) s /\ ring_automorphism k u`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GALOIS_GROUP_RING_AUTOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `cyclotomic_character (k:A ring) 4 u = &3` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `4`; `z4:A`; `u:A->A`; `&3:int`]
      CYCLOTOMIC_CHARACTER_UNIQUE) THEN
    MP_TAC(ISPECL [`k:A ring`; `4`; `z4:A`; `s:A->A`; `&3:int`]
      CYCLOTOMIC_CHARACTER_UNIQUE) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A->A. x IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> cyclotomic_character k 4 x IN
                 group_carrier(unit_group(integer_mod_ring 4))`
  ASSUME_TAC THENL
   [USE_THEN "h4" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((cyclotomic_character (k:A ring) 4 f) pow j) rem &4 = &3`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:A ring) {},k) I`;
      `unit_group(integer_mod_ring 4)`; `cyclotomic_character (k:A ring) 4`;
      `c:A->A`; `f:A->A`; `j:num`] MGSG_HOMOMORPHISM_CONJUGATION_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_conjugation (unit_group(integer_mod_ring 4))
        (cyclotomic_character (k:A ring) 4 c)
        (group_pow (unit_group(integer_mod_ring 4))
           (cyclotomic_character k 4 f) j) =
      group_pow (unit_group(integer_mod_ring 4))
        (cyclotomic_character k 4 f) j`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ABELIAN_GROUP_CONJUGATION THEN
      ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; GROUP_POW];
      ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP_POW; INTEGER_MOD_RING_POW] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `cyclotomic_character (k:A ring) 4 f = &(p MOD 4)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
      VALUATION_LIES_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `4`;
                   `z4:A`; `f:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM] THEN
    ANTS_TAC THENL
     [SUBST1_TAC(ARITH_RULE `4 = 2 * 2`) THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; PRIME_2];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&(p MOD 4) pow j) rem &4 = &3` ASSUME_TAC THENL
   [UNDISCH_TAC
     `((cyclotomic_character (k:A ring) 4 f) pow j) rem &4 = &3` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A->A. x IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_map mgs_red2
                   ((psi:int^2^2->(int#int)^2^2)
                      ((rb:(A->A)->int^2^2) x)) IN
                 group_carrier(general_linear_group(integer_mod_ring 2))`
   (LABEL_TAC "r2in") THENL
   [USE_THEN "r2h" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_matrix_trace (integer_mod_ring 2)
        (ring_matrix_map mgs_red2
          ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) f))) = &0)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_matrix_trace (integer_mod_ring 2)
        (ring_matrix_map mgs_red2
          ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) s))) = &1` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:A ring) {},k) I`;
      `general_linear_group(integer_mod_ring 2):(int^2^2)group`;
      `\sg:A->A. ring_matrix_map mgs_red2
         ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) sg))`;
      `c:A->A`; `f:A->A`; `j:num`] MGSG_HOMOMORPHISM_CONJUGATION_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[group_conjugation; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    MP_TAC(ISPECL
     [`integer_mod_ring 2`;
      `ring_matrix_map mgs_red2
         ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) c))`;
      `group_pow (general_linear_group(integer_mod_ring 2))
         (ring_matrix_map mgs_red2
           ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) f))) j`]
     RING_MATRIX_TRACE_CONJUGATE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP] THEN
        USE_THEN "r2in" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(MESON[IN_GENERAL_LINEAR_GROUP]
         `!r (y:int^2^2). y IN group_carrier(general_linear_group r)
                          ==> ring_matrix r y`) THEN
        MATCH_MP_TAC GROUP_POW THEN
        USE_THEN "r2in" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`ring_matrix_map mgs_red2
         ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) f))`;
      `j:num`] MGSG_F2_TRACE_ZERO_POW) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "r2in" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `~(p = 3)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(3 divides 3 * N)` THEN REWRITE_TAC[] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1];
      ALL_TAC] THEN
    MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN
    UNDISCH_TAC `~(p = 1)` THEN UNDISCH_TAC `~(p = 3)` THEN
    ASM_REWRITE_TAC[] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC)
     (ARITH_RULE `q = 0 \/ q = 1 \/ 2 <= q`) THEN
    ARITH_TAC;
    MATCH_MP_TAC MGSG_MOD4_LEMMA THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
      `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
      `f1:complex->complex`; `N:num`; `b:num->int#int`;
      `h:complex->complex`; `p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]
     MGSG_TH2_FROBENIUS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC]]);;

let MG_S_TH2 = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h (kf:K ring) sp.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\ field kf /\ ring_char kf = 2 /\
       FINITE sp
     ==> ml_non_eisenstein kf sp (ml_theta_int kf (\l. FST(b l))) /\
         ?r0. prime r0 /\ 5 <= r0 /\ ~(r0 IN sp) /\ (r0 == 3) (mod 4) /\
              ~(ring_of_int kf (FST(b r0)) = ring_0 kf)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
      `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
      `f1:complex->complex`; `N:num`; `b:num->int#int`;
      `h:complex->complex`; `kf:K ring`; `sp:num->bool`]
     MGSG_TH2_NON_EISENSTEIN) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[RING_OF_INT_EQ_0; GSYM INT_REM_EQ_0] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
      `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
      `f1:complex->complex`; `N:num`; `b:num->int#int`;
      `h:complex->complex`; `sp:num->bool`] MGSG_TH2_R0) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 4. The quadratic character modulo an odd prime q on the Galois group.     *)
(* ========================================================================= *)

(* A finite field in which -1 is not 1 has a non-square.                     *)
let MGSG_FINITE_FIELD_NONSQUARE = prove
 (`!r:A ring.
        field r /\ FINITE(ring_carrier r) /\
        ~(ring_neg r (ring_1 r) = ring_1 r)
        ==> ?c. c IN ring_carrier r /\ ~(c = ring_0 r) /\
                ~(?y. y IN ring_carrier r /\ ring_mul r y y = c)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`]) THEN
  MP_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] (ISPECL
   [`{x:A | x IN ring_carrier r /\ ~(x = ring_0 r)}`;
    `\y:A. ring_mul r y y`] SURJECTIVE_IFF_INJECTIVE)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier (r:A ring)` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> (p <=> q) ==> F`) THEN CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(c:A = ring_0 r)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[RING_MUL_LZERO; RING_0];
    DISCH_THEN(MP_TAC o SPECL [`ring_neg r (ring_1 r):A`; `ring_1 r:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_1; RING_NEG_EQ_0; FIELD_NONTRIVIAL;
                   RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG; RING_MUL];
      ASM_REWRITE_TAC[]]]);;

let MGSG_NONSQUARE_MOD_PRIME = prove
 (`!q. prime q /\ ~(q = 2)
       ==> ?c. c IN group_carrier(unit_group(integer_mod_ring q)) /\
               ~(?y. y IN ring_carrier(integer_mod_ring q) /\
                     ring_mul (integer_mod_ring q) y y = c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `integer_mod_ring q` MGSG_FINITE_FIELD_NONSQUARE) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               PRIME_IMP_NZ] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REM_DOWN_CONV) THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `(--(&1:int) == &1) (mod n) ==> n divides &2`)) THEN
    REWRITE_TAC[GSYM num_divides] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:int` THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT;
               FIELD_INTEGER_MOD_RING]);;

let MG_S_EPS_GALOIS = prove
 (`!(k:A ring) q (kf:K ring).
     qbar_setting k /\ prime q /\ ~(q = 2) /\ field kf
     ==> (!l v m sg.
             prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
             is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
             ==> mgs_quad q kf (cyclotomic_character k q sg) =
                 mgs_quad q kf (ring_of_num (integer_mod_ring q) l)) /\
         (?v m sg.
             valuation_lies_over k (v,m) q /\
             sg IN group_carrier
                    (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m) /\
             mgs_quad q kf (cyclotomic_character k q sg) =
             ring_neg kf (ring_1 kf))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `zq:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[INTEGER_MOD_RING_OF_NUM] THEN
    SUBGOAL_THEN
     `(sg:A->A) IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated (k:A ring) {},k) I
          (v,m) l (sg:A->A)` THEN
      REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
      MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`; `l:num`;
                   `sg:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
      VALUATION_LIES_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`; `q:num`;
                   `zq:A`; `sg:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] LT_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
   (X_CHOOSE_THEN `s:A->A` (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `q:num` MGSG_NONSQUARE_MOD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `zq:A`]
    QBAR_CYCLOTOMIC_INERTIA_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[GROUP_EPIMORPHISM_ALT; group_image; SUBSET; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `c:int` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:A->A`
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
  ASM_REWRITE_TAC[mgs_quad] THEN
  MATCH_MP_TAC QBAR_INERTIA_GROUP_INTEGERS_SUBSET_VALUATION THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]);;

the_interface := mg_s_galois2_saved_interface;;
type_invention_error := mg_s_galois2_saved_tie;;
