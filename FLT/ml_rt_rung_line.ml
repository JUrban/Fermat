(* ========================================================================= *)
(* MODULARITY LIFTING ON RINGS OF TRACES: THE RUNG THAT ADDS A LINE AT A     *)
(* PRIME.                                                                    *)
(*                                                                           *)
(* Two levels of Hecke data over the coefficient ring l (FLT/                *)
(* ml_rt_defs.ml, ml_rt_types.ml): the lower one of the type                 *)
(* (Smin,ins,lin,zl,cp), with a point piT1 and its pairing; the upper one of *)
(* the type (Smin,ins,t INSERT lin,zl,cp), with a point in the full sense.   *)
(* Here t is a prime other than p outside Smin, ins and lin, f a Frobenius   *)
(* element at a place over t, and al a root in l of X^2 - a X + t over the   *)
(* residual scalar zl t, a the trace of the lower point at f. The two levels *)
(* are linked with the constant al^2 - 1 (ml_rung_link), and the traces of   *)
(* the two points agree.                                                     *)
(*                                                                           *)
(*   ML_RT_RUNG_LINE   if the lower module is free over the lower Hecke      *)
(*       ring, that ring is a complete intersection over l, and every lift   *)
(*       of the lower type over the dual numbers of the quotients of l has   *)
(*       the traces of a point of it, then the upper module is free over the *)
(*       upper Hecke ring, that ring is a complete intersection over l, and  *)
(*       every lift of the upper type over a finite local l-algebra, on any  *)
(*       type, has the traces of a point of it.                              *)
(*                                                                           *)
(* The proof is that of the rungs (FLT/ml_rt_rung_common.ml) with the        *)
(* cotangent bound of FLT/rungbound_line.ml. What belongs to the line:       *)
(*   ML_LIFT_TYPE_LINE_OF_POINT_ROOT, ML_RT_RUNG_LINE_LOWER   the lower lift *)
(*       has the upper type: it is unramified at t, and zl t is a simple     *)
(*       root of the characteristic polynomial of r at f;                    *)
(*   ML_GALOIS_REP_LINE_AT_FROB_CONDITION, ML_LIFT_TYPE_LINE_FROB_CONDITION  *)
(*       a lift of a type with a line at t has the line condition of         *)
(*       FLT/ml_rt_line.ml at every place over t;                            *)
(*   ML_LIFT_TYPE_LINE_OF_TRIVIAL_INERTIA   a lift of the upper type that is *)
(*       trivial on the inertia group of a place over t has the lower type;  *)
(*   ML_RT_RUNG_LINE_BOUND   the cotangent bound at a cover of the two       *)
(*       levels: the length at the cover is at most the length at the lower  *)
(*       Hecke ring plus the length of l / (al^2 - 1).                       *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)

let ml_rt_rung_line_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ml_rung_cover, ML_LIFT_TYPE_DET_FROBENIUS, ML_RUNG_COVER_FRAME,
   ML_RUNG_COVER_POINT, ML_RUNG_COVER_TAME, ML_RT_RUNG; in its closure
   FLT/ml_rt_types.ml, ml_rt_defs.ml, tracelifts.ml *)
needs "FLT/ml_rt_rung_common.ml";;
type_invention_error := false;;
(* LENGTH_COTANGENT_LE_ADD_LINE_REP; in its closure FLT/ml_rt_line.ml:
   ml_line_frob_condition, ML_LINE_CONDITION_OF_MATRIX_LINE *)
needs "FLT/rungbound_line.ml";;
needs "FLT/ml_rt_linecond.ml";;
type_invention_error := true;;

let ml_rt_rung_line_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A tool: the conjunction of the assumptions with the given labels, in      *)
(* that order, is passed to a theorem tactic.                                *)
(* ------------------------------------------------------------------------- *)

let mlrgl_conj_then (ls:string list) (ttac:thm_tactic) : tactic =
  fun (asl,w as gl) ->
    ttac (end_itlist CONJ (map (fun s -> assoc s asl) ls)) gl;;

(* ========================================================================= *)
(* LEMMAS ON THE TYPE OF A LIFT AT A PRIME WITH A LINE.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A finite algebra b over a noetherian ring l that is complete for the      *)
(* kernel of a residue map onto k, with a residue map of its own onto k over *)
(* that of l, is complete for the kernel of its residue map (MLXB_TRACE_RING *)
(* of FLT/tracelifts.ml at the whole ring).                                  *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_FINITE_ALGEBRA_RESIDUE_MAP = prove
 (`!(l:L ring) (k:K ring) (pl:L->K) (b:B ring) (hb:L->B) (pb:B->K).
        noetherian_ring l /\ residue_map (l,k) pl /\
        adically_complete l (ring_kernel (l,k) pl) /\
        finite_algebra (l,b) hb /\ residue_map (b,k) pb /\
        (!c. c IN ring_carrier l ==> pb (hb c) = pl c)
        ==> noetherian_ring b /\
            adically_complete b (ring_kernel (b,k) pb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`; `k:K ring`; `pl:L->K`; `b:B ring`; `hb:L->B`; `pb:B->K`;
    `ring_carrier (b:B ring)`] MLXB_TRACE_RING) THEN
  ASM_REWRITE_TAC[CARRIER_SUBRING_OF; SUBRING_GENERATED_RING_CARRIER] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:L ring` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `finite_algebra (l:L ring,b:B ring) hb` THEN
    SIMP_TAC[finite_algebra];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE LINE FROM A ROOT AT A POINT. A lift rho of a type over a complete     *)
(* local ring a, t a prime other than p at which the type asks nothing (so   *)
(* rho is unramified at t), f a Frobenius element at a place over t, and a   *)
(* homomorphism x of a to a ring l over the residue maps such that           *)
(* X^2 - a X + t, a the trace of x o rho at f, has a root al in l over the   *)
(* residual scalar zl t, the determinant of r at f not being zl t ^ 2: rho   *)
(* has the type with a line at t. For zl t is then a simple root of the      *)
(* characteristic polynomial of r at f, whose constant term is t             *)
(* (ML_LIFT_TYPE_DET_FROBENIUS of FLT/ml_rt_rung_common.ml), and             *)
(* ML_LIFT_TYPE_LINE_OF_UNRAMIFIED of FLT/ml_rt_types.ml applies.            *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_LINE_OF_POINT_ROOT = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho (l:L ring) pl (x:B->L) t v m f al.
        qbar_setting qb /\ prime p /\
        residue_map (a,k) pa /\ adically_complete a (ring_kernel (a,k) pa) /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho /\
        prime t /\ ~(t = p) /\
        ~(t IN Smin) /\ ~(t IN ins) /\ ~(t IN lin) /\
        valuation_lies_over qb (v,m) t /\
        f IN group_carrier
               (decomposition_group (subfield_generated qb {},qb) I
                  (m INTER ring_carrier (ring_of_integers qb))) /\
        (!y. y IN ring_carrier (ring_of_integers qb)
             ==> ring_sub qb (f y) (ring_pow qb y t) IN m) /\
        ~(ring_matrix_det k (r f) = ring_mul k (zl t) (zl t)) /\
        ring_homomorphism (l,k) pl /\ ring_homomorphism (a,l) x /\
        (!y. y IN ring_carrier a ==> pl (x y) = pa y) /\
        al IN ring_carrier l /\ pl al = zl t /\
        ring_add l
          (ring_sub l (ring_pow l al 2)
             (ring_mul l
                (ring_matrix_trace l (ring_matrix_map x (rho f))) al))
          (ring_of_num l t) = ring_0 l
        ==> ml_lift_type qb (k,r) p (Smin,ins,t INSERT lin,zl,cp) (a,pa)
              rho`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pp"; "resa"; "cpa"; "ty"; "pt"; "tp"; "ts"; "ti"; "tl"; "plc";
    "fd"; "fc"; "ne"; "hpl"; "hx"; "xp"; "ala"; "alr"; "aleq"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "ty" (fun th ->
    let th1 = GEN_REWRITE_RULE I [ml_lift_type] th in
    LABEL_TAC "ad" (CONJUNCT1 th1) THEN
    LABEL_TAC "lf" (CONJUNCT1(CONJUNCT2 th1))) THEN
  USE_THEN "ad" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  USE_THEN "fd" (LABEL_TAC "fin" o
    MATCH_MP ML_TYPE_DECOMPOSITION_IN_GALOIS) THEN
  SUBGOAL_THEN `ring_matrix (a:B ring) ((rho:(A->A)->B^2^2) f)`
  (LABEL_TAC "mat") THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_frobenius_at (subfield_generated (qb:A ring) {},qb) I (v,m) t
      (f:A->A)`
  (LABEL_TAC "frob") THENL
   [MP_TAC(ISPECL [`qb:A ring`; `t:num`; `v:A->bool`; `m:A->bool`;
                   `t:num`; `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pl:L->K)
      (ring_matrix_trace l
         (ring_matrix_map (x:B->L) ((rho:(A->A)->B^2^2) f))) =
    ring_matrix_trace k ((r:(A->A)->K^2^2) f)`
  (LABEL_TAC "trk") THENL
   [MP_TAC(ISPECL
     [`l:L ring`; `k:K ring`; `pl:L->K`;
      `ring_matrix_map (x:B->L) ((rho:(A->A)->B^2^2) f)`]
     RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`a:B ring`; `x:B->L`; `pl:L->K`; `pa:B->K`;
      `(rho:(A->A)->B^2^2) f`] MLXB_MATRIX_MAP_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "lf" MATCH_MP_TAC THEN USE_THEN "fin" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k
      (ring_sub k (ring_mul k ((zl:num->K) t) (zl t))
         (ring_mul k (ring_matrix_trace k ((r:(A->A)->K^2^2) f)) (zl t)))
      (ring_matrix_det k (r f)) = ring_0 k`
  (LABEL_TAC "rk") THENL
   [mlrgl_conj_then ["qs"; "pp"; "resa"; "ty"; "pt"; "tp"; "plc"; "frob"]
      (fun th -> SUBST1_TAC(CONJUNCT1
         (MATCH_MP ML_LIFT_TYPE_DET_FROBENIUS th))) THEN
    MP_TAC(ISPECL
     [`l:L ring`; `k:K ring`; `pl:L->K`; `al:L`;
      `ring_matrix_trace l
         (ring_matrix_map (x:B->L) ((rho:(A->A)->B^2^2) f))`;
      `ring_of_num (l:L ring) t`] RING_HOMOMORPHISM_QUADRATIC_ROOT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_OF_NUM] THEN
      REMOVE_THEN "aleq" MP_TAC THEN ASM_SIMP_TAC[RING_POW_2];
      ALL_TAC] THEN
    USE_THEN "hpl" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    USE_THEN "alr" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "trk" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MATCH_MP_TAC ML_LIFT_TYPE_LINE_OF_UNRAMIFIED THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "alr" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:L ring` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* FROM THE LINE IN MATRIX FORM TO THE LINE CONDITION AT A PLACE. A          *)
(* representation rho over a local ring b with the line at the prime t and   *)
(* the scalar z (ml_galois_rep_line_at of FLT/ml_rt_type2.ml) has, at        *)
(* every place (v,m) over t and every Frobenius element f of it, the line    *)
(* condition ml_line_frob_condition of FLT/ml_rt_line.ml at the              *)
(* decomposition group, the inertia group, f and the residue of z: the       *)
(* matrix P of the place serves (ML_LINE_CONDITION_OF_MATRIX_LINE).          *)
(* ------------------------------------------------------------------------- *)

let ML_GALOIS_REP_LINE_AT_FROB_CONDITION = prove
 (`!(qb:A ring) (b:B ring) (rho:(A->A)->B^2^2) t z v m f (z0:K) (hb:L->B)
    (pb:B->K).
        ring_char qb = 0 /\
        galois_extension (subfield_generated qb {},qb) I /\
        prime t /\ local_ring b /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group b) rho /\
        valuation_lies_over qb (v,m) t /\
        f IN group_carrier
               (decomposition_group (subfield_generated qb {},qb) I
                  (m INTER ring_carrier (ring_of_integers qb))) /\
        (!y. y IN ring_carrier (ring_of_integers qb)
             ==> ring_sub qb (f y) (ring_pow qb y t) IN m) /\
        z IN ring_carrier b /\ pb z = z0 /\
        ml_galois_rep_line_at (subfield_generated qb {},qb) I b rho t z
        ==> ml_line_frob_condition
              (group_carrier
                 (decomposition_group (subfield_generated qb {},qb) I
                    (m INTER ring_carrier (ring_of_integers qb))))
              (group_carrier
                 (inertia_group (subfield_generated qb {},qb) I
                    (subring_generated qb v) m))
              f z0 (b,hb,pb) (matrix_action b rho)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["ch"; "gal"; "pt"; "loc"; "hr"; "plc"; "fd"; "fc"; "zb"; "zr"; "ln"]) THEN
  SUBGOAL_THEN
   `is_frobenius_at (subfield_generated (qb:A ring) {},qb) I (v,m) t
      (f:A->A)`
  (LABEL_TAC "frob") THENL
   [MP_TAC(ISPECL [`qb:A ring`; `t:num`; `v:A->bool`; `m:A->bool`;
                   `t:num`; `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier
              (galois_group (subfield_generated (qb:A ring) {},qb) I)
        ==> ring_matrix (b:B ring) ((rho:(A->A)->B^2^2) s)`
  (LABEL_TAC "mat") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ln" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`] o
    GEN_REWRITE_RULE I [ml_galois_rep_line_at]) THEN
  ANTS_TAC THENL [USE_THEN "plc" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B^2^2`
   (mlxb_label_conjuncts ["Pm"; "Pu"; "Pd"; "Pi"; "Pf"])) THEN
  MATCH_MP_TAC ML_LINE_CONDITION_OF_MATRIX_LINE THEN
  MAP_EVERY EXISTS_TAC [`rho:(A->A)->B^2^2`; `P:B^2^2`; `z:B`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "loc" ACCEPT_TAC;
    USE_THEN "Pm" ACCEPT_TAC;
    USE_THEN "Pu" ACCEPT_TAC;
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "mat" MATCH_MP_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
     [MATCH_ACCEPT_TAC ML_TYPE_DECOMPOSITION_IN_GALOIS;
      MATCH_ACCEPT_TAC ML_TYPE_INERTIA_IN_GALOIS];
    USE_THEN "Pd" ACCEPT_TAC;
    USE_THEN "Pi" ACCEPT_TAC;
    USE_THEN "mat" MATCH_MP_TAC THEN
    USE_THEN "fd" (ACCEPT_TAC o MATCH_MP ML_TYPE_DECOMPOSITION_IN_GALOIS);
    REWRITE_TAC[ETA_AX];
    USE_THEN "zb" ACCEPT_TAC;
    USE_THEN "zr" ACCEPT_TAC;
    X_GEN_TAC `w:B^2` THEN DISCH_TAC THEN
    USE_THEN "Pf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same on the type of a lift: at a prime t with a line the lift has the *)
(* line condition with the residual scalar zl t at every place over t.       *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_LINE_FROB_CONDITION = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (b:B ring) pb rho t v m f (hb:L->B).
        qbar_setting qb /\ residue_map (b,k) pb /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (b,pb) rho /\
        t IN lin /\ prime t /\ valuation_lies_over qb (v,m) t /\
        f IN group_carrier
               (decomposition_group (subfield_generated qb {},qb) I
                  (m INTER ring_carrier (ring_of_integers qb))) /\
        (!y. y IN ring_carrier (ring_of_integers qb)
             ==> ring_sub qb (f y) (ring_pow qb y t) IN m)
        ==> ml_line_frob_condition
              (group_carrier
                 (decomposition_group (subfield_generated qb {},qb) I
                    (m INTER ring_carrier (ring_of_integers qb))))
              (group_carrier
                 (inertia_group (subfield_generated qb {},qb) I
                    (subring_generated qb v) m))
              f (zl t) (b,hb,pb) (matrix_action b rho)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "resb"; "ty"; "tin"; "pt"; "plc"; "fd"; "fc"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "ty" (mlxb_label_conjuncts
    ["ad"; "lf"; "un"; "dc"; "up"; "ln"; "rest"] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "ln" (fun th -> USE_THEN "tin" (fun th1 ->
    X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC (MATCH_MP th th1))) THEN
  MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_FROB_CONDITION THEN
  MAP_EVERY EXISTS_TAC [`t:num`; `z:B`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC RESIDUE_MAP_IMP_LOCAL_RING THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `pb:B->K`] THEN
    USE_THEN "resb" ACCEPT_TAC;
    USE_THEN "ad" (ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [galois_rep_adic])]);;

(* ------------------------------------------------------------------------- *)
(* A lift of a type with a line at the prime t that is trivial on the        *)
(* inertia group of one place over t is unramified at t (the places over t   *)
(* are conjugate: GALOIS_REP_UNRAMIFIED_AT_ONE_PLACE of FLT/galrep.ml),      *)
(* so it has the type without t (ML_LIFT_TYPE_UNRAMIFIED_LINE of             *)
(* FLT/ml_rt_types.ml).                                                      *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_LINE_OF_TRIVIAL_INERTIA = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (b:B ring) pb rho t v m.
        qbar_setting qb /\ prime t /\
        ml_lift_type qb (k,r) p (Smin,ins,t INSERT lin,zl,cp) (b,pb) rho /\
        valuation_lies_over qb (v,m) t /\
        (!s. s IN group_carrier
                   (inertia_group (subfield_generated qb {},qb) I
                      (subring_generated qb v) m)
             ==> rho s = ring_matrix_1 b)
        ==> ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (b,pb) rho`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["qs"; "pt"; "ty"; "plc"; "tri"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MATCH_MP_TAC ML_LIFT_TYPE_UNRAMIFIED_LINE THEN EXISTS_TAC `t:num` THEN
  CONJ_TAC THENL [USE_THEN "ty" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_ONE_PLACE THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "ty" (ACCEPT_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic] o CONJUNCT1 o
    GEN_REWRITE_RULE I [ml_lift_type]));;

(* ========================================================================= *)
(* THE RUNG.                                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The parts of the antecedents of the rung that the proofs below read: the  *)
(* frame, the coefficient ring, the two eigenvalues at t, the clauses on t,  *)
(* the place with its Frobenius element, the lower level, the root. With     *)
(* these as assumptions under the labels frame, coeff, lines, tcl, frob3,    *)
(* lower and root, the tactic adds their clauses under labels of their own,  *)
(* and three consequences: f is a Frobenius element at (Vr,Mr), pl is a      *)
(* homomorphism, the determinant of r at f is not zl t ^ 2.                  *)
(* ------------------------------------------------------------------------- *)

let mlrgl_blocks_tac : tactic =
  USE_THEN "frame" (fun th ->
    LABEL_TAC "qs" (CONJUNCT1 th) THEN
    LABEL_TAC "pp" (CONJUNCT1(CONJUNCT2 th))) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "coeff" (mlxb_label_conjuncts
    ["resl"; "noe"; "cpl"; "pidnf"]) THEN
  USE_THEN "lines" (MP_TAC o SPEC `t:num`) THEN
  REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pt") (LABEL_TAC "two")) THEN
  USE_THEN "tcl" (mlxb_label_conjuncts ["tp"; "ts"; "ti"; "tl"]) THEN
  USE_THEN "frob3" (mlxb_label_conjuncts ["plc"; "fd"; "fc"]) THEN
  USE_THEN "root" (mlxb_label_conjuncts ["ala"; "alr"; "aleq"]) THEN
  USE_THEN "lower" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [ml_hecke_datum] (CONJUNCT1 th))
    and ps = CONJUNCTS(GEN_REWRITE_RULE I [ml_hecke_pairing]
                         (CONJUNCT2 th)) in
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     ["resT",el 0 cs; "hT",el 1 cs; "vT",el 2 cs; "finT",el 3 cs;
      "tT",el 4 cs; "hpi",el 0 ps; "ppi",el 2 ps]) THEN
  SUBGOAL_THEN
   `is_frobenius_at (subfield_generated (qb:A ring) {},qb) I (Vr,Mr) t
      (f:A->A)`
  (LABEL_TAC "frob") THENL
   [MP_TAC(ISPECL [`qb:A ring`; `t:num`; `Vr:A->bool`; `Mr:A->bool`;
                   `t:num`; `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l:L ring,k:K ring) pl`
  (LABEL_TAC "hpl") THENL
   [USE_THEN "resl" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_matrix_det k ((r:(A->A)->K^2^2) f) =
      ring_mul k ((zl:num->K) t) (zl t))`
  (LABEL_TAC "ne") THENL
   [USE_THEN "two" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`Vr:A->bool`; `Mr:A->bool`] THEN
    CONJ_TAC THENL [USE_THEN "plc" ACCEPT_TAC; USE_THEN "frob" ACCEPT_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* THE LOWER LIFT HAS THE UPPER TYPE. The lift rhoT1 of the lower level has  *)
(* the type (Smin,ins,t INSERT lin,zl,cp): the lower Hecke ring is finite    *)
(* over l, so complete, and ML_LIFT_TYPE_LINE_OF_POINT_ROOT applies to its   *)
(* point piT1 and the root al.                                               *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG_LINE_LOWER = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (l:L ring) pl (Th1:C ring) hT1 pT1 rhoT1 Fr1 (Mo1:Y group) eT1 B1
    piT1 t Vr Mr f al.
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (!t'. t' IN t INSERT lin
              ==> prime t' /\
                  !v m f. valuation_lies_over qb (v,m) t' /\
                          is_frobenius_at (subfield_generated qb {},qb) I
                            (v,m) t' f
                          ==> ~(ring_matrix_det k (r f) =
                                ring_mul k (zl t') (zl t'))) /\
        (~(t = p) /\ ~(t IN Smin) /\ ~(t IN ins) /\ ~(t IN lin)) /\
        (valuation_lies_over qb (Vr,Mr) t /\
         f IN group_carrier
                (decomposition_group (subfield_generated qb {},qb) I
                   (Mr INTER ring_carrier (ring_of_integers qb))) /\
         (!x. x IN ring_carrier (ring_of_integers qb)
              ==> ring_sub qb (f x) (ring_pow qb x t) IN Mr)) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl)
           (Th1,hT1,pT1) rhoT1 Fr1 (Mo1,eT1) /\
         ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) B1 piT1) /\
        (al IN ring_carrier l /\ pl al = zl t /\
         ring_add l
           (ring_sub l (ring_pow l al 2)
              (ring_mul l
                 (ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 f))) al))
           (ring_of_num l t) = ring_0 l)
        ==> ml_lift_type qb (k,r) p (Smin,ins,t INSERT lin,zl,cp)
              (Th1,pT1) rhoT1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "lines"; "tcl"; "frob3"; "lower"; "root"]) THEN
  mlrgl_blocks_tac THEN
  SUBGOAL_THEN `finite_algebra (l:L ring,Th1:C ring) hT1`
  (LABEL_TAC "faT") THENL
   [REWRITE_TAC[finite_algebra; algebra_module] THEN
    CONJ_TAC THENL [USE_THEN "hT" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "finT" (X_CHOOSE_THEN `sT:C->bool` MP_TAC) THEN
    REWRITE_TAC[MODULE_BASIS_IMP_FINITELY_GENERATED];
    ALL_TAC] THEN
  mlrgl_conj_then ["noe"; "resl"; "cpl"; "faT"; "resT"; "vT"]
   (fun th -> LABEL_TAC "cpT" (CONJUNCT2
      (MATCH_MP ADICALLY_COMPLETE_FINITE_ALGEBRA_RESIDUE_MAP th))) THEN
  mlrgl_conj_then
   ["qs"; "pp"; "resT"; "cpT"; "tT"; "pt"; "tp"; "ts"; "ti"; "tl"; "plc";
    "fd"; "fc"; "ne"; "hpl"; "hpi"; "ppi"; "ala"; "alr"; "aleq"]
   (fun th -> ACCEPT_TAC(MATCH_MP ML_LIFT_TYPE_LINE_OF_POINT_ROOT th)));;

(* ------------------------------------------------------------------------- *)
(* THE COTANGENT BOUND AT A COVER. For a cover R0 of the two levels (a       *)
(* finite local l-algebra with a lift rhoR of the upper type and maps th to  *)
(* the lower and u to the upper Hecke ring: ml_rung_cover of                 *)
(* FLT/ml_rt_rung_common.ml), the cotangent module of R0 at the point        *)
(* piT1 o th has finite length, at most the length at the lower Hecke ring   *)
(* plus the length of l / (al^2 - 1): LENGTH_COTANGENT_LE_ADD_LINE_REP of    *)
(* FLT/rungbound_line.ml at the Galois group, its inertia group and          *)
(* decomposition group at the place (Vr,Mr), the Frobenius element f and the *)
(* scalars zl t and al. Its frame and its group data are those of every      *)
(* rung (ML_RUNG_COVER_FRAME, ML_RUNG_COVER_TAME). Its two clauses on the    *)
(* points ps of R0 in the dual numbers D over a quotient of l                *)
(* (ML_RUNG_COVER_POINT gives the upper type of the lift along ps):          *)
(*  - the line condition of the lift along ps, from the line at t of its     *)
(*    type (ML_LIFT_TYPE_LINE_FROB_CONDITION);                               *)
(*  - a point that is trivial on the conjugates of the inertia group kills   *)
(*    the kernel of th: its lift has the lower type                          *)
(*    (ML_LIFT_TYPE_LINE_OF_TRIVIAL_INERTIA), so by the universality at the  *)
(*    lower level it factors through th.                                     *)
(* The residue of t is the determinant of r at f                             *)
(* (ML_LIFT_TYPE_DET_FROBENIUS), which is not zl t ^ 2.                      *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG_LINE_BOUND = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (l:L ring) pl (Th1:C ring) hT1 pT1 rhoT1 Fr1 (Mo1:Y group) eT1 B1
    piT1 t Vr Mr f al.
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (!t'. t' IN t INSERT lin
              ==> prime t' /\
                  !v m f. valuation_lies_over qb (v,m) t' /\
                          is_frobenius_at (subfield_generated qb {},qb) I
                            (v,m) t' f
                          ==> ~(ring_matrix_det k (r f) =
                                ring_mul k (zl t') (zl t'))) /\
        (~(t = p) /\ ~(t IN Smin) /\ ~(t IN ins) /\ ~(t IN lin)) /\
        (valuation_lies_over qb (Vr,Mr) t /\
         f IN group_carrier
                (decomposition_group (subfield_generated qb {},qb) I
                   (Mr INTER ring_carrier (ring_of_integers qb))) /\
         (!x. x IN ring_carrier (ring_of_integers qb)
              ==> ring_sub qb (f x) (ring_pow qb x t) IN Mr)) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl)
           (Th1,hT1,pT1) rhoT1 Fr1 (Mo1,eT1) /\
         ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) B1 piT1) /\
        (al IN ring_carrier l /\ pl al = zl t /\
         ring_add l
           (ring_sub l (ring_pow l al 2)
              (ring_mul l
                 (ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 f))) al))
           (ring_of_num l t) = ring_0 l) /\
        ~(ring_sub l (ring_pow l al 2) (ring_1 l) = ring_0 l) /\
        ((?b. FINITE b /\ module_basis Th1 (Mo1,eT1) b) /\
         ml_ci_over l (Th1,hT1)) /\
        ml_rt_universal qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl) (Th1,hT1)
          rhoT1 (:(L->bool)#(L->bool))
        ==> !(Th0:T ring) hT0 rhoT0 (R0:E ring) hR pR rhoR th u.
                ml_rung_cover qb (k,r) p (Smin,ins,t INSERT lin,zl,cp)
                  (l,pl) (Th1,hT1,rhoT1) (Th0,hT0,rhoT0) (R0,hR,pR) rhoR
                  th u
                ==> finite_length_module l
                      (cotangent_module l (R0,hR) (piT1 o th)) /\
                    module_length l
                      (cotangent_module l (R0,hR) (piT1 o th)) <=
                    module_length l (cotangent_module l (Th1,hT1) piT1) +
                    module_length l
                      (quotient_module (ring_module l)
                         (ideal_generated l
                            {ring_sub l (ring_pow l al 2) (ring_1 l)}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "lines"; "tcl"; "frob3"; "lower"; "root"; "cst";
    "free1"; "univ1"]) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cover") THEN
  mlrgl_blocks_tac THEN
  mlrgl_conj_then ["frame"; "coeff"; "lower"; "free1"; "cover"]
   (fun th -> MAP_EVERY ASSUME_TAC
     (CONJUNCTS(MATCH_MP ML_RUNG_COVER_FRAME th))) THEN
  USE_THEN "pt" (fun th1 -> USE_THEN "tcl" (fun th2 ->
    LABEL_TAC "ptcl" (CONJ th1 th2))) THEN
  mlrgl_conj_then ["frame"; "coeff"; "ptcl"; "frob3"; "lower"; "cover"]
   (fun th -> X_CHOOSE_THEN `gm:num->A->A`
     (MAP_EVERY ASSUME_TAC o CONJUNCTS)
     (MATCH_MP ML_RUNG_COVER_TAME th)) THEN
  MP_TAC(ISPECL
   [`galois_group (subfield_generated (qb:A ring) {},qb) I`; `k:K ring`;
    `l:L ring`; `pl:L->K`; `ring_kernel (l:L ring,k:K ring) pl`;
    `R0:E ring`; `hR:L->E`; `Th1:C ring`; `hT1:L->C`; `th:E->C`;
    `piT1:C->L`; `rhoR:(A->A)->E^2^2`;
    `group_carrier
       (inertia_group (subfield_generated (qb:A ring) {},qb) I
          (subring_generated qb Vr) Mr)`;
    `f:A->A`; `gm:num->A->A`; `p:num`; `t:num`;
    `ring_matrix_trace (l:L ring)
       (ring_matrix_map (piT1:C->L) ((rhoT1:(A->A)->C^2^2) f))`;
    `group_carrier
       (decomposition_group (subfield_generated (qb:A ring) {},qb) I
          (Mr INTER ring_carrier (ring_of_integers qb)))`;
    `(zl:num->K) t`; `al:L`]
   LENGTH_COTANGENT_LE_ADD_LINE_REP) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `ps:E->(L->bool)#(L->bool)`] THEN
    DISCH_THEN(LABEL_TAC "point") THEN
    mlrgl_conj_then ["frame"; "coeff"; "lower"; "cover"; "point"]
     (fun th -> MP_TAC(MATCH_MP ML_RUNG_COVER_POINT th)) THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "resD" (CONJUNCT1 th) THEN
      LABEL_TAC "tyD" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
    MATCH_MP_TAC ML_LIFT_TYPE_LINE_FROB_CONDITION THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin:num->bool`;
      `ins:num->bool`; `(t:num) INSERT lin`; `cp:num`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[IN_INSERT];
    USE_THEN "hpl" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    mlrgl_conj_then ["qs"; "pp"; "resT"; "tT"; "pt"; "tp"; "plc"; "frob"]
     (fun th -> REWRITE_TAC[GSYM(CONJUNCT1
        (MATCH_MP ML_LIFT_TYPE_DET_FROBENIUS th))]) THEN
    USE_THEN "ne" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`n:num`; `ps:E->(L->bool)#(L->bool)`] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "point"
       (CONJ (CONJUNCT1 th)
          (CONJ (CONJUNCT1(CONJUNCT2 th))
                (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
      LABEL_TAC "conj" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
    mlrgl_conj_then ["frame"; "coeff"; "lower"; "cover"; "point"]
     (fun th -> MP_TAC(MATCH_MP ML_RUNG_COVER_POINT th)) THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "tyD" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
    CONJ_TAC THENL [USE_THEN "univ1" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ML_LIFT_TYPE_LINE_OF_TRIVIAL_INERTIA THEN
    MAP_EVERY EXISTS_TAC [`t:num`; `Vr:A->bool`; `Mr:A->bool`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ML_TYPE_INERTIA_IN_GALOIS) THEN
    REMOVE_THEN "conj" (MP_TAC o SPECL
     [`group_id (galois_group (subfield_generated (qb:A ring) {},qb) I)`;
      `s:A->A`]) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_INV_ID; GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* THE LINE RUNG. From the lower level of the type (Smin,ins,lin,zl,cp) to   *)
(* the upper level of the type (Smin,ins,t INSERT lin,zl,cp): if the lower   *)
(* module is free, the lower Hecke ring a complete intersection, and the     *)
(* lifts of the lower type over the dual numbers of the quotients of l have  *)
(* the traces of points of the lower Hecke ring, then the upper module is    *)
(* free, the upper Hecke ring is a complete intersection, and every lift of  *)
(* the upper type over a finite local l-algebra on the type B has the traces *)
(* of a point of the upper Hecke ring. By the closing theorem of the rungs   *)
(* (ML_RT_RUNG of FLT/ml_rt_rung_common.ml): the lower lift has the          *)
(* upper type (ML_RT_RUNG_LINE_LOWER), and the cotangent bound holds at      *)
(* every cover on the two types of the trace algebras                        *)
(* (ML_RT_RUNG_LINE_BOUND); the constant al^2 - 1 lies in l and is not 0 by  *)
(* the link.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG_LINE = prove
 (`!(B0:X->X->L) (B1:Y->Y->L) (Fr0:(A->A)->bool) (Fr1:(A->A)->bool)
    (Mo0:X group) (Mo1:Y group) (Mr:A->bool) (Smin:num->bool) (Th0:T ring)
    (Th1:C ring) (Vr:A->bool) (al:L) (cp:num) (dl:C) (eT0:T->X->X)
    (eT1:C->Y->Y) (f:A->A) (hT0:L->T) (hT1:L->C) (im:Y->X) (ins:num->bool)
    (jm:X->Y) (k:K ring) (l:L ring) (lin:num->bool) (p:num) (pT0:T->K)
    (pT1:C->K) (piT0:T->L) (piT1:C->L) (pl:L->K) (qb:A ring)
    (r:(A->A)->K^2^2) (rhoT0:(A->A)->T^2^2) (rhoT1:(A->A)->C^2^2) (t:num)
    (zl:num->K).
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (!t'. t' IN t INSERT lin
              ==> prime t' /\
                  !v m f. valuation_lies_over qb (v,m) t' /\
                          is_frobenius_at (subfield_generated qb {},qb) I
                            (v,m) t' f
                          ==> ~(ring_matrix_det k (r f) =
                                ring_mul k (zl t') (zl t'))) /\
        (~(t = p) /\ ~(t IN Smin) /\ ~(t IN ins) /\ ~(t IN lin)) /\
        (valuation_lies_over qb (Vr,Mr) t /\
         f IN group_carrier
                (decomposition_group (subfield_generated qb {},qb) I
                   (Mr INTER ring_carrier (ring_of_integers qb))) /\
         (!x. x IN ring_carrier (ring_of_integers qb)
              ==> ring_sub qb (f x) (ring_pow qb x t) IN Mr)) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl)
           (Th1,hT1,pT1) rhoT1 Fr1 (Mo1,eT1) /\
         ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) B1 piT1) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,t INSERT lin,zl,cp) (l,pl)
           (Th0,hT0,pT0) rhoT0 Fr0 (Mo0,eT0) /\
         ml_hecke_point k (l,pl) (Th0,hT0,pT0) (Mo0,eT0) B0 piT0) /\
        (al IN ring_carrier l /\ pl al = zl t /\
         ring_add l
           (ring_sub l (ring_pow l al 2)
              (ring_mul l
                 (ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 f))) al))
           (ring_of_num l t) = ring_0 l) /\
        ml_rung_link l (Th1,hT1,piT1) (Mo1,eT1) B1 (Th0,hT0,piT0)
          (Mo0,eT0) B0 im jm dl
          (ring_sub l (ring_pow l al 2) (ring_1 l)) /\
        (!gg. gg IN group_carrier
                     (galois_group (subfield_generated qb {},qb) I)
              ==> ring_matrix_trace l (ring_matrix_map piT0 (rhoT0 gg)) =
                  ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 gg))) /\
        ((?b. FINITE b /\ module_basis Th1 (Mo1,eT1) b) /\
         ml_ci_over l (Th1,hT1) /\
         ml_rt_universal qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl) (Th1,hT1)
           rhoT1 (:(L->bool)#(L->bool))) /\
        (cp = 0 \/ cp = 1 \/ cp = 2)
        ==> (?b. FINITE b /\ module_basis Th0 (Mo0,eT0) b) /\
            ml_ci_over l (Th0,hT0) /\
            ml_rt_universal qb (k,r) p (Smin,ins,t INSERT lin,zl,cp) (l,pl)
              (Th0,hT0) rhoT0 (:B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "lines"; "tcl"; "frob3"; "lower"; "upper"; "root";
    "link"; "traces"; "state1"; "cpc"]) THEN
  USE_THEN "state1" (fun th ->
    LABEL_TAC "free1" (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th))) THEN
    LABEL_TAC "univ1" (CONJUNCT2(CONJUNCT2 th))) THEN
  USE_THEN "link" (LABEL_TAC "cst" o el 6 o CONJUNCTS o
    GEN_REWRITE_RULE I [ml_rung_link]) THEN
  SUBGOAL_THEN
   `ring_sub l (ring_pow l al 2) (ring_1 l) IN ring_carrier (l:L ring)`
  (LABEL_TAC "cstin") THENL
   [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
    MATCH_MP_TAC RING_POW THEN USE_THEN "root" (ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  mlrgl_conj_then
   ["frame"; "coeff"; "lines"; "tcl"; "frob3"; "lower"; "root"]
   (fun th -> LABEL_TAC "low0" (MATCH_MP ML_RT_RUNG_LINE_LOWER th)) THEN
  MAP_EVERY (fun (s,ety) ->
    mlrgl_conj_then
     ["frame"; "coeff"; "lines"; "tcl"; "frob3"; "lower"; "root"; "cst";
      "free1"; "univ1"]
     (fun th -> LABEL_TAC s (SPECL
        [`Th0:T ring`; `hT0:L->T`; `rhoT0:(A->A)->T^2^2`]
        (MATCH_MP (INST_TYPE [ety,`:E`] ML_RT_RUNG_LINE_BOUND) th))))
   ["bd1",`:T#C`; "bd2",`:T#(B#C)`] THEN
  mlrgl_conj_then
   ["frame"; "coeff"; "lines"; "lower"; "upper"; "link"; "cstin"; "traces";
    "free1"; "cpc"; "low0"; "bd1"; "bd2"]
   (fun th -> ACCEPT_TAC(MATCH_MP ML_RT_RUNG th)));;

the_interface := ml_rt_rung_line_saved_interface;;
type_invention_error := ml_rt_rung_line_saved_tie;;
