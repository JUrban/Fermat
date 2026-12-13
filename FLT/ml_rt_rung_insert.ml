(* ========================================================================= *)
(* MODULARITY LIFTING ON RINGS OF TRACES: THE CHANGE OF LEVEL AT A PRIME     *)
(* WITHOUT A CONDITION.                                                      *)
(*                                                                           *)
(* The lower level has the type (Smin,ins,lin,zl,cp), the upper level the    *)
(* type (Smin,q INSERT ins,lin,zl,cp): at the prime q, other than p and      *)
(* outside Smin, ins and lin, nothing is asked of a lift any more. With f a  *)
(* Frobenius element at a place over q and a the trace of the lower point at *)
(* f, the constant of the link is (q - 1) (a^2 - (q + 1)^2).                 *)
(*                                                                           *)
(*   ML_RT_RUNG_INSERT_BOUND   at a cover of the two levels: the length of   *)
(*       the cotangent module of the cover at the lower point is at most     *)
(*       that of the lower Hecke ring plus the length of l modulo the        *)
(*       constant (LENGTH_COTANGENT_LE_ADD_INSERT_REP of FLT/                *)
(*       rungbound_insert.ml at the whole Galois group: a homomorphism of    *)
(*       the cover to the dual numbers that is trivial on the conjugates of  *)
(*       inertia at q gives a lift that is unramified at q, so of the lower  *)
(*       type, and kills the kernel of the map to the lower Hecke ring).     *)
(*   ML_RT_RUNG_INSERT   if the lower level is free, a complete intersection *)
(*       and every lift of its type over the dual numbers has the traces of  *)
(*       a point of its Hecke ring, then the upper level is free, a complete *)
(*       intersection, and every lift of its type over a finite local        *)
(*       l-algebra has the traces of a point of its Hecke ring (ML_RT_RUNG   *)
(*       of FLT/ml_rt_rung_common.ml).                                       *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)

let ml_rt_rung_insert_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ml_rung_cover, ML_RUNG_COVER_FRAME, ML_RUNG_COVER_TAME,
   ML_RUNG_COVER_POINT, ML_RT_RUNG; in its closure FLT/ml_rt_types.ml
   (ML_LIFT_TYPE_UNRAMIFIED_INSERT), ml_rt_defs.ml (ML_LIFT_TYPE_MONO),
   galrep.ml (GALOIS_REP_UNRAMIFIED_AT_ONE_PLACE) *)
needs "FLT/ml_rt_rung_common.ml";;
type_invention_error := false;;
(* LENGTH_COTANGENT_LE_ADD_INSERT_REP *)
needs "FLT/rungbound_insert.ml";;
type_invention_error := true;;

let ml_rt_rung_insert_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* THE INEQUALITY OF LENGTHS AT A COVER. The hypotheses of the inequality on *)
(* the rings and on the inertia group at the place (Vr,Mr) are those of      *)
(* ML_RUNG_COVER_FRAME and ML_RUNG_COVER_TAME. Its clause on the             *)
(* homomorphisms ps of the cover to the dual numbers: the lift along ps has  *)
(* the upper type (ML_RUNG_COVER_POINT); if it is trivial on the conjugates  *)
(* of the inertia group at (Vr,Mr), it is unramified at q                    *)
(* (GALOIS_REP_UNRAMIFIED_AT_ONE_PLACE), so of the lower type                *)
(* (ML_LIFT_TYPE_UNRAMIFIED_INSERT), and ps kills the kernel of th.          *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG_INSERT_BOUND = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (l:L ring) pl q Vr Mr f
    (Th1:C ring) hT1 pT1 rhoT1 Fr1 (Mo1:Y group) eT1 (B1:Y->Y->L) piT1
    (Th0:T ring) hT0 rhoT0 (R0:E ring) hR pR rhoR th u.
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (prime q /\ ~(q = p) /\ ~(q IN Smin) /\ ~(q IN ins) /\
         ~(q IN lin)) /\
        (valuation_lies_over qb (Vr,Mr) q /\
         f IN group_carrier
                (decomposition_group(subfield_generated qb {},qb) I
                   (Mr INTER ring_carrier(ring_of_integers qb))) /\
         (!x. x IN ring_carrier(ring_of_integers qb)
              ==> ring_sub qb (f x) (ring_pow qb x q) IN Mr)) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl)
           (Th1,hT1,pT1) rhoT1 Fr1 (Mo1,eT1) /\
         ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) B1 piT1) /\
        ((?b. FINITE b /\ module_basis Th1 (Mo1,eT1) b) /\
         ml_ci_over l (Th1,hT1) /\
         ml_rt_universal qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl) (Th1,hT1)
           rhoT1 (:(L->bool)#(L->bool))) /\
        ~(ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
            (ring_sub l
               (ring_pow l
                  (ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 f))) 2)
               (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2)) =
          ring_0 l) /\
        ml_rung_cover qb (k,r) p (Smin,q INSERT ins,lin,zl,cp) (l,pl)
          (Th1,hT1,rhoT1) (Th0,hT0,rhoT0) (R0,hR,pR) rhoR th u
        ==> finite_length_module l
              (cotangent_module l (R0,hR) (piT1 o th)) /\
            module_length l (cotangent_module l (R0,hR) (piT1 o th)) <=
            module_length l (cotangent_module l (Th1,hT1) piT1) +
            module_length l
              (quotient_module (ring_module l)
                 (ideal_generated l
                   {ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
                      (ring_sub l
                         (ring_pow l
                            (ring_matrix_trace l
                               (ring_matrix_map piT1 (rhoT1 f))) 2)
                         (ring_pow l
                            (ring_add l (ring_of_num l q) (ring_1 l))
                            2))}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "qcl"; "frob"; "lower"; "state1"; "cst0"; "cov"]) THEN
  USE_THEN "state1" (mlxb_label_conjuncts ["bas1"; "ci1"; "univ"]) THEN
  USE_THEN "frame" (fun a -> USE_THEN "coeff" (fun b ->
    USE_THEN "lower" (fun c -> USE_THEN "bas1" (fun d ->
    USE_THEN "ci1" (fun e -> USE_THEN "cov" (fun g ->
      mlxb_label_conjuncts
       ["pid"; "locl"; "nfl"; "maxl"; "noeR"; "hhR"; "hhT1"; "hth"; "onto";
        "vth"; "hpi1"; "spi1"; "hrR"; "pm"; "fin1"]
       (MATCH_MP ML_RUNG_COVER_FRAME
         (end_itlist CONJ [a; b; c; CONJ d e; g])))))))) THEN
  USE_THEN "frame" (fun a -> USE_THEN "coeff" (fun b ->
    USE_THEN "qcl" (fun c -> USE_THEN "frob" (fun d ->
    USE_THEN "lower" (fun e -> USE_THEN "cov" (fun g ->
      X_CHOOSE_THEN `gm:num->A->A` (mlxb_label_conjuncts
       ["isg"; "det1"; "triv"; "fin"; "gmi"; "pp"; "pq"; "pneq"; "pm2";
        "tame1"; "tame2"; "trf"; "dtf"])
       (MATCH_MP ML_RUNG_COVER_TAME
         (end_itlist CONJ [a; b; c; d; e; g])))))))) THEN
  MATCH_MP_TAC(ISPECL
   [`galois_group (subfield_generated (qb:A ring) {},qb) I`; `l:L ring`;
    `ring_kernel (l:L ring,k:K ring) pl`; `R0:E ring`; `hR:L->E`;
    `Th1:C ring`; `hT1:L->C`; `th:E->C`; `piT1:C->L`; `rhoR:(A->A)->E^2^2`;
    `group_carrier
       (inertia_group (subfield_generated (qb:A ring) {},qb) I
          (subring_generated qb Vr) Mr)`;
    `f:A->A`; `gm:num->A->A`; `p:num`; `q:num`;
    `ring_matrix_trace (l:L ring)
       (ring_matrix_map (piT1:C->L) ((rhoT1:(A->A)->C^2^2) f))`]
   LENGTH_COTANGENT_LE_ADD_INSERT_REP) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `ps:E->(L->bool)#(L->bool)`] THEN
  DISCH_THEN(mlxb_label_conjuncts ["hps"; "fps"; "sps"; "conj"]) THEN
  USE_THEN "frame" (fun a -> USE_THEN "coeff" (fun b ->
    USE_THEN "lower" (fun c -> USE_THEN "cov" (fun d ->
    USE_THEN "hps" (fun e -> USE_THEN "fps" (fun g ->
    USE_THEN "sps" (fun h ->
      mlxb_label_conjuncts ["resD"; "finD"; "ty0D"; "kill"]
       (MATCH_MP ML_RUNG_COVER_POINT
         (end_itlist CONJ [a; b; c; d; e; g; h]))))))))) THEN
  REMOVE_THEN "kill" MATCH_MP_TAC THEN
  CONJ_TAC THENL [USE_THEN "univ" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ML_LIFT_TYPE_UNRAMIFIED_INSERT THEN EXISTS_TAC `q:num` THEN
  CONJ_TAC THENL [USE_THEN "ty0D" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "frame" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting] o
    CONJUNCT1) THEN
  USE_THEN "frob" (LABEL_TAC "pl0" o CONJUNCT1) THEN
  MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_ONE_PLACE THEN
  MAP_EVERY EXISTS_TAC [`Vr:A->bool`; `Mr:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "ty0D" (ACCEPT_TAC o CONJUNCT1 o
      MATCH_MP ML_LIFT_TYPE_HOMOMORPHISM);
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
      (galois_group (subfield_generated (qb:A ring) {},qb) I)`
  ASSUME_TAC THENL
   [USE_THEN "isg" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "conj" (MP_TAC o SPECL
   [`group_id (galois_group (subfield_generated (qb:A ring) {},qb) I)`;
    `g:A->A`]) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_INV_ID; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* THE CHANGE OF LEVEL AT A PRIME WITHOUT A CONDITION. The lower lift has    *)
(* the upper type (more primes without a condition: ML_LIFT_TYPE_MONO); the  *)
(* constant lies in l; the inequality of lengths holds at every cover        *)
(* (ML_RT_RUNG_INSERT_BOUND); so ML_RT_RUNG applies.                         *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG_INSERT = prove
 (`!(B0:X->X->L) (B1:Y->Y->L) Fr0 Fr1 (Mo0:X group) (Mo1:Y group) Mr Smin
    (Th0:T ring) (Th1:C ring) Vr cp dl eT0 eT1 f hT0 hT1 im ins jm (k:K ring)
    (l:L ring) lin p pT0 pT1 piT0 piT1 pl q (qb:A ring) r rhoT0 rhoT1 zl.
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (!t. t IN lin
             ==> prime t /\
                 !v m f. valuation_lies_over qb (v,m) t /\
                         is_frobenius_at (subfield_generated qb {},qb) I
                           (v,m) t f
                         ==> ~(ring_matrix_det k (r f) =
                               ring_mul k (zl t) (zl t))) /\
        (prime q /\ ~(q = p) /\ ~(q IN Smin) /\ ~(q IN ins) /\
         ~(q IN lin)) /\
        (valuation_lies_over qb (Vr,Mr) q /\
         f IN group_carrier
                (decomposition_group(subfield_generated qb {},qb) I
                   (Mr INTER ring_carrier(ring_of_integers qb))) /\
         (!x. x IN ring_carrier(ring_of_integers qb)
              ==> ring_sub qb (f x) (ring_pow qb x q) IN Mr)) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl)
           (Th1,hT1,pT1) rhoT1 Fr1 (Mo1,eT1) /\
         ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) B1 piT1) /\
        (ml_hecke_datum qb (k,r) p (Smin,q INSERT ins,lin,zl,cp) (l,pl)
           (Th0,hT0,pT0) rhoT0 Fr0 (Mo0,eT0) /\
         ml_hecke_point k (l,pl) (Th0,hT0,pT0) (Mo0,eT0) B0 piT0) /\
        ml_rung_link l (Th1,hT1,piT1) (Mo1,eT1) B1 (Th0,hT0,piT0) (Mo0,eT0)
          B0 im jm dl
          (ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
             (ring_sub l
                (ring_pow l
                   (ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 f))) 2)
                (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2))) /\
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
            ml_rt_universal qb (k,r) p (Smin,q INSERT ins,lin,zl,cp) (l,pl)
              (Th0,hT0) rhoT0 (:B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "lines"; "qcl"; "frob"; "lower"; "upper"; "link";
    "traces"; "state1"; "cpc"]) THEN
  USE_THEN "link" (LABEL_TAC "cst0" o el 6 o CONJUNCTS o
    GEN_REWRITE_RULE I [ml_rung_link]) THEN
  USE_THEN "state1" (fun th -> LABEL_TAC "free1"
    (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
      (ring_sub l
         (ring_pow l
            (ring_matrix_trace l
               (ring_matrix_map (piT1:C->L) ((rhoT1:(A->A)->C^2^2) f))) 2)
         (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2)) IN
    ring_carrier (l:L ring)`
  (LABEL_TAC "cstin") THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN MATCH_MP_TAC RING_SUB THEN
    SIMP_TAC[RING_POW; RING_ADD; RING_OF_NUM; RING_1;
             RING_MATRIX_TRACE_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_lift_type (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
      (Smin,q INSERT ins,lin,zl,cp) ((Th1:C ring),(pT1:C->K))
      (rhoT1:(A->A)->C^2^2)`
  (LABEL_TAC "ty10") THENL
   [MATCH_MP_TAC ML_LIFT_TYPE_MONO THEN EXISTS_TAC `ins:num->bool` THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    USE_THEN "lower" (ACCEPT_TAC o el 4 o CONJUNCTS o
      GEN_REWRITE_RULE I [ml_hecke_datum] o CONJUNCT1);
    ALL_TAC] THEN
  let bd_tac (ety:hol_type) (lab:string) : tactic =
    let cov = inst [ety,`:E`]
     `ml_rung_cover (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        ((Smin:num->bool),(q:num) INSERT (ins:num->bool),(lin:num->bool),
         (zl:num->K),(cp:num)) ((l:L ring),(pl:L->K))
        ((Th1:C ring),(hT1:L->C),(rhoT1:(A->A)->C^2^2))
        ((Th0:T ring),(hT0:L->T),(rhoT0:(A->A)->T^2^2))
        ((R0:E ring),(hR:L->E),(pR:E->K)) (rhoR:(A->A)->E^2^2)
        (th:E->C) (u:E->T)` in
    let vs = map (fun nm -> find (fun v -> fst(dest_var v) = nm) (frees cov))
                 ["R0"; "hR"; "pR"; "rhoR"; "th"; "u"] in
    USE_THEN "frame" (fun a -> USE_THEN "coeff" (fun b ->
    USE_THEN "qcl" (fun c -> USE_THEN "frob" (fun d ->
    USE_THEN "lower" (fun e -> USE_THEN "state1" (fun g ->
    USE_THEN "cst0" (fun h ->
      LABEL_TAC lab (GENL vs (DISCH cov
        (MATCH_MP ML_RT_RUNG_INSERT_BOUND
          (end_itlist CONJ [a; b; c; d; e; g; h; ASSUME cov]))))))))))) in
  bd_tac `:T#C` "bd1" THEN bd_tac `:T#(B#C)` "bd2" THEN
  USE_THEN "frame" (fun t1 -> USE_THEN "coeff" (fun t2 ->
  USE_THEN "lines" (fun t3 -> USE_THEN "lower" (fun t4 ->
  USE_THEN "upper" (fun t5 -> USE_THEN "link" (fun t6 ->
  USE_THEN "cstin" (fun t7 -> USE_THEN "traces" (fun t8 ->
  USE_THEN "free1" (fun t9 -> USE_THEN "cpc" (fun t10 ->
  USE_THEN "ty10" (fun t11 -> USE_THEN "bd1" (fun t12 ->
  USE_THEN "bd2" (fun t13 ->
    ACCEPT_TAC(MATCH_MP ML_RT_RUNG
      (end_itlist CONJ
        [t1; t2; t3; t4; t5; t6; t7; t8; t9; t10; t11; t12;
         t13]))))))))))))))));;

the_interface := ml_rt_rung_insert_saved_interface;;
type_invention_error := ml_rt_rung_insert_saved_tie;;
