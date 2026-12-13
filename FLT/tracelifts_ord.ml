(* ========================================================================= *)
(* THE ORDINARY CONDITIONS PASS TO THE TRACE ALGEBRA OF TWO LIFTS.           *)
(*                                                                           *)
(* GALOIS_REP_STRICT_ORDINARY_AT_JOINT_PAIR: a representation over a local   *)
(* ring with cyclotomic determinant whose images under two jointly injective *)
(* homomorphisms into local noetherian rings of two types are strictly       *)
(* ordinary at p is strictly ordinary at p. The two rings are seen on one    *)
(* type of pairs (RING_ISOMORPHISM_PROD_SINGLETON: a ring is isomorphic to   *)
(* its product with a ring of one element) and the theorem for points on one *)
(* type applies (GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC of          *)
(* FLT/strictpoints.ml).                                                     *)
(*                                                                           *)
(* TRACE_PAIR_ALGEBRA_STRICT_ORDINARY: over an algebraic closure of Q and    *)
(* for p odd, a lift over the trace algebra of two lifts (FLT/               *)
(* tracelifts.ml) whose projections are conjugate to the two lifts and whose *)
(* determinant is cyclotomic is strictly ordinary at p when the two lifts    *)
(* are. GALOIS_REP_ORDINARY_AT_JOINT_PAIR and TRACE_PAIR_ALGEBRA_ORDINARY    *)
(* are the same for ordinarity (GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC of  *)
(* FLT/ordinarypoints.ml).                                                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)

let tracelifts_ord_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* trace_pair_algebra, TRACE_PAIR_ALGEBRA_RING, TRACE_PAIR_ALGEBRA_PROJECTIONS,
   mlxb_label_conjuncts *)
needs "FLT/tracelifts.ml";;
type_invention_error := false;;
(* GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC *)
needs "FLT/strictpoints.ml";;
type_invention_error := false;;
(* GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC *)
needs "FLT/ordinarypoints.ml";;
type_invention_error := false;;
(* ALGEBRAIC_CLOSURE_CYCLOTOMIC_CHARACTER *)
needs "ANT/cyclotomic_character.ml";;
type_invention_error := true;;

let tracelifts_ord_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A ring is isomorphic to its product with a ring of one element, on either *)
(* side: so it can be seen on a type of pairs.                               *)
(* ------------------------------------------------------------------------- *)

let RING_ISOMORPHISM_PROD_SINGLETON = prove
 (`(!(b:S ring) (u:U).
        ring_isomorphism (b,prod_ring b (singleton_ring u)) (\x. x,u)) /\
   (!(b:U ring) (s:S).
        ring_isomorphism (b,prod_ring (singleton_ring s) b) (\x. s,x))`,
  REWRITE_TAC[ring_isomorphism] THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
   [EXISTS_TAC `FST:S#U->S`; EXISTS_TAC `SND:S#U->U`] THEN
  REWRITE_TAC[ring_isomorphisms; RING_HOMOMORPHISM_FST;
              RING_HOMOMORPHISM_SND] THEN
  REWRITE_TAC[ring_homomorphism; PROD_RING; SINGLETON_RING; SUBSET;
              FORALL_IN_IMAGE; IN_CROSS; IN_SING; FORALL_PAIR_THM; FST; SND;
              PAIR_EQ] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Strict ordinarity for two homomorphisms into rings of two types: a        *)
(* representation over a local ring c with cyclotomic determinant whose      *)
(* images under two jointly injective homomorphisms into local noetherian    *)
(* rings b1, b2 are strictly ordinary at p is strictly ordinary at p. The    *)
(* two rings are seen on one type of pairs (RING_ISOMORPHISM_PROD_SINGLETON) *)
(* and GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC applies to the two    *)
(* points.                                                                   *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_STRICT_ORDINARY_AT_JOINT_PAIR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (c:C ring) mc (b1:S ring) j1
    (b2:U ring) j2 (f1:C->S) (f2:C->U) (r:(B->B)->C^2^2) p.
        local_ring c /\ maximal_ideal c mc /\ prime p /\
        (!d. ring_of_num c d IN mc <=> p divides d) /\
        ring_homomorphism (c,b1) f1 /\ local_ring b1 /\ noetherian_ring b1 /\
        proper_ideal b1 j1 /\
        ring_homomorphism (c,b2) f2 /\ local_ring b2 /\ noetherian_ring b2 /\
        proper_ideal b2 j2 /\
        (!x. x IN ring_carrier c /\ f1 x = ring_0 b1 /\ f2 x = ring_0 b2
             ==> x = ring_0 c) /\
        group_homomorphism (galois_group (k,l) h,general_linear_group c) r /\
        galois_rep_det_cyclotomic (k,l) h c mc r p /\
        integral_domain l /\
        (!e. ?y. y IN ring_carrier l /\ ring_order l y = p EXP e) /\
        (!v m. valuation_lies_over l (v,m) p
               ==> ?g a. g IN group_carrier
                            (inertia_group (k,l) h (subring_generated l v)
                               m) /\
                         (!x. x IN ring_carrier l /\
                              ring_pow l x p = ring_1 l
                              ==> g x = ring_pow l x a) /\
                         ~((a == 1) (mod p))) /\
        galois_rep_strict_ordinary_at (k,l) h b1 j1
          (\g. ring_matrix_map f1 (r g)) p /\
        galois_rep_strict_ordinary_at (k,l) h b2 j2
          (\g. ring_matrix_map f2 (r g)) p
        ==> galois_rep_strict_ordinary_at (k,l) h c mc r p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["loc"; "max"; "pp"; "pd"; "h1"; "l1"; "n1"; "pj1"; "h2"; "l2"; "n2";
    "pj2"; "inj"; "hr"; "dc"; "idl"; "roots"; "inert"; "so1"; "so2"]) THEN
  MP_TAC(ISPECL [`b1:S ring`; `ring_0 (b2:U ring)`]
    (CONJUNCT1 RING_ISOMORPHISM_PROD_SINGLETON)) THEN
  MP_TAC(ISPECL [`b2:U ring`; `ring_0 (b1:S ring)`]
    (CONJUNCT2 RING_ISOMORPHISM_PROD_SINGLETON)) THEN
  ABBREV_TAC
   `R1 = prod_ring (b1:S ring) (singleton_ring (ring_0 (b2:U ring)))` THEN
  ABBREV_TAC
   `R2 = prod_ring (singleton_ring (ring_0 (b1:S ring))) (b2:U ring)` THEN
  DISCH_THEN(LABEL_TAC "i2") THEN DISCH_THEN(LABEL_TAC "i1") THEN
  SUBGOAL_THEN
   `ring_homomorphism (b1:S ring,R1:(S#U) ring) (\x. x,ring_0 (b2:U ring)) /\
    ring_homomorphism (b2:U ring,R2:(S#U) ring) (\x. ring_0 (b1:S ring),x) /\
    local_ring R1 /\ noetherian_ring R1 /\ local_ring R2 /\ noetherian_ring R2`
  (mlxb_label_conjuncts ["e1"; "e2"; "lR1"; "nR1"; "lR2"; "nR2"]) THENL
   [USE_THEN "i1" (fun th ->
      REWRITE_TAC[MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM th] THEN
      MP_TAC(MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC th)) THEN
    USE_THEN "i2" (fun th ->
      REWRITE_TAC[MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM th] THEN
      MP_TAC(MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC th)) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP ISOMORPHIC_RING_LOCALITY th);
                  GSYM(MATCH_MP ISOMORPHIC_RING_NOETHERIANNESS th)]) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP ISOMORPHIC_RING_LOCALITY th);
                  GSYM(MATCH_MP ISOMORPHIC_RING_NOETHERIANNESS th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `J1 = {z:S#U | z IN ring_carrier R1 /\ FST z IN (j1:S->bool)}` THEN
  ABBREV_TAC
   `J2 = {z:S#U | z IN ring_carrier R2 /\ SND z IN (j2:U->bool)}` THEN
  SUBGOAL_THEN
   `ring_0 (R1:(S#U) ring) = (ring_0 b1,ring_0 b2) /\
    ring_0 (R2:(S#U) ring) = (ring_0 b1,ring_0 b2) /\
    proper_ideal R1 (J1:S#U->bool) /\ proper_ideal R2 (J2:S#U->bool)`
  (mlxb_label_conjuncts ["z1"; "z2"; "pJ1"; "pJ2"]) THENL
   [MAP_EVERY EXPAND_TAC ["J1"; "J2"] THEN
    MAP_EVERY EXPAND_TAC ["R1"; "R2"] THEN
    REWRITE_TAC[PROD_RING; SINGLETON_RING; PROPER_IDEAL; IN_ELIM_THM] THEN
    REWRITE_TAC[IN_CROSS; IN_SING; RING_1] THEN
    USE_THEN "pj1" (fun th -> REWRITE_TAC[REWRITE_RULE[PROPER_IDEAL] th]) THEN
    USE_THEN "pj2" (fun th -> REWRITE_TAC[REWRITE_RULE[PROPER_IDEAL] th]) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`prod_ring (b1:S ring) (singleton_ring (ring_0 (b2:U ring)))`;
        `b1:S ring`; `FST:S#U->S`; `j1:S->bool`]
       RING_IDEAL_HOMOMORPHIC_PREIMAGE);
      MP_TAC(ISPECL
       [`prod_ring (singleton_ring (ring_0 (b1:S ring))) (b2:U ring)`;
        `b2:U ring`; `SND:S#U->U`; `j2:U->bool`]
       RING_IDEAL_HOMOMORPHIC_PREIMAGE)] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND; PROD_RING;
                SINGLETON_RING; IN_CROSS; IN_SING] THEN
    DISCH_THEN MATCH_MP_TAC THENL
     [USE_THEN "pj1" (fun th -> REWRITE_TAC[REWRITE_RULE[PROPER_IDEAL] th]);
      USE_THEN "pj2" (fun th ->
        REWRITE_TAC[REWRITE_RULE[PROPER_IDEAL] th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (c:C ring,R1:(S#U) ring)
      (\x. (f1:C->S) x,ring_0 (b2:U ring)) /\
    ring_homomorphism (c,R2:(S#U) ring) (\x. ring_0 (b1:S ring),(f2:C->U) x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THENL
   [SUBGOAL_THEN
     `(\x. (f1:C->S) x,ring_0 (b2:U ring)) = (\x. x,ring_0 b2) o f1 /\
      (\x. ring_0 (b1:S ring),(f2:C->U) x) = (\x. ring_0 b1,x) o f2`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `b1:S ring`; EXISTS_TAC `b2:U ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_strict_ordinary_at (k:A ring,l:B ring) h (R1:(S#U) ring) J1
      (\g. ring_matrix_map (\x. (f1:C->S) x,ring_0 (b2:U ring))
             ((r:(B->B)->C^2^2) g)) p /\
    galois_rep_strict_ordinary_at (k,l) h (R2:(S#U) ring) J2
      (\g. ring_matrix_map (\x. ring_0 (b1:S ring),(f2:C->U) x) (r g)) p`
  (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")) THENL
   [SUBGOAL_THEN
     `(!m:C^2^2. ring_matrix_map (\x:S. x,ring_0 (b2:U ring))
                   (ring_matrix_map (f1:C->S) m) =
                 ring_matrix_map (\x. f1 x,ring_0 b2) m) /\
      (!m:C^2^2. ring_matrix_map (\x:U. ring_0 (b1:S ring),x)
                   (ring_matrix_map (f2:C->U) m) =
                 ring_matrix_map (\x. ring_0 b1,f2 x) m)`
    (CONJUNCTS_THEN2 (LABEL_TAC "mm1") (LABEL_TAC "mm2")) THENL
     [SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism (galois_group (k:A ring,l:B ring) h,
                          general_linear_group (b1:S ring))
        (\g. ring_matrix_map (f1:C->S) ((r:(B->B)->C^2^2) g)) /\
      group_homomorphism (galois_group (k,l) h,
                          general_linear_group (b2:U ring))
        (\g. ring_matrix_map (f2:C->U) (r g))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\g. ring_matrix_map (f1:C->S) ((r:(B->B)->C^2^2) g)) =
        ring_matrix_map f1 o r /\
        (\g. ring_matrix_map (f2:C->U) ((r:(B->B)->C^2^2) g)) =
        ring_matrix_map f2 o r`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group (c:C ring):(C^2^2) group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\x:S. x,ring_0 (b2:U ring)) j1 SUBSET (J1:S#U->bool) /\
      IMAGE (\x:U. ring_0 (b1:S ring),x) j2 SUBSET (J2:S#U->bool)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["J1"; "J2"] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FST; SND] THEN
      SIMP_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:S` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`b1:S ring`; `R1:(S#U) ring`;
                       `(\x:S. x,ring_0 (b2:U ring))`; `x:S`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "pj1" (MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o
          CONJUNCT1 o REWRITE_RULE[PROPER_IDEAL]);
        X_GEN_TAC `x:U` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`b2:U ring`; `R2:(S#U) ring`;
                       `(\x:U. ring_0 (b1:S ring),x)`; `x:U`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "pj2" (MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o
          CONJUNCT1 o REWRITE_RULE[PROPER_IDEAL])] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `b1:S ring`; `j1:S->bool`;
        `R1:(S#U) ring`; `J1:S#U->bool`; `(\x:S. x,ring_0 (b2:U ring))`;
        `(\g. ring_matrix_map (f1:C->S) ((r:(B->B)->C^2^2) g))`; `p:num`]
       GALOIS_REP_STRICT_ORDINARY_AT_BASE_CHANGE);
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `b2:U ring`; `j2:U->bool`;
        `R2:(S#U) ring`; `J2:S#U->bool`; `(\x:U. ring_0 (b1:S ring),x)`;
        `(\g. ring_matrix_map (f2:C->U) ((r:(B->B)->C^2^2) g))`; `p:num`]
       GALOIS_REP_STRICT_ORDINARY_AT_BASE_CHANGE)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `c:C ring`; `mc:C->bool`;
    `\i:num. if i = 0 then (R1:(S#U) ring) else R2`;
    `\i:num. if i = 0 then (J1:S#U->bool) else J2`;
    `\(i:num) (x:C). if i = 0 then ((f1:C->S) x,ring_0 (b2:U ring))
                     else (ring_0 (b1:S ring),(f2:C->U) x)`;
    `2`; `r:(B->B)->C^2^2`; `p:num`]
   GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC) THEN
  REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Inertia at an odd prime moves the p-th roots of unity: at every place of  *)
(* an algebraic closure k of Q over an odd prime p some element of the       *)
(* inertia group raises the p-th roots of unity to a power a with            *)
(* a <> 1 modulo p. (QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT of FLT/          *)
(* galrep.ml with the cyclotomic character of k as the exponent function.)   *)
(* Restated from FLT/ml_p_split.ml (same name, same statement).              *)
(* ------------------------------------------------------------------------- *)

let MLSP_INERTIA_CYCLOTOMIC_EXPONENT = prove
 (`!(k:A ring) p v m.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        valuation_lies_over k (v,m) p
        ==> ?s a. s IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                           (subring_generated k v) m) /\
                  (!x. x IN ring_carrier k /\ ring_pow k x p = ring_1 k
                       ==> s x = ring_pow k x a) /\
                  ~((a == 1) (mod p))`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAIC_CLOSURE_CYCLOTOMIC_CHARACTER) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `\f:A->A. num_of_int(cyclotomic_character k p f)`]
    QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`g0:A->A`; `num_of_int(cyclotomic_character (k:A ring) p g0)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(g0:A->A) IN group_carrier
      (inertia_group (subfield_generated k {},k) I
         (subring_generated k v) m)` THEN
  REWRITE_TAC[inertia_group] THEN
  MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Strict ordinarity passes to the trace algebra of two lifts: for a         *)
(* representation rho over the trace algebra with cyclotomic determinant     *)
(* whose two projections are conjugate to rho1 and rho2, strictly ordinary   *)
(* at the odd prime p.                                                       *)
(* ------------------------------------------------------------------------- *)

let TRACE_PAIR_ALGEBRA_STRICT_ORDINARY = prove
 (`!(qb:A ring) (l:L ring) (k:K ring) (pl:L->K)
    (b1:S ring) (h1:L->S) (p1:S->K) (b2:U ring) (h2:L->U) (p2:U->K)
    (rho1:(A->A)->S^2^2) (rho2:(A->A)->U^2^2) rho p.
     qbar_setting qb /\ prime p /\ ~(p = 2) /\ ring_char k = p /\
     noetherian_ring l /\ residue_map (l,k) pl /\
     adically_complete l (ring_kernel (l,k) pl) /\
     finite_algebra (l,b1) h1 /\ residue_map (b1,k) p1 /\
     (!c. c IN ring_carrier l ==> p1 (h1 c) = pl c) /\
     finite_algebra (l,b2) h2 /\ residue_map (b2,k) p2 /\
     (!c. c IN ring_carrier l ==> p2 (h2 c) = pl c) /\
     (!s. s IN group_carrier (galois_group (subfield_generated qb {},qb) I)
          ==> p1 (ring_matrix_trace b1 (rho1 s)) =
              p2 (ring_matrix_trace b2 (rho2 s))) /\
     group_homomorphism
      (galois_group (subfield_generated qb {},qb) I,general_linear_group b1)
      rho1 /\
     group_homomorphism
      (galois_group (subfield_generated qb {},qb) I,general_linear_group b2)
      rho2 /\
     group_homomorphism
      (galois_group (subfield_generated qb {},qb) I,
       general_linear_group
        (trace_pair_algebra l (galois_group (subfield_generated qb {},qb) I)
           (b1,h1,rho1) (b2,h2,rho2))) rho /\
     galois_rep_equiv (subfield_generated qb {},qb) I b1 rho1
       (\s. ring_matrix_map FST (rho s)) /\
     galois_rep_equiv (subfield_generated qb {},qb) I b2 rho2
       (\s. ring_matrix_map SND (rho s)) /\
     galois_rep_det_cyclotomic (subfield_generated qb {},qb) I
       (trace_pair_algebra l (galois_group (subfield_generated qb {},qb) I)
          (b1,h1,rho1) (b2,h2,rho2))
       (ring_kernel
         (trace_pair_algebra l (galois_group (subfield_generated qb {},qb) I)
            (b1,h1,rho1) (b2,h2,rho2),k) (p1 o FST)) rho p /\
     galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I b1
       (ring_kernel (b1,k) p1) rho1 p /\
     galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I b2
       (ring_kernel (b2,k) p2) rho2 p
     ==> galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I
           (trace_pair_algebra l
             (galois_group (subfield_generated qb {},qb) I)
             (b1,h1,rho1) (b2,h2,rho2))
           (ring_kernel
             (trace_pair_algebra l
               (galois_group (subfield_generated qb {},qb) I)
               (b1,h1,rho1) (b2,h2,rho2),k) (p1 o FST)) rho p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pp"; "p2"; "chk"; "noe"; "resl"; "cpl"; "f1"; "res1"; "v1"; "f2";
    "res2"; "v2"; "trq"; "hr1"; "hr2"; "hr"; "eq1"; "eq2"; "dc"; "so1";
    "so2"]) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `k:K ring`; `pl:L->K`; `b1:S ring`; `h1:L->S`; `p1:S->K`;
    `rho1:(A->A)->S^2^2`; `b2:U ring`; `h2:L->U`; `p2:U->K`;
    `rho2:(A->A)->U^2^2`] TRACE_PAIR_ALGEBRA_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `b1:S ring`; `h1:L->S`; `rho1:(A->A)->S^2^2`; `b2:U ring`; `h2:L->U`;
    `rho2:(A->A)->U^2^2`] TRACE_PAIR_ALGEBRA_PROJECTIONS) THEN
  ABBREV_TAC
   `P = trace_pair_algebra (l:L ring)
          (galois_group (subfield_generated (qb:A ring) {},qb) I)
          (b1:S ring,h1:L->S,rho1:(A->A)->S^2^2)
          (b2:U ring,h2:L->U,rho2:(A->A)->U^2^2)` THEN
  DISCH_THEN(mlxb_label_conjuncts ["hf1"; "hf2"; "inj"]) THEN
  DISCH_THEN(mlxb_label_conjuncts ["pcar"; "pfa"; "pna"; "pres"; "pcpl"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I
      (b1:S ring) (ring_kernel (b1,k:K ring) p1)
      (\s. ring_matrix_map FST ((rho:(A->A)->(S#U)^2^2) s)) p /\
    galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I
      (b2:U ring) (ring_kernel (b2,k) p2)
      (\s. ring_matrix_map SND (rho s)) p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GALOIS_REP_STRICT_ORDINARY_AT_EQUIV THENL
     [EXISTS_TAC `rho1:(A->A)->S^2^2`; EXISTS_TAC `rho2:(A->A)->U^2^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ring_of_num (P:(S#U) ring) d IN ring_kernel (P,k:K ring) (p1 o FST) <=>
        p divides d`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`P:(S#U) ring`; `k:K ring`; `(p1:S->K) o (FST:S#U->S)`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ANTS_TAC THENL
     [USE_THEN "pres" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_ring (P:(S#U) ring) /\
    maximal_ideal P (ring_kernel (P,k:K ring) (p1 o FST)) /\
    local_ring (b1:S ring) /\ proper_ideal b1 (ring_kernel (b1,k) p1) /\
    local_ring (b2:U ring) /\ proper_ideal b2 (ring_kernel (b2,k) p2) /\
    noetherian_ring b1 /\ noetherian_ring b2 /\
    integral_domain (qb:A ring)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "pres" (fun th ->
      REWRITE_TAC[MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING th;
                  MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th]) THEN
    USE_THEN "res1" (fun th ->
      REWRITE_TAC[MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING th;
                  MATCH_MP MAXIMAL_IMP_PROPER_IDEAL
                   (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th)]) THEN
    USE_THEN "res2" (fun th ->
      REWRITE_TAC[MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING th;
                  MATCH_MP MAXIMAL_IMP_PROPER_IDEAL
                   (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th)]) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `b1:S ring`; `h1:L->S`]
        NOETHERIAN_FINITE_TYPE_ALGEBRA) THEN
      ASM_SIMP_TAC[FINITE_IMP_FINITE_TYPE_ALGEBRA];
      MP_TAC(ISPECL [`l:L ring`; `b2:U ring`; `h2:L->U`]
        NOETHERIAN_FINITE_TYPE_ALGEBRA) THEN
      ASM_SIMP_TAC[FINITE_IMP_FINITE_TYPE_ALGEBRA];
      MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN
      MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_STRICT_ORDINARY_AT_JOINT_PAIR THEN
  MAP_EVERY EXISTS_TAC
   [`b1:S ring`; `ring_kernel (b1:S ring,k:K ring) p1`; `b2:U ring`;
    `ring_kernel (b2:U ring,k:K ring) p2`; `FST:S#U->S`; `SND:S#U->U`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `e:num` THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP e`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
    MATCH_MP_TAC MLSP_INERTIA_CYCLOTOMIC_EXPONENT THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Ordinarity for two homomorphisms into rings of two types: a               *)
(* representation over a local ring c with cyclotomic determinant whose      *)
(* images under two jointly injective homomorphisms into rings b1, b2 are    *)
(* ordinary at p is ordinary at p (GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC  *)
(* of FLT/ordinarypoints.ml at the two points seen on one type of            *)
(* pairs).                                                                   *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ORDINARY_AT_JOINT_PAIR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (c:C ring) mc (b1:S ring) (b2:U ring)
    (f1:C->S) (f2:C->U) (r:(B->B)->C^2^2) p.
        local_ring c /\ maximal_ideal c mc /\
        (!d. ring_of_num c d IN mc <=> p divides d) /\
        ring_homomorphism (c,b1) f1 /\ ring_homomorphism (c,b2) f2 /\
        (!x. x IN ring_carrier c /\ f1 x = ring_0 b1 /\ f2 x = ring_0 b2
             ==> x = ring_0 c) /\
        group_homomorphism (galois_group (k,l) h,general_linear_group c) r /\
        galois_rep_det_cyclotomic (k,l) h c mc r p /\
        (!v m. valuation_lies_over l (v,m) p
               ==> ?g a. g IN group_carrier
                            (inertia_group (k,l) h (subring_generated l v)
                               m) /\
                         (!x. x IN ring_carrier l /\
                              ring_pow l x p = ring_1 l
                              ==> g x = ring_pow l x a) /\
                         ~((a == 1) (mod p))) /\
        galois_rep_ordinary_at (k,l) h b1 (\g. ring_matrix_map f1 (r g)) p /\
        galois_rep_ordinary_at (k,l) h b2 (\g. ring_matrix_map f2 (r g)) p
        ==> galois_rep_ordinary_at (k,l) h c r p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["loc"; "max"; "pd"; "h1"; "h2"; "inj"; "hr"; "dc"; "inert"; "so1";
    "so2"]) THEN
  MP_TAC(ISPECL [`b1:S ring`; `ring_0 (b2:U ring)`]
    (CONJUNCT1 RING_ISOMORPHISM_PROD_SINGLETON)) THEN
  MP_TAC(ISPECL [`b2:U ring`; `ring_0 (b1:S ring)`]
    (CONJUNCT2 RING_ISOMORPHISM_PROD_SINGLETON)) THEN
  ABBREV_TAC
   `R1 = prod_ring (b1:S ring) (singleton_ring (ring_0 (b2:U ring)))` THEN
  ABBREV_TAC
   `R2 = prod_ring (singleton_ring (ring_0 (b1:S ring))) (b2:U ring)` THEN
  DISCH_THEN(LABEL_TAC "e2" o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(LABEL_TAC "e1" o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_0 (R1:(S#U) ring) = (ring_0 b1,ring_0 b2) /\
    ring_0 (R2:(S#U) ring) = (ring_0 b1,ring_0 b2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "z1") (LABEL_TAC "z2")) THENL
   [MAP_EVERY EXPAND_TAC ["R1"; "R2"] THEN
    REWRITE_TAC[PROD_RING; SINGLETON_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (c:C ring,R1:(S#U) ring)
      (\x. (f1:C->S) x,ring_0 (b2:U ring)) /\
    ring_homomorphism (c,R2:(S#U) ring) (\x. ring_0 (b1:S ring),(f2:C->U) x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THENL
   [SUBGOAL_THEN
     `(\x. (f1:C->S) x,ring_0 (b2:U ring)) = (\x. x,ring_0 b2) o f1 /\
      (\x. ring_0 (b1:S ring),(f2:C->U) x) = (\x. ring_0 b1,x) o f2`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `b1:S ring`; EXISTS_TAC `b2:U ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_ordinary_at (k:A ring,l:B ring) h (R1:(S#U) ring)
      (\g. ring_matrix_map (\x. (f1:C->S) x,ring_0 (b2:U ring))
             ((r:(B->B)->C^2^2) g)) p /\
    galois_rep_ordinary_at (k,l) h (R2:(S#U) ring)
      (\g. ring_matrix_map (\x. ring_0 (b1:S ring),(f2:C->U) x) (r g)) p`
  (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")) THENL
   [SUBGOAL_THEN
     `(!m:C^2^2. ring_matrix_map (\x:S. x,ring_0 (b2:U ring))
                   (ring_matrix_map (f1:C->S) m) =
                 ring_matrix_map (\x. f1 x,ring_0 b2) m) /\
      (!m:C^2^2. ring_matrix_map (\x:U. ring_0 (b1:S ring),x)
                   (ring_matrix_map (f2:C->U) m) =
                 ring_matrix_map (\x. ring_0 b1,f2 x) m)`
    (CONJUNCTS_THEN2 (LABEL_TAC "mm1") (LABEL_TAC "mm2")) THENL
     [SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism (galois_group (k:A ring,l:B ring) h,
                          general_linear_group (b1:S ring))
        (\g. ring_matrix_map (f1:C->S) ((r:(B->B)->C^2^2) g)) /\
      group_homomorphism (galois_group (k,l) h,
                          general_linear_group (b2:U ring))
        (\g. ring_matrix_map (f2:C->U) (r g))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\g. ring_matrix_map (f1:C->S) ((r:(B->B)->C^2^2) g)) =
        ring_matrix_map f1 o r /\
        (\g. ring_matrix_map (f2:C->U) ((r:(B->B)->C^2^2) g)) =
        ring_matrix_map f2 o r`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group (c:C ring):(C^2^2) group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `b1:S ring`; `R1:(S#U) ring`;
        `(\x:S. x,ring_0 (b2:U ring))`;
        `(\g. ring_matrix_map (f1:C->S) ((r:(B->B)->C^2^2) g))`; `p:num`]
       GALOIS_REP_ORDINARY_AT_BASE_CHANGE);
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `b2:U ring`; `R2:(S#U) ring`;
        `(\x:U. ring_0 (b1:S ring),x)`;
        `(\g. ring_matrix_map (f2:C->U) ((r:(B->B)->C^2^2) g))`; `p:num`]
       GALOIS_REP_ORDINARY_AT_BASE_CHANGE)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `c:C ring`; `mc:C->bool`;
    `\i:num. if i = 0 then (R1:(S#U) ring) else R2`;
    `\(i:num) (x:C). if i = 0 then ((f1:C->S) x,ring_0 (b2:U ring))
                     else (ring_0 (b1:S ring),(f2:C->U) x)`;
    `2`; `r:(B->B)->C^2^2`; `p:num`]
   GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC) THEN
  REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Ordinarity passes to the trace algebra of two lifts, as strict ordinarity *)
(* does.                                                                     *)
(* ------------------------------------------------------------------------- *)

let TRACE_PAIR_ALGEBRA_ORDINARY = prove
 (`!(qb:A ring) (l:L ring) (k:K ring) (pl:L->K)
    (b1:S ring) (h1:L->S) (p1:S->K) (b2:U ring) (h2:L->U) (p2:U->K)
    (rho1:(A->A)->S^2^2) (rho2:(A->A)->U^2^2) rho p.
     qbar_setting qb /\ prime p /\ ~(p = 2) /\ ring_char k = p /\
     noetherian_ring l /\ residue_map (l,k) pl /\
     adically_complete l (ring_kernel (l,k) pl) /\
     finite_algebra (l,b1) h1 /\ residue_map (b1,k) p1 /\
     (!c. c IN ring_carrier l ==> p1 (h1 c) = pl c) /\
     finite_algebra (l,b2) h2 /\ residue_map (b2,k) p2 /\
     (!c. c IN ring_carrier l ==> p2 (h2 c) = pl c) /\
     (!s. s IN group_carrier (galois_group (subfield_generated qb {},qb) I)
          ==> p1 (ring_matrix_trace b1 (rho1 s)) =
              p2 (ring_matrix_trace b2 (rho2 s))) /\
     group_homomorphism
      (galois_group (subfield_generated qb {},qb) I,general_linear_group b1)
      rho1 /\
     group_homomorphism
      (galois_group (subfield_generated qb {},qb) I,general_linear_group b2)
      rho2 /\
     group_homomorphism
      (galois_group (subfield_generated qb {},qb) I,
       general_linear_group
        (trace_pair_algebra l (galois_group (subfield_generated qb {},qb) I)
           (b1,h1,rho1) (b2,h2,rho2))) rho /\
     galois_rep_equiv (subfield_generated qb {},qb) I b1 rho1
       (\s. ring_matrix_map FST (rho s)) /\
     galois_rep_equiv (subfield_generated qb {},qb) I b2 rho2
       (\s. ring_matrix_map SND (rho s)) /\
     galois_rep_det_cyclotomic (subfield_generated qb {},qb) I
       (trace_pair_algebra l (galois_group (subfield_generated qb {},qb) I)
          (b1,h1,rho1) (b2,h2,rho2))
       (ring_kernel
         (trace_pair_algebra l (galois_group (subfield_generated qb {},qb) I)
            (b1,h1,rho1) (b2,h2,rho2),k) (p1 o FST)) rho p /\
     galois_rep_ordinary_at (subfield_generated qb {},qb) I b1 rho1 p /\
     galois_rep_ordinary_at (subfield_generated qb {},qb) I b2 rho2 p
     ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I
           (trace_pair_algebra l
             (galois_group (subfield_generated qb {},qb) I)
             (b1,h1,rho1) (b2,h2,rho2)) rho p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pp"; "p2"; "chk"; "noe"; "resl"; "cpl"; "f1"; "res1"; "v1"; "f2";
    "res2"; "v2"; "trq"; "hr1"; "hr2"; "hr"; "eq1"; "eq2"; "dc"; "so1";
    "so2"]) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `k:K ring`; `pl:L->K`; `b1:S ring`; `h1:L->S`; `p1:S->K`;
    `rho1:(A->A)->S^2^2`; `b2:U ring`; `h2:L->U`; `p2:U->K`;
    `rho2:(A->A)->U^2^2`] TRACE_PAIR_ALGEBRA_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `b1:S ring`; `h1:L->S`; `rho1:(A->A)->S^2^2`; `b2:U ring`; `h2:L->U`;
    `rho2:(A->A)->U^2^2`] TRACE_PAIR_ALGEBRA_PROJECTIONS) THEN
  ABBREV_TAC
   `P = trace_pair_algebra (l:L ring)
          (galois_group (subfield_generated (qb:A ring) {},qb) I)
          (b1:S ring,h1:L->S,rho1:(A->A)->S^2^2)
          (b2:U ring,h2:L->U,rho2:(A->A)->U^2^2)` THEN
  DISCH_THEN(mlxb_label_conjuncts ["hf1"; "hf2"; "inj"]) THEN
  DISCH_THEN(mlxb_label_conjuncts ["pcar"; "pfa"; "pna"; "pres"; "pcpl"]) THEN
  SUBGOAL_THEN
   `galois_rep_ordinary_at (subfield_generated qb {},qb) I (b1:S ring)
      (\s. ring_matrix_map FST ((rho:(A->A)->(S#U)^2^2) s)) p /\
    galois_rep_ordinary_at (subfield_generated qb {},qb) I (b2:U ring)
      (\s. ring_matrix_map SND (rho s)) p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_EQUIV THENL
     [EXISTS_TAC `rho1:(A->A)->S^2^2`; EXISTS_TAC `rho2:(A->A)->U^2^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ring_of_num (P:(S#U) ring) d IN ring_kernel (P,k:K ring) (p1 o FST) <=>
        p divides d`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`P:(S#U) ring`; `k:K ring`; `(p1:S->K) o (FST:S#U->S)`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ANTS_TAC THENL
     [USE_THEN "pres" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_JOINT_PAIR THEN
  MAP_EVERY EXISTS_TAC
   [`ring_kernel (P:(S#U) ring,k:K ring) (p1 o FST)`; `b1:S ring`;
    `b2:U ring`; `FST:S#U->S`; `SND:S#U->U`] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "pres" (fun th ->
    REWRITE_TAC[MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING th;
                MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th]) THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  MATCH_MP_TAC MLSP_INERTIA_CYCLOTOMIC_EXPONENT THEN ASM_REWRITE_TAC[]);;

the_interface := tracelifts_ord_saved_interface;;
type_invention_error := tracelifts_ord_saved_tie;;
