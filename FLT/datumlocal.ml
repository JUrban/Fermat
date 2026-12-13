(* ========================================================================= *)
(* Local conditions I: the local conditions of the Hecke-Galois datum for    *)
(* T_m that need only its Frobenius data, trace generation, and the points   *)
(* in the datum form. ES4 is a hypothesis at the points, in the form of ES0. *)
(* The file needs FLT/pointdatum.ml, FLT/heckelocaluniv.ml and               *)
(* FLT/galrepcond.ml.                                                        *)
(*                                                                           *)
(*   GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINTLY_INJECTIVE and                *)
(*   POINTS_ES4_UNIPOTENT_ON_INERTIA_AT: unipotence on inertia from          *)
(*   jointly injective points.                                               *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC,                               *)
(*   HECKE_LOCAL_ALGEBRA_DATUM_UNIPOTENT_ON_INERTIA_AT and                   *)
(*   HECKE_LOCAL_ALGEBRA_DATUM_UNRAMIFIED_AT: a datum over T_m has           *)
(*   cyclotomic determinant at lam, is unipotent on inertia at q || M        *)
(*   (with ES4), and is unramified at q not dividing M with q <> lam (with   *)
(*   ES0 and H2).                                                            *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_DATUM_TRACES_GENERATE and                           *)
(*   HECKE_LOCAL_ALGEBRA_DATUM_EXISTS_POINTS: T_m is generated over O by     *)
(*   the Frobenius traces of a datum, and has the jointly injective          *)
(*   points.                                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

needs "FLT/pointdatum.ml";;
needs "FLT/heckelocaluniv.ml";;
needs "FLT/galrepcond.ml";;

(* ------------------------------------------------------------------------- *)
(* Unipotence from the points (for n points;                                 *)
(* GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINT is the case of two maps).        *)
(* GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINTLY_INJECTIVE: if the base changes *)
(* of a 2 x 2 representation rT along jointly injective ring homomorphisms   *)
(* chi i are unipotent on inertia at q, so is rT: for 2 x 2 matrices the     *)
(* charpoly is the trace and the determinant (RING_MATRIX_CHARPOLY_EQ_2),    *)
(* and those are detected by the chi i. POINTS_ES4_UNIPOTENT_ON_INERTIA_AT:  *)
(* ES4 at the points. Suppose that, for every coefficient ring a with the    *)
(* side conditions of ES0 and al = chi o Ttl, every adic rho over a with the *)
(* ES0 Frobenius charpolys is unipotent on inertia at every prime q || M     *)
(* with q <> lam. Then it applies to the base changes of rT to jointly       *)
(* injective DVR points of T, so rT is unipotent on inertia at those q.      *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINTLY_INJECTIVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) (R:num->X ring)
    (chi:num->E->X) n (rT:(B->B)->E^2^2) q.
        (!i. i < n ==> ring_homomorphism(Tr,R i) (chi i)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        (!i. i < n
             ==> galois_rep_unipotent_on_inertia_at (k,l) h (R i)
                   (\g. ring_matrix_map (chi i) (rT g)) q)
        ==> galois_rep_unipotent_on_inertia_at (k,l) h Tr rT q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `g:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:B->B) IN group_carrier
        (inertia_group (k:A ring,l:B ring) (h:A->B)
                       (subring_generated l v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) g)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(galois_group(k:A ring,l:B ring) (h:A->B),
                         general_linear_group Tr) (rT:(B->B)->E^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `(rT:(B->B)->E^2^2) g`;
                 `ring_matrix_1 Tr:E^2^2`] RING_MATRIX_CHARPOLY_EQ_2) THEN
  ASM_REWRITE_TAC[RING_MATRIX_1] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (chi:num->E->X) i (ring_matrix_trace Tr ((rT:(B->B)->E^2^2) g)) =
            chi i (ring_matrix_trace Tr (ring_matrix_1 Tr:E^2^2)) /\
            chi i (ring_matrix_det Tr (rT g)) =
            chi i (ring_matrix_det Tr (ring_matrix_1 Tr:E^2^2))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      can (find_term ((=) `galois_rep_unipotent_on_inertia_at:(A ring#B ring)->
            (A->B)->(X)ring->((B->B)->X^2^2)->num->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`; `g:B->B`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(R:num->X ring) i`;
                   `ring_matrix_map ((chi:num->E->X) i)
                      ((rT:(B->B)->E^2^2) g)`;
                   `ring_matrix_1 ((R:num->X ring) i):X^2^2`]
      RING_MATRIX_CHARPOLY_EQ_2) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_MATRIX_1] THEN
      MATCH_MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`;
                           `(chi:num->E->X) i`] RING_MATRIX_MAP) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 (ASSUME
      `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`))] THEN
    ASM_SIMP_TAC[ISPECL [`Tr:E ring`; `(R:num->X ring) i`;
                         `(chi:num->E->X) i`] RING_MATRIX_TRACE_MAP;
                 ISPECL [`Tr:E ring`; `(R:num->X ring) i`;
                         `(chi:num->E->X) i`] RING_MATRIX_DET_MAP;
                 RING_MATRIX_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace Tr ((rT:(B->B)->E^2^2) g) IN ring_carrier Tr /\
    ring_matrix_trace Tr (ring_matrix_1 Tr:E^2^2) IN ring_carrier Tr /\
    ring_matrix_det Tr ((rT:(B->B)->E^2^2) g) IN ring_carrier Tr /\
    ring_matrix_det Tr (ring_matrix_1 Tr:E^2^2) IN ring_carrier Tr`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix_trace; RING_SUM; RING_MATRIX_DET]; ALL_TAC] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(ISPEC `Tr:E ring` (MESON[RING_SUB_EQ_0]
   `!r x y:E. x IN ring_carrier r /\ y IN ring_carrier r /\
              ring_sub r x y = ring_0 r ==> x = y`)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o check (fun th ->
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "ring_homomorphism"))
      (concl th))) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
    `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`)] THEN
  MATCH_MP_TAC RING_SUB_REFL THEN
  MATCH_MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[]);;

let POINTS_ES4_UNIPOTENT_ON_INERTIA_AT = prove
 (`!(k:Q ring) (O:B ring) (kf:K ring) (pl:B->K) (HA:A ring) (Tr:E ring)
    (pT:E->K) (pr:A->E) (Ttl:num->A) (rT:(Q->Q)->E^2^2) M S lam.
        residue_map (O,kf) pl /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        residue_map (Tr,kf) pT /\ ring_homomorphism(HA,Tr) pr /\
        (!p. Ttl p IN ring_carrier HA) /\
        galois_rep_adic (subfield_generated k {},k) I
          Tr (ring_kernel (Tr,kf) pT) rT /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace Tr (rT f) = pr (Ttl p) /\
                ring_matrix_det Tr (rT f) = ring_of_num Tr p) /\
        (?n (A:num->P ring) hA chi.
            (!i. i < n
                 ==> DVR(A i) /\
                     (?Mi. maximal_ideal (A i) Mi /\
                           adically_complete (A i) Mi /\
                           FINITE(ring_carrier(quotient_ring (A i) Mi))) /\
                     ring_char(A i) = 0 /\
                     ring_homomorphism(O,A i) (hA i) /\
                     (!c. c IN ring_carrier O /\ ring_unit (A i) (hA i c)
                          ==> ring_unit O c) /\
                     ring_homomorphism(Tr,A i) (chi i) /\
                     (!x. x IN ring_carrier Tr /\ ring_unit (A i) (chi i x)
                          ==> ring_unit Tr x)) /\
            (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (A i))
                 ==> x = ring_0 Tr)) /\
        (!(a:P ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> !(rho:(Q->Q)->P^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    a j rho /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p)
                  ==> !q. prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
                          ~(q = lam)
                          ==> galois_rep_unipotent_on_inertia_at
                                (subfield_generated k {},k) I a rho q)
        ==> !q. prime q /\ q divides M /\ ~(q EXP 2 divides M) /\ ~(q = lam)
                ==> galois_rep_unipotent_on_inertia_at
                      (subfield_generated k {},k) I Tr rT q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
     [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
       `Tr:E ring`; `A:num->P ring`; `chi:num->E->P`; `n:num`;
       `rT:(Q->Q)->E^2^2`; `q:num`]
    GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINTLY_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[galois_rep_adic];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
        can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
    SUBGOAL_THEN
     `ring_of_num ((A:num->P ring) i) lam IN Mi`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(A:num->P ring) i`; `Mi:P->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[DVR];
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
      SUBGOAL_THEN
       `ring_of_num ((A:num->P ring) i) lam =
        (hA:num->B->P) i (ring_of_num O lam)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num O lam:B` o check (fun th ->
          can (find_term ((=) `hA:num->B->P`)) (concl th) &&
          can (find_term ((=) `ring_unit (O:B ring)`)) (concl th))) THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN
      MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `ring_of_num O lam:B`]
        RESIDUE_MAP_UNIT) THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN
      UNDISCH_TAC
       `ring_of_num (O:B ring) lam IN ring_kernel (O,kf) (pl:B->K)` THEN
      SIMP_TAC[ring_kernel; IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
       [`(A:num->P ring) i`; `Mi:P->bool`;
         `\p. (chi:num->E->P) i ((pr:A->E) ((Ttl:num->A) p))`;
         `(chi:num->E->P) i o (pr:A->E)`] o
      check (fun th ->
        can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
        can (find_term ((=)
          `galois_rep_unipotent_on_inertia_at:(Q ring#Q ring)->
             (Q->Q)->(P)ring->((Q->Q)->P^2^2)->num->bool`)) (concl th))) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `Tr:E ring` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC
         `\g. ring_matrix_map ((chi:num->E->P) i)
                ((rT:(Q->Q)->E^2^2) g)`)] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL
           [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
             `Tr:E ring`;
             `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
             `(A:num->P ring) i`; `Mi:P->bool`; `(chi:num->E->P) i`;
             `rT:(Q->Q)->E^2^2`] GALOIS_REP_ADIC_BASE_CHANGE) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
          ASM_SMT_TAC[residue_map; ring_epimorphism];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`(A:num->P ring) i`; `Mi:P->bool`]
          LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[DVR];
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; ring_kernel] THEN
        X_GEN_TAC `x:E` THEN STRIP_TAC THEN CONJ_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_TAC] THEN
        MP_TAC(ISPECL
           [`Tr:E ring`; `kf:K ring`; `pT:E->K`; `x:E`] RESIDUE_MAP_UNIT) THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
      STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_matrix (Tr:E ring) ((rT:(Q->Q)->E^2^2) f)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `(f:Q->Q) IN group_carrier
            (galois_group(subfield_generated (k:Q ring) {},k) I)`
        MP_TAC THENL
         [UNDISCH_TAC
           `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                            (f:Q->Q)` THEN
          SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
          ALL_TAC] THEN
        UNDISCH_TAC
         `galois_rep_adic (subfield_generated k {},k) I
            (Tr:E ring) (ring_kernel (Tr,kf:K ring) (pT:E->K))
            (rT:(Q->Q)->E^2^2)` THEN
        REWRITE_TAC[galois_rep_adic; group_homomorphism; SUBSET;
          FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ISPECL
         [`Tr:E ring`; `(A:num->P ring) i`; `(chi:num->E->P) i`]
        RING_MATRIX_TRACE_MAP;
        ISPECL
         [`Tr:E ring`; `(A:num->P ring) i`; `(chi:num->E->P) i`]
        RING_MATRIX_DET_MAP] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:Q->bool`; `m:Q->bool`;
           `f:Q->Q`] o check (fun th ->
          can (find_term ((=) `rT:(Q->Q)->E^2^2`)) (concl th) &&
          can (find_term ((=) `Ttl:num->A`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
      DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Local conditions of a datum over T_m. A datum is here any rT adic over    *)
(* T_m with Frobenius traces hecke_local_projection(Ttl p) and determinants  *)
(* p outside S. HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC: its determinant is *)
(* cyclotomic at lam (GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS; Qbar has  *)
(* the lam^n-th roots of unity).                                             *)
(* HECKE_LOCAL_ALGEBRA_DATUM_UNIPOTENT_ON_INERTIA_AT: with ES4 at the points *)
(* of HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED, rT is unipotent  *)
(* on inertia at q || M, q <> lam.                                           *)
(* HECKE_LOCAL_ALGEBRA_DATUM_UNRAMIFIED_AT: a datum whose residual is        *)
(* absolutely irreducible is equivalent to the one of                        *)
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM                                      *)
(* (GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS), so it is unramified at q   *)
(* not dividing M with q <> lam; this uses ES0 and H2.                       *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2) S lam.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = lam EXP n) /\
        residue_map (O,kf) pl /\ noetherian_ring O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        ring_homomorphism(HA,kf) theta /\
        (?b. FINITE b /\
             module_basis integer_ring
               (algebra_module (integer_ring,HA) (ring_of_int HA)) b) /\
        prime lam /\ ring_of_num O lam IN ring_kernel (O,kf) pl /\
        FINITE S /\
        galois_rep_adic (subfield_generated k {},k) I
          (hecke_local_algebra O HA kf pl theta)
          (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                       (hecke_local_residue O HA kf pl theta)) rT /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_det (hecke_local_algebra O HA kf pl theta)
                  (rT f) =
                ring_of_num (hecke_local_algebra O HA kf pl theta) p)
        ==> galois_rep_det_cyclotomic (subfield_generated k {},k) I
              (hecke_local_algebra O HA kf pl theta)
              (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                           (hecke_local_residue O HA kf pl theta)) rT lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                 `theta:A->K`] HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS THEN
  EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING];
    ASM_SMT_TAC[RESIDUE_MAP_MAXIMAL_IDEAL; MAXIMAL_IMP_PROPER_IDEAL];
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    SUBGOAL_THEN
     `ring_of_num (hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring)
                     pl theta) lam =
      hecke_local_structure O HA kf pl theta (ring_of_num O lam)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_OF_NUM] THEN
    UNDISCH_TAC
     `ring_of_num (O:B ring) lam IN ring_kernel (O,kf) (pl:B->K)` THEN
    SIMP_TAC[ring_kernel; IN_ELIM_THM]]);;

let HECKE_LOCAL_ALGEBRA_DATUM_UNIPOTENT_ON_INERTIA_AT = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    mb (w:num->A) (Ttl:num->A)
    (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2) M S lam.
        residue_map (O,kf) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\ ring_char O = 0 /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        ring_homomorphism(HA,kf) theta /\
        free_basis (integer_ring,HA) (ring_of_int HA) mb w /\
        (!x. ring_nilpotent HA x ==> x = ring_0 HA) /\
        (!p. Ttl p IN ring_carrier HA) /\
        galois_rep_adic (subfield_generated k {},k) I
          (hecke_local_algebra O HA kf pl theta)
          (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                       (hecke_local_residue O HA kf pl theta)) rT /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace (hecke_local_algebra O HA kf pl theta)
                  (rT f) =
                hecke_local_projection O HA kf pl theta (Ttl p) /\
                ring_matrix_det (hecke_local_algebra O HA kf pl theta)
                  (rT f) =
                ring_of_num (hecke_local_algebra O HA kf pl theta) p) /\
        (!(a:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)
             ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> !(rho:(Q->Q)->
                       (((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
                        ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)
                        ->bool)^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    a j rho /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p)
                  ==> !q. prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
                          ~(q = lam)
                          ==> galois_rep_unipotent_on_inertia_at
                                (subfield_generated k {},k) I a rho q)
        ==> !q. prime q /\ q divides M /\ ~(q EXP 2 divides M) /\ ~(q = lam)
                ==> galois_rep_unipotent_on_inertia_at
                      (subfield_generated k {},k) I
                      (hecke_local_algebra O HA kf pl theta) rT q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (O:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                 `theta:A->K`] HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `IMAGE (w:num->A) {i | i < mb}` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC FREE_BASIS_IMP_MODULE_BASIS THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `O:B ring`; `kf:K ring`; `pl:B->K`; `HA:A ring`;
    `hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
    `hecke_local_residue (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
    `hecke_local_projection (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
    `Ttl:num->A`;
    `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
    `M:num`; `S:num->bool`; `lam:num`]
   (INST_TYPE [`:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)`,
               `:P`]
     POINTS_ES4_UNIPOTENT_ON_INERTIA_AT)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                 `theta:A->K`; `mb:num`; `w:num->A`]
    HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  SIMP_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Trace generation and the points in the datum form.                        *)
(* HECKE_LOCAL_ALGEBRA_DATUM_TRACES_GENERATE: suppose HA is generated by the *)
(* Ttl p outside S and Qbar has a valuation over each prime outside S. Then  *)
(* T_m is generated over O by the traces ring_add ((rT g)$1$1) ((rT g)$2$2)  *)
(* at the Frobenius elements outside S, in the form of the hypothesis of     *)
(* HECKE_DATUM_DEFORMATION_RING_EPIMORPHISM.                                 *)
(* The proof uses HECKE_LOCAL_ALGEBRA_GENERATED and IS_FROBENIUS_AT_EXISTS.  *)
(* HECKE_LOCAL_ALGEBRA_DATUM_EXISTS_POINTS: the points of                    *)
(* HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED, for any datum.      *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_ALGEBRA_DATUM_TRACES_GENERATE = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    (Ttl:num->A)
    (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        residue_map (O,kf) pl /\ noetherian_ring O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        ring_homomorphism(HA,kf) theta /\
        (?b. FINITE b /\
             module_basis integer_ring
               (algebra_module (integer_ring,HA) (ring_of_int HA)) b) /\
        (!p. Ttl p IN ring_carrier HA) /\
        ring_carrier(subring_generated HA {Ttl p | prime p /\ ~(p IN S)}) =
        ring_carrier HA /\
        (!p. prime p /\ ~(p IN S) ==> ?v m. valuation_lies_over k (v,m) p) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group (hecke_local_algebra O HA kf pl theta)) rT /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace (hecke_local_algebra O HA kf pl theta)
                  (rT f) =
                hecke_local_projection O HA kf pl theta (Ttl p))
        ==> {f | ?p v m. prime p /\ ~(p IN S) /\
                         valuation_lies_over k (v,m) p /\
                         is_frobenius_at (subfield_generated k {},k) I
                           (v,m) p f} SUBSET
            group_carrier(galois_group(subfield_generated k {},k) I) /\
            ring_carrier
              (subring_generated (hecke_local_algebra O HA kf pl theta)
                 (IMAGE (hecke_local_structure O HA kf pl theta)
                        (ring_carrier O) UNION
                  {ring_add (hecke_local_algebra O HA kf pl theta)
                     ((rT g)$1$1) ((rT g)$2$2) |
                   g IN {f | ?p v m. prime p /\ ~(p IN S) /\
                                     valuation_lies_over k (v,m) p /\
                                     is_frobenius_at
                                       (subfield_generated k {},k) I
                                       (v,m) p f}})) =
            ring_carrier (hecke_local_algebra O HA kf pl theta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `Fr = {f | ?p v m. prime p /\ ~(p IN S) /\
                      valuation_lies_over (k:Q ring) (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f}` THEN
  SUBGOAL_THEN
   `Fr SUBSET
    group_carrier(galois_group(subfield_generated (k:Q ring) {},k) I)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Fr" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                      (x:Q->Q)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `{ring_add (hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta)
       (((rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2) g)$1$1)
       ((rT g)$2$2) | g IN Fr} =
    {ring_matrix_trace (hecke_local_algebra (O:B ring) (HA:A ring)
                          (kf:K ring) pl theta) (rT g) | g IN Fr}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!g:Z. g IN s ==> (f:Z->W) g = h g)
      ==> {f g | g IN s} = {h g | g IN s}`) THEN
    X_GEN_TAC `g:Q->Q` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC(MESON[RING_MATRIX_TRACE_DET_2]
     `!(r:Z ring) (m:Z^2^2).
        ring_matrix r m
        ==> ring_matrix_trace r m = ring_add r (m$1$1) (m$2$2)`) THEN
    UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group (hecke_local_algebra (O:B ring) (HA:A ring)
                                (kf:K ring) pl theta))
       (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                 `theta:A->K`; `{(Ttl:num->A) p | prime p /\ ~(p IN S)}`]
    HECKE_LOCAL_ALGEBRA_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ASM SET_TAC[]];
    DISCH_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
  MATCH_MP_TAC(SET_RULE
   `(t:Z->bool) SUBSET u ==> s UNION t SUBSET s UNION u`) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (fun th ->
    can (find_term ((=)
      `valuation_lies_over:Q ring->(Q->bool)#(Q->bool)->num->bool`))
      (concl th) &&
    not (can (find_term ((=) `is_frobenius_at:(Q)ring#(Q)ring->(Q->Q)->
          (Q->bool)#(Q->bool)->num->(Q->Q)->bool`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:Q->bool` (X_CHOOSE_TAC `m:Q->bool`)) THEN
  MP_TAC(ISPECL [`k:Q ring`; `p:num`; `v:Q->bool`; `m:Q->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:Q->Q`) THEN
  EXISTS_TAC `f:Q->Q` THEN EXPAND_TAC "Fr" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;
