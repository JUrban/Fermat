(* ========================================================================= *)
(* The Hecke-Galois datum for T_m. ES0 is a hypothesis; the descent          *)
(* hypothesis H2 is an antecedent. The file needs FLT/pointfamily.ml         *)
(* and FLT/reduceddisc.ml.                                                   *)
(*                                                                           *)
(*   POINTS_ES0_GALOIS_REP_DESCENT: ES0 at jointly injective local points    *)
(*   of T gives the adic representation over T (generic in the type of the   *)
(*   points).                                                                *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_OF_POINTS and                      *)
(*   HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM: the adic representation over      *)
(*   T_m with residual exactly rbar, Frobenius traces                        *)
(*   hecke_local_projection(Ttl p) and determinants p outside S,             *)
(*   unramified at q not dividing M with q <> lam; the second for a          *)
(*   reduced HA with a finite Z-basis, with ES0 at the type of the points    *)
(*   of HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED.                *)
(* ========================================================================= *)

needs "FLT/pointfamily.ml";;
needs "FLT/reduceddisc.ml";;

(* ------------------------------------------------------------------------- *)
(* ES0 at the points (generic in the type P of the points). Let T have       *)
(* jointly injective local points chi i into O-algebras A i finite over O.   *)
(* Suppose that at every point ES0's conclusion holds with coefficients      *)
(* chi i(tl p): a ring b i finite over A i (DVR, complete, finite residue    *)
(* field, characteristic 0, injective local structure map) and an adic       *)
(* representation rb i over b i with Frobenius traces hh i(chi i(tl p)) and  *)
(* determinants p, unramified at q not dividing M with q <> lam. Then the    *)
(* family theorem (POINTS_FAMILY_GALOIS_REP_DESCENT) applies to the b i with *)
(* the points hh i o chi i. It gives an adic representation over T with      *)
(* residual exactly rbar, Frobenius traces tl p and determinants p outside   *)
(* S, unramified at q not dividing M with q <> lam:                          *)
(* POINTS_ES0_GALOIS_REP_DESCENT.                                            *)
(* ------------------------------------------------------------------------- *)

let POINTS_ES0_GALOIS_REP_DESCENT = prove
 (`!(k:Q ring) (O:B ring) (kf:K ring) (pl:B->K) (rbar:(Q->Q)->K^2^2)
    (Tr:E ring) (hT:B->E) (pT:E->K) (tl:num->E)
    (A:num->P ring) (hA:num->B->P) (chi:num->E->P) n M S lam.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        residue_map (O,kf) pl /\ noetherian_ring O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group kf) rbar /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group kf) rbar /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          kf rbar /\
        residue_map (Tr,kf) pT /\ noetherian_ring Tr /\
        adically_complete Tr (ring_kernel (Tr,kf) pT) /\
        ring_homomorphism(O,Tr) hT /\
        (!c. c IN ring_carrier O ==> pT(hT c) = pl c) /\
        (!i. i < n
             ==> local_ring (A i) /\ finite_algebra (O,A i) (hA i) /\
                 (!c. c IN ring_carrier O /\ ring_unit (A i) (hA i c)
                      ==> ring_unit O c) /\
                 ring_homomorphism(Tr,A i) (chi i) /\
                 (!c. c IN ring_carrier O ==> chi i (hT c) = hA i c) /\
                 (!x. x IN ring_carrier Tr /\ ring_unit (A i) (chi i x)
                      ==> ring_unit Tr x)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (A i))
             ==> x = ring_0 Tr) /\
        FINITE S /\ (!q. prime q /\ q divides M ==> q IN S) /\
        (!p. prime p /\ ~(p IN S) ==> tl p IN ring_carrier Tr) /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace kf (rbar f) = pT(tl p) /\
                ring_matrix_det kf (rbar f) = ring_of_num kf p) /\
        (!i. i < n
             ==> ?(b:C ring) hh jb (rb:(Q->Q)->C^2^2).
                   ring_homomorphism(A i,b) hh /\
                   (!x. x IN ring_carrier (A i) /\ hh x = ring_0 b
                        ==> x = ring_0 (A i)) /\
                   (!x. x IN ring_carrier (A i) /\ ring_unit b (hh x)
                        ==> ring_unit (A i) x) /\
                   finite_algebra (A i,b) hh /\
                   DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
                   FINITE(ring_carrier(quotient_ring b jb)) /\
                   ring_char b = 0 /\
                   galois_rep_adic (subfield_generated k {},k) I
                     b jb rb /\
                   (!p v m f.
                       prime p /\ ~(p divides M) /\ ~(p IN S) /\
                       valuation_lies_over k (v,m) p /\
                       is_frobenius_at (subfield_generated k {},k) I
                         (v,m) p f
                       ==> ring_matrix_trace b (rb f) = hh(chi i (tl p)) /\
                           ring_matrix_det b (rb f) = ring_of_num b p) /\
                   (!p. prime p /\ ~(p divides M) /\ ~(p = lam)
                        ==> galois_rep_unramified_at
                              (subfield_generated k {},k) I
                              (general_linear_group b) rb p)) /\
        (!(Bq:(num->C) ring) (hB:B->num->C) (pB:(num->C)->K)
          (Mq:(Q->Q)->(num->C)^2^2) Tq.
            residue_map (Bq,kf) pB /\ ring_homomorphism(O,Bq) hB /\
            (!c. c IN ring_carrier O ==> pB(hB c) = pl c) /\
            noetherian_ring Bq /\
            adically_complete Bq (ring_kernel (Bq,kf) pB) /\
            finite_algebra (O,Bq) hB /\
            galois_rep_adic (subfield_generated k {},k) I
              Bq (ring_kernel (Bq,kf) pB) Mq /\
            (!g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                 ==> ring_matrix_map pB (Mq g) = rbar g) /\
            Tq subring_of Bq /\ IMAGE hB (ring_carrier O) SUBSET Tq /\
            (!x. x IN ring_carrier Bq /\
                 (!N. ?t. t IN Tq /\
                          ring_sub Bq x t IN
                          ideal_pow Bq (ring_kernel (Bq,kf) pB) N)
                 ==> x IN Tq) /\
            (!g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                 ==> ring_matrix_trace Bq (Mq g) IN Tq)
            ==> ?C. C IN group_carrier(general_linear_group Bq) /\
                    !g i j.
                      g IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                      1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                      ==> (ring_matrix_mul Bq C
                            (ring_matrix_mul Bq (Mq g)
                              (ring_matrix_inv Bq C)))$i$j IN Tq)
        ==> ?rT. galois_rep_adic (subfield_generated k {},k) I
                   Tr (ring_kernel (Tr,kf) pT) rT /\
                 (!g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                      ==> ring_matrix_map pT (rT g) = rbar g) /\
                 (!p v m f.
                    prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
                    is_frobenius_at (subfield_generated k {},k) I
                      (v,m) p f
                    ==> ring_matrix_trace Tr (rT f) = tl p /\
                        ring_matrix_det Tr (rT f) = ring_of_num Tr p) /\
                 (!q. prime q /\ ~(q divides M) /\ ~(q = lam)
                      ==> galois_rep_unramified_at
                            (subfield_generated k {},k) I
                            (general_linear_group Tr) rT q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num->C ring` (X_CHOOSE_THEN
       `hh:num->P->C` (X_CHOOSE_THEN `jb:num->C->bool` (X_CHOOSE_THEN
           `rb:num->(Q->Q)->C^2^2` (LABEL_TAC "es0")))) o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o check (fun th ->
      can (find_term ((=) `DVR:(C)ring->bool`)) (concl th))) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 Tr:E` o check (fun th ->
        can (find_term ((=) `chi:num->E->P`)) (concl th) &&
        can (find_term ((=) `ring_0 (Tr:E ring)`)) (concl th) &&
        not (can (find_term ((=) `ring_unit (Tr:E ring)`)) (concl th)))) THEN
    ASM_REWRITE_TAC[LT; RING_1] THEN
    ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING; LOCAL_IMP_NONTRIVIAL_RING;
      TRIVIAL_RING_10];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:Q ring`; `O:B ring`; `kf:K ring`; `pl:B->K`;
       `rbar:(Q->Q)->K^2^2`; `Tr:E ring`; `hT:B->E`; `pT:E->K`;
       `tl:num->E`; `b:num->C ring`;
       `\i. (hh:num->P->C) i o (hA:num->B->P) i`;
       `\i. (hh:num->P->C) i o (chi:num->E->P) i`;
       `jb:num->C->bool`; `n:num`; `rb:num->(Q->Q)->C^2^2`;
       `S:num->bool`] POINTS_FAMILY_GALOIS_REP_DESCENT) THEN
  REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "es0" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `hA:num->B->P`)) (concl th) &&
          can (find_term ((=) `local_ring:(P)ring->bool`)) (concl th))) THEN
      SUBGOAL_THEN `ring_homomorphism(O,(A:num->P ring) i) ((hA:num->B->P) i)`
      ASSUME_TAC THENL [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[DVR];
        MATCH_MP_TAC FINITE_ALGEBRA_TRANS THEN
        EXISTS_TAC `(A:num->P ring) i` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `c:B` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `ring_unit (O:B ring)`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `hh:num->P->C`)) (concl th) &&
            can (find_term ((=) `ring_unit ((A:num->P ring) i)`))
            (concl th))) THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(A:num->P ring) i` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[];
        X_GEN_TAC `x:E` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `ring_unit (Tr:E ring)`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `hh:num->P->C`)) (concl th) &&
            can (find_term ((=) `ring_unit ((A:num->P ring) i)`))
            (concl th))) THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      X_GEN_TAC `x:E` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `chi:num->E->P`)) (concl th) &&
          can (find_term ((=) `ring_0 (Tr:E ring)`)) (concl th) &&
          not (can (find_term ((=) `hh:num->P->C`)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "es0" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `hA:num->B->P`)) (concl th) &&
          can (find_term ((=) `local_ring:(P)ring->bool`)) (concl th))) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `hh:num->P->C`)) (concl th) &&
          can (find_term ((=) `ring_0 ((b:num->C ring) i)`)) (concl th) &&
          not (can (find_term ((=) `chi:num->E->P`)) (concl th)))) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MAP_EVERY X_GEN_TAC [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o
        SPECL [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] o
        check (fun th ->
          can (find_term ((=) `rbar:(Q->Q)->K^2^2`)) (concl th) &&
          can (find_term ((=) `tl:num->E`)) (concl th))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
      REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "es0" (MP_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
      DISCH_THEN(MP_TAC o SPECL [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] o
        CONJUNCT1 o funpow 10 CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rT:(Q->Q)->E^2^2` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "es0" (MP_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    DISCH_THEN(MP_TAC o SPEC `q:num` o funpow 11 CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The datum for T_m. ES0 is a hypothesis, stated for every coefficient ring *)
(* a whose residue characteristic is lam and every ring homomorphism chi     *)
(* from HA, with al = chi o Ttl. The descent hypothesis H2 is an antecedent. *)
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_OF_POINTS: for jointly injective DVR *)
(* points of T_m of any type P, ES0 at the points gives an adic              *)
(* representation over T_m with residual exactly rbar, Frobenius traces      *)
(* hecke_local_projection(Ttl p) and determinants p outside S, unramified at *)
(* q not dividing M with q <> lam; HECKE_LOCAL_ALGEBRA_STRUCTURE gives the   *)
(* ring shape. HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM: the same for a reduced  *)
(* HA with a finite Z-basis, with the points of                              *)
(* HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED.                     *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_OF_POINTS = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    (Ttl:num->A) (rbar:(Q->Q)->K^2^2) M S lam.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        residue_map (O,kf) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\ ring_char O = 0 /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        ring_homomorphism(HA,kf) theta /\
        (?b. FINITE b /\
             module_basis integer_ring
               (algebra_module (integer_ring,HA) (ring_of_int HA)) b) /\
        (!p. Ttl p IN ring_carrier HA) /\
        FINITE S /\ lam IN S /\ (!q. prime q /\ q divides M ==> q IN S) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group kf) rbar /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group kf) rbar /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          kf rbar /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace kf (rbar f) = theta(Ttl p) /\
                ring_matrix_det kf (rbar f) = ring_of_num kf p) /\
        (?n (A:num->P ring) hA chi.
            (!i. i < n
                 ==> DVR(A i) /\
                     (?Mi. maximal_ideal (A i) Mi /\
                           adically_complete (A i) Mi /\
                           FINITE(ring_carrier(quotient_ring (A i) Mi))) /\
                     ring_char(A i) = 0 /\
                     ring_homomorphism(O,A i) (hA i) /\
                     finite_algebra (O,A i) (hA i) /\
                     (!c. c IN ring_carrier O /\ ring_unit (A i) (hA i c)
                          ==> ring_unit O c) /\
                     ring_homomorphism
                      (hecke_local_algebra O HA kf pl theta,A i) (chi i) /\
                     (!c. c IN ring_carrier O
                          ==> chi i
                                (hecke_local_structure O HA kf pl theta c) =
                              hA i c) /\
                     (!x. x IN ring_carrier
                                 (hecke_local_algebra O HA kf pl theta) /\
                          ring_unit (A i) (chi i x)
                          ==> ring_unit (hecke_local_algebra O HA kf pl theta)
                                        x)) /\
            (!x. x IN ring_carrier(hecke_local_algebra O HA kf pl theta) /\
                 (!i. i < n ==> chi i x = ring_0 (A i))
                 ==> x = ring_0 (hecke_local_algebra O HA kf pl theta))) /\
        (!(a:P ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> (?(b:C ring) hh jb (rb:(Q->Q)->C^2^2).
                   ring_homomorphism(a,b) hh /\
                   (!x. x IN ring_carrier a /\ hh x = ring_0 b
                        ==> x = ring_0 a) /\
                   (!x. x IN ring_carrier a /\ ring_unit b (hh x)
                        ==> ring_unit a x) /\
                   finite_algebra (a,b) hh /\
                   DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
                   FINITE(ring_carrier(quotient_ring b jb)) /\
                   ring_char b = 0 /\
                   galois_rep_adic (subfield_generated k {},k) I
                     b jb rb /\
                   (!p v m f.
                       prime p /\ ~(p divides M) /\ ~(p IN S) /\
                       valuation_lies_over k (v,m) p /\
                       is_frobenius_at (subfield_generated k {},k) I
                         (v,m) p f
                       ==> ring_matrix_trace b (rb f) = hh(al p) /\
                           ring_matrix_det b (rb f) = ring_of_num b p) /\
                   (!p. prime p /\ ~(p divides M) /\ ~(p = lam)
                        ==> galois_rep_unramified_at
                              (subfield_generated k {},k) I
                              (general_linear_group b) rb p))) /\
        (!(Bq:(num->C) ring) (hB:B->num->C) (pB:(num->C)->K)
          (Mq:(Q->Q)->(num->C)^2^2) Tq.
            residue_map (Bq,kf) pB /\ ring_homomorphism(O,Bq) hB /\
            (!c. c IN ring_carrier O ==> pB(hB c) = pl c) /\
            noetherian_ring Bq /\
            adically_complete Bq (ring_kernel (Bq,kf) pB) /\
            finite_algebra (O,Bq) hB /\
            galois_rep_adic (subfield_generated k {},k) I
              Bq (ring_kernel (Bq,kf) pB) Mq /\
            (!g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                 ==> ring_matrix_map pB (Mq g) = rbar g) /\
            Tq subring_of Bq /\ IMAGE hB (ring_carrier O) SUBSET Tq /\
            (!x. x IN ring_carrier Bq /\
                 (!N. ?t. t IN Tq /\
                          ring_sub Bq x t IN
                          ideal_pow Bq (ring_kernel (Bq,kf) pB) N)
                 ==> x IN Tq) /\
            (!g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                 ==> ring_matrix_trace Bq (Mq g) IN Tq)
            ==> ?C. C IN group_carrier(general_linear_group Bq) /\
                    !g i j.
                      g IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                      1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                      ==> (ring_matrix_mul Bq C
                            (ring_matrix_mul Bq (Mq g)
                              (ring_matrix_inv Bq C)))$i$j IN Tq)
        ==> ?rT. galois_rep_adic (subfield_generated k {},k) I
                   (hecke_local_algebra O HA kf pl theta)
                   (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                (hecke_local_residue O HA kf pl theta)) rT /\
                 (!g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                      ==> ring_matrix_map
                            (hecke_local_residue O HA kf pl theta) (rT g) =
                          rbar g) /\
                 (!p v m f.
                    prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
                    is_frobenius_at (subfield_generated k {},k) I
                      (v,m) p f
                    ==> ring_matrix_trace
                          (hecke_local_algebra O HA kf pl theta) (rT f) =
                        hecke_local_projection O HA kf pl theta (Ttl p) /\
                        ring_matrix_det
                          (hecke_local_algebra O HA kf pl theta) (rT f) =
                        ring_of_num
                          (hecke_local_algebra O HA kf pl theta) p) /\
                 (!q. prime q /\ ~(q divides M) /\ ~(q = lam)
                      ==> galois_rep_unramified_at
                            (subfield_generated k {},k) I
                            (general_linear_group
                              (hecke_local_algebra O HA kf pl theta)) rT q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (O:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
       `theta:A->K`] HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
     [`k:Q ring`; `O:B ring`; `kf:K ring`; `pl:B->K`; `rbar:(Q->Q)->K^2^2`;
       `hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
       `hecke_local_structure (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
       `hecke_local_residue (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
       `\p. hecke_local_projection (O:B ring) (HA:A ring) (kf:K ring) pl theta
              ((Ttl:num->A) p)`;
       `A:num->P ring`; `hA:num->B->P`;
       `chi:num->(((B#A->int)->bool)#((B#A->int)->bool)->bool)->P`;
       `n:num`; `M:num`; `S:num->bool`; `lam:num`]
    POINTS_ES0_GALOIS_REP_DESCENT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[DVR];
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
        not (can (find_term ((=) `DVR:(C)ring->bool`)) (concl th)))) THEN
    REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Mi:P->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
       [`(A:num->(P)ring) i`; `Mi:P->bool`;
         `\p. (chi:num->(((B#A->int)->bool)#((B#A->int)->bool)->bool)->P) i
                (hecke_local_projection (O:B ring) (HA:A ring) (kf:K ring)
                   (pl:B->K) (theta:A->K) ((Ttl:num->A) p))`;
         `(chi:num->(((B#A->int)->bool)#((B#A->int)->bool)->bool)->P) i o
          hecke_local_projection (O:B ring) (HA:A ring) (kf:K ring)
            (pl:B->K) (theta:A->K)`] o
      check (fun th ->
        can (find_term ((=) `DVR:(C)ring->bool`)) (concl th))) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `ring_homomorphism(O,(A:num->(P)ring) i) ((hA:num->B->P) i)`
        ASSUME_TAC THENL [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
        MP_TAC(ISPECL [`(A:num->(P)ring) i`; `Mi:P->bool`]
          LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[DVR];
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
        SUBGOAL_THEN
         `ring_of_num ((A:num->(P)ring) i) lam =
          (hA:num->B->P) i (ring_of_num O lam)`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
        DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num O lam:B` o check (fun th ->
            can (find_term ((=) `hA:num->B->P`)) (concl th) &&
            can (find_term ((=) `ring_unit (O:B ring)`)) (concl th))) THEN
        ASM_REWRITE_TAC[RING_OF_NUM] THEN
        MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`;
                       `ring_of_num O lam:B`] RESIDUE_MAP_UNIT) THEN
        ASM_REWRITE_TAC[RING_OF_NUM] THEN
        UNDISCH_TAC
         `ring_of_num (O:B ring) lam IN ring_kernel (O,kf) (pl:B->K)` THEN
        SIMP_TAC[ring_kernel; IN_ELIM_THM];
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring)
                      (pl:B->K) (theta:A->K)` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]]);;

let HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    mb (w:num->A) (Ttl:num->A) (rbar:(Q->Q)->K^2^2) M S lam.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        residue_map (O,kf) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\ ring_char O = 0 /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        ring_homomorphism(HA,kf) theta /\
        free_basis (integer_ring,HA) (ring_of_int HA) mb w /\
        (!x. ring_nilpotent HA x ==> x = ring_0 HA) /\
        (!p. Ttl p IN ring_carrier HA) /\
        FINITE S /\ lam IN S /\ (!q. prime q /\ q divides M ==> q IN S) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group kf) rbar /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group kf) rbar /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          kf rbar /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace kf (rbar f) = theta(Ttl p) /\
                ring_matrix_det kf (rbar f) = ring_of_num kf p) /\
        (!(a:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)
             ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> (?(b:C ring) hh jb (rb:(Q->Q)->C^2^2).
                   ring_homomorphism(a,b) hh /\
                   (!x. x IN ring_carrier a /\ hh x = ring_0 b
                        ==> x = ring_0 a) /\
                   (!x. x IN ring_carrier a /\ ring_unit b (hh x)
                        ==> ring_unit a x) /\
                   finite_algebra (a,b) hh /\
                   DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
                   FINITE(ring_carrier(quotient_ring b jb)) /\
                   ring_char b = 0 /\
                   galois_rep_adic (subfield_generated k {},k) I
                     b jb rb /\
                   (!p v m f.
                       prime p /\ ~(p divides M) /\ ~(p IN S) /\
                       valuation_lies_over k (v,m) p /\
                       is_frobenius_at (subfield_generated k {},k) I
                         (v,m) p f
                       ==> ring_matrix_trace b (rb f) = hh(al p) /\
                           ring_matrix_det b (rb f) = ring_of_num b p) /\
                   (!p. prime p /\ ~(p divides M) /\ ~(p = lam)
                        ==> galois_rep_unramified_at
                              (subfield_generated k {},k) I
                              (general_linear_group b) rb p))) /\
        (!(Bq:(num->C) ring) (hB:B->num->C) (pB:(num->C)->K)
          (Mq:(Q->Q)->(num->C)^2^2) Tq.
            residue_map (Bq,kf) pB /\ ring_homomorphism(O,Bq) hB /\
            (!c. c IN ring_carrier O ==> pB(hB c) = pl c) /\
            noetherian_ring Bq /\
            adically_complete Bq (ring_kernel (Bq,kf) pB) /\
            finite_algebra (O,Bq) hB /\
            galois_rep_adic (subfield_generated k {},k) I
              Bq (ring_kernel (Bq,kf) pB) Mq /\
            (!g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                 ==> ring_matrix_map pB (Mq g) = rbar g) /\
            Tq subring_of Bq /\ IMAGE hB (ring_carrier O) SUBSET Tq /\
            (!x. x IN ring_carrier Bq /\
                 (!N. ?t. t IN Tq /\
                          ring_sub Bq x t IN
                          ideal_pow Bq (ring_kernel (Bq,kf) pB) N)
                 ==> x IN Tq) /\
            (!g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                 ==> ring_matrix_trace Bq (Mq g) IN Tq)
            ==> ?C. C IN group_carrier(general_linear_group Bq) /\
                    !g i j.
                      g IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                      1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                      ==> (ring_matrix_mul Bq C
                            (ring_matrix_mul Bq (Mq g)
                              (ring_matrix_inv Bq C)))$i$j IN Tq)
        ==> ?rT. galois_rep_adic (subfield_generated k {},k) I
                   (hecke_local_algebra O HA kf pl theta)
                   (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                (hecke_local_residue O HA kf pl theta)) rT /\
                 (!g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                      ==> ring_matrix_map
                            (hecke_local_residue O HA kf pl theta) (rT g) =
                          rbar g) /\
                 (!p v m f.
                    prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
                    is_frobenius_at (subfield_generated k {},k) I
                      (v,m) p f
                    ==> ring_matrix_trace
                          (hecke_local_algebra O HA kf pl theta) (rT f) =
                        hecke_local_projection O HA kf pl theta (Ttl p) /\
                        ring_matrix_det
                          (hecke_local_algebra O HA kf pl theta) (rT f) =
                        ring_of_num
                          (hecke_local_algebra O HA kf pl theta) p) /\
                 (!q. prime q /\ ~(q divides M) /\ ~(q = lam)
                      ==> galois_rep_unramified_at
                            (subfield_generated k {},k) I
                            (general_linear_group
                              (hecke_local_algebra O HA kf pl theta)) rT q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE
   [`:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
       ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)`,
    `:P`]
   HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_OF_POINTS) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `IMAGE (w:num->A) {i | i < mb}` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC FREE_BASIS_IMP_MODULE_BASIS THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    MATCH_MP_TAC HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED THEN
    EXISTS_TAC `mb:num` THEN EXISTS_TAC `w:num->A` THEN
    ASM_REWRITE_TAC[]]);;
