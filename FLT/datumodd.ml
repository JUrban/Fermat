(* ========================================================================= *)
(* Local conditions III: the descent hypothesis H2 of the Hecke-Galois       *)
(* datum, discharged by TRACE_ALGEBRA_DESCENDS_2 for odd rbar (char kf <> 2  *)
(* and an involution c with det(rbar c) = -1), and the datum for T_m without *)
(* H2. The file needs FLT/datumlocal.ml and FLT/tracealgebra.ml.             *)
(*                                                                           *)
(*   GALOIS_REP_TRACE_ALGEBRA_DESCENT_H2: H2 for odd rbar.                   *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_ODD and                            *)
(*   HECKE_LOCAL_ALGEBRA_DATUM_UNRAMIFIED_AT_ODD: the datum for T_m and      *)
(*   its unramified corollary, without H2.                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

needs "FLT/datumlocal.ml";;
needs "FLT/tracealgebra.ml";;

(* ------------------------------------------------------------------------- *)
(* The descent hypothesis H2 for odd rbar, by TRACE_ALGEBRA_DESCENDS_2.      *)
(* GALOIS_REP_TRACE_ALGEBRA_DESCENT_H2: if rbar is absolutely irreducible,   *)
(* char kf <> 2 and the Galois group has an involution c with det(rbar c) =  *)
(* -1, then H2 holds. TRACE_ALGEBRA_DESCENDS_2 applies with G the Galois     *)
(* group, l = O and b the ring of H2. finite_algebra gives the finitely      *)
(* generated module. The residual of Mq is rbar on the group, so its         *)
(* absolute irreducibility (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_CHARPOLY)   *)
(* and det = -1 at c carry over. The conjugate gam rho(g) gam^-1 is          *)
(* regrouped by RING_MATRIX_MUL_ASSOC. The Noetherian, completeness and      *)
(* closedness clauses of H2 are not used.                                    *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_TRACE_ALGEBRA_DESCENT_H2 = prove
 (`!(k:Q ring) (O:B ring) (kf:K ring) (pl:B->K) (rbar:(Q->Q)->K^2^2) cc.
        residue_map (O,kf) pl /\ ~(ring_char kf = 2) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group kf) rbar /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          kf rbar /\
        cc IN group_carrier
                (galois_group(subfield_generated k {},k) I) /\
        group_mul (galois_group(subfield_generated k {},k) I) cc cc =
        group_id (galois_group(subfield_generated k {},k) I) /\
        ring_matrix_det kf (rbar cc) = ring_neg kf (ring_1 kf)
        ==> !(Bq:Z ring) (hB:B->Z) (pB:Z->K) (Mq:(Q->Q)->Z^2^2) Tq.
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
                          (galois_group
                            (subfield_generated k {},k) I) /\
                        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                        ==> (ring_matrix_mul Bq C
                              (ring_matrix_mul Bq (Mq g)
                                (ring_matrix_inv Bq C)))$i$j IN Tq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:Q->Q),
      general_linear_group Bq) (Mq:(Q->Q)->Z^2^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated k {},k) (I:Q->Q)`;
    `O:B ring`; `kf:K ring`; `pl:B->K`; `Bq:Z ring`; `hB:B->Z`;
    `pB:Z->K`; `Mq:(Q->Q)->Z^2^2`; `Tq:Z->bool`; `cc:Q->Q`]
   TRACE_ALGEBRA_DESCENDS_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[finite_algebra];
      SUBGOAL_THEN
       `galois_rep_absolutely_irreducible
          (subfield_generated k {},k) (I:Q->Q) kf
          (\g. ring_matrix_map (pB:Z->K) ((Mq:(Q->Q)->Z^2^2) g))`
      MP_TAC THENL
       [MATCH_MP_TAC(ISPECL
         [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
          `kf:K ring`; `rbar:(Q->Q)->K^2^2`]
         GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_CHARPOLY) THEN
        ASM_SIMP_TAC[] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[RESIDUE_MAP_FIELD]; ALL_TAC] THEN
        MATCH_MP_TAC(ISPECL
         [`galois_group(subfield_generated k {},k) (I:Q->Q)`;
          `Bq:Z ring`; `kf:K ring`; `pB:Z->K`]
         GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
        ASM_SMT_TAC[residue_map; ring_epimorphism];
        REWRITE_TAC[galois_rep_absolutely_irreducible; DIMINDEX_2]];
      ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `gam:Z^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `gam:Z^2^2` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`g:Q->Q`; `i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix Bq (gam:Z^2^2) /\
      ring_matrix Bq ((Mq:(Q->Q)->Z^2^2) g)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC
         `(gam:Z^2^2) IN group_carrier(general_linear_group Bq)` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
        UNDISCH_TAC
         `group_homomorphism
           (galois_group(subfield_generated k {},k) (I:Q->Q),
            general_linear_group Bq) (Mq:(Q->Q)->Z^2^2)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                    GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The datum for T_m and its unramified corollary without H2, for odd rbar.  *)
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_ODD (with char kf <> 2 and rbar      *)
(* odd):                                                                     *)
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM with H2 discharged; ES0 stays a      *)
(* hypothesis. HECKE_LOCAL_ALGEBRA_DATUM_UNRAMIFIED_AT_ODD:                  *)
(* HECKE_LOCAL_ALGEBRA_DATUM_UNRAMIFIED_AT with H2 discharged in the same    *)
(* way.                                                                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_ODD = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    mb (w:num->A) (Ttl:num->A) (rbar:(Q->Q)->K^2^2) M S lam (cc:Q->Q).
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
        ~(ring_char kf = 2) /\
        cc IN group_carrier
                (galois_group(subfield_generated k {},k) I) /\
        group_mul (galois_group(subfield_generated k {},k) I) cc cc =
        group_id (galois_group(subfield_generated k {},k) I) /\
        ring_matrix_det kf (rbar cc) = ring_neg kf (ring_1 kf) /\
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
                              (general_linear_group b) rb p)))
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
  MATCH_MP_TAC(SPECL
   [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
    `theta:A->K`; `mb:num`; `w:num->A`; `Ttl:num->A`;
    `rbar:(Q->Q)->K^2^2`; `M:num`; `S:num->bool`; `lam:num`]
   HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`k:Q ring`; `O:B ring`; `kf:K ring`; `pl:B->K`; `rbar:(Q->Q)->K^2^2`;
    `cc:Q->Q`] GALOIS_REP_TRACE_ALGEBRA_DESCENT_H2) THEN
  ASM_REWRITE_TAC[]);;
