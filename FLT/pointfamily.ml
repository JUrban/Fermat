(* ========================================================================= *)
(* The family theorem, with the descent hypothesis H2 as an antecedent.      *)
(* Generic: T, its points and the Hecke operators are parameters. The file   *)
(* needs FLT/pointdescent.ml.                                                *)
(*                                                                           *)
(*   GALOIS_REP_ADIC_NORMALIZED and RING_MATRIX_MAP_RESIDUE_LIFTS:           *)
(*   normalisation to residual exactly rbar, and residuals from lifts.       *)
(*                                                                           *)
(*   POINTS_FAMILY_GALOIS_REP_DESCENT: from adic representations at          *)
(*   jointly injective points of T with Frobenius traces in T, an adic       *)
(*   representation over T with residual exactly rbar, Frobenius traces      *)
(*   and determinants as given, unramified wherever all the point            *)
(*   representations are.                                                    *)
(* ========================================================================= *)

needs "FLT/pointdescent.ml";;

(* ------------------------------------------------------------------------- *)
(* Normalised representations and residuals. GALOIS_REP_ADIC_NORMALIZED:     *)
(* GALOIS_REP_ADIC_RESIDUAL_NORMALIZE as an adic representation rb'          *)
(* equivalent to rb (galois_rep_equiv) whose residual is exactly rbar in the *)
(* form of lifts from O. RING_MATRIX_MAP_RESIDUE_LIFTS: if every entry of a  *)
(* 2 x 2 matrix over T is congruent mod the kernel of the residue map to     *)
(* h_T(c) for every lift c in O of the matching entry of a residual matrix,  *)
(* the residue map takes the matrix to that residual matrix.                 *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ADIC_NORMALIZED = prove
 (`!(k:A ring) (O:B ring) (kf:K ring) (pl:B->K) (R:X ring) (h:B->X) M
    (rbar:(A->A)->K^2^2) (rb:(A->A)->X^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        residue_map (O,kf) pl /\ local_ring R /\ maximal_ideal R M /\
        ring_homomorphism(O,R) h /\
        (!c. c IN ring_carrier O /\ ring_unit R (h c) ==> ring_unit O c) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group kf) rbar /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group kf) rbar /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          kf rbar /\
        galois_rep_adic (subfield_generated k {},k) I R M rb /\
        FINITE S /\
        (!p v m f c d.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
            c IN ring_carrier O /\ pl c = ring_matrix_trace kf (rbar f) /\
            d IN ring_carrier O /\ pl d = ring_matrix_det kf (rbar f)
            ==> ring_sub R (ring_matrix_trace R (rb f)) (h c) IN M /\
                ring_sub R (ring_matrix_det R (rb f)) (h d) IN M)
        ==> ?rb'. galois_rep_adic (subfield_generated k {},k) I
                    R M rb' /\
                  galois_rep_equiv (subfield_generated k {},k) I R
                    rb rb' /\
                  !g i j c.
                    g IN group_carrier
                         (galois_group(subfield_generated k {},k) I) /\
                    1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                    c IN ring_carrier O /\ pl c = (rbar g)$i$j
                    ==> ring_sub R ((rb' g)$i$j) (h c) IN M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `O:B ring`; `kf:K ring`; `pl:B->K`; `R:X ring`;
                 `h:B->X`; `M:X->bool`; `rbar:(A->A)->K^2^2`;
                 `rb:(A->A)->X^2^2`; `S:num->bool`]
    GALOIS_REP_ADIC_RESIDUAL_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:X^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `rb' = \g. ring_matrix_mul R C
                (ring_matrix_mul R ((rb:(A->A)->X^2^2) g)
                  (ring_matrix_inv R C))` THEN
  SUBGOAL_THEN
   `galois_rep_equiv (subfield_generated k {},k) I (R:X ring)
      (rb:(A->A)->X^2^2) rb'`
  ASSUME_TAC THENL
   [REWRITE_TAC[galois_rep_equiv] THEN EXISTS_TAC `C:X^2^2` THEN
    EXPAND_TAC "rb'" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `rb':(A->A)->X^2^2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_ADIC THEN
    EXISTS_TAC `rb:(A->A)->X^2^2` THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
    EXPAND_TAC "rb'" THEN ASM_REWRITE_TAC[]]);;

let RING_MATRIX_MAP_RESIDUE_LIFTS = prove
 (`!(O:B ring) (kf:K ring) (pl:B->K) (Tr:E ring) (hT:B->E) (pT:E->K)
    (x:E^2^2) (y:K^2^2).
        residue_map (O,kf) pl /\ residue_map (Tr,kf) pT /\
        ring_homomorphism(O,Tr) hT /\
        (!c. c IN ring_carrier O ==> pT(hT c) = pl c) /\
        ring_matrix Tr x /\ ring_matrix kf y /\
        (!i j c. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                 c IN ring_carrier O /\ pl c = y$i$j
                 ==> ring_sub Tr (x$i$j) (hT c) IN ring_kernel (Tr,kf) pT)
        ==> ring_matrix_map pT x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(Tr,kf) (pT:E->K) /\
                IMAGE (pl:B->K) (ring_carrier O) = ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `((y:K^2^2)$i$j) IN ring_carrier kf` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix kf (y:K^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?c:B. c IN ring_carrier O /\ pl c = (y:K^2^2)$i$j`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`; `c:B`]) THEN
  ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  SUBGOAL_THEN `((x:E^2^2)$i$j) IN ring_carrier Tr /\
                (hT:B->E) c IN ring_carrier Tr`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_matrix Tr (x:E^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
    `ring_homomorphism(Tr:E ring,kf:K ring) pT`); RING_SUB] THEN
  SUBGOAL_THEN `(pT:E->K)((x:E^2^2)$i$j) IN ring_carrier kf` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The family theorem, with the descent hypothesis H2 as an antecedent at    *)
(* the type of the fibre ring. The points chi i of T are jointly injective   *)
(* and local, into local O-algebras R i finite over O. The rb i are adic     *)
(* over R i, with Frobenius traces chi i(tl p) and determinants p outside S. *)
(* The residual rbar is absolutely irreducible, with Frobenius traces p_T(tl *)
(* p) and determinants p. Normalise each rb i (GALOIS_REP_ADIC_NORMALIZED)   *)
(* and glue them over the fibre ring (POINTS_FIBRE_REP_HOMOMORPHISM,         *)
(* POINTS_FIBRE_REP_ADIC). The traces lie in the closed image of T           *)
(* (POINTS_FIBRE_REP_TRACES_IN_IMAGE, POINTS_FIBRE_RING_IMAGE_CLOSED), so H2 *)
(* conjugates the entries into it. Then descend to T                         *)
(* (GALOIS_REP_ADIC_DESCENT) and normalise again over T. The result is an    *)
(* adic representation over T with residual exactly rbar, Frobenius traces   *)
(* tl p and determinants p outside S, unramified wherever all the rb i are:  *)
(* POINTS_FAMILY_GALOIS_REP_DESCENT.                                         *)
(* ------------------------------------------------------------------------- *)

let POINTS_FAMILY_GALOIS_REP_DESCENT = prove
 (`!(k:A ring) (O:B ring) (kf:K ring) (pl:B->K) (rbar:(A->A)->K^2^2)
    (Tr:E ring) (hT:B->E) (pT:E->K) (tl:num->E)
    (R:num->X ring) (h:num->B->X) (chi:num->E->X) M n
    (rb:num->(A->A)->X^2^2) S.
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
        ~(n = 0) /\
        (!i. i < n
             ==> local_ring (R i) /\ maximal_ideal (R i) (M i) /\
                 finite_algebra (O,R i) (h i) /\
                 (!c. c IN ring_carrier O /\ ring_unit (R i) (h i c)
                      ==> ring_unit O c) /\
                 ring_homomorphism(Tr,R i) (chi i) /\
                 (!c. c IN ring_carrier O ==> chi i (hT c) = h i c) /\
                 (!x. x IN ring_carrier Tr /\ ring_unit (R i) (chi i x)
                      ==> ring_unit Tr x) /\
                 galois_rep_adic (subfield_generated k {},k) I
                   (R i) (M i) (rb i)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        FINITE S /\
        (!p. prime p /\ ~(p IN S) ==> tl p IN ring_carrier Tr) /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace kf (rbar f) = pT(tl p) /\
                ring_matrix_det kf (rbar f) = ring_of_num kf p /\
                !i. i < n
                    ==> ring_matrix_trace (R i) (rb i f) = chi i (tl p) /\
                        ring_matrix_det (R i) (rb i f) =
                        ring_of_num (R i) p) /\
        (!(Bq:(num->X) ring) (hB:B->num->X) (pB:(num->X)->K)
          (Mq:(A->A)->(num->X)^2^2) Tq.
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
                 (!q. (!i. i < n
                           ==> galois_rep_unramified_at
                                 (subfield_generated k {},k) I
                                 (general_linear_group (R i)) (rb i) q)
                      ==> galois_rep_unramified_at
                            (subfield_generated k {},k) I
                            (general_linear_group Tr) rT q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN
   `ring_homomorphism(O,kf) (pl:B->K) /\ ring_homomorphism(Tr,kf) (pT:E->K) /\
    field kf /\ local_ring Tr /\
    maximal_ideal Tr (ring_kernel (Tr,kf) (pT:E->K)) /\
    ring_ideal Tr (ring_kernel (Tr,kf) (pT:E->K))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism; RESIDUE_MAP_FIELD;
      RESIDUE_MAP_IMP_LOCAL_RING; RESIDUE_MAP_MAXIMAL_IDEAL;
      MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> local_ring((R:num->X ring) i) /\ maximal_ideal (R i) (M i) /\
            ring_homomorphism(O,R i) ((h:num->B->X) i) /\
            (!c. c IN ring_carrier O /\ ring_unit (R i) (h i c)
                 ==> ring_unit O c) /\
            ring_homomorphism(Tr,R i) ((chi:num->E->X) i) /\
            (!c. c IN ring_carrier O ==> chi i ((hT:B->E) c) = h i c) /\
            (!x. x IN ring_carrier Tr /\ ring_unit (R i) (chi i x)
                 ==> ring_unit Tr x) /\
            (!y. y IN M i <=> y IN ring_carrier (R i) /\ ~ring_unit (R i) y)`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `finite_algebra:(B)ring#(X)ring->(B->X)->bool`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(R:num->X ring) i`; `(M:num->X->bool) i`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i < n /\ x IN ring_carrier Tr /\ (pT:E->K) x = ring_0 kf
          ==> (chi:num->E->X) i x IN (M:num->X->bool) i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`Tr:E ring`; `kf:K ring`; `pT:E->K`; `x:E`]
      RESIDUE_MAP_UNIT) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i c. i < n /\ c IN ring_carrier O /\ (pl:B->K) c = ring_0 kf
          ==> (h:num->B->X) i c IN (M:num->X->bool) i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `c:B`]
      RESIDUE_MAP_UNIT) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rb':num->(A->A)->X^2^2.
      !i. i < n
          ==> galois_rep_adic (subfield_generated k {},k) I
                ((R:num->X ring) i) ((M:num->X->bool) i) (rb' i) /\
              galois_rep_equiv (subfield_generated k {},k) I
                (R i) ((rb:num->(A->A)->X^2^2) i) (rb' i) /\
              !g a b c.
                g IN group_carrier G /\
                1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\
                c IN ring_carrier O /\ (pl:B->K) c = (rbar:(A->A)->K^2^2) g$a$b
                ==> ring_sub (R i) ((rb' i g)$a$b) ((h:num->B->X) i c) IN M i`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM; GSYM SKOLEM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `O:B ring`; `kf:K ring`; `pl:B->K`;
         `(R:num->X ring) i`; `(h:num->B->X) i`;
         `(M:num->X->bool) i`; `rbar:(A->A)->K^2^2`;
         `(rb:num->(A->A)->X^2^2) i`; `S:num->bool`]
      GALOIS_REP_ADIC_NORMALIZED) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC
       [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `c:B`; `d:B`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
           `f:A->A`] o check (fun th ->
          can (find_term ((=) `tl:num->E`)) (concl th) &&
          can (find_term ((=) `ring_matrix_det:(K)ring->K^2^2->K`))
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (MP_TAC o SPEC `i:num`))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      SUBGOAL_THEN
       `ring_sub ((R:num->X ring) i) ((chi:num->E->X) i ((tl:num->E) p))
          ((h:num->B->X) i c) IN (M:num->X->bool) i /\
        ring_sub (R i) (ring_of_num (R i) p) (h i d) IN M i`
      MP_TAC THENL
       [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `(tl:num->E) p IN ring_carrier Tr /\ (hT:B->E) c IN ring_carrier Tr /\
        (pT:E->K) (tl p) IN ring_carrier kf`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `ring_sub ((R:num->X ring) i) ((chi:num->E->X) i ((tl:num->E) p))
            ((h:num->B->X) i c) =
          chi i (ring_sub Tr (tl p) ((hT:B->E) c))`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `chi:num->E->X`)) (concl th) &&
            can (find_term ((=) `pT:E->K`)) (concl th) &&
            not (can (find_term ((=) `hT:B->E`)) (concl th)))) THEN
        ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
             `ring_homomorphism(Tr:E ring,kf:K ring) pT`)] THEN
        ASM_SIMP_TAC[RING_SUB_REFL];
        SUBGOAL_THEN
         `ring_sub ((R:num->X ring) i) (ring_of_num (R i) p)
            ((h:num->B->X) i d) =
          h i (ring_sub O (ring_of_num O p) d)`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_RING_OF_NUM;
            RING_OF_NUM];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `h:num->B->X`)) (concl th) &&
            can (find_term ((=) `pl:B->K`)) (concl th) &&
            is_forall(concl th) &&
            not (can (find_term ((=) `pT:E->K`)) (concl th)))) THEN
        ASM_SIMP_TAC[RING_SUB; RING_OF_NUM;
                     MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
                       `ring_homomorphism(O:B ring,kf:K ring) pl`)] THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
             `ring_homomorphism(O:B ring,kf:K ring) pl`)] THEN
        SIMP_TAC[RING_SUB_REFL; RING_OF_NUM]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> finite_algebra (O,(R:num->X ring) i) ((h:num->B->X) i) /\
            galois_rep_adic (subfield_generated k {},k) I (R i)
              ((M:num->X->bool) i) ((rb:num->(A->A)->X^2^2) i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `finite_algebra:(B)ring#(X)ring->(B->X)->bool`))
        (concl th) &&
        can (find_term ((=) `rb:num->(A->A)->X^2^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->A)group`; `O:B ring`; `kf:K ring`; `pl:B->K`;
       `R:num->X ring`; `h:num->B->X`; `n:num`;
       `rbar:(A->A)->K^2^2`; `rb':num->(A->A)->X^2^2`]
    POINTS_FIBRE_REP_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `rb':num->(A->A)->X^2^2`)) (concl th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `finite_algebra:(B)ring#(X)ring->(B->X)->bool`))
        (concl th) &&
        not (can (find_term ((=) `chi:num->E->X`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `galois_rep_adic (subfield_generated k {},k) I
          ((R:num->X ring) i) ((M:num->X->bool) i)
          ((rb':num->(A->A)->X^2^2) i)` THEN
      ASM_SIMP_TAC[galois_rep_adic];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_sub ((R:num->X ring) i) ((rb':num->(A->A)->X^2^2) i g$a$b)
          ((h:num->B->X) i c) IN (M:num->X->bool) i`
      MP_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
      SIMP_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!p v m f. is_frobenius_at (subfield_generated k {},k) I (v,m) p f
              ==> (f:A->A) IN group_carrier G`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "G" THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
       `I:A->A`; `O:B ring`; `kf:K ring`; `pl:B->K`;
       `R:num->X ring`; `h:num->B->X`; `M:num->X->bool`; `n:num`;
       `rb':num->(A->A)->X^2^2`] POINTS_FIBRE_REP_ADIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `R:num->X ring`;
       `h:num->B->X`; `n:num`] POINTS_FIBRE_RING_STRUCTURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `Tr:E ring`; `hT:B->E`;
       `pT:E->K`; `R:num->X ring`; `h:num->B->X`;
       `chi:num->E->X`; `n:num`] POINTS_FIBRE_RING_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `O:B ring`; `kf:K ring`; `pl:B->K`; `Tr:E ring`;
       `hT:B->E`; `pT:E->K`; `R:num->X ring`; `h:num->B->X`;
       `chi:num->E->X`; `M:num->X->bool`; `n:num`;
       `rb':num->(A->A)->X^2^2`; `S:num->bool`]
    POINTS_FIBRE_REP_TRACES_IN_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(tl:num->E) p`; `ring_of_num Tr p:E`] THEN
    ASM_SIMP_TAC[RING_OF_NUM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    SUBGOAL_THEN `(f:A->A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
         `I:A->A`; `(R:num->X ring) i`;
         `(rb:num->(A->A)->X^2^2) i`; `(rb':num->(A->A)->X^2^2) i`;
         `f:A->A`] GALOIS_REP_EQUIV_CHARPOLY) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
         `f:A->A`] o check (fun th ->
        can (find_term ((=) `tl:num->E`)) (concl th) &&
        can (find_term ((=) `ring_matrix_det:(K)ring->K^2^2->K`))
        (concl th))) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
         `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`)];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `Tr:E ring`; `hT:B->E`;
       `pT:E->K`; `R:num->X ring`; `h:num->B->X`; `chi:num->E->X`;
       `n:num`] POINTS_FIBRE_RING_IMAGE_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL
     [`points_fibre_ring O (R:num->X ring) (h:num->B->X) n`;
       `points_fibre_structure (h:num->B->X) n`;
       `points_fibre_residue O (pl:B->K) (R:num->X ring) (h:num->B->X) n`;
       `points_fibre_rep (rb':num->(A->A)->X^2^2) n`;
       `IMAGE (\x:E. RESTRICTION {i | i < n} (\i. (chi:num->E->X) i x))
              (ring_carrier Tr)`] o
    check (fun th -> can (find_term ((=)
      `(subring_of):((num->X)->bool)->((num->X))ring->bool`))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
      X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      EXISTS_TAC `(hT:B->E) c` THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      REWRITE_TAC[EXISTS_IN_IMAGE; IN_IMAGE] THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `C:(num->X)^2^2` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ring_homomorphism(points_fibre_ring O R (h:num->B->X) n,kf)
      (points_fibre_residue O (pl:B->K) (R:num->X ring) h n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
       `Tr:E ring`; `points_fibre_ring O (R:num->X ring) (h:num->B->X) n`;
       `\x:E. RESTRICTION {i | i < n} (\i. (chi:num->E->X) i x)`;
       `ring_kernel (Tr,kf) (pT:E->K)`;
       `ring_kernel (points_fibre_ring O R (h:num->B->X) n,kf)
                    (points_fibre_residue O (pl:B->K) (R:num->X ring) h n)`;
       `points_fibre_rep (rb':num->(A->A)->X^2^2) n`;
       `C:(num->X)^2^2`] GALOIS_REP_ADIC_DESCENT) THEN
  REWRITE_TAC[DIMINDEX_2] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL;
      RESIDUE_MAP_FINITE_QUOTIENT_IDEAL_POW] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN ASM_SMT_TAC[];
      REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ISPECL [`points_fibre_ring O (R:num->X ring) (h:num->B->X) n`;
           `ring_kernel (points_fibre_ring O R (h:num->B->X) n,kf)
             (points_fibre_residue O (pl:B->K) (R:num->X ring) h n)`]
        ADICALLY_COMPLETE) THEN
      ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL];
      ASM_SMT_TAC[IN_IMAGE]];
    DISCH_THEN(X_CHOOSE_THEN `rT0:(A->A)->E^2^2` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier Tr /\ y IN ring_carrier Tr /\
          RESTRICTION {i | i < n} (\i. (chi:num->E->X) i x) =
          RESTRICTION {i | i < n} (\i. chi i y)
          ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Tr:E ring`;
         `points_fibre_ring O (R:num->X ring) (h:num->B->X) n`;
         `\x:E. RESTRICTION {i | i < n} (\i. (chi:num->E->X) i x)`]
      RING_MONOMORPHISM_ALT) THEN
    REWRITE_TAC[ring_monomorphism] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p v m f.
      prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
      is_frobenius_at (subfield_generated k {},k) I (v,m) p f
      ==> ring_matrix_trace Tr ((rT0:(A->A)->E^2^2) f) = (tl:num->E) p /\
          ring_matrix_det Tr (rT0 f) = ring_of_num Tr p`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:A->A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> ring_matrix_trace ((R:num->X ring) i)
                ((rb':num->(A->A)->X^2^2) i f) =
              (chi:num->E->X) i ((tl:num->E) p) /\
              ring_matrix_det (R i) (rb' i f) = chi i (ring_of_num Tr p)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
           `I:A->A`; `(R:num->X ring) i`;
           `(rb:num->(A->A)->X^2^2) i`;
           `(rb':num->(A->A)->X^2^2) i`;
           `f:A->A`] GALOIS_REP_EQUIV_CHARPOLY) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
           `f:A->A`] o check (fun th ->
          can (find_term ((=) `tl:num->E`)) (concl th) &&
          can (find_term ((=) `ring_matrix_det:(K)ring->K^2^2->K`))
          (concl th))) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
           `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (points_fibre_ring O (R:num->X ring) (h:num->B->X) n)
        (points_fibre_rep (rb':num->(A->A)->X^2^2) n f)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism
         (G,general_linear_group (points_fibre_ring O (R:num->X ring)
                                   (h:num->B->X) n))
         (points_fibre_rep (rb':num->(A->A)->X^2^2) n)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
        GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `f:A->A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `rT0:(A->A)->E^2^2`)) (concl th) &&
        can (find_term ((=) `C:(num->X)^2^2`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `R:num->X ring`; `h:num->B->X`; `n:num`;
         `rb':num->(A->A)->X^2^2`; `f:A->A`]
      POINTS_FIBRE_REP_TRACE_DET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `RESTRICTION:(num->bool)->(num->X)->num->X`))
        (concl th) &&
        not (can (find_term ((=) `rT0:(A->A)->E^2^2`)) (concl th)) &&
        not (can (find_term ((=) `rb':num->(A->A)->X^2^2`)) (concl th)) &&
        can (find_term ((=) `y:E`)) (concl th))) THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ring_matrix_trace; RING_SUM];
        ASM_SIMP_TAC[];
        TRANS_TAC EQ_TRANS
         `ring_matrix_trace
            (points_fibre_ring O (R:num->X ring) (h:num->B->X) n)
            (points_fibre_rep (rb':num->(A->A)->X^2^2) n f)` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM]]];
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RING_MATRIX_DET];
        REWRITE_TAC[RING_OF_NUM];
        TRANS_TAC EQ_TRANS
         `ring_matrix_det (points_fibre_ring O (R:num->X ring) (h:num->B->X) n)
            (points_fibre_rep (rb':num->(A->A)->X^2^2) n f)` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM]]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `O:B ring`; `kf:K ring`; `pl:B->K`; `Tr:E ring`;
       `hT:B->E`; `ring_kernel (Tr,kf) (pT:E->K)`;
       `rbar:(A->A)->K^2^2`; `rT0:(A->A)->E^2^2`; `S:num->bool`]
    GALOIS_REP_ADIC_NORMALIZED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `c:B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `c:B`]
        RESIDUE_MAP_UNIT) THEN
      MP_TAC(ISPECL [`Tr:E ring`; `kf:K ring`; `pT:E->K`; `(hT:B->E) c`]
        RESIDUE_MAP_UNIT) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `c:B`; `d:B`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
         `f:A->A`] o check (fun th ->
        can (find_term ((=) `rT0:(A->A)->E^2^2`)) (concl th) &&
        can (find_term ((=) `tl:num->E`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
         `f:A->A`] o check (fun th ->
        can (find_term ((=) `tl:num->E`)) (concl th) &&
        can (find_term ((=) `ring_matrix_det:(K)ring->K^2^2->K`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(tl:num->E) p IN ring_carrier Tr /\ (hT:B->E) c IN ring_carrier Tr /\
      (hT:B->E) d IN ring_carrier Tr`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[ring_kernel; IN_ELIM_THM; RING_SUB; RING_OF_NUM;
      MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
         `ring_homomorphism(Tr:E ring,kf:K ring) pT`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
         `ring_homomorphism(Tr:E ring,kf:K ring) pT`)] THEN
    SUBGOAL_THEN `(pT:E->K) ((tl:num->E) p) IN ring_carrier kf`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_OF_NUM];
    DISCH_THEN(X_CHOOSE_THEN `rT:(A->A)->E^2^2` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `rT:(A->A)->E^2^2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix Tr ((rT:(A->A)->E^2^2) g) /\
            ring_matrix Tr ((rT0:(A->A)->E^2^2) g) /\
            ring_matrix kf ((rbar:(A->A)->K^2^2) g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `galois_rep_adic (subfield_generated k {},k) I Tr
          (ring_kernel (Tr,kf) (pT:E->K)) (rT:(A->A)->E^2^2)`;
      UNDISCH_TAC
       `galois_rep_adic (subfield_generated k {},k) I Tr
          (ring_kernel (Tr,kf) (pT:E->K)) (rT0:(A->A)->E^2^2)`;
      UNDISCH_TAC
       `group_homomorphism(G,general_linear_group kf)
          (rbar:(A->A)->K^2^2)` THEN
      REWRITE_TAC[group_homomorphism]] THEN
    ASM_REWRITE_TAC[galois_rep_adic; group_homomorphism; SUBSET;
      FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `Tr:E ring`;
         `hT:B->E`; `pT:E->K`] RING_MATRIX_MAP_RESIDUE_LIFTS) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ring_kernel] THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:A->A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
         `I:A->A`; `Tr:E ring`; `rT0:(A->A)->E^2^2`;
         `rT:(A->A)->E^2^2`; `f:A->A`] GALOIS_REP_EQUIV_CHARPOLY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[];
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_EQUIV THEN
    EXISTS_TAC `rT0:(A->A)->E^2^2` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC POINTS_FIBRE_REP_UNRAMIFIED_AT THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_EQUIV THEN
      EXISTS_TAC `(rb:num->(A->A)->X^2^2) i` THEN ASM_SIMP_TAC[]]]);;
