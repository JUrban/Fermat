(* ========================================================================= *)
(* Strict ordinary II: a Hecke-Galois datum over T_m whose residual is       *)
(* absolutely irreducible and not flat at lam is strictly ordinary at lam    *)
(* when lam || M and lam <> 2, with the hypothesis as the point form         *)
(* ES_POINT_STRICT_ORDINARY_AT and "not flat" exactly as                     *)
(* EC_GALOIS_REP_NOT_FLAT_AT_NOT_PEU_RAMIFIEE concludes it. The file needs   *)
(* FLT/strictpoints.ml and FLT/datumord.ml.                                  *)
(*                                                                           *)
(*   FLAT_GALOIS_MODULE_ACTION_CONG, GALOIS_REP_FLAT_AT_CONG,                *)
(*   RING_HOMOMORPHISM_FIELD_INJECTIVE_STRICT and                            *)
(*   GALOIS_REP_RESIDUAL_FLAT_AT_DESCENT: flatness depends only on the       *)
(*   Galois group, and a residual is flat when its base change to a finite   *)
(*   residue field of a point is.                                            *)
(*                                                                           *)
(*   POINTS_ES_STRICT_ORDINARY_AT and                                        *)
(*   HECKE_LOCAL_ALGEBRA_DATUM_STRICT_ORDINARY_AT: strict ordinary at the    *)
(*   points, and a datum over T_m is strictly ordinary at lam.               *)
(* ========================================================================= *)

needs "FLT/strictpoints.ml";;
needs "FLT/datumord.ml";;

(* ------------------------------------------------------------------------- *)
(* Flatness and the residue fields of the points.                            *)
(* FLAT_GALOIS_MODULE_ACTION_CONG and GALOIS_REP_FLAT_AT_CONG:               *)
(* flat_galois_module uses the action only on the Galois group, so           *)
(* representations equal there are flat together.                            *)
(* RING_HOMOMORPHISM_FIELD_INJECTIVE_STRICT: a ring homomorphism from a      *)
(* field to a nonzero ring is injective.                                     *)
(* GALOIS_REP_RESIDUAL_FLAT_AT_DESCENT: for chi : T -> R with chi(mT) SUBSET *)
(* Mx (both maximal) and finite residue fields, if the residual of chi(rT)   *)
(* over R/Mx is flat at p, so is that of rT over T/mT: on the Galois group   *)
(* it is the base change along the induced map T/mT -> R/Mx                  *)
(* (MATRIX_ACTION_QUOTIENT_MAP), which is injective, so                      *)
(* GALOIS_REP_FLAT_AT_JOINT applies with both maps equal to it. So "not      *)
(* flat" passes from the datum's residual to the residuals of its points.    *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_ACTION_CONG = prove
 (`!(r:A ring) (w:D ring) (u:A->D) (M:V group) m1 m2.
        (!g. g IN group_carrier(galois_group(r,w) u) ==> m1 g = m2 g)
        ==> (flat_galois_module (r,w) u M m1 <=>
             flat_galois_module (r,w) u M m2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[flat_galois_module] THEN
  ASM_SIMP_TAC[]);;

let GALOIS_REP_FLAT_AT_CONG = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r1:(B->B)->R^N^N) r2 p.
        (!g. g IN group_carrier
                   (galois_group
                     (subring_generated l (rat_localized_at l p),l) (\x. x))
             ==> r1 g = r2 g)
        ==> (galois_rep_flat_at (k,l) h a j r1 p <=>
             galois_rep_flat_at (k,l) h a j r2 p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[galois_rep_flat_at] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC FLAT_GALOIS_MODULE_ACTION_CONG THEN
  ASM_SIMP_TAC[FUN_EQ_THM; matrix_action]);;

let RING_HOMOMORPHISM_FIELD_INJECTIVE_STRICT = prove
 (`!(c:A ring) (a:B ring) (f:A->B).
        field c /\ ~(ring_1 a = ring_0 a) /\ ring_homomorphism(c,a) f
        ==> !x. x IN ring_carrier c /\ f x = ring_0 a ==> x = ring_0 c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `field(c:A ring)` THEN REWRITE_TAC[field] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(ring_1 a = ring_0 (a:B ring))` THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
    RING_HOMOMORPHISM_1 th)]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let GALOIS_REP_RESIDUAL_FLAT_AT_DESCENT = prove
 (`!(l:B ring) (Tr:E ring) mT (R:X ring) Mx (chi:E->X)
    (rT:(B->B)->E^2^2) p.
        field l /\ ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        ring_homomorphism(Tr,R) chi /\ maximal_ideal Tr mT /\
        maximal_ideal R Mx /\ (!x. x IN mT ==> chi x IN Mx) /\
        FINITE(ring_carrier(quotient_ring Tr mT)) /\
        FINITE(ring_carrier(quotient_ring R Mx)) /\
        group_homomorphism(galois_group(subfield_generated l {},l) I,
                           general_linear_group Tr) rT /\
        galois_rep_flat_at (subfield_generated l {},l) I
          (quotient_ring R Mx) {ring_0 (quotient_ring R Mx)}
          (\g. ring_matrix_map (ring_coset R Mx) (ring_matrix_map chi (rT g)))
          p
        ==> galois_rep_flat_at (subfield_generated l {},l) I
              (quotient_ring Tr mT) {ring_0 (quotient_ring Tr mT)}
              (\g. ring_matrix_map (ring_coset Tr mT) (rT g)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal Tr (mT:E->bool) /\ ring_ideal R (Mx:X->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `R:X ring`; `chi:E->X`; `mT:E->bool`;
                 `Mx:X->bool`; `rT:(B->B)->E^2^2`]
    MATRIX_ACTION_QUOTIENT_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = ring_quotient_lift Tr (mT:E->bool) (ring_coset R (Mx:X->bool) o
                                            (chi:E->X))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated l {},l) (I:B->B))
        ==> ring_matrix Tr ((rT:(B->B)->E^2^2) g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC
     `galois_group(subfield_generated l {},l) (I:B->B)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_flat_at (subfield_generated l {},l) I
      (quotient_ring R Mx) {ring_0 (quotient_ring R (Mx:X->bool))}
      (\g. ring_matrix_map (f:(E->bool)->X->bool)
             (ring_matrix_map (ring_coset Tr (mT:E->bool))
                ((rT:(B->B)->E^2^2) g))) p`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "galois_rep_flat_at")) (concl th))) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC GALOIS_REP_FLAT_AT_CONG THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Tr:E ring`; `ring_coset R (Mx:X->bool) o (chi:E->X)`;
                   `f:(E->bool)->X->bool`; `ring_coset Tr (mT:E->bool)`;
                   `(rT:(B->B)->E^2^2) g`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    MP_TAC(ISPECL [`Tr:E ring`; `ring_coset R (Mx:X->bool) o (chi:E->X)`;
                   `ring_coset R (Mx:X->bool)`; `chi:E->X`;
                   `(rT:(B->B)->E^2^2) g`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated l {}:B ring`; `l:B ring`; `I:B->B`;
    `quotient_ring Tr (mT:E->bool)`; `{ring_0
      (quotient_ring Tr (mT:E->bool))}`;
    `quotient_ring R (Mx:X->bool)`; `{ring_0 (quotient_ring R (Mx:X->bool))}`;
    `quotient_ring R (Mx:X->bool)`; `{ring_0 (quotient_ring R (Mx:X->bool))}`;
    `f:(E->bool)->X->bool`; `f:(E->bool)->X->bool`;
    `\g. ring_matrix_map (ring_coset Tr (mT:E->bool)) ((rT:(B->B)->E^2^2) g)`;
    `p:num`] GALOIS_REP_FLAT_AT_JOINT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`quotient_ring Tr (mT:E->bool)`;
                   `quotient_ring R (Mx:X->bool)`; `f:(E->bool)->X->bool`]
      RING_HOMOMORPHISM_FIELD_INJECTIVE_STRICT) THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`R:X ring`; `Mx:X->bool`] FIELD_QUOTIENT_RING) THEN
      ASM_SIMP_TAC[field];
      MESON_TAC[]];
    MP_TAC(ISPECL [`quotient_ring Tr (mT:E->bool)`;
                   `{ring_0 (quotient_ring Tr (mT:E->bool))}`]
      QUOTIENT_RING_CARRIER) THEN
    REWRITE_TAC[RING_IDEAL_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `Tr:E ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(g:B->B) IN group_carrier
        (galois_group (subring_generated l (rat_localized_at l p),l)
           (\x. x))` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Strict ordinary at the points. ES_POINT_STRICT_ORDINARY_AT, the           *)
(* hypothesis: at a point of HA into a complete DVR a with finite residue    *)
(* field, characteristic 0 and lam in its maximal ideal j, every adic        *)
(* representation rho over a with absolutely irreducible residual, residual  *)
(* not flat at lam (over the residue field, with the zero ideal) and the ES0 *)
(* Frobenius characteristic polynomials is strictly ordinary at lam, when    *)
(* lam || M and lam <> 2.                                                    *)
(* POINTS_ES_STRICT_ORDINARY_AT: at jointly injective DVR points of T it     *)
(* applies to the base changes, which are strictly ordinary, and             *)
(* GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC gives rT strictly         *)
(* ordinary at lam, with its cyclotomic determinant, Qbar's inertia elements *)
(* at lam and its roots of unity of order lam^n.                             *)
(* HECKE_LOCAL_ALGEBRA_DATUM_STRICT_ORDINARY_AT: a datum over T_m with       *)
(* absolutely irreducible residual not flat at lam is strictly ordinary at   *)
(* lam when lam || M and lam <> 2, at the points of                          *)
(* HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED, with the cyclotomic *)
(* determinant of HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC.                  *)
(* ------------------------------------------------------------------------- *)

let POINTS_ES_STRICT_ORDINARY_AT = prove
 (`!(k:Q ring) (O:B ring) (kf:K ring) (pl:B->K) (HA:A ring) (Tr:E ring)
    (pT:E->K) (pr:A->E) (Ttl:num->A) (rT:(Q->Q)->E^2^2) M S lam.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = lam EXP n) /\
        residue_map (O,kf) pl /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        residue_map (Tr,kf) pT /\ FINITE(ring_carrier kf) /\
        ring_homomorphism(HA,Tr) pr /\ (!p. Ttl p IN ring_carrier HA) /\
        galois_rep_adic (subfield_generated k {},k) I
          Tr (ring_kernel (Tr,kf) pT) rT /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring Tr (ring_kernel (Tr,kf) pT))
          (\g. ring_matrix_map (ring_coset Tr (ring_kernel (Tr,kf) pT))
                 (rT g)) /\
        ~galois_rep_flat_at (subfield_generated k {},k) I
          (quotient_ring Tr (ring_kernel (Tr,kf) pT))
          {ring_0 (quotient_ring Tr (ring_kernel (Tr,kf) pT))}
          (\g. ring_matrix_map (ring_coset Tr (ring_kernel (Tr,kf) pT))
                 (rT g)) lam /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          Tr (ring_kernel (Tr,kf) pT) rT lam /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace Tr (rT f) = pr (Ttl p) /\
                ring_matrix_det Tr (rT f) = ring_of_num Tr p) /\
        (!v m. valuation_lies_over k (v,m) lam
               ==> ?g a. g IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                               (subring_generated k v) m) /\
                         (!x. x IN ring_carrier k /\
                              ring_pow k x lam = ring_1 k
                              ==> g x = ring_pow k x a) /\
                         ~((a == 1) (mod lam))) /\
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
                  galois_rep_absolutely_irreducible
                    (subfield_generated k {},k) I
                    (quotient_ring a j)
                    (\g. ring_matrix_map (ring_coset a j) (rho g)) /\
                  ~galois_rep_flat_at (subfield_generated k {},k) I
                     (quotient_ring a j) {ring_0 (quotient_ring a j)}
                     (\g. ring_matrix_map (ring_coset a j) (rho g)) lam /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p) /\
                  lam divides M /\ ~(lam EXP 2 divides M) /\ ~(lam = 2)
                  ==> galois_rep_strict_ordinary_at
                        (subfield_generated k {},k) I a j rho lam) /\
        prime lam /\ ~(lam = 2) /\ lam divides M /\ ~(lam EXP 2 divides M)
        ==> galois_rep_strict_ordinary_at (subfield_generated k {},k) I
              Tr (ring_kernel (Tr,kf) pT) rT lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Mx:num->P->bool` STRIP_ASSUME_TAC o
    REWRITE_RULE[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM;
      RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
      can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
  SUBGOAL_THEN `ring_homomorphism(Tr:E ring,kf:K ring) pT` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `local_ring(Tr:E ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ring_of_num Tr d IN ring_kernel (Tr:E ring,kf:K ring) pT <=>
        lam divides d`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RESIDUE_MAP_RING_OF_NUM_KERNEL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_homomorphism(O:B ring,kf:K ring) pl` ASSUME_TAC THENL
     [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_of_num (O:B ring) lam IN ring_kernel (O,kf:K ring) pl` THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_homomorphism(Tr,(A:num->P ring) i) ((chi:num->E->P) i) /\
            local_ring (A i) /\ maximal_ideal (A i) ((Mx:num->P->bool) i) /\
            ring_ideal (A i) (Mx i) /\
            (!x. x IN ring_kernel (Tr:E ring,kf:K ring) pT
                 ==> chi i x IN Mx i) /\
            (!y. y IN Mx i <=>
                 y IN ring_carrier (A i) /\ ~ring_unit (A i) y) /\
            ring_of_num (A i) lam IN Mx i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
        can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
    SUBGOAL_THEN `local_ring((A:num->P ring) i)` ASSUME_TAC THENL
     [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN (Mx:num->P->bool) i <=>
          y IN ring_carrier ((A:num->P ring) i) /\ ~ring_unit (A i) y`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(A:num->P ring) i`; `(Mx:num->P->bool) i`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `x:E` THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_TAC] THEN
      MP_TAC(ISPECL
         [`Tr:E ring`; `kf:K ring`; `pT:E->K`; `x:E`] RESIDUE_MAP_UNIT) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RING_OF_NUM] THEN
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
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:Q->Q),
      general_linear_group Tr) (rT:(Q->Q)->E^2^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
  SUBGOAL_THEN `field(k:Q ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring Tr
             (ring_kernel (Tr:E ring,kf:K ring) pT)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Tr:E ring`; `kf:K ring`; `pT:E->K`]
      FIRST_RING_EPIMORPHISM_THEOREM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[residue_map]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
    `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`;
    `A:num->P ring`; `Mx:num->P->bool`; `chi:num->E->P`; `n:num`;
    `rT:(Q->Q)->E^2^2`; `lam:num`]
   GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
        can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `local_ring:(P)ring->bool`)) (concl th) &&
        not(can (find_term ((=) `hA:num->B->P`)) (concl th)))) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN
    ASM_SMT_TAC[DVR; PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
      can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `local_ring:(P)ring->bool`)) (concl th) &&
      not(can (find_term ((=) `hA:num->B->P`)) (concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
     [`(A:num->P ring) i`; `(Mx:num->P->bool) i`;
      `\p. (chi:num->E->P) i ((pr:A->E) ((Ttl:num->A) p))`;
      `(chi:num->E->P) i o (pr:A->E)`] o
    check (fun th ->
      can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "galois_rep_strict_ordinary_at"))
            (concl th))) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC
       `\g. ring_matrix_map ((chi:num->E->P) i) ((rT:(Q->Q)->E^2^2) g)`) THEN
    REWRITE_TAC[]] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
       [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
        `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
        `(A:num->P ring) i`; `(Mx:num->P->bool) i`; `(chi:num->E->P) i`;
        `rT:(Q->Q)->E^2^2`] GALOIS_REP_ADIC_BASE_CHANGE) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    MATCH_MP_TAC(ISPECL
       [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
        `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
        `(A:num->P ring) i`; `(Mx:num->P->bool) i`; `(chi:num->E->P) i`;
        `rT:(Q->Q)->E^2^2`]
      GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC
     `~galois_rep_flat_at (subfield_generated k {},k) I
        (quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT))
        {ring_0 (quotient_ring Tr (ring_kernel (Tr,kf) pT))}
        (\g. ring_matrix_map (ring_coset Tr (ring_kernel (Tr,kf) pT))
               ((rT:(Q->Q)->E^2^2) g)) lam` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
       [`k:Q ring`; `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`;
        `(A:num->P ring) i`; `(Mx:num->P->bool) i`; `(chi:num->E->P) i`;
        `rT:(Q->Q)->E^2^2`; `lam:num`]
      GALOIS_REP_RESIDUAL_FLAT_AT_DESCENT) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix (Tr:E ring) ((rT:(Q->Q)->E^2^2) f)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC
       `galois_group(subfield_generated (k:Q ring) {},k) I` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                        (f:Q->Q)` THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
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
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]]);;

let HECKE_LOCAL_ALGEBRA_DATUM_STRICT_ORDINARY_AT = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    mb (w:num->A) (Ttl:num->A)
    (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2) M S lam.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = lam EXP n) /\
        residue_map (O,kf) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\ ring_char O = 0 /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        ring_homomorphism(HA,kf) theta /\
        free_basis (integer_ring,HA) (ring_of_int HA) mb w /\
        (!x. ring_nilpotent HA x ==> x = ring_0 HA) /\
        (!p. Ttl p IN ring_carrier HA) /\
        FINITE S /\
        galois_rep_adic (subfield_generated k {},k) I
          (hecke_local_algebra O HA kf pl theta)
          (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                       (hecke_local_residue O HA kf pl theta)) rT /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring (hecke_local_algebra O HA kf pl theta)
             (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                          (hecke_local_residue O HA kf pl theta)))
          (\g. ring_matrix_map
                 (ring_coset (hecke_local_algebra O HA kf pl theta)
                    (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                 (hecke_local_residue O HA kf pl theta)))
                 (rT g)) /\
        ~galois_rep_flat_at (subfield_generated k {},k) I
          (quotient_ring (hecke_local_algebra O HA kf pl theta)
             (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                          (hecke_local_residue O HA kf pl theta)))
          {ring_0 (quotient_ring (hecke_local_algebra O HA kf pl theta)
             (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                          (hecke_local_residue O HA kf pl theta)))}
          (\g. ring_matrix_map
                 (ring_coset (hecke_local_algebra O HA kf pl theta)
                    (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                 (hecke_local_residue O HA kf pl theta)))
                 (rT g)) lam /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace (hecke_local_algebra O HA kf pl theta)
                  (rT f) =
                hecke_local_projection O HA kf pl theta (Ttl p) /\
                ring_matrix_det (hecke_local_algebra O HA kf pl theta)
                  (rT f) =
                ring_of_num (hecke_local_algebra O HA kf pl theta) p) /\
        (!v m. valuation_lies_over k (v,m) lam
               ==> ?g a. g IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                               (subring_generated k v) m) /\
                         (!x. x IN ring_carrier k /\
                              ring_pow k x lam = ring_1 k
                              ==> g x = ring_pow k x a) /\
                         ~((a == 1) (mod lam))) /\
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
                  galois_rep_absolutely_irreducible
                    (subfield_generated k {},k) I
                    (quotient_ring a j)
                    (\g. ring_matrix_map (ring_coset a j) (rho g)) /\
                  ~galois_rep_flat_at (subfield_generated k {},k) I
                     (quotient_ring a j) {ring_0 (quotient_ring a j)}
                     (\g. ring_matrix_map (ring_coset a j) (rho g)) lam /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p) /\
                  lam divides M /\ ~(lam EXP 2 divides M) /\ ~(lam = 2)
                  ==> galois_rep_strict_ordinary_at
                        (subfield_generated k {},k) I a j rho lam) /\
        prime lam /\ ~(lam = 2) /\ lam divides M /\ ~(lam EXP 2 divides M)
        ==> galois_rep_strict_ordinary_at (subfield_generated k {},k) I
              (hecke_local_algebra O HA kf pl theta)
              (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                           (hecke_local_residue O HA kf pl theta)) rT lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (O:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. FINITE b /\
        module_basis integer_ring
          (algebra_module (integer_ring,HA) (ring_of_int (HA:A ring))) b`
  ASSUME_TAC THENL
   [EXISTS_TAC `IMAGE (w:num->A) {i | i < mb}` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC FREE_BASIS_IMP_MODULE_BASIS THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                 `theta:A->K`] HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
    `theta:A->K`;
    `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
    `S:num->bool`; `lam:num`] HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:Q->bool`; `m:Q->bool`;
                                  `f:Q->Q`] o check (fun th ->
      can (find_term ((=)
        `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`))
        (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_matrix_det")) (concl th))) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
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
     POINTS_ES_STRICT_ORDINARY_AT)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                 `theta:A->K`; `mb:num`; `w:num->A`]
    HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  SIMP_TAC[] THEN MESON_TAC[]);;
