(* ========================================================================= *)
(* Strict ordinary III: for an absolutely irreducible, odd rbar that is not  *)
(* flat at lam (over kf with the zero ideal), with lam || M and lam <> 2,    *)
(* the datum over T_m whose residual is exactly rbar is strictly ordinary at *)
(* lam, with its other local conditions and                                  *)
(* galois_rep_strict_ordinary_condition, and rbar itself is strictly         *)
(* ordinary at lam (with oddness and with the hypotheses as point forms).    *)
(* The file needs FLT/datumstrict.ml and FLT/datumfrob.ml.                   *)
(*                                                                           *)
(*   GALOIS_REP_RESIDUE_MAP_QUOTIENT_FLAT_AT: "not flat" passes from rbar    *)
(*   to the residual in quotient form.                                       *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_ODD,                        *)
(*   HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_LOCAL_CONDITIONS and        *)
(*   HECKE_LOCAL_ALGEBRA_RESIDUAL_STRICT_ORDINARY_AT: the datum strictly     *)
(*   ordinary at lam, the datum with its local conditions, and rbar          *)
(*   strictly ordinary at lam.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

needs "FLT/datumstrict.ml";;
needs "FLT/datumfrob.ml";;

(* ------------------------------------------------------------------------- *)
(* Not flat in quotient form. GALOIS_REP_RESIDUE_MAP_QUOTIENT_FLAT_AT: let   *)
(* pT : T -> kf be a residue map with kf finite and pT(rT) = rbar on the     *)
(* Galois group. On the Galois group the residual of rT modulo ker pT is the *)
(* base change of rbar along the section g : kf -> T/ker pT of               *)
(* RESIDUE_MAP_QUOTIENT_SECTION, which is injective. So if that residual is  *)
(* flat at p, GALOIS_REP_FLAT_AT_JOINT with both maps equal to g             *)
(* makes rbar flat at p (with the zero ideal). Hence "not flat" for rbar     *)
(* gives the quotient form that FLT/datumstrict.ml assumes.                  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_RESIDUE_MAP_QUOTIENT_FLAT_AT = prove
 (`!(l:B ring) (Tr:E ring) (kf:K ring) (pT:E->K) (rT:(B->B)->E^N^N)
    (rbar:(B->B)->K^N^N) p.
        field l /\ ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        residue_map (Tr,kf) pT /\ FINITE(ring_carrier kf) /\
        group_homomorphism(galois_group(subfield_generated l {},l) I,
                           general_linear_group Tr) rT /\
        group_homomorphism(galois_group(subfield_generated l {},l) I,
                           general_linear_group kf) rbar /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated l {},l) I)
             ==> ring_matrix_map pT (rT g) = rbar g) /\
        galois_rep_flat_at (subfield_generated l {},l) I
          (quotient_ring Tr (ring_kernel (Tr,kf) pT))
          {ring_0 (quotient_ring Tr (ring_kernel (Tr,kf) pT))}
          (\g. ring_matrix_map (ring_coset Tr (ring_kernel (Tr,kf) pT))
                 (rT g)) p
        ==> galois_rep_flat_at (subfield_generated l {},l) I
              kf {ring_0 kf} rbar p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:K->E->bool` STRIP_ASSUME_TAC o
    MATCH_MP RESIDUE_MAP_QUOTIENT_SECTION) THEN
  SUBGOAL_THEN
   `ring_ideal Tr (ring_kernel (Tr:E ring,kf:K ring) pT) /\
    field(quotient_ring Tr (ring_kernel (Tr,kf) pT)) /\
    field(kf:K ring) /\ ring_homomorphism(Tr,kf) pT`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_MAXIMAL_IDEAL; MAXIMAL_IMP_RING_IDEAL;
                  FIELD_QUOTIENT_RING; RESIDUE_MAP_FIELD; residue_map;
                  ring_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `galois_rep_flat_at (subfield_generated l {},l) I
      (quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT))
      {ring_0 (quotient_ring Tr (ring_kernel (Tr,kf) pT))}
      (\g. ring_matrix_map (s:K->E->bool) ((rbar:(B->B)->K^N^N) g)) p`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "galois_rep_flat_at")) (concl th))) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC GALOIS_REP_FLAT_AT_CONG THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^N^N) g)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(g:B->B) IN group_carrier
                 (galois_group(subfield_generated l {},l) I)`))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `rbar:(B->B)->K^N^N`)) (concl th) &&
        can (find_term ((=) `pT:E->K`)) (concl th) &&
        not(can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "galois_rep_flat_at")) (concl th)))) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `Tr:E ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier
      (quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (s:K->E->bool) (ring_carrier kf)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
    X_GEN_TAC `x:E` THEN DISCH_TAC THEN EXISTS_TAC `(pT:E->K) x` THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated l {}:B ring`; `l:B ring`; `I:B->B`;
    `kf:K ring`; `{ring_0(kf:K ring)}`;
    `quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`;
    `{ring_0 (quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT))}`;
    `quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`;
    `{ring_0 (quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT))}`;
    `s:K->E->bool`; `s:K->E->bool`; `rbar:(B->B)->K^N^N`; `p:num`]
   GALOIS_REP_FLAT_AT_JOINT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`kf:K ring`;
                   `quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`;
                   `s:K->E->bool`] RING_HOMOMORPHISM_FIELD_INJECTIVE_STRICT)
                     THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; MESON_TAC[]];
    MP_TAC(ISPECL [`kf:K ring`; `{ring_0(kf:K ring)}`]
      QUOTIENT_RING_CARRIER) THEN
    REWRITE_TAC[RING_IDEAL_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated l {},l) (I:B->B)` THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The datum strictly ordinary at lam.                                       *)
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_ODD: let rbar be absolutely   *)
(* irreducible, odd (an involution c with det(rbar c) = -1, and char kf =    *)
(* lam <> 2) and not flat at lam, with lam || M. Then the datum over T_m     *)
(* whose residual is exactly rbar (HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_ODD) *)
(* is strictly ordinary at lam, and its determinant is cyclotomic. This is   *)
(* HECKE_LOCAL_ALGEBRA_DATUM_STRICT_ORDINARY_AT, whose residual hypotheses   *)
(* come in quotient form from                                                *)
(* GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE and                *)
(* GALOIS_REP_RESIDUE_MAP_QUOTIENT_FLAT_AT. ES0 and                          *)
(* ES_POINT_STRICT_ORDINARY_AT are hypotheses at the points.                 *)
(*                                                                           *)
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_LOCAL_CONDITIONS: the same    *)
(* datum, with the local conditions of                                       *)
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_LOCAL_CONDITIONS_FROBENIUS in the    *)
(* not-flat case. It is unramified at every q not dividing M with q <> lam,  *)
(* and unipotent on inertia at every q || M with q <> lam (ES4 at the        *)
(* points). At lam it is strictly ordinary, in place of ordinary, and it     *)
(* satisfies galois_rep_strict_ordinary_condition for S. The Frobenius       *)
(* charpolys are defined at every q not dividing M with q <> lam.            *)
(*                                                                           *)
(* HECKE_LOCAL_ALGEBRA_RESIDUAL_STRICT_ORDINARY_AT: rbar is strictly         *)
(* ordinary at lam, over kf with the zero ideal, since it is the base change *)
(* of the datum along                                                        *)
(* the residue map (GALOIS_REP_STRICT_ORDINARY_AT_BASE_CHANGE and            *)
(* GALOIS_REP_STRICT_ORDINARY_AT_EQUIV). rbar is assumed only "not flat" at  *)
(* lam, neither ordinary nor flat. rbar is odd, as in FLT/datumodd.ml        *)
(* (for TRACE_ALGEBRA_DESCENDS_2), and the point forms ES0 and               *)
(* ES_POINT_STRICT_ORDINARY_AT are hypotheses.                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_ODD = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    mb (w:num->A) (Ttl:num->A) (rbar:(Q->Q)->K^2^2) M S lam (cc:Q->Q).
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
        FINITE S /\ lam IN S /\ (!q. prime q /\ q divides M ==> q IN S) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group kf) rbar /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group kf) rbar /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          kf rbar /\
        cc IN group_carrier
                (galois_group(subfield_generated k {},k) I) /\
        group_mul (galois_group(subfield_generated k {},k) I) cc cc =
        group_id (galois_group(subfield_generated k {},k) I) /\
        ring_matrix_det kf (rbar cc) = ring_neg kf (ring_1 kf) /\
        prime lam /\ ~(lam = 2) /\ ~(lam EXP 2 divides M) /\
        lam divides M /\
        ~galois_rep_flat_at (subfield_generated k {},k) I
          kf {ring_0 kf} rbar lam /\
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
                        (subfield_generated k {},k) I a j rho lam)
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
                              (hecke_local_algebra O HA kf pl theta)) rT q) /\
                 galois_rep_det_cyclotomic
                   (subfield_generated k {},k) I
                   (hecke_local_algebra O HA kf pl theta)
                   (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                (hecke_local_residue O HA kf pl theta))
                   rT lam /\
                 galois_rep_strict_ordinary_at
                   (subfield_generated k {},k) I
                   (hecke_local_algebra O HA kf pl theta)
                   (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                (hecke_local_residue O HA kf pl theta))
                   rT lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(kf:K ring) = lam` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_homomorphism(O:B ring,kf:K ring) pl` ASSUME_TAC THENL
     [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_of_num (O:B ring) lam IN ring_kernel (O,kf:K ring) pl` THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
      `ring_homomorphism(O:B ring,kf:K ring) pl`)] THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(ring_char(kf:K ring) = 1)` MP_TAC THENL
     [REWRITE_TAC[RING_CHAR_EQ_1] THEN
      ASM_SMT_TAC[FIELD_IMP_NONTRIVIAL_RING; RESIDUE_MAP_FIELD];
      ASM_SMT_TAC[prime]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
       `theta:A->K`; `mb:num`; `w:num->A`; `Ttl:num->A`;
       `rbar:(Q->Q)->K^2^2`; `M:num`; `S:num->bool`; `lam:num`;
       `cc:Q->Q`] HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
     `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2` THEN
  ASM_REWRITE_TAC[] THEN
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
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:Q->Q),
      general_linear_group (hecke_local_algebra (O:B ring) (HA:A ring)
                              (kf:K ring) pl theta))
     (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
  SUBGOAL_THEN `field(k:Q ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_absolutely_irreducible (subfield_generated k {},k) I
      (quotient_ring (hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring)
                        pl theta)
         (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                      (hecke_local_residue O HA kf pl theta)))
      (\g. ring_matrix_map
             (ring_coset (hecke_local_algebra O HA kf pl theta)
                (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                             (hecke_local_residue O HA kf pl theta)))
             ((rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2)
                g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
       [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
         `hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
         `kf:K ring`;
         `hecke_local_residue (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
         `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
         `rbar:(Q->Q)->K^2^2`]
      GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~galois_rep_flat_at (subfield_generated k {},k) I
      (quotient_ring (hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring)
                        pl theta)
         (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                      (hecke_local_residue O HA kf pl theta)))
      {ring_0 (quotient_ring (hecke_local_algebra O HA kf pl theta)
         (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                      (hecke_local_residue O HA kf pl theta)))}
      (\g. ring_matrix_map
             (ring_coset (hecke_local_algebra O HA kf pl theta)
                (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                             (hecke_local_residue O HA kf pl theta)))
             ((rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2)
                g)) lam`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~galois_rep_flat_at (subfield_generated k {},k) I
        (kf:K ring) {ring_0 kf} (rbar:(Q->Q)->K^2^2) lam` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
       [`k:Q ring`;
        `hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
        `kf:K ring`;
        `hecke_local_residue (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
        `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
        `rbar:(Q->Q)->K^2^2`; `lam:num`]
      GALOIS_REP_RESIDUE_MAP_QUOTIENT_FLAT_AT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_det_cyclotomic (subfield_generated k {},k) I
      (hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta)
      (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                   (hecke_local_residue O HA kf pl theta))
      (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2) lam`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
       [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
         `theta:A->K`;
         `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
         `S:num->bool`; `lam:num`]
       HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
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
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_strict_ordinary_at (subfield_generated k {},k) I
      (hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta)
      (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                   (hecke_local_residue O HA kf pl theta))
      (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2) lam`
  ASSUME_TAC THENL
   [MP_TAC(SPECL
       [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
         `theta:A->K`; `mb:num`; `w:num->A`; `Ttl:num->A`;
         `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
         `M:num`; `S:num->bool`; `lam:num`]
      HECKE_LOCAL_ALGEBRA_DATUM_STRICT_ORDINARY_AT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_LOCAL_CONDITIONS = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    mb (w:num->A) (Ttl:num->A) (rbar:(Q->Q)->K^2^2) M S lam (cc:Q->Q).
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
        FINITE S /\ lam IN S /\ (!q. prime q /\ q divides M ==> q IN S) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group kf) rbar /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group kf) rbar /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          kf rbar /\
        cc IN group_carrier
                (galois_group(subfield_generated k {},k) I) /\
        group_mul (galois_group(subfield_generated k {},k) I) cc cc =
        group_id (galois_group(subfield_generated k {},k) I) /\
        ring_matrix_det kf (rbar cc) = ring_neg kf (ring_1 kf) /\
        prime lam /\ ~(lam = 2) /\ ~(lam EXP 2 divides M) /\
        lam divides M /\
        ~galois_rep_flat_at (subfield_generated k {},k) I
          kf {ring_0 kf} rbar lam /\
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
                              (subfield_generated k {},k) I a rho q) /\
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
                        (subfield_generated k {},k) I a j rho lam)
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
                              (hecke_local_algebra O HA kf pl theta)) rT q) /\
                 galois_rep_det_cyclotomic
                   (subfield_generated k {},k) I
                   (hecke_local_algebra O HA kf pl theta)
                   (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                (hecke_local_residue O HA kf pl theta))
                   rT lam /\
                 (!q. prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
                      ~(q = lam)
                      ==> galois_rep_unipotent_on_inertia_at
                            (subfield_generated k {},k) I
                            (hecke_local_algebra O HA kf pl theta) rT q) /\
                 galois_rep_strict_ordinary_at
                   (subfield_generated k {},k) I
                   (hecke_local_algebra O HA kf pl theta)
                   (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                (hecke_local_residue O HA kf pl theta))
                   rT lam /\
                 galois_rep_strict_ordinary_condition
                   (subfield_generated k {},k) I
                   (hecke_local_algebra O HA kf pl theta)
                   (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                (hecke_local_residue O HA kf pl theta))
                   rT lam S /\
                 (!q. prime q /\ ~(q divides M) /\ ~(q = lam)
                      ==> ?t. t IN ring_carrier
                                     (hecke_local_algebra O HA kf pl theta) /\
                              !v m f.
                                valuation_lies_over k (v,m) q /\
                                is_frobenius_at
                                  (subfield_generated k {},k) I
                                  (v,m) q f
                                ==> ring_matrix_trace
                                      (hecke_local_algebra O HA kf pl theta)
                                      (rT f) = t /\
                                    ring_matrix_det
                                      (hecke_local_algebra O HA kf pl theta)
                                      (rT f) =
                                    ring_of_num
                                      (hecke_local_algebra O HA kf pl theta)
                                      q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
       `theta:A->K`; `mb:num`; `w:num->A`; `Ttl:num->A`;
       `rbar:(Q->Q)->K^2^2`; `M:num`; `S:num->bool`; `lam:num`;
       `cc:Q->Q`] HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
     `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2` THEN
  ASM_REWRITE_TAC[] THEN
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
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:Q->Q),
      general_linear_group (hecke_local_algebra (O:B ring) (HA:A ring)
                              (kf:K ring) pl theta))
     (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
  ASM_REWRITE_TAC[galois_rep_strict_ordinary_condition] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL
       [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
         `theta:A->K`; `mb:num`; `w:num->A`; `Ttl:num->A`;
         `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
         `M:num`; `S:num->bool`; `lam:num`]
      HECKE_LOCAL_ALGEBRA_DATUM_UNIPOTENT_ON_INERTIA_AT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "galois_rep_unramified_at")) (concl th) &&
      is_forall(concl th))) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:Q ring`;
      `hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
      `ring_kernel
         (hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta,kf)
         (hecke_local_residue O HA kf pl theta)`;
      `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
      `lam:num`; `q:num`] GALOIS_REP_FROBENIUS_TRACE_DET_UNRAMIFIED) THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING; RESIDUE_MAP_MAXIMAL_IDEAL;
                  MAXIMAL_IMP_PROPER_IDEAL]]);;
