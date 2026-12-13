(* ========================================================================= *)
(* The level of a residually modular elliptic curve with good reduction at   *)
(* p can be taken prime to p.                                                *)
(*                                                                           *)
(* ML_ATP_GOOD_LEVEL: in the setting of FLT/ml_frame_resrep.ml (k an         *)
(* algebraically closed field of characteristic 0, Galois over its prime     *)
(* subfield; a semistable integral model with nonzero discriminant; an odd   *)
(* prime p with irreducible p-torsion), let the model be good at p and       *)
(* residually modular of a level M that p^2 does not divide. Unless p        *)
(* divides both M and one of a_p - 1, a_p + 1, the curve is residually       *)
(* modular of a level M' dividing M that is prime to p.                      *)
(*                                                                           *)
(* Two statements that are proved elsewhere enter through the theorems that  *)
(* rest on them:                                                             *)
(*  - the statement on the newforms whose level a prime divides exactly      *)
(*    once (a representation over a finite extension of O with the           *)
(*    Frobenius traces of the newform and, at a place over that prime, a     *)
(*    stable line with unramified quotient on which the Frobenius elements   *)
(*    act by the coefficient at the prime), through                          *)
(*    ML_NEWFORM_MULT_LINE_RESIDUAL;                                         *)
(*  - the Galois representations of the eigenforms of weight two, through    *)
(*    the theorems of FLT/ml_frame_resrep.ml.                                *)
(*                                                                           *)
(* The proof. If p does not divide M, take M' = M. Otherwise the clause of   *)
(* the statement says that p divides neither a_p - 1 nor a_p + 1. Let f0 be  *)
(* the newform of ML_NEWFORM_RM_ALL, of level M0 dividing M, congruent to    *)
(* the curve at all good primes not dividing M0 p. If p divided M0 (exactly  *)
(* once, as p^2 does not divide M), the base change of the p-torsion to the  *)
(* residue field of the ring O of ML_RESREP_EIGENFORM_ADIC for f0 would be   *)
(* an absolutely irreducible residual representation with the Frobenius      *)
(* traces of f0 (ML_RESREP_EC_RESIDUAL, ML_RESREP_CONGRUENCE_HOM). By        *)
(* ML_NEWFORM_MULT_LINE_RESIDUAL of FLT/ml_p_split.ml (for a newform         *)
(* whose level is divisible by p exactly once,                               *)
(* every such residual representation has a line stable under the            *)
(* decomposition group at p, with the inertia trivial on the quotient and    *)
(* the Frobenius elements acting there by a_p(f0) = 1 or -1) the p-torsion   *)
(* would have such a line, and by ML_ATP_GOOD of FLT/ml_p_ecfrob.ml          *)
(* (for a curve that is good at p such a line of the p-torsion forces        *)
(* a_p = 1 or -1 modulo p) p would divide a_p - 1 or a_p + 1. So p does not  *)
(* divide M0, and M' = M0. No conjugation of the line is needed: the         *)
(* statement on the newform is applied to the p-torsion itself.              *)
(*                                                                           *)
(* Loading. Six needs lines, in this order:                                  *)
(*   FLT/ml_p_split.ml       ML_NEWFORM_MULT_LINE_RESIDUAL (its closure      *)
(*                                has nearly all that this file cites)       *)
(*   FLT/ml_frame_resrep.ml  ML_NEWFORM_RM_ALL (and                          *)
(*                                ML_RESREP_EIGENFORM_ADIC with the other    *)
(*                                theorems named above)                      *)
(*   FLT/ml_p_ecfrob.ml      ML_ATP_GOOD                                     *)
(*   FLT/ml_p_points.ml      (no name any more)                              *)
(*   FLT/ml_inputs.ml        (no name any more)                              *)
(*   FLT/artinlocal.ml       the constant residue_map                        *)
(* (the last three lines add no file: the lines before them bring them).     *)
(* type_invention_error is                                                   *)
(* switched off before every needs line and put back after the last one.     *)
(* For its own text the file calls prioritize_int, _complex, _num, _real     *)
(* (real on top) with type_invention_error on, and restores the interface    *)
(* and the flag at the end.                                                  *)
(* ========================================================================= *)

let ml_frame_atpgood_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_p_split.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_resrep.ml";;
type_invention_error := false;;
needs "FLT/ml_p_ecfrob.ml";;
type_invention_error := false;;
needs "FLT/ml_p_points.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
type_invention_error := false;;
needs "FLT/artinlocal.ml";;
type_invention_error := ml_frame_atpgood_saved_tie;;

let ml_frame_atpgood_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The theorem. The statement on newforms at a prime that divides the level  *)
(* exactly once is used through ML_NEWFORM_MULT_LINE_RESIDUAL, the Galois    *)
(* representations of eigenforms over k through the theorems of              *)
(* FLT/ml_frame_resrep.ml.                                                   *)
(* ------------------------------------------------------------------------- *)

let ML_ATP_GOOD_LEVEL = prove
 (`!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) M.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
       ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ec_semistable_model
       (A1,A2,A3,A4,A6) /\ ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
       ec_good_prime_for (A1,A2,A3,A4,A6) p /\ ~(M = 0) /\
       ec_residually_modular_of_level (A1,A2,A3,A4,A6) p (M) /\
     ~(p EXP 2 divides M) /\ ~(ec_good_prime_for (A1,A2,A3,A4,A6) p /\
       ((&p:int) divides (ec_ap (A1,A2,A3,A4,A6) p - &1) \/ (&p:int)
       divides (ec_ap (A1,A2,A3,A4,A6) p + &1)) /\ p divides M)
     ==> ?M'. M' divides M /\ ~(p divides M') /\
       ec_residually_modular_of_level (A1,A2,A3,A4,A6) p (M')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(p:num) divides M` THENL
   [ALL_TAC;
    EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `M:num`] ML_NEWFORM_RM_ALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num`
   (X_CHOOSE_THEN `f0:complex->complex`
    (X_CHOOSE_THEN `mi:complex->bool` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `M0:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a ==> b) /\ a ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[ec_residually_modular_of_level] THEN
    MAP_EVERY EXISTS_TAC [`f0:complex->complex`; `mi:complex->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  (* now p divides M0, exactly once *)
  SUBGOAL_THEN `~(p EXP 2 divides M0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(p EXP 2 divides M)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(M0 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides M` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ec_good_prime_for]) THEN
  (* the ring O of f0, its residue field and the p-torsion over it *)
  MP_TAC(ISPECL
   [`k:A ring`; `M0:num`; `f0:complex->complex`; `mi:complex->bool`;
    `p:num`] ML_RESREP_EIGENFORM_ADIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:complex->bool`
   (X_CHOOSE_THEN `O:(num->num->complex->bool) ring`
    (X_CHOOSE_THEN `j:(num->num->complex->bool)->bool`
     (X_CHOOSE_THEN `iota:complex->num->num->complex->bool`
      (X_CHOOSE_THEN `rho:(A->A)->(num->num->complex->bool)^2^2`
        STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`]
   ML_RESREP_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `O:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`; `s0:complex->bool`;
    `iota:complex->num->num->complex->bool`;
    `rho:(A->A)->(num->num->complex->bool)^2^2`;
    `qcoefficient (&1) (f0:complex->complex)`; `M0:num`; `p:num`]
   ML_RESREP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `quotient_ring (O:(num->num->complex->bool) ring) j`;
    `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] ML_RESREP_EC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  (* the congruence in the residue field, at every good l not dividing M0 p *)
  SUBGOAL_THEN
   `!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
        ~(l divides M0) /\ ~(l = p)
        ==> ring_coset (O:(num->num->complex->bool) ring) j
              ((iota:complex->num->num->complex->bool)
                 (qcoefficient (&1) (f0:complex->complex) l)) =
            ring_of_int (quotient_ring O j) (ec_ap (A1,A2,A3,A4,A6) l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring (O:(num->num->complex->bool) ring) j`;
      `s0:complex->bool`;
      `\x:complex. ring_coset (O:(num->num->complex->bool) ring) j
                     ((iota:complex->num->num->complex->bool) x)`;
      `mi:complex->bool`; `qcoefficient (&1) (f0:complex->complex) l`;
      `ec_ap (A1,A2,A3,A4,A6) l`] ML_RESREP_CONGRUENCE_HOM) THEN
    ASM_SIMP_TAC[] THEN
    TRY(DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  (* a place over p and a Frobenius element there *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`] SER_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_TAC `m:A->bool`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `frb:A->A`) THEN
  (* the quotient map of O is a residue map *)
  SUBGOAL_THEN `local_ring (O:(num->num->complex->bool) ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (O:(num->num->complex->bool) ring)` THEN
    SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (O:(num->num->complex->bool) ring) j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `residue_map (O:(num->num->complex->bool) ring,quotient_ring O j)
                (ring_coset O j)`
  ASSUME_TAC THENL
   [REWRITE_TAC[residue_map] THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; RING_KERNEL_RING_COSET] THEN
    MP_TAC(ISPECL
     [`O:(num->num->complex->bool) ring`;
      `j:(num->num->complex->bool)->bool`]
     LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the traces of the p-torsion over the residue field are those of f0 *)
  SUBGOAL_THEN
   `!q v' m' sg.
        prime q /\ ~(q divides M0) /\
        ~(q IN {d:num | d divides M0} UNION {p} UNION
               {d:num | (&d:int) divides
                        ec_disc(integer_ring,A1,A2,A3,A4,A6)}) /\
        valuation_lies_over (k:A ring) (v',m') q /\
        is_frobenius_at (subfield_generated k {},k) I (v',m') q sg
        ==> ring_matrix_trace
              (quotient_ring (O:(num->num->complex->bool) ring) j)
              (ring_matrix_map (ring_of_int (quotient_ring O j))
                (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p (P,Q) sg)) =
            ring_coset O j
              ((iota:complex->num->num->complex->bool)
                 (qcoefficient (&1) (f0:complex->complex) q)) /\
            ring_matrix_det (quotient_ring O j)
              (ring_matrix_map (ring_of_int (quotient_ring O j))
                (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p (P,Q) sg)) =
            ring_of_num (quotient_ring O j) q`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_SING; IN_ELIM_THM; DE_MORGAN_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_good_prime_for (A1,A2,A3,A4,A6) q` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ec_good_prime_for]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`q:num`; `v':A->bool`; `m':A->bool`; `sg:A->A`] o
     check (fun th -> is_forall(concl th) && can (find_term (fun u ->
       is_const u && fst(dest_const u) = "ec_galois_rep")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the line of the residual form of G3, for the p-torsion itself *)
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `M0:num`; `f0:complex->complex`; `p:num`;
    `{d:num | d divides M0} UNION {p} UNION
     {d:num | (&d:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)}`;
    `O:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`;
    `iota:complex->num->num->complex->bool`;
    `quotient_ring (O:(num->num->complex->bool) ring) j`;
    `ring_coset (O:(num->num->complex->bool) ring) j`;
    `v:A->bool`; `m:A->bool`;
    `\t:A->A. ring_matrix_map
        (ring_of_int (quotient_ring (O:(num->num->complex->bool) ring) j))
        (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) p (P,Q) t)`]
   ML_NEWFORM_MULT_LINE_RESIDUAL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_SING; FINITE_DIVISORS;
                 FINITE_NUM_INT_DIVISORS; IN_UNION; IN_SING; IN_ELIM_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
    EXISTS_TAC `s0:complex->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:((num->num->complex->bool)->bool)^2^2`
   (X_CHOOSE_THEN `ep:(num->num->complex->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(ep:(num->num->complex->bool)->bool) IN
    ring_carrier (quotient_ring (O:(num->num->complex->bool) ring) j) /\
    ring_mul (quotient_ring O j) ep ep = ring_1 (quotient_ring O j)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN (SUBST1_TAC o CONJUNCT2)) THEN
    SIMP_TAC[RING_1; RING_NEG; RING_MUL; RING_MUL_LID; RING_MUL_LNEG;
             RING_MUL_RNEG; RING_NEG_NEG];
    ALL_TAC] THEN
  (* the local statement at p: p divides a_p - 1 or a_p + 1 *)
  UNDISCH_TAC
   `~(ec_good_prime_for (A1,A2,A3,A4,A6) p /\
      ((&p:int) divides (ec_ap (A1,A2,A3,A4,A6) p - &1) \/
       (&p:int) divides (ec_ap (A1,A2,A3,A4,A6) p + &1)) /\
      p divides M)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_ap] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `quotient_ring (O:(num->num->complex->bool) ring) j`;
    `ring_of_int (quotient_ring (O:(num->num->complex->bool) ring) j)`;
    `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`; `v:A->bool`; `m:A->bool`;
    `frb:A->A`; `P0:((num->num->complex->bool)->bool)^2^2`;
    `ep:(num->num->complex->bool)->bool`] ML_ATP_GOOD) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL] THEN
  X_GEN_TAC `x:((num->num->complex->bool)->bool)^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_frame_atpgood_saved_interface;;
type_invention_error := ml_frame_atpgood_saved_tie;;
