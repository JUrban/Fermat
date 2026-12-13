(* ========================================================================= *)
(* Points of a local finite torsion-free algebra over a complete DVR with    *)
(* one common conductor. The file needs Library/pidmodules.ml and            *)
(* FLT/dvrpoints.ml.                                                         *)
(*                                                                           *)
(* ISLOCALRING_EXISTS_FIN_POINTS_DVR_IINF_KER_EQ_BOT: O is a DVR with a      *)
(* residue map onto a finite field, adically complete at its kernel and of   *)
(* characteristic 0; R is local and reduced, a finite O-algebra on which     *)
(* the nonzero elements of O are not zero divisors. Then there are finitely  *)
(* many local O-algebra points chi_i : R -> A_i into complete DVRs A_i with  *)
(* finite residue fields and characteristic 0, finite over O; the points     *)
(* are jointly injective, and for one nonzero a in O every tuple of the      *)
(* products a * y_i (y_i in A_i) is the tuple of images of one element of R. *)
(*                                                                           *)
(* Route: a free O-basis of R (finite and torsion-free over a PID); the      *)
(* points of FREE_REDUCED_COMPLETE_DVR_POINTS with fraction and separator    *)
(* data (local extended copies of MINIMAL_PRIME_COMPLETE_DVR_POINT and       *)
(* FREE_REDUCED_COMPLETE_DVR_POINTS of FLT/dvrpoints.ml); one denominator    *)
(* per point (local copy of FINITELY_GENERATED_TORSION_QUOTIENT_ANNIHILATOR  *)
(* of FLT/hondamodules.ml); slots from the separators and divisibility in    *)
(* integral extensions; assembly by induction on the number of points.       *)
(* All helpers are local lets of the theorem.                                *)
(* ========================================================================= *)

needs "Library/pidmodules.ml";;
needs "FLT/dvrpoints.ml";;

let ISLOCALRING_EXISTS_FIN_POINTS_DVR_IINF_KER_EQ_BOT =
  let HQG_FREE_BASIS = prove
   (`!(O:B ring) (R:X ring) (hR:B->X).
          DVR O /\ finite_algebra (O,R) hR /\
          (!c x. c IN ring_carrier O /\ x IN ring_carrier R /\
                 ring_mul R (hR c) x = ring_0 R
                 ==> c = ring_0 O \/ x = ring_0 R)
          ==> ?r w. free_basis (O,R) hR r w`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tf"))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [finite_algebra]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
    SUBGOAL_THEN
     `module_torsion (O:B ring) (algebra_module (O,R) (hR:B->X)) =
      {group_id (FST (algebra_module (O,R) hR))}`
    ASSUME_TAC THENL
     [REWRITE_TAC[algebra_module; module_torsion; FST; RING_ADDITIVE_GROUP] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `x:X` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)) THEN
        REMOVE_THEN "tf" (MP_TAC o SPECL [`a:B`; `x:X`]) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
        EXISTS_TAC `ring_1 (O:B ring)` THEN REWRITE_TAC[RING_1] THEN
        CONJ_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
          SIMP_TAC[integral_domain];
          MATCH_MP_TAC RING_MUL_RZERO THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[RING_1]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `FST(algebra_module (O,R) (hR:B->X))`;
                   `SND(algebra_module (O,R) (hR:B->X))`]
      PID_TORSION_FREE_FREE) THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `b:X->bool` THEN STRIP_TAC
      THEN
    EXISTS_TAC `CARD(b:X->bool)` THEN MATCH_MP_TAC FREE_BASIS_MODULE_BASIS THEN
    ASM_REWRITE_TAC[]) in
  let HQG_INTEGRAL_DIVIDES = prove
   (`!(r:A ring) (s:B ring) (f:A->B) (y:B).
          ring_monomorphism(r,s) f /\ integral_domain s /\
          integral_element (r,s) f y /\ ~(y = ring_0 s)
          ==> ?c e. c IN ring_carrier r /\ ~(c = ring_0 r) /\
                    e IN ring_carrier s /\ ring_mul s y e = f c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [integral_domain]) THEN
    UNDISCH_TAC `integral_element (r,s) (f:A->B) y` THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_ALT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    SUBGOAL_THEN `!i. (f:A->B)((c:num->A) i) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_CASES_TAC `n = 0` THENL
     [UNDISCH_TAC `ring_sum s (0..n)
        (\i. ring_mul s ((f:A->B)(c i)) (ring_pow s y i)) = ring_0 s` THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_POW; ring_pow;
                   RING_MUL_RID] THEN
      UNDISCH_TAC `(c:num->A) n = ring_1 r` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o MATCH_MP
     (MESON[num_CASES; ADD1] `!n. ~(n = 0) ==> ?m. n = m + 1`)) THEN
    SUBGOAL_THEN
     `ring_sum s (0..m+1) (\i. ring_mul s ((f:A->B)(c i)) (ring_pow s y i)) =
      ring_add s (f(c 0))
        (ring_mul s y (ring_sum s (0..m)
           (\i. ring_mul s (f(c(i+1))) (ring_pow s y i))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`s:B ring`;
        `\i. ring_mul s ((f:A->B)((c:num->A) i)) (ring_pow s y i)`;
        `0`; `m + 1`] RING_SUM_CLAUSES_LEFT) THEN
      REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; ring_pow; RING_MUL_RID] THEN
      AP_TERM_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
      MP_TAC(ISPECL [`1`; `s:B ring`;
        `\i. ring_mul s ((f:A->B)(c i)) (ring_pow s y i)`; `0`; `m:num`]
        RING_SUM_OFFSET) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`s:B ring`;
        `\i. ring_mul s ((f:A->B)(c(i+1))) (ring_pow s y i)`; `y:B`; `0..m`]
        RING_SUM_LMUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN REWRITE_TAC[GSYM ADD1; ring_pow] THEN
      MATCH_MP_TAC(RING_RULE
       `!r (a:B) b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                      x IN ring_carrier r
                      ==> ring_mul r a (ring_mul r x b) =
                          ring_mul r x (ring_mul r a b)`) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    ABBREV_TAC `S = ring_sum s (0..m)
           (\i. ring_mul s ((f:A->B)(c(i+1))) (ring_pow s y i))` THEN
    SUBGOAL_THEN `ring_add s ((f:A->B)(c 0)) (ring_mul s y S) = ring_0 s`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(S:B) IN ring_carrier s` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    ASM_CASES_TAC `(c:num->A) 0 = ring_0 r` THENL
     [FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ARITH_RULE `m < m + 1`)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXISTS_TAC `\i. (c:num->A)(i + 1)` THEN BETA_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul s y (S:B) = ring_0 s` MP_TAC THENL
       [UNDISCH_TAC `ring_add s ((f:A->B)(c 0)) (ring_mul s y S) = ring_0 s`
         THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
        ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL];
        ASM_SMT_TAC[]];
      MAP_EVERY EXISTS_TAC [`(c:num->A) 0`; `ring_neg s (S:B)`] THEN
      ASM_SIMP_TAC[RING_NEG] THEN
      MATCH_MP_TAC(RING_RULE
       `!r (a:B) b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                      x IN ring_carrier r /\
                      ring_add r a (ring_mul r x b) = ring_0 r
                      ==> ring_mul r x (ring_neg r b) = a`) THEN
      ASM_REWRITE_TAC[]]) in
  let HQG_POINT_FRACTION = prove
   (`!(O:B ring) (k:K ring) (pl:B->K) (R:X ring) (hR:B->X) n w p.
          residue_map (O,k) pl /\ DVR O /\
          adically_complete O (ring_kernel (O,k) pl) /\
          FINITE(ring_carrier k) /\ ring_char O = 0 /\
          ring_homomorphism(O,R) hR /\ free_basis (O,R) hR n w /\
          minimal_prime_ideal R p
          ==> ?(A:((X->bool)#(X->bool)->bool) ring) hA chi.
                (!y. y IN ring_carrier A
                     ==> ?c x. c IN ring_carrier O /\ ~(c = ring_0 O) /\
                               x IN ring_carrier R /\
                               chi x = ring_mul A (hA c) y) /\
                ring_monomorphism(O,A) hA /\
                DVR A /\
                (?M. maximal_ideal A M /\ adically_complete A M /\
                     FINITE(ring_carrier(quotient_ring A M))) /\
                ring_char A = 0 /\
                ring_homomorphism(O,A) hA /\ finite_algebra (O,A) hA /\
                (!c. c IN ring_carrier O /\ ring_unit A (hA c)
                     ==> ring_unit O c) /\
                ring_homomorphism(R,A) chi /\
                (!c. c IN ring_carrier O ==> chi(hR c) = hA c) /\
                (!x. x IN ring_carrier R ==> (chi x = ring_0 A <=> x IN p))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `integral_domain (O:B ring) /\ noetherian_ring O /\
      maximal_ideal O (ring_kernel (O,k) (pl:B->K)) /\
      integral_extension (O,R) (hR:B->X) /\ noetherian_ring R /\
      prime_ideal R (p:X->bool) /\ ring_ideal R p`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
      ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN; PID_IMP_NOETHERIAN_RING;
                   RESIDUE_MAP_MAXIMAL_IDEAL] THEN
      SUBGOAL_THEN `finite_algebra (O,R) (hR:B->X)` ASSUME_TAC THENL
       [MATCH_MP_TAC FREE_BASIS_FINITE_ALGEBRA THEN
        MAP_EVERY EXISTS_TAC [`n:num`; `w:num->X`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION] THEN
      UNDISCH_TAC `minimal_prime_ideal R (p:X->bool)` THEN
      SIMP_TAC[minimal_prime_ideal; PRIME_IMP_RING_IDEAL] THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`O:B ring`; `R:X ring`; `hR:B->X`]
        NOETHERIAN_FINITE_TYPE_ALGEBRA) THEN
      ASM_SIMP_TAC[FINITE_IMP_FINITE_TYPE_ALGEBRA; PID_IMP_NOETHERIAN_RING];
      ALL_TAC] THEN
    ABBREV_TAC `D = quotient_ring (R:X ring) p` THEN
    ABBREV_TAC `Fd = fraction_ring (D:(X->bool) ring)` THEN
    ABBREV_TAC `jD = ring_fractionate (D:(X->bool) ring)
                       {d | ring_regular D d}` THEN
    SUBGOAL_THEN
     `field (Fd:((X->bool)#(X->bool)->bool) ring) /\
      ring_monomorphism (D,Fd) (jD:(X->bool)->(X->bool)#(X->bool)->bool) /\
      ring_homomorphism (R,D) (ring_coset R (p:X->bool)) /\
      ring_0 D = p`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Fd"; "jD"] THEN
      REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE; FRACTION_FIELD] THEN
      EXPAND_TAC "D" THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING; QUOTIENT_RING_0] THEN
      ASM_SMT_TAC[RING_EPIMORPHISM_RING_COSET; ring_epimorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_monomorphism (O,Fd)
        (((jD:(X->bool)->(X->bool)#(X->bool)->bool) o ring_coset R p) o
         (hR:B->X))`
    ASSUME_TAC THENL
     [REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `R:X ring` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `D:(X->bool) ring` THEN
        ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      X_GEN_TAC `c:B` THEN REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`O:B ring`; `R:X ring`; `hR:B->X`; `n:num`;
        `w:num->X`; `p:X->bool`] FREE_BASIS_MINIMAL_PRIME_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(hR:B->X) c IN ring_carrier R` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_coset R p ((hR:B->X) c) = ring_0 D` MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT] o
          check (fun th -> rator(concl th) =
            `ring_monomorphism (D,Fd):((X->bool)->(X->bool)#(X->bool)->bool)
                                      ->bool`)) THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SIMP_TAC[RING_COSET_EQ_IDEAL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `fraction_ring (O:B ring)`;
                   `ring_fractionate (O:B ring) {a | ring_regular O a}`;
                   `Fd:((X->bool)#(X->bool)->bool) ring`;
                   `((jD:(X->bool)->(X->bool)#(X->bool)->bool) o
                     ring_coset R p) o (hR:B->X)`]
      FRACTION_FIELD_MAP) THEN
    ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    ABBREV_TAC
     `h = fraction_field_map (O,fraction_ring O)
            (ring_fractionate (O:B ring) {a | ring_regular O a}) Fd
            (((jD:(X->bool)->(X->bool)#(X->bool)->bool) o
              ring_coset R p) o (hR:B->X))` THEN
    REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `field (fraction_ring (O:B ring)) /\
      ring_homomorphism (O,fraction_ring O)
        (ring_fractionate (O:B ring) {a | ring_regular O a}) /\
      field_extension (fraction_ring O,Fd)
        (h:(B#B->bool)->(X->bool)#(X->bool)->bool) /\
      ring_char (fraction_ring (O:B ring)) = 0`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FRACTION_FIELD; field_extension] THEN
      MP_TAC(ISPEC `O:B ring` RING_MONOMORPHISM_FRACTIONATE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP
        RING_MONOMORPHISM_IMP_HOMOMORPHISM th] THEN
        ASSUME_TAC(MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE th)) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier R
          ==> integral_element (O,Fd)
                ((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
                 ring_fractionate O {a | ring_regular O a})
                ((jD:(X->bool)->(X->bool)#(X->bool)->bool)
                   (ring_coset R p x))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`O:B ring`; `R:X ring`;
                     `Fd:((X->bool)#(X->bool)->bool) ring`; `hR:B->X`;
                     `(jD:(X->bool)->(X->bool)#(X->bool)->bool) o
                      ring_coset R p`; `x:X`]
        INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `D:(X->bool) ring` THEN
          ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
          ASM_SMT_TAC[integral_extension]];
        ALL_TAC] THEN
      REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_EQ_MAP THEN ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    ABBREV_TAC
     `b = IMAGE (\i. (jD:(X->bool)->(X->bool)#(X->bool)->bool)
                       (ring_coset R p ((w:num->X) i))) {i | i < n}` THEN
    MP_TAC(ISPECL [`h:(B#B->bool)->(X->bool)#(X->bool)->bool`;
                   `fraction_ring (O:B ring)`;
                   `Fd:((X->bool)#(X->bool)->bool) ring`;
                   `b:((X->bool)#(X->bool)->bool)->bool`]
      FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "b" THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC INTEGRAL_FRACTION_RING_ALGEBRAIC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[FREE_BASIS_IN_CARRIER];
      ALL_TAC] THEN
    ABBREV_TAC
     `L = subring_generated (Fd:((X->bool)#(X->bool)->bool) ring)
            (IMAGE (h:(B#B->bool)->(X->bool)#(X->bool)->bool)
                   (ring_carrier(fraction_ring O)) UNION b)` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_TAC `g:num->(X->bool)#(X->bool)->bool` o
      MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
    SUBGOAL_THEN
     `field_extension (fraction_ring (O:B ring),L)
        (h:(B#B->bool)->(X->bool)#(X->bool)->bool) /\
      ~(ring_of_num (fraction_ring (O:B ring))
          (extension_degree (fraction_ring O,L)
             (h:(B#B->bool)->(X->bool)#(X->bool)->bool)) =
        ring_0 (fraction_ring O))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [ASM_SMT_TAC[finite_extension]; DISCH_TAC] THEN
      UNDISCH_TAC `ring_char (fraction_ring (O:B ring)) = 0` THEN
      SIMP_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(K ALL_TAC) THEN
      ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `L:((X->bool)#(X->bool)->bool) ring`;
                   `h:(B#B->bool)->(X->bool)#(X->bool)->bool`;
                   `extension_degree (fraction_ring (O:B ring),L)
                      (h:(B#B->bool)->(X->bool)#(X->bool)->bool)`;
                   `g:num->(X->bool)#(X->bool)->bool`;
                   `ring_kernel (O,k) (pl:B->K)`]
      COMPLETE_DVR_INTEGRAL_CLOSURE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `A = subring_generated (L:((X->bool)#(X->bool)->bool) ring)
            {x | integral_element (O,L)
                   ((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
                    ring_fractionate O {a | ring_regular O a}) x}` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_TAC `wA:num->(X->bool)#(X->bool)->bool`)
      (X_CHOOSE_THEN `M:((X->bool)#(X->bool)->bool)->bool`
         STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `ring_homomorphism (O,L)
        ((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
         ring_fractionate O {a | ring_regular O a})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring (O:B ring)` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier A =
        {x | integral_element (O,L)
               ((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
                ring_fractionate O {a | ring_regular O a}) x} /\
      ring_0 A = ring_0 Fd /\
      ring_carrier L subring_of (Fd:((X->bool)#(X->bool)->bool) ring) /\
      ring_mul L = ring_mul Fd /\
      (!y. y IN ring_carrier (fraction_ring (O:B ring))
           ==> (h:(B#B->bool)->(X->bool)#(X->bool)->bool) y IN ring_carrier L)
             /\
      (!i. i < n
           ==> (jD:(X->bool)->(X->bool)#(X->bool)->bool)
                 (ring_coset R p ((w:num->X) i)) IN ring_carrier L)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "A" THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
        MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXPAND_TAC ["A"; "L"] THEN
      REWRITE_TAC[SUBRING_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN REWRITE_TAC[IN_UNION] THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                        RING_HOMOMORPHISM_IN_CARRIER];
          DISJ1_TAC THEN ASM SET_TAC[]];
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `D:(X->bool) ring` THEN
          CONJ_TAC THENL
           [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `R:X ring` THEN ASM_SMT_TAC[FREE_BASIS_IN_CARRIER];
          DISJ2_TAC THEN EXPAND_TAC "b" THEN REWRITE_TAC[IN_IMAGE] THEN
          EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[IN_ELIM_THM]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_monomorphism (O,A)
        ((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
         ring_fractionate O {a | ring_regular O a})`
    ASSUME_TAC THENL
     [REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
       [EXPAND_TAC "A" THEN
        MP_TAC(ISPECL [`O:B ring`; `L:((X->bool)#(X->bool)->bool) ring`;
          `{x | integral_element (O,L)
                 ((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
                  ring_fractionate O {a | ring_regular O a}) x}`;
          `(h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
           ring_fractionate O {a | ring_regular O a}`]
          RING_HOMOMORPHISM_INTO_SUBRING_EQ) THEN
        ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `c:B` THEN REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      UNDISCH_TAC
       `(h:(B#B->bool)->(X->bool)#(X->bool)->bool)
          (ring_fractionate O {a | ring_regular O a} c) = ring_0 Fd` THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT] o
        check (fun th -> rator(concl th) =
          `ring_monomorphism (O,Fd):(B->(X->bool)#(X->bool)->bool)->bool`)) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_algebra (O,A)
        ((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
         ring_fractionate O {a | ring_regular O a}) /\
      ring_homomorphism (O,A)
        ((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
         ring_fractionate O {a | ring_regular O a})`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
                      DISCH_TAC] THEN
      MATCH_MP_TAC FREE_BASIS_FINITE_ALGEBRA THEN
      MAP_EVERY EXISTS_TAC
       [`extension_degree (fraction_ring (O:B ring),L)
           (h:(B#B->bool)->(X->bool)#(X->bool)->bool)`;
        `wA:num->(X->bool)#(X->bool)->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN ring_carrier O
          ==> (ring_unit A (((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
                             ring_fractionate O {a | ring_regular O a}) c) <=>
               ring_unit O c)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL
       [`O:B ring`; `A:((X->bool)#(X->bool)->bool) ring`;
        `(h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
         ring_fractionate (O:B ring) {a | ring_regular O a}`]
        INTEGRAL_EXTENSION_UNIT) THEN
      ASM_SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`A:((X->bool)#(X->bool)->bool) ring`;
      `(h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
       ring_fractionate (O:B ring) {a | ring_regular O a}`;
      `(jD:(X->bool)->(X->bool)#(X->bool)->bool) o ring_coset (R:X ring) p`]
        THEN
    CONJ_TAC THENL
     [
        X_GEN_TAC `y:(X->bool)#(X->bool)->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:(X->bool)#(X->bool)->bool) IN ring_carrier L /\
                        y IN ring_carrier Fd` STRIP_ASSUME_TAC THENL
           [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
             [UNDISCH_TAC `(y:(X->bool)#(X->bool)->bool) IN ring_carrier A` THEN
              ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[integral_element];
              ASM_SMT_TAC[subring_of; SUBSET]];
            ALL_TAC] THEN
        SUBGOAL_THEN `integral_domain (D:(X->bool) ring) /\
                        ring_homomorphism (D,Fd)
                          (jD:(X->bool)->(X->bool)#(X->bool)->bool)`
          STRIP_ASSUME_TAC THENL
           [CONJ_TAC THENL
             [EXPAND_TAC "D" THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING];
              ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
            ALL_TAC] THEN
        MP_TAC(ISPECL [`D:(X->bool) ring`; `y:(X->bool)#(X->bool)->bool`]
            INTEGRAL_FRACTION_RING_DENOMINATOR) THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN `a:X->bool` (X_CHOOSE_THEN `b:X->bool`
            STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN `(b:X->bool) IN ring_carrier D /\ ~(b = ring_0 D)`
          STRIP_ASSUME_TAC THENL
           [UNDISCH_TAC `ring_regular D (b:X->bool)` THEN
            REWRITE_TAC[ring_regular; ring_zerodivisor] THEN
            ASM_SMT_TAC[RING_1; RING_MUL_LZERO; integral_domain];
            ALL_TAC] THEN
        SUBGOAL_THEN `?x0:X. x0 IN ring_carrier R /\ ring_coset R p x0 = b`
          STRIP_ASSUME_TAC THENL
           [MP_TAC(ISPECL [`R:X ring`; `p:X->bool`] RING_EPIMORPHISM_RING_COSET)
             THEN
            ASM_REWRITE_TAC[ring_epimorphism] THEN
            REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
            ALL_TAC] THEN
        SUBGOAL_THEN `ring_monomorphism (O,D) (ring_coset R p o (hR:B->X))`
          ASSUME_TAC THENL
           [REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
             [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `R:X ring`
               THEN
              ASM_REWRITE_TAC[];
              X_GEN_TAC `c:B` THEN REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
              FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT] o
                check (fun th -> rator(concl th) =
                  `ring_monomorphism
                    (O,Fd):(B->(X->bool)#(X->bool)->bool)->bool`)) THEN
              DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[o_THM]
                THEN
              ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
            ALL_TAC] THEN
        SUBGOAL_THEN `integral_element (O,D) (ring_coset R p o (hR:B->X)) b`
          ASSUME_TAC THENL
           [UNDISCH_TAC `ring_coset R p (x0:X) = b` THEN
            DISCH_THEN(SUBST1_TAC o SYM) THEN
            MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE THEN
            EXISTS_TAC `R:X ring` THEN ASM_REWRITE_TAC[] THEN
            ASM_SMT_TAC[integral_extension];
            ALL_TAC] THEN
        MP_TAC(ISPECL [`O:B ring`; `D:(X->bool) ring`; `ring_coset R p o
          (hR:B->X)`;
                         `b:X->bool`] HQG_INTEGRAL_DIVIDES) THEN
          ASM_REWRITE_TAC[o_THM] THEN
          DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `e:X->bool`
            STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN `?x1:X. x1 IN ring_carrier R /\ ring_coset R p x1 =
          ring_mul D e a`
          STRIP_ASSUME_TAC THENL
           [MP_TAC(ISPECL [`R:X ring`; `p:X->bool`] RING_EPIMORPHISM_RING_COSET)
             THEN
            ASM_REWRITE_TAC[ring_epimorphism] THEN
            REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[RING_MUL];
            ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`c:B`; `x1:X`] THEN ASM_REWRITE_TAC[o_THM] THEN
        SUBGOAL_THEN `ring_mul A = ring_mul (Fd:((X->bool)#(X->bool)->bool)
          ring)`
          SUBST1_TAC THENL
           [EXPAND_TAC "A" THEN ASM_REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC]
             THEN
        UNDISCH_TAC `ring_mul D b e = ring_coset R p ((hR:B->X) c)` THEN
          DISCH_THEN(ASSUME_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`D:(X->bool) ring`; `Fd:((X->bool)#(X->bool)->bool)
          ring`;
                         `jD:(X->bool)->(X->bool)#(X->bool)->bool`]
            RING_HOMOMORPHISM_MUL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC(RING_RULE
           `!r (u:A) v w z. u IN ring_carrier r /\ v IN ring_carrier r /\
                            w IN ring_carrier r /\ z IN ring_carrier r /\
                            ring_mul r z v = w
                            ==> ring_mul r u w = ring_mul r (ring_mul r v u) z`)
                              THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `M:((X->bool)#(X->bool)->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL
       [`O:B ring`; `k:K ring`; `pl:B->K`;
        `A:((X->bool)#(X->bool)->bool) ring`;
        `(h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
         ring_fractionate (O:B ring) {a | ring_regular O a}`;
        `extension_degree (fraction_ring (O:B ring),L)
           (h:(B#B->bool)->(X->bool)#(X->bool)->bool)`;
        `wA:num->(X->bool)#(X->bool)->bool`;
        `M:((X->bool)#(X->bool)->bool)->bool`]
        FREE_BASIS_QUOTIENT_RING_FINITE) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
      SUBGOAL_THEN `local_ring (A:((X->bool)#(X->bool)->bool) ring)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `DVR (A:((X->bool)#(X->bool)->bool) ring)` THEN
        SIMP_TAC[DVR];
        ALL_TAC] THEN
      UNDISCH_TAC `maximal_ideal (A:((X->bool)#(X->bool)->bool) ring) M` THEN
      ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
      DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `c:B` THEN
      UNDISCH_TAC `residue_map (O,k) (pl:B->K)` THEN
      REWRITE_TAC[residue_map] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
        check (fun th -> rator(concl th) =
          `ring_monomorphism (O:B ring,A:((X->bool)#(X->bool)->bool) ring)`))
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[IMP_CONJ] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism (R,Fd)
        ((jD:(X->bool)->(X->bool)#(X->bool)->bool) o ring_coset R p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `D:(X->bool) ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier R
          ==> (jD:(X->bool)->(X->bool)#(X->bool)->bool) (ring_coset R p x) IN
              ring_carrier L`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `x:X` o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [free_basis] o
        check (fun th -> rator(concl th) =
          `free_basis (O:B ring,R:X ring) (hR:B->X) n`)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->B` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `x:X`)) THEN
      MP_TAC(ISPECL
       [`\i. ring_mul R ((hR:B->X) ((c:num->B) i)) ((w:num->X) i)`;
        `{i:num | i < n}`]
       (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
         `ring_homomorphism (R,Fd)
            ((jD:(X->bool)->(X->bool)#(X->bool)->bool) o ring_coset R p)`)))
      THEN REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `O:B ring` THEN ASM_SIMP_TAC[];
          ASM_SMT_TAC[FREE_BASIS_IN_CARRIER]];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(c:num->B) i IN ring_carrier O /\ (w:num->X) i IN ring_carrier R`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[FREE_BASIS_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`R:X ring`; `Fd:((X->bool)#(X->bool)->bool) ring`;
                     `(jD:(X->bool)->(X->bool)#(X->bool)->bool) o
                      ring_coset R p`] RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[o_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`(hR:B->X) ((c:num->B) i)`; `(w:num->X) i`])
      THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
        GEN_REWRITE_RULE I [subring_of] o check (fun th ->
          concl th = `ring_carrier L subring_of
                      (Fd:((X->bool)#(X->bool)->bool) ring)`)) THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM(MATCH_MP th
        (ASSUME `(c:num->B) i IN ring_carrier O`))]) o check (fun th ->
          is_forall(concl th) &&
          fst(dest_var(fst(dest_forall(concl th)))) = "a")) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `subring_generated Fd (ring_carrier L) =
                  (L:((X->bool)#(X->bool)->bool) ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "L" THEN REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier R
          ==> integral_element (O,L)
                ((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
                 ring_fractionate O {a | ring_regular O a})
                ((jD:(X->bool)->(X->bool)#(X->bool)->bool)
                   (ring_coset R p x))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`O:B ring`; `Fd:((X->bool)#(X->bool)->bool) ring`;
                     `(h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
                      ring_fractionate (O:B ring) {a | ring_regular O a}`;
                     `ring_carrier (L:((X->bool)#(X->bool)->bool) ring)`;
                     `(jD:(X->bool)->(X->bool)#(X->bool)->bool)
                        (ring_coset R p (x:X))`]
        INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `fraction_ring (O:B ring)` THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
          ASM_SMT_TAC[field_extension];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
          X_GEN_TAC `c:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "A" THEN
      MP_TAC(ISPECL [`R:X ring`; `L:((X->bool)#(X->bool)->bool) ring`;
        `{x | integral_element (O,L)
               ((h:(B#B->bool)->(X->bool)#(X->bool)->bool) o
                ring_fractionate O {a | ring_regular O a}) x}`;
        `(jD:(X->bool)->(X->bool)#(X->bool)->bool) o ring_coset R p`]
        RING_HOMOMORPHISM_INTO_SUBRING_EQ) THEN
      ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`(jD:(X->bool)->(X->bool)#(X->bool)->bool) o ring_coset R p`;
        `R:X ring`; `Fd:((X->bool)#(X->bool)->bool) ring`;
        `IMAGE (h:(B#B->bool)->(X->bool)#(X->bool)->bool)
               (ring_carrier(fraction_ring O)) UNION b`]
        RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`R:X ring`; `p:X->bool`; `x:X`] RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> concl th = `ring_0 (D:(X->bool) ring) = p`)) THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT] o
        check (fun th -> rator(concl th) =
          `ring_monomorphism (D,Fd):((X->bool)->(X->bool)#(X->bool)->bool)
                                    ->bool`)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:X ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[]]) in
  let HQG_FREE_POINTS = prove
   (`!(O:B ring) (k:K ring) (pl:B->K) (R:X ring) (hR:B->X) r w.
          residue_map (O,k) pl /\ DVR O /\
          adically_complete O (ring_kernel (O,k) pl) /\
          FINITE(ring_carrier k) /\ ring_char O = 0 /\
          ring_homomorphism(O,R) hR /\ free_basis (O,R) hR r w /\
          radical R {ring_0 R} = {ring_0 R}
          ==> ?n (A:num->((X->bool)#(X->bool)->bool) ring) hA chi.
                (!i. i < n
                     ==> DVR(A i) /\
                         (?M. maximal_ideal (A i) M /\
                              adically_complete (A i) M /\
                              FINITE(ring_carrier(quotient_ring (A i) M))) /\
                         ring_char(A i) = 0 /\
                         ring_homomorphism(O,A i) (hA i) /\
                         finite_algebra (O,A i) (hA i) /\
                         (!c. c IN ring_carrier O /\ ring_unit (A i) (hA i c)
                              ==> ring_unit O c) /\
                         ring_homomorphism(R,A i) (chi i) /\
                         (!c. c IN ring_carrier O ==> chi i (hR c) = hA i c) /\
                         ring_monomorphism(O,A i) (hA i) /\
                         (!y. y IN ring_carrier (A i)
                              ==> ?c x. c IN ring_carrier O /\ ~(c = ring_0 O)
                                /\
                                        x IN ring_carrier R /\
                                        chi i x = ring_mul (A i) (hA i c) y) /\
                         (?s. s IN ring_carrier R /\ ~(chi i s = ring_0 (A i))
                           /\
                              !j. j < n /\ ~(j = i) ==> chi j s = ring_0 (A j)))
                                /\
                (!x. x IN ring_carrier R /\
                     (!i. i < n ==> chi i x = ring_0 (A i))
                     ==> x = ring_0 R)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `noetherian_ring (R:X ring)` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`O:B ring`; `R:X ring`; `hR:B->X`]
        NOETHERIAN_FINITE_TYPE_ALGEBRA) THEN
      CONJ_TAC THENL [ASM_MESON_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
      MATCH_MP_TAC FINITE_IMP_FINITE_TYPE_ALGEBRA THEN
      MATCH_MP_TAC FREE_BASIS_FINITE_ALGEBRA THEN
      MAP_EVERY EXISTS_TAC [`r:num`; `w:num->X`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `trivial_ring (R:X ring)` THENL
     [EXISTS_TAC `0` THEN REWRITE_TAC[LT] THEN
      UNDISCH_TAC `trivial_ring (R:X ring)` THEN
      REWRITE_TAC[TRIVIAL_RING] THEN DISCH_THEN(X_CHOOSE_TAC `a:X`) THEN
      MP_TAC(ISPEC `R:X ring` RING_0) THEN ASM_REWRITE_TAC[IN_SING] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {p:X->bool | minimal_prime_ideal R p}` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `{p:X->bool | minimal_prime_ideal R p} =
        {p | minimal_prime_over R {ring_0 R} p}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; minimal_prime_ideal;
                    minimal_prime_over; SING_SUBSET] THEN
        MESON_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL];
        MATCH_MP_TAC FINITE_MINIMAL_PRIMES_OVER THEN
        ASM_REWRITE_TAC[RING_IDEAL_0]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{p:X->bool | minimal_prime_ideal R p}`;
                   `CARD {p:X->bool | minimal_prime_ideal R p}`]
      HAS_SIZE_INDEX) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN
    ABBREV_TAC `nm = CARD {p:X->bool | minimal_prime_ideal R p}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->X->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!i. i < nm
          ==> ?(A:((X->bool)#(X->bool)->bool) ring) hA chi.
                (!y. y IN ring_carrier A
                     ==> ?c x. c IN ring_carrier O /\ ~(c = ring_0 O) /\
                               x IN ring_carrier R /\
                               chi x = ring_mul A (hA c) y) /\
                ring_monomorphism(O,A) hA /\
                DVR A /\
                (?M. maximal_ideal A M /\ adically_complete A M /\
                     FINITE(ring_carrier(quotient_ring A M))) /\
                ring_char A = 0 /\
                ring_homomorphism(O,A) hA /\ finite_algebra (O,A) hA /\
                (!c. c IN ring_carrier O /\ ring_unit A (hA c)
                     ==> ring_unit O c) /\
                ring_homomorphism(R,A) chi /\
                (!c. c IN ring_carrier O ==> chi((hR:B->X) c) = hA c) /\
                (!x. x IN ring_carrier R
                     ==> (chi x = ring_0 A <=> x IN (f:num->X->bool) i))`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`O:B ring`; `k:K ring`; `pl:B->K`; `R:X ring`;
                     `hR:B->X`; `r:num`; `w:num->X`;
                     `(f:num->X->bool) i`] HQG_POINT_FRACTION) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `A:num->((X->bool)#(X->bool)->bool) ring`
     (X_CHOOSE_THEN `hA:num->B->(X->bool)#(X->bool)->bool`
       (X_CHOOSE_TAC `chi:num->X->(X->bool)#(X->bool)->bool`))) THEN
    MAP_EVERY EXISTS_TAC
     [`nm:num`; `A:num->((X->bool)#(X->bool)->bool) ring`;
      `hA:num->B->(X->bool)#(X->bool)->bool`;
      `chi:num->X->(X->bool)#(X->bool)->bool`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < (nm:num)`) o check
        (fun th -> is_forall(concl th) &&
                   fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
                   is_conj(rand(snd(dest_forall(concl th)))))) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
                           REWRITE_TAC[th]) THEN
      SUBGOAL_THEN
       `!j x. j < nm /\ x IN ring_carrier R
              ==> ((chi:num->X->(X->bool)#(X->bool)->bool) j x =
                   ring_0 ((A:num->((X->bool)#(X->bool)->bool) ring) j) <=>
                   x IN (f:num->X->bool) j)`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!j. j < nm /\ ~(j = i)
            ==> ?s:X. s IN ring_carrier R /\ s IN (f:num->X->bool) j /\
                      ~(s IN f i)`
      MP_TAC THENL
       [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        MATCH_MP_TAC(SET_RULE
         `~(t SUBSET u) /\ t SUBSET c ==> ?s:X. s IN c /\ s IN t /\ ~(s IN u)`)
           THEN
        CONJ_TAC THENL
         [DISCH_TAC THEN
          SUBGOAL_THEN `(f:num->X->bool) j = f i` ASSUME_TAC THENL
           [ASM_SMT_TAC[minimal_prime_ideal]; ALL_TAC] THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `(f:num->X->bool) i` o check (fun th ->
            is_forall(concl th) &&
            type_of(fst(dest_forall(concl th))) = `:X->bool`)) THEN
          ASM_SIMP_TAC[] THEN REWRITE_TAC[EXISTS_UNIQUE] THEN ASM_SMT_TAC[];
          ASM_SMT_TAC[minimal_prime_ideal; PRIME_IMP_RING_IDEAL; ring_ideal]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `s:num->X` o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      SUBGOAL_THEN `FINITE {j:num | j < nm /\ ~(j = i)}` ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < nm}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `ring_product R {j:num | j < nm /\ ~(j = i)} (s:num->X)` THEN
      REWRITE_TAC[RING_PRODUCT] THEN ASM_SIMP_TAC[RING_PRODUCT] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`R:X ring`; `(f:num->X->bool) i`;
                       `{j:num | j < nm /\ ~(j = i)}`; `s:num->X`]
          RING_PRODUCT_IN_PRIME_IDEAL) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[minimal_prime_ideal];
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
          ASM_SMT_TAC[]];
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        MATCH_MP_TAC RING_PRODUCT_IN_RING_IDEAL THEN EXISTS_TAC `j:num` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[minimal_prime_ideal; PRIME_IMP_RING_IDEAL]];
      ALL_TAC] THEN
    X_GEN_TAC `x:X` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:X) IN INTERS {p | minimal_prime_ideal R p}` MP_TAC THENL
     [REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN
      X_GEN_TAC `q:X->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:X->bool` o check (fun th ->
        is_forall(concl th) &&
        type_of(fst(dest_forall(concl th))) = `:X->bool`)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o EXISTENCE) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `q:X->bool`)) THEN
      FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `j < (nm:num)`) o check
        (fun th -> is_forall(concl th) &&
                   fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
                   is_conj(rand(snd(dest_forall(concl th)))))) THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(x:X) IN ring_carrier R`))]) o check (fun th ->
          is_forall(concl th) &&
          fst(dest_var(fst(dest_forall(concl th)))) = "x")) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[GSYM NILRADICAL_EQ_INTERS_MINIMAL_PRIMES; IN_SING]]) in
  let HQG_ASSEMBLE = prove
   (`!(O:B ring) (R:X ring) (hR:B->X) n (A:num->C ring) hA chi g.
          integral_domain O /\ ring_homomorphism(O,R) hR /\
          (!i. i < n
               ==> ring_homomorphism(O,A i) (hA i) /\
                   ring_homomorphism(R,A i) (chi i) /\
                   (!c. c IN ring_carrier O ==> chi i (hR c) = hA i c) /\
                   g i IN ring_carrier O /\ ~(g i = ring_0 O) /\
                   (!z. z IN ring_carrier (A i)
                        ==> ?x. x IN ring_carrier R /\
                                chi i x = ring_mul (A i) (hA i (g i)) z /\
                                !j. j < n /\ ~(j = i)
                                    ==> chi j x = ring_0 (A j)))
          ==> !m. m <= n
                  ==> ?a. a IN ring_carrier O /\ ~(a = ring_0 O) /\
                          !y. (!i. i < n ==> y i IN ring_carrier (A i))
                              ==> ?x. x IN ring_carrier R /\
                                      (!i. i < m
                                           ==> chi i x =
                                               ring_mul (A i) (hA i a) (y i)) /\
                                      (!j. m <= j /\ j < n
                                           ==> chi j x = ring_0 (A j))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "slot"))) THEN
    INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `ring_1 O:B` THEN
      REWRITE_TAC[RING_1; LT; LE_0] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[integral_domain]; ALL_TAC] THEN
      X_GEN_TAC `y:num->C` THEN DISCH_TAC THEN EXISTS_TAC `ring_0 R:X` THEN
      REWRITE_TAC[RING_0] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      REMOVE_THEN "slot" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")))) THEN
    SUBGOAL_THEN `m < (n:num)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "slot" (MP_TAC o C MATCH_MP (ASSUME `m < (n:num)`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zm")))))) THEN
    EXISTS_TAC `ring_mul O (a:B) (g(m:num))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC] THEN
    X_GEN_TAC `y:num->C` THEN DISCH_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `y:num->C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:X` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "x0a") (LABEL_TAC "x0b")))) THEN
    REMOVE_THEN "zm" (MP_TAC o SPEC
      `ring_mul (A(m:num)) ((hA:num->B->C) m a) ((y:num->C) m)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:X` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "x1a") (LABEL_TAC "x1b")))) THEN
    EXISTS_TAC `ring_add R (ring_mul R ((hR:B->X)(g(m:num))) x0) x1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> (chi:num->X->C) i
                (ring_add R (ring_mul R ((hR:B->X)(g(m:num))) x0) x1) =
              ring_add (A i) (ring_mul (A i) ((hA:num->B->C) i (g m))
                                      (chi i x0)) (chi i x1) /\
              ring_mul (A i) (hA i (ring_mul O a (g m))) (y i) =
              ring_mul (A i) (hA i (g m)) (ring_mul (A i) (hA i a) (y i)) /\
              hA i (g m) IN ring_carrier (A i) /\
              hA i a IN ring_carrier (A i)`
    (LABEL_TAC "lin") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "slot" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i < (n:num)`))
        THEN
      SUBGOAL_THEN `(hR:B->X)(g(m:num)) IN ring_carrier R` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `(hA:num->B->C) i (g(m:num)) IN ring_carrier (A i) /\
                    hA i a IN ring_carrier (A i)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`R:X ring`; `(A:num->C ring) i`; `(chi:num->X->C) i`]
        RING_HOMOMORPHISM_ADD) THEN
      MP_TAC(ISPECL [`R:X ring`; `(A:num->C ring) i`; `(chi:num->X->C) i`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`O:B ring`; `(A:num->C ring) i`; `(hA:num->B->C) i`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `!r (u:C) v w. u IN ring_carrier r /\ v IN ring_carrier r /\
                      w IN ring_carrier r
                      ==> ring_mul r (ring_mul r u v) w =
                          ring_mul r v (ring_mul r u w)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `i < (n:num)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "lin" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i < (n:num)`)) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i:num = m` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        REMOVE_THEN "x0b" (MP_TAC o SPEC `m:num`) THEN
        ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(RING_RULE
         `!r (u:C) w. u IN ring_carrier r /\ w IN ring_carrier r
                      ==> ring_add r (ring_mul r u (ring_0 r)) w = w`) THEN
        ASM_SIMP_TAC[RING_MUL] THEN
        ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        REMOVE_THEN "x1b" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN
        REMOVE_THEN "x0a" (MP_TAC o SPEC `i:num`) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC(RING_RULE
         `!r (u:C) w. u IN ring_carrier r /\ w IN ring_carrier r
                      ==> ring_add r (ring_mul r u w) (ring_0 r) =
                          ring_mul r u w`) THEN
        ASM_SIMP_TAC[RING_MUL] THEN ASM_MESON_TAC[]];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      USE_THEN "lin" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `j < (n:num)`)) THEN
      ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "x0b" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      REMOVE_THEN "x1b" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!r (u:C). u IN ring_carrier r
                  ==> ring_add r (ring_mul r u (ring_0 r)) (ring_0 r) =
                      ring_0 r`) THEN
      ASM_REWRITE_TAC[]]) in
  let HQG_TQ_ANNIHILATOR = prove
   (`!r G (e:A->B->B) n.
          integral_domain r /\ module r (G,e) /\
          finitely_generated_module r (G,e) /\ submodule r (G,e) n /\
          (!x. x IN group_carrier G
               ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\ e a x IN n)
          ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                  !x. x IN group_carrier G ==> e a x IN n`,
    (* Library/pidmodules.ml *)
    ACCEPT_TAC FINITELY_GENERATED_TORSION_QUOTIENT_ANNIHILATOR) in
  let HQG_UNIFORM = prove
   (`!(O:B ring) (R:X ring) (A:C ring) (hR:B->X) (hA:B->C) (chi:X->C).
          integral_domain O /\ finite_algebra (O,A) hA /\
          ring_homomorphism(O,R) hR /\ ring_homomorphism(R,A) chi /\
          (!c. c IN ring_carrier O ==> chi(hR c) = hA c) /\
          (!y. y IN ring_carrier A
               ==> ?c x. c IN ring_carrier O /\ ~(c = ring_0 O) /\
                         x IN ring_carrier R /\ chi x = ring_mul A (hA c) y)
          ==> ?a. a IN ring_carrier O /\ ~(a = ring_0 O) /\
                  !z. z IN ring_carrier A
                      ==> ?x. x IN ring_carrier R /\
                              chi x = ring_mul A (hA a) z`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`O:B ring`; `ring_additive_group(A:C ring)`;
                   `\a (x:C). ring_mul A ((hA:B->C) a) x`;
                   `IMAGE (chi:X->C) (ring_carrier R)`] HQG_TQ_ANNIHILATOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`O:B ring`; `A:C ring`; `hA:B->C`]
          MODULE_ALGEBRA_MODULE) THEN
        REWRITE_TAC[algebra_module] THEN ASM_SMT_TAC[finite_algebra];
        UNDISCH_TAC `finite_algebra (O:B ring,A:C ring) hA` THEN
        REWRITE_TAC[finite_algebra; algebra_module] THEN MESON_TAC[];
        REWRITE_TAC[submodule] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
          EXISTS_TAC `ring_additive_group(R:X ring)` THEN
          ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP] THEN
          MP_TAC(ISPEC `ring_additive_group(R:X ring)` CARRIER_SUBGROUP_OF) THEN
          REWRITE_TAC[RING_ADDITIVE_GROUP];
          REWRITE_TAC[IN_IMAGE] THEN BETA_TAC THEN
          MAP_EVERY X_GEN_TAC [`a:B`; `z:C`] THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `u:X` STRIP_ASSUME_TAC)) THEN
          EXISTS_TAC `ring_mul R ((hR:B->X) a) u` THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(hR:B->X) a IN ring_carrier R` ASSUME_TAC THENL
           [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
          ASM_SIMP_TAC[RING_MUL] THEN
          MP_TAC(ISPECL [`R:X ring`; `A:C ring`; `chi:X->C`]
            RING_HOMOMORPHISM_MUL) THEN
          ASM_SIMP_TAC[]];
        REWRITE_TAC[RING_ADDITIVE_GROUP; IN_IMAGE] THEN BETA_TAC THEN
        X_GEN_TAC `y:C` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; IN_IMAGE] THEN BETA_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:C`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]) in
  let HQG_SLOT = prove
   (`!(O:B ring) (R:X ring) (A:C ring) (hR:B->X) (hA:B->C) (chi:X->C) I s.
          integral_domain O /\ integral_domain A /\ finite_algebra (O,A) hA /\
          ring_monomorphism(O,A) hA /\
          ring_homomorphism(O,R) hR /\ ring_homomorphism(R,A) chi /\
          (!c. c IN ring_carrier O ==> chi(hR c) = hA c) /\
          (!y. y IN ring_carrier A
               ==> ?c x. c IN ring_carrier O /\ ~(c = ring_0 O) /\
                         x IN ring_carrier R /\ chi x = ring_mul A (hA c) y) /\
          I SUBSET ring_carrier R /\
          (!x y. x IN I /\ y IN ring_carrier R ==> ring_mul R x y IN I) /\
          s IN I /\ ~(chi s = ring_0 A)
          ==> ?g. g IN ring_carrier O /\ ~(g = ring_0 O) /\
                  !z. z IN ring_carrier A
                      ==> ?x. x IN I /\ chi x = ring_mul A (hA g) z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(O:B ring,A:C ring) hA` ASSUME_TAC THENL
     [ASM_MESON_TAC[finite_algebra]; ALL_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `R:X ring`; `A:C ring`; `hR:B->X`; `hA:B->C`;
                   `chi:X->C`] HQG_UNIFORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uni")))) THEN
    SUBGOAL_THEN `(s:X) IN ring_carrier R` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(chi:X->C) s IN ring_carrier A` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `A:C ring`; `hA:B->C`; `(chi:X->C) s`]
      HQG_INTEGRAL_DIVIDES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
      REWRITE_TAC[integral_extension] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:B` (X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `?c x. c IN ring_carrier O /\ ~(c = ring_0 O) /\ x IN ring_carrier R /\
            (chi:X->C) x = ring_mul A ((hA:B->C) c) u`
    (X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `x1:X` STRIP_ASSUME_TAC)) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul O (ring_mul O c d) (a:B)` THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    REMOVE_THEN "uni" (MP_TAC o SPEC `z:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:X` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul R (ring_mul R s x1) (x2:X)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(hA:B->C) c IN ring_carrier A /\ hA d IN ring_carrier A /\
      hA a IN ring_carrier A /\ (chi:X->C) x1 IN ring_carrier A /\
      chi x2 IN ring_carrier A /\ ring_mul R s x1 IN ring_carrier R`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:X ring`; `A:C ring`; `chi:X->C`] RING_HOMOMORPHISM_MUL)
      THEN
    MP_TAC(ISPECL [`O:B ring`; `A:C ring`; `hA:B->C`] RING_HOMOMORPHISM_MUL)
      THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN `(hA:B->C) d = ring_mul A ((chi:X->C) s) u` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r (t:C) u p q z.
        t IN ring_carrier r /\ u IN ring_carrier r /\ p IN ring_carrier r /\
        q IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_mul r (ring_mul r t (ring_mul r p u)) (ring_mul r q z) =
            ring_mul r (ring_mul r (ring_mul r p (ring_mul r t u)) q) z`) THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(O:B ring) (k:K ring) (pl:B->K) (R:X ring) (hR:B->X).
          residue_map (O,k) pl /\ DVR O /\
          adically_complete O (ring_kernel (O,k) pl) /\
          FINITE(ring_carrier k) /\ ring_char O = 0 /\
          local_ring R /\ radical R {ring_0 R} = {ring_0 R} /\
          ring_homomorphism(O,R) hR /\ finite_algebra (O,R) hR /\
          (!c x. c IN ring_carrier O /\ x IN ring_carrier R /\
                 ring_mul R (hR c) x = ring_0 R
                 ==> c = ring_0 O \/ x = ring_0 R)
          ==> ?n (A:num->((X->bool)#(X->bool)->bool) ring) hA chi.
                (!i. i < n
                     ==> DVR(A i) /\
                         (?M. maximal_ideal (A i) M /\
                              adically_complete (A i) M /\
                              FINITE(ring_carrier(quotient_ring (A i) M))) /\
                         ring_char(A i) = 0 /\
                         ring_homomorphism(O,A i) (hA i) /\
                         finite_algebra (O,A i) (hA i) /\
                         (!c. c IN ring_carrier O /\ ring_unit (A i) (hA i c)
                              ==> ring_unit O c) /\
                         ring_homomorphism(R,A i) (chi i) /\
                         (!c. c IN ring_carrier O ==> chi i (hR c) = hA i c) /\
                         (!x. x IN ring_carrier R /\ ring_unit (A i) (chi i x)
                              ==> ring_unit R x)) /\
                (!x. x IN ring_carrier R /\
                     (!i. i < n ==> chi i x = ring_0 (A i))
                     ==> x = ring_0 R) /\
                (?a. a IN ring_carrier O /\ ~(a = ring_0 O) /\
                     !y. (!i. i < n ==> y i IN ring_carrier (A i))
                         ==> ?x. x IN ring_carrier R /\
                                 !i. i < n
                                     ==> chi i x =
                                         ring_mul (A i) (hA i a) (y i))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain (O:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `R:X ring`; `hR:B->X`] HQG_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_TAC `w:num->X`)) THEN
    MP_TAC(ISPECL [`O:B ring`; `k:K ring`; `pl:B->K`; `R:X ring`; `hR:B->X`;
                   `r:num`; `w:num->X`] HQG_FREE_POINTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num`
     (X_CHOOSE_THEN `A:num->((X->bool)#(X->bool)->bool) ring`
      (X_CHOOSE_THEN `hA:num->B->(X->bool)#(X->bool)->bool`
       (X_CHOOSE_THEN `chi:num->X->(X->bool)#(X->bool)->bool`
          (CONJUNCTS_THEN2 (LABEL_TAC "pts") (LABEL_TAC "inj")))))) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `A:num->((X->bool)#(X->bool)->bool) ring`;
      `hA:num->B->(X->bool)#(X->bool)->bool`;
      `chi:num->X->(X->bool)#(X->bool)->bool`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < (n:num)`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th] THEN STRIP_ASSUME_TAC th) THEN
      X_GEN_TAC `x:X` THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`O:B ring`; `R:X ring`; `(A:num->((X->bool)#(X->bool)->bool) ring) i`;
        `hR:B->X`; `(hA:num->B->(X->bool)#(X->bool)->bool) i`;
        `(chi:num->X->(X->bool)#(X->bool)->bool) i`]
       INTEGRAL_LOCAL_ALGEBRA_POINT_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `local_ring (O:B ring) /\
                    local_ring ((A:num->((X->bool)#(X->bool)->bool) ring) i)`
      (fun th -> REWRITE_TAC[th]) THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `DVR (O:B ring)` THEN SIMP_TAC[DVR];
          UNDISCH_TAC `DVR ((A:num->((X->bool)#(X->bool)->bool) ring) i)` THEN
          SIMP_TAC[DVR]];
        ALL_TAC] THEN
      MATCH_MP_TAC FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [REMOVE_THEN "inj" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> ?g. g IN ring_carrier O /\ ~(g = ring_0 O) /\
                  !z. z IN ring_carrier
                         ((A:num->((X->bool)#(X->bool)->bool) ring) i)
                      ==> ?x. x IN ring_carrier R /\
                              (chi:num->X->(X->bool)#(X->bool)->bool) i x =
                              ring_mul (A i)
                               ((hA:num->B->(X->bool)#(X->bool)->bool) i g) z /\
                              !j. j < n /\ ~(j = i) ==> chi j x = ring_0 (A j)`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < (n:num)`)) THEN
      DISCH_THEN STRIP_ASSUME_TAC THEN
      SUBGOAL_THEN
       `integral_domain ((A:num->((X->bool)#(X->bool)->bool) ring) i)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`O:B ring`; `R:X ring`; `(A:num->((X->bool)#(X->bool)->bool) ring) i`;
        `hR:B->X`; `(hA:num->B->(X->bool)#(X->bool)->bool) i`;
        `(chi:num->X->(X->bool)#(X->bool)->bool) i`;
        `{x | x IN ring_carrier R /\
              !j. j < n /\ ~(j = i)
                  ==> (chi:num->X->(X->bool)#(X->bool)->bool) j x =
                      ring_0 ((A:num->((X->bool)#(X->bool)->bool) ring) j)}`;
        `s:X`] HQG_SLOT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN
        TRY(CONJ_TAC THENL [MESON_TAC[]; ALL_TAC]) THEN
        MAP_EVERY X_GEN_TAC [`x:X`; `y:X`] THEN STRIP_TAC THEN
        CONJ_TAC THENL [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC]
          THEN
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `j < (n:num)`)) THEN
        STRIP_TAC THEN
        SUBGOAL_THEN
         `(chi:num->X->(X->bool)#(X->bool)->bool) j y IN
          ring_carrier ((A:num->((X->bool)#(X->bool)->bool) ring) j)`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        MP_TAC(ISPECL
         [`R:X ring`; `(A:num->((X->bool)#(X->bool)->bool) ring) j`;
          `(chi:num->X->(X->bool)#(X->bool)->bool) j`]
         RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_MUL_LZERO]);
        ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num->B` (LABEL_TAC "gs") o
      GEN_REWRITE_RULE I [SKOLEM_THM] o
      GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
    MP_TAC(ISPECL [`O:B ring`; `R:X ring`; `hR:B->X`; `n:num`;
                   `A:num->((X->bool)#(X->bool)->bool) ring`;
                   `hA:num->B->(X->bool)#(X->bool)->bool`;
                   `chi:num->X->(X->bool)#(X->bool)->bool`; `g:num->B`]
      HQG_ASSEMBLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < (n:num)`)) THEN
      USE_THEN "gs" (MP_TAC o C MATCH_MP (ASSUME `i < (n:num)`)) THEN
      SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:num->(X->bool)#(X->bool)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:num->(X->bool)#(X->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
