(* ========================================================================= *)
(* Torsion fields of elliptic curves: the coordinates of the n-torsion       *)
(* points (n prime to the characteristic) are separable, and they generate,  *)
(* with the image of the ground field, a finite Galois extension on which    *)
(* the Galois group acts faithfully through the torsion points.              *)
(*                                                                           *)
(* The main statement (EC_TORSION_FIELD_GALOIS) and the two separability     *)
(* theorems before it.                                                       *)
(*                                                                           *)
(* In the section on the p-torsion over an algebraically closed field:       *)
(* EC_TORSION_FINRANK_TWO: over an algebraically closed field f, for a curve *)
(* with nonzero discriminant and a prime p nonzero in f, the p-torsion has a *)
(* Z/p-basis (P,Q) (ec_torsion_basis of Elliptic/ecgalrep.ml), i.e. E[p] has *)
(* rank two over Z/p. Proof: EC_TORSION_BASIS_EXISTS.                        *)
(*                                                                           *)
(* In the first section, on multiplication by n over an algebraically closed *)
(* field: EC_ZMUL_SURJECTIVE, for any integer n <> 0, from EC_MUL_SURJECTIVE *)
(* (Elliptic/ecdual.ml).                                                     *)
(*                                                                           *)
(* In the section on torsion points at the primes not dividing their order,  *)
(* before the good-models section: EC_TORSION_INTEGRAL_OF_NOT_DVD, from      *)
(* EC_TORSION_INTEGRAL_COPRIME (Elliptic/ecgalq2.ml, in this file's needs    *)
(* closure).                                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 10 theorems of this file are kept.   *)

needs "Elliptic/ecgalrep.ml";;
needs "FLT/ecdivcomp.ml";;
needs "FLT/ecgoodmodel.ml";;
needs "FLT/ecdeuringvr.ml";;

(* ------------------------------------------------------------------------- *)
(* The x-coordinates of the n-torsion points are separable over k.           *)
(* ------------------------------------------------------------------------- *)

(* The UCC_ helpers are local lemmas.                                        *)
let EC_TORSION_X_SEPARABLE =
  let UCC_SEP_ROOT = prove
   (`!(h:A->B) k l x q.
       field_extension(k,l) h /\ x IN ring_carrier l /\
       q IN ring_carrier(poly_ring k (:1)) /\ ~(q = poly_0 k) /\
       poly_separable k q /\ poly_eval l (h o q) x = ring_0 l
       ==> separable_element(k,l) h x`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[separable_element] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `poly_extend (k,l) (h:A->B) (\v:1. x:B) (q:(1->num)->A) =
                  ring_0 l`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval]; ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) x` ASSUME_TAC THENL
     [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `q:(1->num)->A` THEN ASM_REWRITE_TAC[POLY_RING]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      MINIMAL_POLYNOMIAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC POLY_SEPARABLE_DIVISOR THEN
    EXISTS_TAC `q:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`; `q:(1->num)->A`]
      MINIMAL_POLYNOMIAL_DIVIDES) THEN
    ASM_REWRITE_TAC[]) in
  let UCC_CARD3B = prove
   (`!e1 e2 e3:B. ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) ==> CARD {e1,e2,e3} =
       3`,
    (* Elliptic/ecthreefive.ml *)
    MATCH_ACCEPT_TAC HTR_CARD_3) in
  let UCC_PSISQ2_SEP = prove
   (`!(h:A->B) k l a1 a2 a3 a4 a6.
       field_extension(k,l) h /\ algebraically_closed_field l /\
       a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
       a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
       ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(ring_char k divides 2)
       ==> poly_separable k (ec_psisq(k,a1,a2,a3,a4,a6) (&2))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B)(ec_disc(k,a1,a2,a3,a4,a6)) = ring_0 l)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `ec_disc(k:A ring,a1,a2,a3,a4,a6)`]
            RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_char (k:A ring) = 2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `integral_domain (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num (k:A ring) 2 = ring_0 k)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num (k:A ring) 4 = ring_0 k)` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `4 = 2 * 2`; RING_OF_NUM_MUL] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`]
           EC_TWO_TORSION_ROOTS_ALGCLOSED) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EC_DISC_MAP; RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e1:B`; `e2:B`; `e3:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
                  h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
                  h a6 IN ring_carrier l` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{e1,e2,e3} SUBSET
      {x | x IN ring_carrier l /\
           poly_eval l ((h:A->B) o ec_psisq(k,a1,a2,a3,a4,a6) (&2)) x =
           ring_0 l}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN
      DISCH_THEN(fun th -> REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC th) THEN
      ASM_SIMP_TAC[EC_PSISQ_MAP_EVAL; EC_PSISQ_EVAL_2] THEN 
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `p = ec_psisq(k:A ring,a1,a2,a3,a4,a6) (&2)` THEN
    SUBGOAL_THEN `p IN ring_carrier(poly_ring (k:A ring) (:1))` ASSUME_TAC
        THENL
     [EXPAND_TAC "p" THEN MATCH_MP_TAC EC_PSISQ_IN_POLY THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `&2:int`]
      EC_PSISQ_DEG) THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; INT_OF_NUM_POW;
                    RING_OF_INT_OF_NUM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((p:(1->num)->A) = poly_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN ASM_SMT_TAC[COEFF_POLY_0]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:(1->num)->A`]
      POLY_ROOT_BOUND_EXTENSION) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:(1->num)->A`]
      POLY_INSEPARABLE_ROOTS_LT_DEG) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `R = {x | x IN ring_carrier l /\
                         poly_eval l ((h:A->B) o p) x = ring_0 l}` THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`{e1:B,e2,e3}`; `R:B->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `CARD {e1:B,e2,e3} = 3` SUBST1_TAC THENL
     [MATCH_MP_TAC UCC_CARD3B THEN ASM_REWRITE_TAC[];
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        not(free_in `CARD(R:B->bool)` (concl th) ||
            free_in `poly_deg (k:A ring) (p:(1->num)->A)` (concl th))))) THEN
      ASM_ARITH_TAC]) in
  prove
   (`!(h:A->B) k l a1 a2 a3 a4 a6 (n:num) x y.
      algebraic_extension(k,l) h /\ algebraically_closed_field l /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(ring_char k divides n) /\
      SOME(x,y) IN ec_tors(l,h a1,h a2,h a3,h a4,h a6) n
      ==> separable_element(k,l) h x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ec_disc(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_DISC_MAP] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `ec_disc(k:A ring,a1,a2,a3,a4,a6)`]
            RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `SOME(x:B,y:B) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC
       `ec_curve(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (SOME(x,y))` THEN
      REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num (k:A ring) n = ring_0 k)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num (l:B ring) n = ring_0 l)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `integral_domain (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_separable k (ec_prepsi (k:A ring,a1,a2,a3,a4,a6) (&n))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EC_PREPSI_SEPARABLE THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM];
      ALL_TAC] THEN
    MATCH_MP_TAC UCC_SEP_ROOT THEN
    ASM_CASES_TAC `ODD n` THENL
     [EXISTS_TAC `ec_prepsi (k:A ring,a1,a2,a3,a4,a6) (&n)` THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `n:num`] EC_PREPSI_DEG) THEN
      ASM_REWRITE_TAC[GSYM NOT_ODD] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(ec_prepsi (k:A ring,a1,a2,a3,a4,a6) (&n) = poly_0 k)`
      ASSUME_TAC THENL
       [DISCH_TAC THEN ASM_SMT_TAC[COEFF_POLY_0]; ALL_TAC] THEN
      SUBGOAL_THEN
       `poly_eval l (ec_prepsi (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (&n))
                  x = ring_0 l`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                       `(h:A->B) a4`; `(h:A->B) a6`; `x:B`; `y:B`; `n:num`]
          EC_POW_EQ_NONE_PREPSI_ODD) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[EC_PREPSI_IN_POLY; EC_PREPSI_MAP_EVAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `EVEN n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM NOT_ODD]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_char (k:A ring) divides 2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_2]; ALL_TAC] THEN
    ASM_CASES_TAC
     `group_pow (ec_group(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6))
                (SOME(x:B,y:B)) 2 = NONE` THENL
     [EXISTS_TAC `ec_psisq (k:A ring,a1,a2,a3,a4,a6) (&2)` THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `&2:int`] EC_PSISQ_DEG) THEN
      ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; INT_OF_NUM_POW;
                      RING_OF_INT_OF_NUM] THEN
      CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(ring_of_num (k:A ring) 2 = ring_0 k)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_of_num (k:A ring) 4 = ring_0 k)` ASSUME_TAC THENL
       [REWRITE_TAC[ARITH_RULE `4 = 2 * 2`; RING_OF_NUM_MUL] THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(ec_psisq (k:A ring,a1,a2,a3,a4,a6) (&2) = poly_0 k)`
      ASSUME_TAC THENL
       [DISCH_TAC THEN ASM_SMT_TAC[COEFF_POLY_0]; ALL_TAC] THEN
      SUBGOAL_THEN `poly_separable k (ec_psisq (k:A ring,a1,a2,a3,a4,a6) (&2))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC UCC_PSISQ2_SEP THEN
        MAP_EVERY EXISTS_TAC [`h:A->B`; `l:B ring`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `poly_eval l (ec_psisq (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (&2))
                  x = ring_0 l`
      ASSUME_TAC THENL
       [MATCH_MP_TAC EC_PSISQ_OF_ZPOW_EQ_NONE THEN EXISTS_TAC `y:B` THEN
        ASM_SIMP_TAC[group_zpow; INT_POS; NUM_OF_INT_OF_NUM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[EC_PSISQ_IN_POLY; EC_PSISQ_MAP_EVAL];
      ALL_TAC] THEN
    EXISTS_TAC `ec_prepsi (k:A ring,a1,a2,a3,a4,a6) (&n)` THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`] EC_PREPSI_DEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_of_num (k:A ring) (n DIV 2) = ring_0 k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(ring_char (k:A ring) divides n)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `n = 2 * (n DIV 2)` SUBST1_TAC THENL
       [MP_TAC(SPECL [`n:num`; `2`] DIVISION) THEN
        UNDISCH_TAC `EVEN n` THEN REWRITE_TAC[EVEN_MOD] THEN ARITH_TAC;
        ASM_SIMP_TAC[DIVIDES_LMUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ec_prepsi (k:A ring,a1,a2,a3,a4,a6) (&n) = poly_0 k)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN ASM_SMT_TAC[COEFF_POLY_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_eval l (ec_prepsi (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (&n))
                x = ring_0 l`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                     `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `x:B`; `y:B`]
        EC_PREPSI_ROOT_IFF) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[EC_PREPSI_IN_POLY; EC_PREPSI_MAP_EVAL]);;

(* ------------------------------------------------------------------------- *)
(* Both coordinates of the n-torsion points are separable over k.            *)
(* ------------------------------------------------------------------------- *)

(* The UCC_ helpers and the tactic UCC_IN_TAC are local.                     *)
let EC_TORSION_COORDS_SEPARABLE =
  let UCC_TWOTORS_ODD = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 (n:num) (x:A) (y:A).
      field f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n) /\
      ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ODD n /\
      group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) n = NONE
      ==> ~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 = NONE)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_of_num (f:A ring) n = ring_0 f)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `x:A`; `y:A`] EC_PREPSI_ROOT_IFF) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `n:num`] EC_POW_EQ_NONE_PREPSI_ODD) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  let UCC_PSI2_EQ_0_TWOTORS = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
      field f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
      ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
      ring_add f (ring_mul f (ring_of_num f 2) y)
                 (ring_add f (ring_mul f a1 x) a3) = ring_0 f
      ==> group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 = NONE`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`] EC_DOUBLE_EQ_NONE_PSI2SQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[EC_PSISQ_EVAL_2] THEN
    REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN RING_TAC) in
  let UCC_ODD_POW_IN = prove
   (`!(r:A ring) s w q.
       field r /\ s subfield_of r /\ w IN ring_carrier r /\
       ring_pow r w 2 IN s /\ ring_pow r w q IN s /\ ODD q
       ==> w IN s`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
    ASM_CASES_TAC `w = ring_0 (r:A ring)` THENL
     [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ODD_EXISTS]) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `~(ring_pow r (w:A) (2 * m) = ring_0 r)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow r (w:A) (2 * m) IN s` ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_pow r (w:A) (2 * m) = ring_pow r (ring_pow r w 2) m`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_POW_POW]; ASM_MESON_TAC[IN_SUBRING_POW]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `ring_pow r (w:A) (2 * m)`]
           IN_SUBFIELD_LINV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `w = ring_mul r (ring_pow r (w:A) (SUC(2 * m)))
                     (ring_inv r (ring_pow r w (2 * m)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_pow] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_INV; RING_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]) in
  let UCC_AS_IN = prove
   (`!(r:A ring) s z j.
       field r /\ s subfield_of r /\ ring_of_num r 2 = ring_0 r /\
       z IN ring_carrier r /\ ring_add r (ring_pow r z 2) z IN s /\
       ring_pow r z (2 EXP j) IN s
       ==> z IN s`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
    SUBGOAL_THEN
     `!t:A. t IN ring_carrier r
            ==> ring_sub r (ring_pow r t 2) z =
                ring_add r (ring_add r (ring_pow r z 2) z)
                           (ring_pow r (ring_sub r t z) 2)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!i. ring_sub r (ring_pow r (z:A) (2 EXP i)) z IN s`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [ASM_SIMP_TAC[EXP; RING_POW_1; RING_SUB_REFL; IN_SUBRING_0];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_pow r (z:A) (2 EXP SUC i) = ring_pow r (ring_pow r z (2 EXP i)) 2`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_POW_POW; EXP] THEN AP_TERM_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW] THEN
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[IN_SUBRING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow r (z:A) (2 EXP j) IN ring_carrier r` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `z = ring_sub r (ring_pow r (z:A) (2 EXP j))
                     (ring_sub r (ring_pow r z (2 EXP j)) z)`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]) in
  let UCC_IN_TAC =
    REPEAT((MATCH_MP_TAC IN_SUBRING_ADD ORELSE MATCH_MP_TAC IN_SUBRING_MUL
        ORELSE
            MATCH_MP_TAC IN_SUBRING_SUB ORELSE MATCH_MP_TAC IN_SUBRING_POW)
                THEN
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC) in
  let UCC_Y_IN_ODDCHAR = prove
   (`!(r:A ring) s a1 a2 a3 a4 a6 x y q.
       field r /\ s subfield_of r /\
       a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\ x IN s /\
       ec_curve(r,a1,a2,a3,a4,a6) (SOME(x,y)) /\
       ~(ring_of_num r 2 = ring_0 r) /\ ODD q /\
       ring_pow r (ring_add r (ring_mul r (ring_of_num r 2) y)
                              (ring_add r (ring_mul r a1 x) a3)) q IN s
       ==> y IN s`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of]) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a1:A) IN ring_carrier r /\ a2 IN ring_carrier r /\
      a3 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 r IN (s:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_SUBRING_1]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num r 2 IN (s:A->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_of_num r 2 = ring_add r (ring_1 r) (ring_1 (r:A
         ring))`
      SUBST1_TAC THENL
       [RING_TAC; UCC_IN_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow r (ring_add r (ring_mul r (ring_of_num r 2) y)
                             (ring_add r (ring_mul r a1 x) a3)) 2 IN
                                 (s:A->bool)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_pow r (ring_add r (ring_mul r (ring_of_num r 2) y)
                               (ring_add r (ring_mul r a1 x) a3)) 2 =
        ring_add r
         (ring_mul r (ring_mul r (ring_of_num r 2) (ring_of_num r 2))
            (ring_add r (ring_pow r x 3)
               (ring_add r (ring_mul r a2 (ring_pow r x 2))
                           (ring_add r (ring_mul r a4 x) a6))))
         (ring_pow r (ring_add r (ring_mul r a1 x) a3) 2):A`
      SUBST1_TAC THENL
       [RING_TAC; UCC_IN_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add r (ring_mul r (ring_of_num r 2) y)
                 (ring_add r (ring_mul r a1 x) a3) IN ring_carrier (r:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM]; ALL_TAC]
        THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                   `ring_add r (ring_mul r (ring_of_num r 2) y)
                               (ring_add r (ring_mul r a1 x) a3):A`;
                   `q:num`] UCC_ODD_POW_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `ring_of_num r 2:A`]
           IN_SUBFIELD_LINV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv r (ring_of_num r 2) IN ring_carrier (r:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `y = ring_mul r (ring_sub r (ring_add r (ring_mul r (ring_of_num r 2) y)
                                             (ring_add r (ring_mul r a1 x) a3))
                                 (ring_add r (ring_mul r a1 x) a3))
                     (ring_inv r (ring_of_num r 2)):A`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    UCC_IN_TAC) in
  let UCC_Y_IN_CHAR2 = prove
   (`!(r:A ring) s a1 a2 a3 a4 a6 x y j.
       field r /\ s subfield_of r /\
       a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\ x IN s /\
       ec_curve(r,a1,a2,a3,a4,a6) (SOME(x,y)) /\
       ring_of_num r 2 = ring_0 r /\
       ~(ring_add r (ring_mul r a1 x) a3 = ring_0 r) /\
       ring_pow r (ring_mul r y (ring_inv r (ring_add r (ring_mul r a1 x) a3)))
         (2 EXP j) IN s
       ==> y IN s`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of]) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a1:A) IN ring_carrier r /\ a2 IN ring_carrier r /\
      a3 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_add r (ring_mul r a1 x) a3 IN (s:A->bool)` ASSUME_TAC
    THENL [UCC_IN_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `ring_add r (ring_mul r a1 x)
        a3:A`]
           IN_SUBFIELD_LINV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv r (ring_add r (ring_mul r a1 x) a3) IN ring_carrier (r:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_ADD; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r y (ring_inv r (ring_add r (ring_mul r a1 x) a3))
      IN ring_carrier (r:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add r
       (ring_pow r (ring_mul r y (ring_inv r (ring_add r (ring_mul r a1 x)
           a3))) 2)
       (ring_mul r y (ring_inv r (ring_add r (ring_mul r a1 x) a3))) IN
      (s:A->bool)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_add r
         (ring_pow r (ring_mul r y (ring_inv r (ring_add r (ring_mul r a1 x)
             a3))) 2)
         (ring_mul r y (ring_inv r (ring_add r (ring_mul r a1 x) a3))) =
        ring_mul r
         (ring_add r (ring_pow r x 3)
            (ring_add r (ring_mul r a2 (ring_pow r x 2))
                        (ring_add r (ring_mul r a4 x) a6)))
         (ring_pow r (ring_inv r (ring_add r (ring_mul r a1 x) a3)) 2):A`
      SUBST1_TAC THENL
       [UNDISCH_THEN `ring_of_num (r:A ring) 2 = ring_0 r` (K ALL_TAC) THEN
        RING_TAC; UCC_IN_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
      `ring_mul r y (ring_inv r (ring_add r (ring_mul r a1 x) a3)):A`;
      `j:num`] UCC_AS_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `y = ring_mul r (ring_mul r y (ring_inv r (ring_add r (ring_mul r a1 x)
         a3)))
                     (ring_add r (ring_mul r a1 x) a3):A`
    SUBST1_TAC THENL
     [UNDISCH_THEN `ring_of_num (r:A ring) 2 = ring_0 r` (K ALL_TAC) THEN
      RING_TAC; UCC_IN_TAC]) in
  prove
   (`!(h:A->B) k l a1 a2 a3 a4 a6 (n:num) x y.
      algebraic_extension(k,l) h /\ algebraically_closed_field l /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(ring_char k divides n) /\
      SOME(x,y) IN ec_tors(l,h a1,h a2,h a3,h a4,h a6) n
      ==> separable_element(k,l) h x /\ separable_element(k,l) h y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL EC_TORSION_X_SEPARABLE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ec_disc(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_DISC_MAP] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `ec_disc(k:A ring,a1,a2,a3,a4,a6)`]
            RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `SOME(x:B,y:B) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ec_curve(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (SOME(x,y))` THEN
      REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    STRIP_TAC THENL
     [MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_ELEMENT THEN
      ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
           SUBFIELD_OF_SEPARABLE_CLOSURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN separable_closure(k:A ring,l) (h:A->B)` ASSUME_TAC
        THENL
     [ASM_REWRITE_TAC[IN_SEPARABLE_CLOSURE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) a1 IN separable_closure(k,l) h /\
      h a2 IN separable_closure(k,l) h /\ h a3 IN separable_closure(k,l) h /\
      h a4 IN separable_closure(k,l) h /\ h a6 IN separable_closure(k,l) h /\
      h a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
      h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
      h a6 IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `IMAGE (h:A->B) (ring_carrier k) SUBSET separable_closure(k,l) h` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN separable_closure(k:A ring,l) (h:A->B)` MP_TAC THENL
     [ALL_TAC; SIMP_TAC[IN_SEPARABLE_CLOSURE]] THEN
    ASM_CASES_TAC `ring_char(k:A ring) = 2` THENL
     [SUBGOAL_THEN `ring_of_num (l:B ring) 2 = ring_0 l` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
      ASM_CASES_TAC
       `ring_add l (ring_mul l ((h:A->B) a1) x) (h a3) = ring_0 l` THENL
       [SUBGOAL_THEN `ODD n` ASSUME_TAC THENL
         [UNDISCH_TAC `~(ring_char (k:A ring) divides n)` THEN
          ASM_REWRITE_TAC[DIVIDES_2; NOT_EVEN];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                       `(h:A->B) a4`; `(h:A->B) a6`; `x:B`; `y:B`]
               UCC_PSI2_EQ_0_TWOTORS) THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0] THEN DISCH_TAC
            THEN
        MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                       `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `x:B`; `y:B`]
               UCC_TWOTORS_ODD) THEN
        ASM_REWRITE_TAC[DIVIDES_2; NOT_EVEN];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
        `ring_mul l y (ring_inv l (ring_add l (ring_mul l ((h:A->B) a1) x)
                                             (h a3)))`]
        SEPARABLE_ELEMENT_POW_EXISTS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[PRIME_2] THEN FIRST_ASSUM MATCH_MP_TAC THEN
           RING_CARRIER_TAC;
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:num` MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_pow l (ring_mul l y (ring_inv l (ring_add l
          (ring_mul l ((h:A->B) a1) x) (h a3)))) (2 EXP e) IN
        separable_closure(k,l) h`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[IN_SEPARABLE_CLOSURE] THEN RING_CARRIER_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `separable_closure(k,l) (h:A->B)`;
                     `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                     `(h:A->B) a4`; `(h:A->B) a6`; `x:B`; `y:B`; `e:num`]
             UCC_Y_IN_CHAR2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num (l:B ring) 2 = ring_0 l)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `ODD(ring_char(k:A ring))` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_ODD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
      `ring_add l (ring_mul l (ring_of_num l 2) y)
                  (ring_add l (ring_mul l ((h:A->B) a1) x) (h a3))`]
      SEPARABLE_ELEMENT_POW_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    SUBGOAL_THEN
     `ring_pow l (ring_add l (ring_mul l (ring_of_num l 2) y)
         (ring_add l (ring_mul l ((h:A->B) a1) x) (h a3)))
        (ring_char(k:A ring) EXP e) IN separable_closure(k,l) h`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_SEPARABLE_CLOSURE] THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ODD(ring_char(k:A ring) EXP e)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ODD_EXP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `separable_closure(k,l) (h:A->B)`;
                   `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `x:B`; `y:B`;
                   `ring_char(k:A ring) EXP e`] UCC_Y_IN_ODDCHAR) THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The torsion field: a finite Galois extension acted on faithfully through  *)
(* the torsion points.                                                       *)
(* ------------------------------------------------------------------------- *)

let EC_TORS_SUBFIELD_GENERATED = prove
 (`!(l:B ring) s b1 b2 b3 b4 b6 (n:num).
    field l /\ s subfield_of l /\
    b1 IN s /\ b2 IN s /\ b3 IN s /\ b4 IN s /\ b6 IN s /\
    ~(ec_disc(l,b1,b2,b3,b4,b6) = ring_0 l) /\
    (!x y. SOME(x,y) IN ec_tors(l,b1,b2,b3,b4,b6) n ==> x IN s /\ y IN s)
    ==> ec_tors(subfield_generated l s,b1,b2,b3,b4,b6) n =
        ec_tors(l,b1,b2,b3,b4,b6) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `subring_generated l (s:B->bool) = subfield_generated l s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD th)]) THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
                 `b6:B`] SSA_SUBFIELD_EC) THEN
  ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; FIELD_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  REWRITE_TAC[ec_tors; EXTENSION; IN_ELIM_THM] THEN
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ec_curve]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN EQ_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[];
    SUBGOAL_THEN `(x:B) IN s /\ (y:B) IN s` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

let RING_HOMOMORPHISM_FIXES_SUBFIELD_GENERATED = prove
 (`!(l:B ring) G (g:B->B).
    field l /\ G SUBSET ring_carrier l /\
    ring_homomorphism(subfield_generated l G,subfield_generated l G) g /\
    (!x. x IN G ==> g x = x)
    ==> !x. x IN ring_carrier(subfield_generated l G) ==> g x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(G:B->bool) SUBSET ring_carrier(subfield_generated l G)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:B->B`; `I:B->B`; `subfield_generated l (G:B->bool)`;
                 `subfield_generated l (G:B->bool)`; `G:B->bool`]
         RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_HOMOMORPHISM_I; I_THM] THEN
  MATCH_MP_TAC(SET_RULE
   `(t:B->bool) SUBSET s ==> (!x. x IN s ==> P x) ==> (!x. x IN t ==> P x)`)
       THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBFIELD_OF_SUBFIELD_GENERATED_REV THEN
    EXISTS_TAC `G:B->bool` THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]]);;

let EC_TORSION_FIELD_GALOIS =
prove
 (`!(h:A->B) k l a1 a2 a3 a4 a6 (n:num).
    algebraic_extension(k,l) h /\ algebraically_closed_field l /\
    a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
    ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(ring_char k divides n)
    ==> ?s. s IN finite_galois_subfields(k,l) h /\
            FINITE {p | ec_curve(subfield_generated l s,
                                 h a1,h a2,h a3,h a4,h a6) p /\
                        group_pow (ec_group(subfield_generated l s,
                                            h a1,h a2,h a3,h a4,h a6))
                                  p n = NONE} /\
            CARD {p | ec_curve(subfield_generated l s,
                               h a1,h a2,h a3,h a4,h a6) p /\
                      group_pow (ec_group(subfield_generated l s,
                                          h a1,h a2,h a3,h a4,h a6))
                                p n = NONE} =
            n EXP 2 /\
            !g. g IN group_carrier(galois_group(k,subfield_generated l s) h)
                /\
                (!P. P IN ec_tors(subfield_generated l s,
                                  h a1,h a2,h a3,h a4,h a6) n
                     ==> ec_map g P = P)
                ==> !x. x IN s ==> g x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
      THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_DISC_MAP] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `ec_disc(k:A ring,a1,a2,a3,a4,a6)`]
          RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`] EC_TORSION_CARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
          ==> x IN ring_carrier l /\ y IN ring_carrier l /\
              separable_element(k,l) (h:A->B) x /\
              separable_element(k,l) h y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `n:num`; `x:B`; `y:B`]
           EC_TORSION_COORDS_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `SOME(x:B,y:B) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6)
        n` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x y. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
            SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n ==>
                SOME(f x,f y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `f:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `SOME(x:B,y:B)`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[ec_map];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {q:B#B | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h
      a4,h a6) n}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[option_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (h:A->B) (ring_carrier k) UNION IMAGE FST {q:B#B |
      SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n} UNION IMAGE SND
          {q:B#B | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n})
              SUBSET ring_carrier l` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                FST; SND] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated l (IMAGE (h:A->B)
      (ring_carrier k) UNION IMAGE FST {q:B#B | SOME q IN ec_tors(l,(h:A->B)
          a1,h a2,h a3,h a4,h a6) n} UNION IMAGE SND {q:B#B | SOME q IN
              ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n})) IN
                  finite_galois_subfields(k,l) (h:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_SUBFIELD_GENERATED_SEPARABLE THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                FST; SND] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_carrier(subfield_generated l (IMAGE (h:A->B) (ring_carrier
      k) UNION IMAGE FST {q:B#B | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h
          a4,h a6) n} UNION IMAGE SND {q:B#B | SOME q IN ec_tors(l,(h:A->B)
              a1,h a2,h a3,h a4,h a6) n}))` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN `(IMAGE (h:A->B) (ring_carrier k) UNION IMAGE FST {q:B#B |
      SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n} UNION IMAGE SND
          {q:B#B | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n})
              SUBSET ring_carrier(subfield_generated l (IMAGE (h:A->B)
                  (ring_carrier k) UNION IMAGE FST {q:B#B | SOME q IN
                      ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n} UNION
                          IMAGE SND {q:B#B | SOME q IN ec_tors(l,(h:A->B)
                              a1,h a2,h a3,h a4,h a6) n}))` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k ==> (h:A->B) c IN
       ring_carrier(subfield_generated l (IMAGE (h:A->B) (ring_carrier k)
           UNION IMAGE FST {q:B#B | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h
               a3,h a4,h a6) n} UNION IMAGE SND {q:B#B | SOME q IN
                   ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n}))) /\
    (!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n ==> x IN
        ring_carrier(subfield_generated l (IMAGE (h:A->B) (ring_carrier k)
            UNION IMAGE FST {q:B#B | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h
                a3,h a4,h a6) n} UNION IMAGE SND {q:B#B | SOME q IN
                    ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n})) /\ y IN
                        ring_carrier(subfield_generated l (IMAGE (h:A->B)
                            (ring_carrier k) UNION IMAGE FST {q:B#B | SOME q
                                IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6)
                                    n} UNION IMAGE SND {q:B#B | SOME q IN
                                        ec_tors(l,(h:A->B) a1,h a2,h a3,h
                                            a4,h a6) n})))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(IMAGE (h:A->B) (ring_carrier k) UNION IMAGE FST {q:B#B |
       SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n} UNION IMAGE
           SND {q:B#B | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6)
               n}) SUBSET ring_carrier(subfield_generated l (IMAGE (h:A->B)
                   (ring_carrier k) UNION IMAGE FST {q:B#B | SOME q IN
                       ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n} UNION
                           IMAGE SND {q:B#B | SOME q IN ec_tors(l,(h:A->B)
                               a1,h a2,h a3,h a4,h a6) n}))` THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                FST; SND] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_carrier(subfield_generated l (IMAGE
      (h:A->B) (ring_carrier k) UNION IMAGE FST {q:B#B | SOME q IN
          ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n} UNION IMAGE SND
              {q:B#B | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6)
                  n}))`; `(h:A->B) a1`; `(h:A->B) a2`;
                 `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`; `n:num`]
         EC_TORS_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[GSYM ec_tors] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  SUBGOAL_THEN `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6)
      n ==> (g:B->B) x = x /\ g y = y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x:B,y:B)`) THEN
    ASM_REWRITE_TAC[ec_map; option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FIXES_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                FST; SND] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Good models at 3-torsion: the cube-root analogue of the 2-torsion case    *)
(* (EC_GALOIS_GOOD_MODEL_INERTIA_FAITHFUL_TWO in FLT/ecgoodmodel.ml).        *)
(* ------------------------------------------------------------------------- *)

let INERTIA_GROUP_FIX_CUBE_UNIT = prove
 (`!(h:A->B) k l v q g x.
        field_extension(k,l) h /\ valuation_subring l v /\
        maximal_ideal (subring_generated l v) q /\
        ring_inv l (ring_of_num l 3) IN v /\
        g IN group_carrier(inertia_group(k,l) h (subring_generated l v) q) /\
        x IN ring_carrier l /\ ring_pow l x 3 IN v /\
        ring_inv l (ring_pow l x 3) IN v /\
        g(ring_pow l x 3) = ring_pow l x 3
        ==> g x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l (v:B->bool)) = v`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `subring_generated l (v:B->bool)`; `q:B->bool`]
           (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_DECOMPOSITION_GROUP; IN_ELIM_THM;
                   MAXIMAL_IMP_RING_IDEAL; SUBSET_REFL];
      DISCH_TAC THEN
      UNDISCH_TAC
       `(g:B->B) IN
        group_carrier
         (inertia_group(k,l) (h:A->B) (subring_generated l v) q)` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ASM_CASES_TAC `x = ring_0 (l:B ring)` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN v` ASSUME_TAC THENL
     [MP_TAC(SPEC `x:B` (ASSUME
       `!x. x IN ring_carrier l /\ ~(x = ring_0 l)
            ==> x IN v \/ ring_inv l (x:B) IN v`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `x = ring_mul l (ring_pow l x 3)
                       (ring_mul l (ring_inv l (x:B)) (ring_inv l x))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(RING_RULE
         `!l x y:B. x IN ring_carrier l /\ y IN ring_carrier l /\
                    ring_mul l x y = ring_1 l
                    ==> ring_mul l (ring_pow l x 3) (ring_mul l y y) = x`) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
        ASM_SIMP_TAC[IN_SUBRING_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->B) x IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(l,l) (g:B->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow l ((g:B->B) x) 3 = ring_pow l x 3` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:B`; `3`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l ((g:B->B) x) x IN q` ASSUME_TAC THENL
     [MATCH_MP_TAC(ASSUME `!x. x IN v ==> ring_sub l ((g:B->B) x) x IN q`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(g:B->B) x = x` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `ring_of_num l 3 = ring_0 (l:B ring)` THENL
     [SUBGOAL_THEN `ring_pow l (ring_sub l ((g:B->B) x) x) 3 = ring_0 l`
      MP_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `(g:B->B) x`; `x:B`] (RING_RULE
         `!l y x:B. y IN ring_carrier l /\ x IN ring_carrier l
                    ==> ring_pow l (ring_sub l y x) 3 =
                        ring_add l (ring_sub l (ring_pow l y 3)
                                               (ring_pow l x 3))
                         (ring_mul l (ring_of_num l 3)
                           (ring_sub l (ring_mul l y (ring_pow l x 2))
                                       (ring_mul l (ring_pow l y 2) x)))`))
                                           THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC(RING_RULE
         `!l a b:B. a IN ring_carrier l /\ b IN ring_carrier l
                    ==> ring_add l (ring_sub l b b) (ring_mul l (ring_0 l) a) =
                        ring_0 l`) THEN
        CONJ_TAC THEN RING_CARRIER_TAC;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB; ARITH_EQ;
                     RING_SUB_EQ_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add l (ring_pow l ((g:B->B) x) 2)
        (ring_add l (ring_mul l (g x) x) (ring_pow l x 2)) = ring_0 l`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `ring_sub l ((g:B->B) x) x`;
                     `ring_add l (ring_pow l ((g:B->B) x) 2)
                        (ring_add l (ring_mul l (g x) x) (ring_pow l x 2))`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_POW; RING_SUB_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC(RING_RULE
       `!l x y:B. x IN ring_carrier l /\ y IN ring_carrier l /\
                  ring_pow l y 3 = ring_pow l x 3
                  ==> ring_mul l (ring_sub l y x)
                        (ring_add l (ring_pow l y 2)
                          (ring_add l (ring_mul l y x) (ring_pow l x 2))) =
                      ring_0 l`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 l IN (q:B->bool)` MP_TAC THENL
     [SUBGOAL_THEN
       `ring_1 l =
        ring_mul l
         (ring_mul l (ring_mul l (ring_neg l (ring_inv l (ring_of_num l 3)))
                     (ring_mul l x (ring_inv l (ring_pow l x 3))))
            (ring_add l (ring_sub l ((g:B->B) x) x) (ring_add l x
               (ring_add l x x))))
         (ring_sub l ((g:B->B) x) x)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!l x y i j:B.
            x IN ring_carrier l /\ y IN ring_carrier l /\
            i IN ring_carrier l /\ j IN ring_carrier l /\
            ring_mul l (ring_of_num l 3) i = ring_1 l /\
            ring_mul l (ring_pow l x 3) j = ring_1 l /\
            ring_add l (ring_pow l y 2)
              (ring_add l (ring_mul l y x) (ring_pow l x 2)) = ring_0 l
            ==> ring_1 l =
                ring_mul l (ring_mul l (ring_mul l (ring_neg l i)
                   (ring_mul l x j))
                   (ring_add l (ring_sub l y x) (ring_add l x
                     (ring_add l x x))))
                 (ring_sub l y x)`) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM; RING_POW;
                     INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ];
        SUBGOAL_THEN `ring_sub l ((g:B->B) x) x IN v` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `q:B->bool`]
            RING_IDEAL_IMP_SUBSET) THEN
          ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; SUBSET];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`subring_generated l (v:B->bool)`; `q:B->bool`;
          `ring_mul l (ring_mul l (ring_neg l (ring_inv l (ring_of_num l 3)))
                      (ring_mul l x (ring_inv l (ring_pow l x 3))))
            (ring_add l (ring_sub l ((g:B->B) x) x) (ring_add l x
               (ring_add l x x))):B`;
          `ring_sub l ((g:B->B) x) x`] IN_RING_IDEAL_LMUL) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC;
                      MATCH_MP_TAC IN_SUBRING_MUL; MATCH_MP_TAC IN_SUBRING_ADD;
                      MATCH_MP_TAC IN_SUBRING_NEG])];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `q:B->bool`]
      RING_IDEAL_EQ_CARRIER) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `q:B->bool`]
      MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]);;

(* The UCD_ helpers are local lemmas.                                        *)
let EC_GALOIS_GOOD_MODEL_INERTIA_FAITHFUL_THREE =
  let OPS = tl(CONJUNCTS SUBFIELD_GENERATED) @
      [RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
       RING_OF_NUM_SUBFIELD_GENERATED; RING_CHAR_SUBFIELD_GENERATED] in
  let UCD_EC_INVARIANTS_MAP = prove
     (`!k l (h:A->B) a1 a2 a3 a4 a6.
            field k /\ ring_homomorphism(k,l) h /\
            a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN
                ring_carrier k
                /\
            a4 IN ring_carrier k /\ a6 IN ring_carrier k
            ==> ec_b2(l,h a1,h a2,h a3,h a4,h a6) =
                h(ec_b2(k,a1,a2,a3,a4,a6)) /\
                ec_b4(l,h a1,h a2,h a3,h a4,h a6) =
                    h(ec_b4(k,a1,a2,a3,a4,a6)) /\
                ec_b6(l,h a1,h a2,h a3,h a4,h a6) =
                    h(ec_b6(k,a1,a2,a3,a4,a6)) /\
                ec_jinv(l,h a1,h a2,h a3,h a4,h a6) =
                h(ec_jinv(k,a1,a2,a3,a4,a6))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ec_c4(l,h a1,h a2,h a3,h a4,h a6) = (h:A->B)(ec_c4(k,a1,a2,a3,a4,a6))`
      ASSUME_TAC THENL
       [CONV_TAC SYM_CONV THEN REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
        FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN REWRITE_TAC[ec_b2] THEN
        FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
        CONV_TAC SYM_CONV THEN REWRITE_TAC[ec_b4] THEN
        FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
        CONV_TAC SYM_CONV THEN REWRITE_TAC[ec_b6] THEN
        FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
        ALL_TAC] THEN
      REWRITE_TAC[ec_jinv; ring_div] THEN ASM_SIMP_TAC[EC_DISC_MAP] THEN
      SUBGOAL_THEN
       `ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring) /\
        ec_c4(k,a1,a2,a3,a4,a6) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8] THEN
        CONJ_TAC THEN RING_CARRIER_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL)
          THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_POW)
          THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV)
          THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_POW;
          RING_INV]) in
  let UCD_CUBE_ROOT_SEPARABLE = prove
   (`!(h:A->B) k l x.
          field_extension(k,l) h /\ ~(ring_char k = 3) /\
          x IN ring_carrier l /\ algebraic_over(k,l) h x /\
          separable_element(k,l) h (ring_pow l x 3)
          ==> separable_element(k,l) h x`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `ring_char(k:A ring) = 0` THENL
     [ASM_MESON_TAC[SEPARABLE_ELEMENT_CHAR0]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SUBGOAL_THEN `prime(ring_char(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      SEPARABLE_ELEMENT_POW_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    SUBGOAL_THEN `~(3 divides ring_char(k:A ring) EXP n)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`n:num`; `3`; `ring_char(k:A ring)`] PRIME_DIVEXP) THEN
      ASM_REWRITE_TAC[PRIME_3] THEN
      ASM_MESON_TAC[prime; ARITH_RULE `~(3 = 1)`];
      ALL_TAC] THEN
    ABBREV_TAC `N = ring_char(k:A ring) EXP n` THEN
    SUBGOAL_THEN `?q. N EXP 2 = SUC(3 * q)` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `!d r. r < 3 /\ ~(r = 0) ==> ?q. (d * 3 + r) EXP 2 = SUC(3 * q)`
      MP_TAC THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `r = 1 \/ r = 2` (DISJ_CASES_THEN SUBST1_TAC) THENL
         [ASM_ARITH_TAC;
          EXISTS_TAC `3 * d EXP 2 + 2 * d`;
          EXISTS_TAC `3 * d EXP 2 + 4 * d + 1`] THEN
        REWRITE_TAC[EXP_2; ADD1] THEN CONV_TAC NUM_RING;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`N DIV 3`; `N MOD 3`]) THEN
      MP_TAC(SPECL [`N:num`; `3`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th; GSYM(CONJUNCT1 th)]) THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      SUBFIELD_OF_SEPARABLE_CLOSURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN separable_closure(k,l) (h:A->B)` MP_TAC THENL
     [ALL_TAC; SIMP_TAC[IN_SEPARABLE_CLOSURE]] THEN
    SUBGOAL_THEN
     `ring_pow l (x:B) 3 IN separable_closure(k,l) (h:A->B) /\
      ring_pow l x N IN separable_closure(k,l) h`
    MP_TAC THENL [ASM_SIMP_TAC[IN_SEPARABLE_CLOSURE; RING_POW]; ALL_TAC] THEN
    ABBREV_TAC `t = separable_closure(k:A ring,l:B ring) h` THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `x = ring_0 l:B` THENL
     [ASM_SMT_TAC[subring_of; SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
    SUBGOAL_THEN `!j. ring_pow l (ring_pow l (x:B) 3) j IN t /\
                      ring_pow l (ring_pow l (x:B) N) j IN t` ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ring_pow] THEN
      ASM_SMT_TAC[subring_of; SUBFIELD_IMP_SUBRING_OF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l x (ring_pow l (ring_pow l x 3) q) IN (t:B->bool)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul l x (ring_pow l (ring_pow l x 3) q) =
        ring_pow l (ring_pow l (x:B) N) N` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_POW_POW; GSYM EXP_2] THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ring_pow; RING_POW_POW];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow l (ring_pow l (x:B) 3) q IN ring_carrier l /\
                  ~(ring_pow l (ring_pow l (x:B) 3) q = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `x:B = ring_mul l (ring_mul l x (ring_pow l (ring_pow l x 3) q))
                       (ring_inv l (ring_pow l (ring_pow l x 3) q))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
         RING_MUL_RID];
      ALL_TAC] THEN
    ASM_SMT_TAC[subring_of; SUBFIELD_IMP_SUBRING_OF; IN_SUBFIELD_INV]) in
  let UCD_CUBE_ROOTS_FINITE = prove
   (`!l (d:B). field l ==> FINITE {x | x IN ring_carrier l /\ ring_pow l x 3
       = d}`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `?w:B. w IN ring_carrier l /\ ring_pow l w 3 = d` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `w:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      ASM_CASES_TAC `w = ring_0 (l:B ring)` THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{ring_0 l:B}` THEN
        REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `x:B` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `x:B`; `3`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW_ZERO; ARITH_EQ];
        ALL_TAC] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (\u. ring_mul l w u)
                    {u | u IN ring_carrier l /\ ring_pow l u 3 = ring_1 (l:B
                        ring)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN
        MP_TAC(ISPECL [`l:B ring`; `3`] ROOTS_OF_UNITY_BOUND) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH_RULE `1 <= 3`];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      EXISTS_TAC `ring_mul l x (ring_inv l w):B` THEN
      SUBGOAL_THEN `ring_mul l w (ring_inv l w) = ring_1 (l:B ring) /\
                    ring_inv l w IN ring_carrier l` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!l w x i:B. w IN ring_carrier l /\ x IN ring_carrier l /\
                      i IN ring_carrier l /\ ring_mul l w i = ring_1 l
                      ==> x = ring_mul l w (ring_mul l x i)`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC(RING_RULE
         `!l w x i:B. w IN ring_carrier l /\ x IN ring_carrier l /\
                      i IN ring_carrier l /\ ring_mul l w i = ring_1 l /\
                      ring_pow l x 3 = ring_pow l w 3
                      ==> ring_pow l (ring_mul l x i) 3 = ring_1 l`) THEN
        EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:B->bool` THEN
      REWRITE_TAC[FINITE_EMPTY] THEN ASM SET_TAC[]]) in
  let UCD_SFIELD = prove
   (`!(h:A->B) k l a1 a2 a3 a4 a6.
      algebraic_extension(k,l) h /\ algebraically_closed_field l /\
      ~(ring_char k = 3) /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
      ==> ring_carrier(subfield_generated l
            (IMAGE h (ring_carrier k) UNION IMAGE FST {q:B#B | SOME q IN
                ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3} UNION IMAGE SND
                    {q:B#B | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h
                        a6) 3} UNION
             {z:B | z IN ring_carrier l /\ ?x y. SOME(x,y) IN
                 ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 /\ ring_pow l z
                     3 = ring_add l (ring_add l (ring_mul l (ring_of_num l 2)
                         y) (ring_mul l ((h:A->B) a1) x)) (h a3)})) IN
                             finite_galois_subfields(k,l) h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ec_disc(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_DISC_MAP] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `ec_disc(k:A ring,a1,a2,a3,a4,a6)`]
            RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_char(k:A ring) divides 3)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_3; prime; RING_CHAR_EQ_1; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `3`] EC_TORSION_CARD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3
            ==> x IN ring_carrier l /\ y IN ring_carrier l /\
                separable_element(k,l) (h:A->B) x /\
                separable_element(k,l) h y`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a1:A`; `a2:A`; `a3:A`;
                     `a4:A`; `a6:A`; `3`; `x:B`; `y:B`]
             EC_TORSION_COORDS_SEPARABLE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `SOME(x:B,y:B) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h
          a6) 3` THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f x y. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
              SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 ==>
                  SOME(f x,f y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6)
                      3`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                     `a4:A`; `a6:A`; `f:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`3`; `SOME(x:B,y:B)`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[ec_map];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {q:B#B | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h
        a4,h a6) 3}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[option_INJ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      SUBFIELD_OF_SEPARABLE_CLOSURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
    SUBGOAL_THEN
     `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 ==>
         separable_element(k,l) (h:A->B) (ring_add l (ring_add l (ring_mul l
             (ring_of_num l 2) y) (ring_mul l ((h:A->B) a1) x)) (h a3))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(x:B) IN separable_closure(k,l) (h:A->B) /\
        (y:B) IN separable_closure(k,l) h /\
        (h:A->B) a1 IN separable_closure(k,l) h /\
        (h:A->B) a3 IN separable_closure(k,l) h`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN
         `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l /\
          separable_element(k,l) (h:A->B) x /\ separable_element(k,l) h y`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[IN_SEPARABLE_CLOSURE];
             ASM_SIMP_TAC[IN_SEPARABLE_CLOSURE];
          ASM SET_TAC[]; ASM SET_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_add l (ring_add l (ring_mul l (ring_of_num l 2) y)
          (ring_mul l ((h:A->B) a1) x)) (h a3) IN separable_closure(k,l)
              (h:A->B)` MP_TAC THENL
       [REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC;
                      MATCH_MP_TAC IN_SUBRING_ADD; MATCH_MP_TAC IN_SUBRING_MUL;
                      MATCH_MP_TAC IN_SUBRING_NUM]);
        SIMP_TAC[IN_SEPARABLE_CLOSURE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. z IN ring_carrier l /\ (?x y. SOME(x,y) IN
        ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 /\ ring_pow l z 3 =
            ring_add l (ring_add l (ring_mul l (ring_of_num l 2) y) (ring_mul
                l ((h:A->B) a1) x)) (h a3)) ==> separable_element(k,l)
                    (h:A->B) z` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC UCD_CUBE_ROOT_SEPARABLE THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!f z. f IN group_carrier(galois_group(k,l) (h:A->B)) /\ z
        IN ring_carrier l /\ (?x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h
            a3,h a4,h a6) 3 /\ ring_pow l z 3 = ring_add l (ring_add l
                (ring_mul l (ring_of_num l 2) y) (ring_mul l ((h:A->B) a1)
                    x)) (h a3))
                        ==> (f:B->B) z IN ring_carrier l /\
                            (?x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h
                                a3,h a4,h a6) 3 /\
                                   ring_pow l (f z) 3 = ring_add l (ring_add
                                       l (ring_mul l (ring_of_num l 2) y)
                                           (ring_mul l ((h:A->B) a1) x)) (h
                                               a3))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)))) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(l,l) (f:B->B)` THEN
        REWRITE_TAC[ring_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`(f:B->B) x`; `(f:B->B) y`] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`] RING_HOMOMORPHISM_POW)
          THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z:B`; `3`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(f:B->B)((h:A->B) a1) = h a1 /\ f(h a3) = h a3`
      (fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [GSYM th]) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {z:B | z IN ring_carrier l /\ ?x y. SOME(x,y) IN
        ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 /\ ring_pow l z 3 =
            ring_add l (ring_add l (ring_mul l (ring_of_num l 2) y) (ring_mul
                l ((h:A->B) a1) x)) (h a3)}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `UNIONS (IMAGE (\q:B#B. {z | z IN ring_carrier l /\
                           ring_pow l z 3 = ring_add l (ring_add l (ring_mul
                               l (ring_of_num l 2) (SND q)) (ring_mul l
                                   ((h:A->B) a1) (FST q))) (h a3)}) {q:B#B |
                                       SOME q IN ec_tors(l,(h:A->B) a1,h a2,h
                                           a3,h a4,h a6) 3})` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
                     UCD_CUBE_ROOTS_FINITE];
        REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
                    EXISTS_PAIR_THM; FST; SND] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_GALOIS_SUBFIELD_GENERATED_SEPARABLE THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                FST; SND] THEN
    ASM_MESON_TAC[]) in
  let UCD_CUBE_ONE = prove
   (`!l v q (u:B).
          field l /\ valuation_subring l v /\
          maximal_ideal (subring_generated l v) q /\
          ring_inv l (ring_of_num l 3) IN v /\
          u IN ring_carrier l /\ ring_pow l u 3 = ring_1 l /\
          ring_sub l u (ring_1 l) IN q
          ==> u = ring_1 l`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l (v:B->bool)) = v`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l u (ring_1 l) IN (v:B->bool) /\ ring_1 l IN v`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `q:B->bool`]
          RING_IDEAL_IMP_SUBSET) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; SUBSET];
        ASM_SMT_TAC[subring_of]];
      ALL_TAC] THEN
    ASM_CASES_TAC `u = ring_1 (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ring_of_num l 3 = ring_0 (l:B ring)` THENL
     [SUBGOAL_THEN `ring_pow l (ring_sub l u (ring_1 l)) 3 = ring_0 (l:B ring)`
      MP_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `u:B`; `ring_1 l:B`] (RING_RULE
         `!l y x:B. y IN ring_carrier l /\ x IN ring_carrier l
                    ==> ring_pow l (ring_sub l y x) 3 =
                        ring_add l (ring_sub l (ring_pow l y 3)
                                               (ring_pow l x 3))
                         (ring_mul l (ring_of_num l 3)
                           (ring_sub l (ring_mul l y (ring_pow l x 2))
                                       (ring_mul l (ring_pow l y 2) x)))`))
                                           THEN
        ASM_REWRITE_TAC[RING_1; RING_POW_ONE] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC(RING_RULE
         `!l a b:B. a IN ring_carrier l /\ b IN ring_carrier l
                    ==> ring_add l (ring_sub l b b) (ring_mul l (ring_0 l) a) =
                        ring_0 l`) THEN
        CONJ_TAC THEN RING_CARRIER_TAC;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB; RING_1; ARITH_EQ;
                     RING_SUB_EQ_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add l (ring_pow l u 2) (ring_add l u (ring_1 l)) = ring_0 (l:B
         ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `ring_sub l u (ring_1 l):B`;
                     `ring_add l (ring_pow l u 2) (ring_add l u (ring_1 l)):B`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_POW; RING_1; RING_SUB_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC(RING_RULE
       `!l u:B. u IN ring_carrier l /\ ring_pow l u 3 = ring_1 l
                ==> ring_mul l (ring_sub l u (ring_1 l))
                      (ring_add l (ring_pow l u 2) (ring_add l u (ring_1 l))) =
                    ring_0 l`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 l IN (q:B->bool)` MP_TAC THENL
     [SUBGOAL_THEN
       `ring_1 l =
        ring_mul l
         (ring_mul l (ring_neg l (ring_inv l (ring_of_num l 3)))
           (ring_add l (ring_sub l u (ring_1 l))
             (ring_add l (ring_1 l) (ring_add l (ring_1 l) (ring_1 l)))))
         (ring_sub l u (ring_1 l:B))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!l u i:B. u IN ring_carrier l /\ i IN ring_carrier l /\
                    ring_mul l (ring_of_num l 3) i = ring_1 l /\
                    ring_add l (ring_pow l u 2) (ring_add l u (ring_1 l)) =
                    ring_0 l
                    ==> ring_1 l =
                        ring_mul l
                         (ring_mul l (ring_neg l i)
                           (ring_add l (ring_sub l u (ring_1 l))
                             (ring_add l (ring_1 l)
                               (ring_add l (ring_1 l) (ring_1 l)))))
                         (ring_sub l u (ring_1 l))`) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM];
        MP_TAC(ISPECL
         [`subring_generated l (v:B->bool)`; `q:B->bool`;
          `ring_mul l (ring_neg l (ring_inv l (ring_of_num l 3)))
            (ring_add l (ring_sub l u (ring_1 l))
              (ring_add l (ring_1 l) (ring_add l (ring_1 l) (ring_1 l)))):B`;
          `ring_sub l u (ring_1 l):B`] IN_RING_IDEAL_LMUL) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC;
                      MATCH_MP_TAC IN_SUBRING_MUL; MATCH_MP_TAC IN_SUBRING_ADD;
                      MATCH_MP_TAC IN_SUBRING_NEG])];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `q:B->bool`]
      RING_IDEAL_EQ_CARRIER) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `q:B->bool`]
      MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]) in
  let UCD_POW12_UNIT = prove
   (`!l v (w:B).
          valuation_subring l v /\ w IN ring_carrier l /\ ~(w = ring_0 l) /\
          ring_pow l w 12 IN v /\ ring_inv l (ring_pow l w 12) IN v
          ==> ring_pow l w 3 IN v /\ ring_inv l (ring_pow l w 3) IN v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN
     `ring_pow l (w:B) 3 IN ring_carrier l /\ ~(ring_pow l w 3 = ring_0 l) /\
      ring_pow l w 12 IN ring_carrier l /\ ~(ring_pow l w 12 = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_pow l (w:B) 3) (ring_inv l (ring_pow l w 3)) = ring_1
         l /\
      ring_mul l (ring_pow l w 12) (ring_inv l (ring_pow l w 12)) = ring_1 l /\
      ring_inv l (ring_pow l w 3) IN ring_carrier l /\
      ring_inv l (ring_pow l w 12) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_pow l (w:B) 3`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `ring_inv l (ring_pow l (w:B) 3) =
        ring_mul l (ring_inv l (ring_pow l w 12))
          (ring_mul l (ring_pow l w 3)
            (ring_mul l (ring_pow l w 3) (ring_pow l w 3)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!l w i j:B. w IN ring_carrier l /\ i IN ring_carrier l /\
                      j IN ring_carrier l /\
                      ring_mul l (ring_pow l w 3) i = ring_1 l /\
                      ring_mul l (ring_pow l w 12) j = ring_1 l
                      ==> i = ring_mul l j
                           (ring_mul l (ring_pow l w 3)
                             (ring_mul l (ring_pow l w 3) (ring_pow l w
                                 3)))`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[IN_SUBRING_MUL]];
      SUBGOAL_THEN
       `ring_pow l (w:B) 3 =
        ring_mul l (ring_pow l w 12)
          (ring_mul l (ring_inv l (ring_pow l w 3))
            (ring_mul l (ring_inv l (ring_pow l w 3))
                        (ring_inv l (ring_pow l w 3))))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!l w i:B. w IN ring_carrier l /\ i IN ring_carrier l /\
                    ring_mul l (ring_pow l w 3) i = ring_1 l
                    ==> ring_pow l w 3 =
                        ring_mul l (ring_pow l w 12)
                          (ring_mul l i (ring_mul l i i))`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[IN_SUBRING_MUL]]]) in
  let UCD_FIX_C = prove
   (`!l v q (g:B->B) c r s t u1 r1 z1 t1.
          field l /\ valuation_subring l v /\
          maximal_ideal (subring_generated l v) q /\
          ring_inv l (ring_of_num l 3) IN v /\ ring_homomorphism(l,l) g /\
          c IN ring_carrier l /\ ~(c = ring_0 l) /\
          g(ring_pow l c 3) = ring_pow l c 3 /\
          ec_cov_mul l (ec_cov_inv l (g c,g r,g s,g t)) (c,r,s,t) =
          (u1,r1,z1,t1) /\
          ring_sub l u1 (ring_1 l) IN q
          ==> g c = c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    UNDISCH_TAC
     `ec_cov_mul l (ec_cov_inv l ((g:B->B) c,g r,g s,g t)) (c,r,s,t) =
      (u1,r1,z1,t1)` THEN
    REWRITE_TAC[ec_cov_mul; ec_cov_inv; PAIR_EQ] THEN
    DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT1) THEN
    SUBGOAL_THEN `(g:B->B) c IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(l,l) (g:B->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow l ((g:B->B) c) 3 = ring_pow l c 3` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`c:B`; `3`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN `~((g:B->B) c = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_pow l ((g:B->B) c) 3 = ring_pow l c 3` THEN
      ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((g:B->B) c) (ring_inv l (g c)) = ring_1 l /\
      ring_inv l ((g:B->B) c) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `q:B->bool`; `u1:B`]
      UCD_CUBE_ONE) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `u1:B`))
        THEN
    ASM_SIMP_TAC[RING_MUL] THEN ANTS_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!l a c i:B. a IN ring_carrier l /\ c IN ring_carrier l /\
                    i IN ring_carrier l /\ ring_mul l a i = ring_1 l /\
                    ring_pow l a 3 = ring_pow l c 3
                    ==> ring_pow l (ring_mul l i c) 3 = ring_1 l`) THEN
      EXISTS_TAC `(g:B->B) c` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!l a c i:B. a IN ring_carrier l /\ c IN ring_carrier l /\
                  i IN ring_carrier l /\ ring_mul l a i = ring_1 l /\
                  ring_mul l i c = ring_1 l
                  ==> a = c`) THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `ring_inv l ((g:B->B) c)`] THEN
    ASM_REWRITE_TAC[]) in
  let UCD_FIX_Z0 = prove
   (`!(h:A->B) k l v q g c z d D0 D1.
          field_extension(k,l) h /\ valuation_subring l v /\
          maximal_ideal (subring_generated l v) q /\
          ring_inv l (ring_of_num l 3) IN v /\
          g IN group_carrier(inertia_group(k,l) h (subring_generated l v) q) /\
          ring_homomorphism(l,l) g /\
          c IN ring_carrier l /\ ~(c = ring_0 l) /\
          z IN ring_carrier l /\ ~(z = ring_0 l) /\
          d IN ring_carrier l /\ ~(d = ring_0 l) /\
          g c = c /\ g(ring_pow l z 3) = ring_pow l z 3 /\
          D0 = ring_div l d (ring_pow l c 12) /\
          D1 = ring_div l d (ring_pow l z 12) /\
          D0 IN v /\ ring_inv l D0 IN v /\ D1 IN v /\ ring_inv l D1 IN v
          ==> g z = z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SUBGOAL_THEN
     `ring_mul l c (ring_inv l c) = ring_1 l /\
      ring_mul l (ring_pow l c 12) (ring_inv l (ring_pow l c 12)) = ring_1 l /\
      ring_mul l (ring_pow l z 12) (ring_inv l (ring_pow l z 12)) =
      ring_1 (l:B ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l D0 (ring_pow l c 12) = d /\
                  ring_mul l D1 (ring_pow l z 12) = (d:B)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ring_div] THEN CONJ_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!l a b i:B. a IN ring_carrier l /\ b IN ring_carrier l /\
                    i IN ring_carrier l /\ ring_mul l b i = ring_1 l
                    ==> ring_mul l (ring_mul l a i) b = a`) THEN
      ASM_SIMP_TAC[RING_POW; RING_INV];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check ((=) `D0:B` o lhs o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o check ((=) `D1:B` o lhs o concl)) THEN
    SUBGOAL_THEN `D0 IN ring_carrier l /\ D1 IN ring_carrier (l:B ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l D0 (ring_inv l D0) = ring_1 l /\
                  ring_mul l D1 (ring_inv l D1) = ring_1 (l:B ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_MUL_LZERO; RING_POW];
      ALL_TAC] THEN
    ABBREV_TAC `w = ring_mul l z (ring_inv l (c:B))` THEN
    SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `z = ring_mul l w (c:B)` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC(RING_RULE
       `!l z c i:B. z IN ring_carrier l /\ c IN ring_carrier l /\
                    i IN ring_carrier l /\ ring_mul l c i = ring_1 l
                    ==> z = ring_mul l (ring_mul l z i) c`) THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w = ring_0 (l:B ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(z = ring_0 (l:B ring))` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow l w 12 = ring_mul l D0 (ring_inv l (D1:B))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `z:B`; `ring_inv l c:B`; `c:B`; `w:B`;
                     `D0:B`; `D1:B`; `ring_inv l D1:B`; `d:B`] (RING_RULE
       `!l z ic c w D0 D1 i1 d:B.
          z IN ring_carrier l /\ ic IN ring_carrier l /\ c IN ring_carrier l /\
          D0 IN ring_carrier l /\ D1 IN ring_carrier l /\
          i1 IN ring_carrier l /\ d IN ring_carrier l /\
          ring_mul l c ic = ring_1 l /\ ring_mul l z ic = w /\
          ring_mul l D0 (ring_pow l c 12) = d /\
          ring_mul l D1 (ring_pow l z 12) = d /\ ring_mul l D1 i1 = ring_1 l
          ==> ring_pow l w 12 = ring_mul l D0 i1`)) THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (ring_pow l w 12) = ring_mul l D1 (ring_inv l (D0:B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_POW; RING_MUL; RING_INV] THEN
      MP_TAC(ISPECL [`l:B ring`; `z:B`; `ring_inv l c:B`; `c:B`; `w:B`;
                     `D0:B`; `D1:B`; `ring_inv l D0:B`; `d:B`] (RING_RULE
       `!l z ic c w D0 D1 i0 d:B.
          z IN ring_carrier l /\ ic IN ring_carrier l /\ c IN ring_carrier l /\
          D0 IN ring_carrier l /\ D1 IN ring_carrier l /\
          i0 IN ring_carrier l /\ d IN ring_carrier l /\
          ring_mul l c ic = ring_1 l /\ ring_mul l z ic = w /\
          ring_mul l D0 (ring_pow l c 12) = d /\
          ring_mul l D1 (ring_pow l z 12) = d /\ ring_mul l D0 i0 = ring_1 l
          ==> ring_mul l (ring_pow l w 12) (ring_mul l D1 i0) = ring_1 l`))
              THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `w:B`] UCD_POW12_UNIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN `ring_pow l w 3 IN ring_carrier l /\
                  ring_pow l c 3 IN ring_carrier (l:B ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->B)(ring_pow l w 3) IN ring_carrier l` ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism(l,l) (g:B->B)`) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:B->B)(ring_mul l (ring_pow l w 3) (ring_pow l c 3)) =
      ring_mul l (g(ring_pow l w 3)) (ring_pow l c 3)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                        MATCH_MP RING_HOMOMORPHISM_POW th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_pow l w 3) (ring_pow l c 3) = ring_pow l (z:B) 3`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o check ((=) `z:B` o lhs o concl)) THEN
      MATCH_MP_TAC(RING_RULE
       `!l w c:B. w IN ring_carrier l /\ c IN ring_carrier l
                  ==> ring_mul l (ring_pow l w 3) (ring_pow l c 3) =
                      ring_pow l (ring_mul l w c) 3`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->B)(ring_pow l w 3) = ring_pow l w 3` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul l ((g:B->B)(ring_pow l w 3)) (ring_pow l c 3) =
        ring_mul l (ring_pow l w 3) (ring_pow l c 3)` MP_TAC THENL
       [MP_TAC(ASSUME `(g:B->B)(ring_pow l z 3) = ring_pow l z 3`) THEN
        MP_TAC(ASSUME
         `ring_mul l (ring_pow l w 3) (ring_pow l c 3) = ring_pow l (z:B) 3`)
        THEN
        MP_TAC(ASSUME
         `(g:B->B)(ring_mul l (ring_pow l w 3) (ring_pow l c 3)) =
          ring_mul l (g(ring_pow l w 3)) (ring_pow l c 3)`) THEN
        MESON_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN MATCH_MP_TAC(RING_RULE
       `!l a b c i:B. a IN ring_carrier l /\ b IN ring_carrier l /\
                      c IN ring_carrier l /\ i IN ring_carrier l /\
                      ring_mul l c i = ring_1 l /\
                      ring_mul l a (ring_pow l c 3) =
                      ring_mul l b (ring_pow l c 3) ==> a = b`) THEN
      MAP_EVERY EXISTS_TAC [`l:B ring`; `c:B`; `ring_inv l c:B`] THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`; `q:B->bool`;
                   `g:B->B`; `w:B`] INERTIA_GROUP_FIX_CUBE_UNIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check ((=) `z:B` o lhs o concl)) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th])) in
  let UCD_FIX_Z = prove
   (`!(h:A->B) k l v q g a1 a2 a3 a4 a6 x0 y0 c x1 y1 z.
          field_extension(k,l) h /\ valuation_subring l v /\
          maximal_ideal (subring_generated l v) q /\
          ~(ring_char l = 3) /\ ring_inv l (ring_of_num l 3) IN v /\
          g IN group_carrier(inertia_group(k,l) h (subring_generated l v) q) /\
          ring_homomorphism(l,l) g /\
          a1 IN ring_carrier l /\ a2 IN ring_carrier l /\
          a3 IN ring_carrier l /\
          a4 IN ring_carrier l /\ a6 IN ring_carrier l /\
          ~(ec_disc(l,a1,a2,a3,a4,a6) = ring_0 l) /\
          ec_jinv(l,a1,a2,a3,a4,a6) IN v /\
          ec_curve(l,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
          group_pow (ec_group(l,a1,a2,a3,a4,a6)) (SOME(x0,y0)) 3 = NONE /\
          ec_curve(l,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
          group_pow (ec_group(l,a1,a2,a3,a4,a6)) (SOME(x1,y1)) 3 = NONE /\
          c IN ring_carrier l /\
          ring_pow l c 3 = ring_add l
            (ring_add l (ring_mul l (ring_of_num l 2) y0) (ring_mul l a1 x0))
                a3 /\
          z IN ring_carrier l /\
          ring_pow l z 3 = ring_add l
            (ring_add l (ring_mul l (ring_of_num l 2) y1) (ring_mul l a1 x1))
                a3 /\
          g c = c /\ g(ring_pow l z 3) = ring_pow l z 3
          ==> g z = z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
                   `a6:B`; `x0:B`; `y0:B`; `c:B`]
           EC_DEURING_FORM_VALUATION_SUBRING) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`al0:B`; `s0:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check ((=) `s0:B` o lhs o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o check ((=) `al0:B` o lhs o concl)) THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
                   `a6:B`; `x1:B`; `y1:B`; `z:B`]
           EC_DEURING_FORM_VALUATION_SUBRING) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`al1:B`; `s1:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check ((=) `s1:B` o lhs o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o check ((=) `al1:B` o lhs o concl)) THEN
    SUBGOAL_THEN `~(c = ring_0 l) /\ x0 IN ring_carrier l /\
                  s0 IN ring_carrier l /\ (y0:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(c,x0,s0,y0) IN ec_covs(l:B ring)` THEN
      REWRITE_TAC[ec_covs; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0 l) /\ x1 IN ring_carrier l /\
                  s1 IN ring_carrier l /\ (y1:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(z,x1,s1,y1) IN ec_covs(l:B ring)` THEN
      REWRITE_TAC[ec_covs; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
                   `c:B`; `x0:B`; `s0:B`; `y0:B`] EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
                   `z:B`; `x1:B`; `s1:B`; `y1:B`] EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_disc(l:B ring,a1,a2,a3,a4,a6) IN ring_carrier l`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`; `q:B->bool`;
                   `g:B->B`; `c:B`; `z:B`; `ec_disc(l:B ring,a1,a2,a3,a4,a6)`;
                   `ec_disc(l,al0,ring_0 l,ring_1 l,ring_0 l,ring_0 (l:B
                       ring))`;
                   `ec_disc(l,al1,ring_0 l,ring_1 l,ring_0 l,ring_0 (l:B
                       ring))`]
           UCD_FIX_Z0) THEN
    ASM_REWRITE_TAC[]) in
  let UCD_FIX_PSI = prove
   (`!l (g:B->B) a1 a3 x y.
          ring_homomorphism(l,l) g /\
          a1 IN ring_carrier l /\ a3 IN ring_carrier l /\
          x IN ring_carrier l /\ y IN ring_carrier l /\
          g a1 = a1 /\ g a3 = a3 /\ g x = x /\ g y = y
          ==> g(ring_add l (ring_add l (ring_mul l (ring_of_num l 2) y)
                  (ring_mul l a1 x)) a3) =
              ring_add l (ring_add l (ring_mul l (ring_of_num l 2) y)
                  (ring_mul l a1 x)) a3`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                                       MATCH_MP RING_HOMOMORPHISM_MUL th;
                                       MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                                           th;
                                       RING_ADD; RING_MUL; RING_OF_NUM])) in
  let UCD_FIXED_GENERATED = prove
   (`!(g:B->B) l m t.
          field l /\ m subfield_of l /\
          ring_homomorphism(subfield_generated l m,subfield_generated l m) g /\
          t SUBSET m /\ (!x. x IN t ==> g x = x)
          ==> !x. x IN ring_carrier(subfield_generated l t) ==> g x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `g:B->B`]
      SUBFIELD_OF_FIXPOINTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; ring_endomorphism]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_SUBFIELD_GENERATED_REV) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `{x:B | x IN m /\ g x = x}`; `t:B->bool`]
      SUBFIELD_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; SET_TAC[]]) in
  prove
   (`!(h:A->B) k l a1 a2 a3 a4 a6.
      algebraic_extension(k,l) h /\ algebraically_closed_field l /\
      ~(ring_char k = 3) /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
      ==> ?s. s IN finite_galois_subfields(k,l) h /\
              !m v q.
                m subfield_of l /\ s SUBSET m /\
                valuation_subring (subfield_generated l m) v /\
                maximal_ideal (subring_generated (subfield_generated l m) v)
                    q /\
                ring_inv l (ring_of_num l 3) IN v /\
                h(ec_jinv(k,a1,a2,a3,a4,a6)) IN v
                ==> ?u r z t b1 b2 b3 b4 b6.
                      (u,r,z,t) IN ec_covs(subfield_generated l m) /\
                      ec_cov(subfield_generated l m,h a1,h a2,h a3,h a4,h a6)
                            (u,r,z,t) =
                      (subfield_generated l m,b1,b2,b3,b4,b6) /\
                      b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
                      ~(ec_disc(subfield_generated l m,b1,b2,b3,b4,b6) =
                        ring_0 l) /\
                      ring_inv l (ec_disc(subfield_generated l
                          m,b1,b2,b3,b4,b6))
                      IN v /\
                      !g. g IN group_carrier
                                (inertia_group(k,subfield_generated l m) h
                                  (subring_generated (subfield_generated l m)
                                      v)
                                  q) /\
                          (!P. P IN ec_tors(subfield_generated l m,h a1,h a2,
                                            h a3,h a4,h a6) 3
                               ==> ec_map g P = P) /\
                          (?u1 r1 z1 t1.
                             ec_cov_mul (subfield_generated l m)
                               (ec_cov_inv (subfield_generated l m)
                                 (g u,g r,g z,g t)) (u,r,z,t) = (u1,r1,z1,t1)
                                     /\
                             u1 IN v /\ ring_inv l u1 IN v /\
                             r1 IN v /\ z1 IN v /\ t1 IN v /\
                             ring_sub l u1 (ring_1 l) IN q /\
                             r1 IN q /\ z1 IN q /\ t1 IN q)
                          ==> !x. x IN s ==> g x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ec_disc(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_DISC_MAP] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `ec_disc(k:A ring,a1,a2,a3,a4,a6)`]
            RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_char(k:A ring) divides 3)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_3; prime; RING_CHAR_EQ_1; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_char(l:B ring) = 3)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num l 3 = ring_0 (l:B ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `3`] EC_TORSION_CARD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3
            ==> x IN ring_carrier l /\ y IN ring_carrier l`
    ASSUME_TAC THENL
     [SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?x0 y0. SOME(x0,y0) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 SUBSET {NONE}`
      MP_TAC THENL
       [REWRITE_TAC[SUBSET; IN_SING; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
      REWRITE_TAC[FINITE_SING; CARD_SING] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x0:B) IN ring_carrier l /\ (y0:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `ring_add l (ring_add l (ring_mul l (ring_of_num l 2) y0)
                      (ring_mul l ((h:A->B) a1) x0)) (h a3)`; `3`]
           ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    SUBGOAL_THEN `(h:A->B) a1 IN ring_carrier l /\ (h:A->B) a3 IN
        ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    ANTS_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] UCD_SFIELD) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `gens = IMAGE h (ring_carrier k) UNION IMAGE FST {q:B#B | SOME q IN
         ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3} UNION IMAGE SND {q:B#B
             | SOME q IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3} UNION
             {z:B | z IN ring_carrier l /\ ?x y. SOME(x,y) IN
                 ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 /\ ring_pow l z
                     3 = ring_add l (ring_add l (ring_mul l (ring_of_num l 2)
                         y) (ring_mul l ((h:A->B) a1) x)) (h a3)}` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(gens:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "gens" THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  FORALL_PAIR_THM; FST; SND] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:B) IN gens /\ (x0:B) IN gens /\ (y0:B) IN gens`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "gens" THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM; FST; SND]
      THEN REPEAT CONJ_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_carrier(subfield_generated l (gens:B->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`m:B->bool`; `v:B->bool`; `q:B->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(gens:B->bool) SUBSET m` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `gens:B->bool`]
             SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      UNDISCH_TAC
       `ring_carrier(subfield_generated l (gens:B->bool)) SUBSET m` THEN
      UNDISCH_TAC `(gens:B->bool) SUBSET ring_carrier l` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN m` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN UNDISCH_TAC `(gens:B->bool) SUBSET m` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      EXPAND_TAC "gens" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3
            ==> x IN m /\ y IN m`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `(gens:B->bool) SUBSET m` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
      EXPAND_TAC "gens" THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM; FST; SND]
      THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:B) IN m /\ (x0:B) IN m /\ (y0:B) IN m` STRIP_ASSUME_TAC
    THENL
     [UNDISCH_TAC `(gens:B->bool) SUBSET m` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field(subfield_generated l (m:B->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `field_extension(k,subfield_generated l m) (h:A->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,subfield_generated l m) (h:A->B)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension(k,subfield_generated l m) (h:A->B)` THEN
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_disc(subfield_generated l m,(h:A->B) a1,h a2,h a3,h a4,h a6) =
      ec_disc(l,h a1,h a2,h a3,h a4,h a6)` ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN REWRITE_TAC OPS;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_jinv(subfield_generated l m,h a1,h a2,h a3,h a4,h a6) =
      (h:A->B)(ec_jinv(k,a1,a2,a3,a4,a6))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (m:B->bool)`;
                     `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
             UCD_EC_INVARIANTS_MAP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `m:B->bool`; `(h:A->B) a1`; `(h:A->B) a2`;
                   `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`; `3`]
           EC_TORS_SUBFIELD_GENERATED) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3
            ==> ec_curve(subfield_generated l m,h a1,h a2,h a3,h a4,h a6)
                  (SOME(x,y)) /\
                group_pow (ec_group(subfield_generated l m,h a1,h a2,h a3,h a4,
                  h a6)) (SOME(x,y)) 3 = NONE`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME
       `ec_tors(subfield_generated l m,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 =
        ec_tors(l,h a1,h a2,h a3,h a4,h a6) 3`)] THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (subfield_generated l m) (ring_of_num l 3) =
      ring_inv l (ring_of_num l 3:B)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `3`] RING_OF_NUM) THEN
      ASM_SIMP_TAC[RING_OF_NUM_SUBFIELD_GENERATED;
                   CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `v:B->bool`;
                   `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`; `(h:A->B) a4`;
                   `(h:A->B) a6`; `x0:B`; `y0:B`; `c:B`]
           EC_DEURING_FORM_VALUATION_SUBRING) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC(CARRIER_SUBFIELD_GENERATED_SUBFIELD :: OPS); ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`al0:B`; `s0:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check ((=) `s0:B` o lhs o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o check ((=) `al0:B` o lhs o concl)) THEN
    SUBGOAL_THEN `~(c = ring_0 (l:B ring)) /\ (s0:B) IN m` STRIP_ASSUME_TAC
    THENL
     [UNDISCH_TAC `(c,x0,s0,y0) IN ec_covs(subfield_generated l (m:B->bool))`
      THEN REWRITE_TAC([ec_covs; IN_ELIM_THM; PAIR_EQ] @ OPS) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    ABBREV_TAC
     `D0 = ec_disc(subfield_generated l m,al0,ring_0(subfield_generated l m),
                   ring_1(subfield_generated l m),ring_0(subfield_generated l
                       m),
                   ring_0(subfield_generated l (m:B->bool)))` THEN
    SUBGOAL_THEN `~(D0 = ring_0 (l:B ring)) /\ ring_inv l D0 IN v`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `(D0:B) IN ring_carrier(subfield_generated l m)`
      ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `~(D0 = ring_0 (l:B ring))` ASSUME_TAC THENL
       [UNDISCH_TAC `~(D0 = ring_0(subfield_generated l (m:B->bool)))` THEN
        REWRITE_TAC OPS;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `m:B->bool`; `D0:B`]
             RING_INV_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`c:B`; `x0:B`; `s0:B`; `y0:B`; `al0:B`;
      `ring_0(subfield_generated l (m:B->bool))`;
      `ring_1(subfield_generated l (m:B->bool))`;
      `ring_0(subfield_generated l (m:B->bool))`;
      `ring_0(subfield_generated l (m:B->bool))`] THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1] THEN
    X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_carrier(subring_generated (subfield_generated l m) (v:B->bool)) = v`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (m:B->bool)`;
                   `subring_generated (subfield_generated l m) (v:B->bool)`;
                   `q:B->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_DECOMPOSITION_GROUP; IN_ELIM_THM;
                   MAXIMAL_IMP_RING_IDEAL; SUBSET_REFL];
      DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[th; IN_ELIM_THM] (ASSUME
       `(g:B->B) IN
        group_carrier
         (inertia_group(k,subfield_generated l m) (h:A->B)
           (subring_generated (subfield_generated l m) v) q)`))) THEN
      STRIP_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (g:B->B)((h:A->B) x) = h x`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(g:B->B) IN
        group_carrier(galois_group(k,subfield_generated l m) (h:A->B))` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3
            ==> (g:B->B) x = x /\ g y = y`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `SOME(x:B,y:B)` o check (is_forall o concl) o
        check (free_in `ec_map:(B->B)->(B#B)option->(B#B)option` o concl)) THEN
      REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN DISCH_THEN MATCH_MP_TAC
          THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->B) x0 = x0 /\ g y0 = y0` STRIP_ASSUME_TAC THENL
     [ACCEPT_TAC(MATCH_MP (SPECL [`x0:B`; `y0:B`] (ASSUME
        `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 ==>
            (g:B->B) x = x /\ g y = y`))
        (ASSUME `SOME(x0:B,y0:B) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h
            a6) 3`));
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3
            ==> (g:B->B)(ring_add l (ring_add l (ring_mul l (ring_of_num l 2)
                y)
                  (ring_mul l (h a1) x)) (h a3)) =
                ring_add l (ring_add l (ring_mul l (ring_of_num l 2) y)
                  (ring_mul l (h a1) x)) (h a3)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(MATCH_MP (SPECL [`x:B`; `y:B`] (ASSUME
        `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 ==>
            x IN m /\ y IN m`))
        (ASSUME `SOME(x:B,y:B) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6)
            3`)) THEN
      MP_TAC(MATCH_MP (SPECL [`x:B`; `y:B`] (ASSUME
        `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 ==>
            (g:B->B) x = x /\ g y = y`))
        (ASSUME `SOME(x:B,y:B) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6)
            3`)) THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `g:B->B`;
                     `(h:A->B) a1`; `(h:A->B) a3`; `x:B`; `y:B`] UCD_FIX_PSI)
                         THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; REWRITE_TAC OPS];
      ALL_TAC] THEN
    ASSUME_TAC(MATCH_MP (SPECL [`x0:B`; `y0:B`] (ASSUME
        `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 ==>
            (g:B->B)(ring_add l (ring_add l (ring_mul l (ring_of_num l 2) y)
                (ring_mul l (h a1) x)) (h a3)) = ring_add l (ring_add l
                    (ring_mul l (ring_of_num l 2) y) (ring_mul l (h a1) x))
                        (h a3)`))
        (ASSUME `SOME(x0:B,y0:B) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h
            a6) 3`)) THEN
    MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `v:B->bool`;
        `q:B->bool`;
                   `g:B->B`; `c:B`; `x0:B`; `s0:B`; `y0:B`; `u1:B`; `r1:B`;
                   `z1:B`; `t1:B`] UCD_FIX_C) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC(CARRIER_SUBFIELD_GENERATED_SUBFIELD :: OPS); DISCH_TAC] THEN
    SUBGOAL_THEN
     `!z x y. z IN ring_carrier l /\
              SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 /\
              ring_pow l z 3 =
              ring_add l (ring_add l (ring_mul l (ring_of_num l 2) y)
                (ring_mul l (h a1) x)) (h a3)
              ==> (g:B->B) z = z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASSUME_TAC(MATCH_MP (SPECL [`x:B`; `y:B`] (ASSUME
        `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) 3 ==>
            (g:B->B)(ring_add l (ring_add l (ring_mul l (ring_of_num l 2) y)
                (ring_mul l (h a1) x)) (h a3)) = ring_add l (ring_add l
                    (ring_mul l (ring_of_num l 2) y) (ring_mul l (h a1) x))
                        (h a3)`))
        (ASSUME `SOME(x:B,y:B) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6)
            3`)) THEN
      SUBGOAL_THEN `(z:B) IN m` ASSUME_TAC THENL
       [UNDISCH_TAC `(gens:B->bool) SUBSET m` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "gens" THEN
        REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
        DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXISTS_TAC [`x:B`; `y:B`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (m:B->bool)`;
                     `v:B->bool`; `q:B->bool`; `g:B->B`; `(h:A->B) a1`;
                     `(h:A->B) a2`; `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B)
                         a6`;
                     `x0:B`; `y0:B`; `c:B`; `x:B`; `y:B`; `z:B`] UCD_FIX_Z)
                         THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC(CARRIER_SUBFIELD_GENERATED_SUBFIELD :: OPS);
        SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC UCD_FIXED_GENERATED THEN
    EXISTS_TAC `m:B->bool` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "gens" THEN
    REWRITE_TAC[IN_UNION; TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
                FORALL_AND_THM; FORALL_IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
                FST; SND] THEN
    MP_TAC(ASSUME `!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h
        a6) 3 ==> (g:B->B) x = x /\ g y = y`) THEN
    MP_TAC(ASSUME `!x. x IN ring_carrier k ==> (g:B->B)((h:A->B) x) = h x`)
    THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `ring_pow l
        (z:B) 3`)) (concl th) && is_forall (concl th))) THEN
    SMT_TAC[]);;
