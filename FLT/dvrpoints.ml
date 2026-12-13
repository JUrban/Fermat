(* ========================================================================= *)
(* Points of a reduced finite free algebra in complete DVRs. The file needs  *)
(* FLT/dvrextension.ml, Algebra/primary.ml and FLT/artinlocal.ml.            *)
(*                                                                           *)
(*   FREE_REDUCED_COMPLETE_DVR_POINTS:                                       *)
(*   O is a DVR with a residue map onto a finite field, adically complete    *)
(*   at its kernel and of characteristic 0, and R is reduced with a free     *)
(*   O-basis. Then there are points chi_i : R -> A_i (i < n) into complete   *)
(*   DVRs A_i with finite residue fields and characteristic 0, finite over   *)
(*   O with local structure maps; the chi_i are O-algebra maps and jointly   *)
(*   injective.                                                              *)
(*                                                                           *)
(*   INTEGRAL_LOCAL_ALGEBRA_POINT_LOCAL and                                  *)
(*   FREE_REDUCED_LOCAL_COMPLETE_DVR_POINTS: for R local the points are      *)
(*   local.                                                                  *)
(*                                                                           *)
(*   MINIMAL_PRIME_COMPLETE_DVR_POINT: the point at one minimal prime p,     *)
(*   into the integral closure of O in the fraction field of R/p.            *)
(*                                                                           *)
(*   FREE_BASIS_FINITE_ALGEBRA, FREE_BASIS_MUL_EQ_0,                         *)
(*   FREE_BASIS_MINIMAL_PRIME_PREIMAGE and FREE_BASIS_QUOTIENT_RING_FINITE   *)
(*   (generic).                                                              *)
(*                                                                           *)
(* Proofs: the minimal primes of the Noetherian R are finitely many and      *)
(* miss O; the integral closure of O in the fraction field of R/p is a       *)
(* complete DVR finite over O (COMPLETE_DVR_INTEGRAL_CLOSURE); the minimal   *)
(* primes meet in the nilradical, which is 0.                                *)
(* ========================================================================= *)

needs "FLT/dvrextension.ml";;
needs "Algebra/primary.ml";;
needs "FLT/artinlocal.ml";;

(* ------------------------------------------------------------------------- *)
(* Free algebras over a domain. For a ring homomorphism h : r -> s with a    *)
(* free basis w of n elements (free_basis of Library/ring_det.ml), s is a    *)
(* finite r-algebra (FREE_BASIS_FINITE_ALGEBRA). Over a domain r, h(c) x = 0 *)
(* forces c = 0 or x = 0, by the coordinates of h(c) x                       *)
(* (FREE_BASIS_MUL_EQ_0). So for s Noetherian a minimal prime p of s, an     *)
(* associated prime of s (MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED of       *)
(* Algebra/primary.ml) and so made of zero divisors, contains no h(c) with c *)
(* nonzero: r -> s/p is injective (FREE_BASIS_MINIMAL_PRIME_PREIMAGE).       *)
(* If r has a residue map pl onto a finite field and j is an ideal of s      *)
(* containing h(ker pl), then s/j is finite: the coset of sum_i h(c_i) w_i   *)
(* depends only on the residues of the c_i                                   *)
(* (FREE_BASIS_QUOTIENT_RING_FINITE).                                        *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_FINITE_ALGEBRA = prove
 (`!(r:A ring) (s:B ring) (h:A->B) n w.
        ring_homomorphism(r,s) h /\ free_basis (r,s) h n w
        ==> finite_algebra (r,s) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[algebra_module] o
    MATCH_MP MODULE_SPAN_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[finite_algebra; algebra_module; finitely_generated_module;
                  RING_ADDITIVE_GROUP] THEN
  EXISTS_TAC `IMAGE (w:num->B) {i | i < n}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[RING_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_SUM THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN
  SUBGOAL_THEN `(c:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let FREE_BASIS_MUL_EQ_0 = prove
 (`!(r:A ring) (s:B ring) (h:A->B) n w c x.
        integral_domain r /\ ring_homomorphism(r,s) h /\
        free_basis (r,s) h n w /\
        c IN ring_carrier r /\ x IN ring_carrier s /\
        ring_mul s (h c) x = ring_0 s
        ==> c = ring_0 r \/ x = ring_0 s`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `c:A = ring_0 r` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i < n ==> ring_mul r (c:A) ((a:num->A) i) = ring_0 r`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `\i. ring_mul r (c:A) ((a:num->A) i)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    TRANS_TAC EQ_TRANS `ring_mul s ((h:A->B) c) x` THEN CONJ_TAC THENL
     [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      (MATCH_MP RING_HOMOMORPHISM_MUL th)
      (CONJ (ASSUME `(c:A) IN ring_carrier r`)
            (MATCH_MP (ASSUME
              `!i. i < n ==> (a:num->A) i IN ring_carrier r`)
              (ASSUME `(i:num) < n`)))]) THEN
    MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (a:num->A) i = ring_0 r` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A`; `(a:num->A) i`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[]);;

let FREE_BASIS_MINIMAL_PRIME_PREIMAGE = prove
 (`!(r:A ring) (s:B ring) (h:A->B) n w p c.
        integral_domain r /\ noetherian_ring s /\ ring_homomorphism(r,s) h /\
        free_basis (r,s) h n w /\ minimal_prime_ideal s p /\
        c IN ring_carrier r /\ h c IN p
        ==> c = ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `ring_module (s:B ring)`; `p:B->bool`]
    MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE;
                  MODULE_ANNIHILATOR_RING_MODULE] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `minimal_prime_ideal s (p:B->bool)` THEN
    REWRITE_TAC[minimal_prime_ideal; minimal_prime_over; SING_SUBSET] THEN
    MESON_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[associated_primes; IN_ELIM_THM; element_annihilator;
              ring_module; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_mul s ((h:A->B) c) y = ring_0 s` ASSUME_TAC THENL
   [UNDISCH_TAC `(h:A->B) c IN p` THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM th]) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y:B = ring_0 s)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `prime_ideal s (p:B->bool)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `p:B->bool`)) THEN
    ASM_REWRITE_TAC[prime_ideal; proper_ideal] THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier s /\ ring_mul s a (ring_0 s) = ring_0 s} =
      ring_carrier (s:B ring)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[RING_MUL_RZERO];
      REWRITE_TAC[PSUBSET_IRREFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `n:num`; `w:num->B`;
                 `c:A`; `y:B`] FREE_BASIS_MUL_EQ_0) THEN
  ASM_REWRITE_TAC[]);;

let FREE_BASIS_QUOTIENT_RING_FINITE = prove
 (`!(r:A ring) (k:K ring) (pl:A->K) (s:B ring) (h:A->B) n w j.
        residue_map (r,k) pl /\ FINITE(ring_carrier k) /\
        ring_homomorphism(r,s) h /\ free_basis (r,s) h n w /\
        ring_ideal s j /\
        (!c. c IN ring_kernel (r,k) pl ==> h c IN j)
        ==> FINITE(ring_carrier(quotient_ring s j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,k) (pl:A->K)` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?sg:K->A. !y. y IN ring_carrier k
                  ==> sg y IN ring_carrier r /\ (pl:A->K)(sg y) = y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM; GSYM SKOLEM_THM] THEN
    UNDISCH_TAC `residue_map (r,k) (pl:A->K)` THEN
    REWRITE_TAC[residue_map; ring_epimorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\f:num->K. ring_coset s j
       (ring_sum s {i | i < n}
          (\i. ring_mul s ((h:A->B)((sg:K->A)(f i))) ((w:num->B) i))))
     (cartesian_product {i | i < n} (\i:num. ring_carrier (k:K ring)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN
    DISJ2_TAC THEN ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:B`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `RESTRICTION {i | i < n} (\i. (pl:A->K) ((c:num->A) i))` THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (h:A->B) ((sg:K->A) (RESTRICTION {i | i < n}
                         (\i. (pl:A->K) ((c:num->A) i)) i)) IN
            ring_carrier s /\
            ring_sub r (c i) (sg (RESTRICTION {i | i < n}
                         (\i. pl (c i)) i)) IN ring_kernel (r,k) pl /\
            sg (RESTRICTION {i | i < n} (\i. pl (c i)) i) IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(pl:A->K) ((c:num->A) i) IN ring_carrier k /\
                  (c:num->A) i IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      (MATCH_MP RING_HOMOMORPHISM_SUB th)
      (CONJ (ASSUME `(c:num->A) i IN ring_carrier r`)
            (CONJUNCT1(MATCH_MP (ASSUME
               `!y. y IN ring_carrier k
                    ==> (sg:K->A) y IN ring_carrier r /\
                        (pl:A->K) (sg y) = y`)
               (ASSUME `(pl:A->K) ((c:num->A) i) IN ring_carrier k`))))]) THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_SUM] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    REWRITE_TAC[RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:num) < n`) o check (fun th ->
    is_forall(concl th) && is_conj(rand(snd(dest_forall(concl th)))))) THEN
  STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUB_RDISTRIB o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB
    (ASSUME `ring_homomorphism(r,s) (h:A->B)`))
    (CONJ (ASSUME `(c:num->A) i IN ring_carrier r`)
          (ASSUME `(sg:K->A) (RESTRICTION {i | i < n}
                     (\i. (pl:A->K) ((c:num->A) i)) i) IN ring_carrier r`)))]
  THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The point at a minimal prime.                                             *)
(* O is a DVR with a residue map pl onto a finite field k, adically complete *)
(* at the kernel of pl and of characteristic 0, and R has a free O-basis.    *)
(* For a minimal prime p of R, O -> D = R/p is injective                     *)
(* (FREE_BASIS_MINIMAL_PRIME_PREIMAGE) and extends to h : Frac O -> F =      *)
(* fraction_ring D (fraction_field_map, FRACTION_FIELD_MAP). The images in F *)
(* of the basis are integral over O, hence algebraic over Frac O, so the     *)
(* subring L of F that they generate with h(Frac O) is a finite extension of *)
(* Frac O (FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION,                    *)
(* FINITE_EXTENSION_FREE_BASIS), of nonzero degree in characteristic 0. By   *)
(* COMPLETE_DVR_INTEGRAL_CLOSURE the integral closure A of O in L is a DVR,  *)
(* adically complete at a maximal ideal M and free over O. The structure map *)
(* O -> A is injective and integral, hence local (INTEGRAL_EXTENSION_UNIT),  *)
(* so A/M is finite (FREE_BASIS_QUOTIENT_RING_FINITE), and ring_char A = 0.  *)
(* The composite R -> D -> F lands in A, since R is integral over O and      *)
(* spanned by the basis, and its kernel is p                                 *)
(* (MINIMAL_PRIME_COMPLETE_DVR_POINT).                                       *)
(* ------------------------------------------------------------------------- *)

let MINIMAL_PRIME_COMPLETE_DVR_POINT = prove
 (`!(O:B ring) (k:K ring) (pl:B->K) (R:X ring) (hR:B->X) n w p.
        residue_map (O,k) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,k) pl) /\
        FINITE(ring_carrier k) /\ ring_char O = 0 /\
        ring_homomorphism(O,R) hR /\ free_basis (O,R) hR n w /\
        minimal_prime_ideal R p
        ==> ?(A:((X->bool)#(X->bool)->bool) ring) hA chi.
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
         ==> (h:(B#B->bool)->(X->bool)#(X->bool)->bool) y IN ring_carrier L) /\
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
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Points into complete DVRs. For R reduced (radical R {0} = {0}) and free   *)
(* over O, the points at its finitely many minimal primes                    *)
(* (FINITE_MINIMAL_PRIMES_OVER), indexed by i < n, are O-algebra maps        *)
(* chi_i : R -> A_i into complete DVRs with finite residue fields and        *)
(* characteristic 0, finite over O with local structure maps; they are       *)
(* jointly injective since the minimal primes meet in the nilradical         *)
(* (NILRADICAL_EQ_INTERS_MINIMAL_PRIMES):                                    *)
(* FREE_REDUCED_COMPLETE_DVR_POINTS. An O-algebra map from a local ring      *)
(* integral over O into a local ring with a local structure map is local:    *)
(* the preimage of the maximal ideal is a prime lying over the maximal ideal *)
(* of O, hence maximal (MAXIMAL_IDEAL_INTEGRAL_EXTENSION), hence the maximal *)
(* ideal (INTEGRAL_LOCAL_ALGEBRA_POINT_LOCAL). For R local the points are    *)
(* local (FREE_REDUCED_LOCAL_COMPLETE_DVR_POINTS).                           *)
(* ------------------------------------------------------------------------- *)

let FREE_REDUCED_COMPLETE_DVR_POINTS = prove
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
                       (!c. c IN ring_carrier O ==> chi i (hR c) = hA i c)) /\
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
                   `(f:num->X->bool) i`] MINIMAL_PRIME_COMPLETE_DVR_POINT) THEN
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
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < (nm:num)`) o check
      (fun th -> is_forall(concl th) &&
                 fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
                 is_conj(rand(snd(dest_forall(concl th)))))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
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
    ASM_SIMP_TAC[GSYM NILRADICAL_EQ_INTERS_MINIMAL_PRIMES; IN_SING]]);;

let INTEGRAL_LOCAL_ALGEBRA_POINT_LOCAL = prove
 (`!(O:B ring) (R:X ring) (A:Y ring) (hR:B->X) (hA:B->Y) chi x.
        local_ring O /\ local_ring R /\ local_ring A /\
        integral_extension (O,R) hR /\ ring_homomorphism(O,A) hA /\
        (!c. c IN ring_carrier O /\ ring_unit A (hA c) ==> ring_unit O c) /\
        ring_homomorphism(R,A) chi /\
        (!c. c IN ring_carrier O ==> chi(hR c) = hA c) /\
        x IN ring_carrier R /\ ring_unit A (chi x)
        ==> ring_unit R x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `q = {y | y IN ring_carrier R /\
                       (chi:X->Y) y IN {z | z IN ring_carrier A /\
                                            ~ring_unit A z}}` THEN
  SUBGOAL_THEN `prime_ideal R (q:X->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `A:Y ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MAXIMAL_IMP_PRIME_IDEAL THEN
    ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal R (q:X->bool)` MP_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `R:X ring`; `hR:B->X`; `q:X->bool`]
      MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
    EXPAND_TAC "q" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `c:B` THEN
    ASM_CASES_TAC `(c:B) IN ring_carrier O` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(hR:B->X) c IN ring_carrier R /\ (hA:B->Y) c IN ring_carrier A`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    EQ_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ASM_SMT_TAC[]];
    ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]] THEN
  EXPAND_TAC "q" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[]);;

let FREE_REDUCED_LOCAL_COMPLETE_DVR_POINTS = prove
 (`!(O:B ring) (k:K ring) (pl:B->K) (R:X ring) (hR:B->X) r w.
        residue_map (O,k) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,k) pl) /\
        FINITE(ring_carrier k) /\ ring_char O = 0 /\
        local_ring R /\ ring_homomorphism(O,R) hR /\ free_basis (O,R) hR r w /\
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
                       (!x. x IN ring_carrier R /\ ring_unit (A i) (chi i x)
                            ==> ring_unit R x)) /\
              (!x. x IN ring_carrier R /\
                   (!i. i < n ==> chi i x = ring_0 (A i))
                   ==> x = ring_0 R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `k:K ring`; `pl:B->K`; `R:X ring`; `hR:B->X`;
                 `r:num`; `w:num->X`] FREE_REDUCED_COMPLETE_DVR_POINTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `A:num->((X->bool)#(X->bool)->bool) ring`
    (X_CHOOSE_THEN `hA:num->B->(X->bool)#(X->bool)->bool`
     (X_CHOOSE_THEN `chi:num->X->(X->bool)#(X->bool)->bool`
        STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `A:num->((X->bool)#(X->bool)->bool) ring`;
    `hA:num->B->(X->bool)#(X->bool)->bool`;
    `chi:num->X->(X->bool)#(X->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < (n:num)`) o check
    (fun th -> is_forall(concl th) &&
               fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
               is_conj(rand(snd(dest_forall(concl th)))))) THEN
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
  MATCH_MP_TAC FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION THEN
  MATCH_MP_TAC FREE_BASIS_FINITE_ALGEBRA THEN
  MAP_EVERY EXISTS_TAC [`r:num`; `w:num->X`] THEN ASM_REWRITE_TAC[]);;
