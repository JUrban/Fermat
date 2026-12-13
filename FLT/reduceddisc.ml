(* ========================================================================= *)
(* A reduced Hecke algebra has a nonzero discriminant: if HA has a free      *)
(* Z-basis and no nonzero nilpotents, the discriminant of the basis is       *)
(* nonzero, so that HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE holds with  *)
(* HA reduced in place of its discriminant hypothesis. The file needs        *)
(* ANT/finite_field_trace.ml and FLT/heckepoints.ml.                         *)
(*                                                                           *)
(*   FREE_REDUCED_ALGEBRA_FIELD_SPLIT,                                       *)
(*   TRACE_FORM_NONDEGENERATE_REDUCED_CHAR_0 and                             *)
(*   BASIS_DISCRIMINANT_NONZERO_REDUCED_CHAR_0 (generic): a reduced          *)
(*   algebra with a finite free basis over a field K splits off a field      *)
(*   factor not killing a given nonzero element (the analogue of             *)
(*   FINITE_REDUCED_RING_SPLIT of ANT/finite_field_trace.ml); if K has       *)
(*   characteristic 0 its trace form is nondegenerate and its discriminant   *)
(*   is nonzero.                                                             *)
(*                                                                           *)
(*   FRACTION_RING_INTEGER_RING and HECKE_BASE_ALGEBRA_FIELD_REDUCED: the    *)
(*   fraction field of the integers has characteristic 0 and integer         *)
(*   denominators; over such a field Q, Q (x) HA is reduced when HA is       *)
(*   reduced with a free Z-basis.                                            *)
(*                                                                           *)
(*   INTEGER_FREE_BASIS_REDUCED_DISCRIMINANT: a reduced HA with a free       *)
(*   Z-basis has a nonzero discriminant.                                     *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED                    *)
(*   (HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE with HA reduced in place  *)
(*   of the discriminant hypothesis) and                                     *)
(*   HECKE_LOCAL_ALGEBRA_REDUCED_OF_REDUCED (T_m is reduced).                *)
(* ========================================================================= *)

needs "ANT/finite_field_trace.ml";;
needs "FLT/heckepoints.ml";;

(* ------------------------------------------------------------------------- *)
(* Reduced algebras over a field split off field factors. For a field K and  *)
(* a reduced K-algebra L with a finite free basis, L is Noetherian           *)
(* (NOETHERIAN_FINITE_TYPE_ALGEBRA) and integral over K, so its finitely     *)
(* many minimal primes (FINITE_MINIMAL_PRIMES_OVER) are maximal              *)
(* (MAXIMAL_IDEAL_INTEGRAL_EXTENSION) and meet in {0}                        *)
(* (NILRADICAL_EQ_INTERS_MINIMAL_PRIMES). For x <> 0 a minimal prime m not   *)
(* containing x and the product j of the others satisfy L = m + j and m      *)
(* INTER j = {0}: FREE_REDUCED_ALGEBRA_FIELD_SPLIT, the analogue of          *)
(* FINITE_REDUCED_RING_SPLIT of ANT/finite_field_trace.ml.                   *)
(* ------------------------------------------------------------------------- *)

let FREE_REDUCED_ALGEBRA_FIELD_SPLIT = prove
 (`!(K:A ring) (L:B ring) (h:A->B) n g x.
        field K /\ ring_homomorphism(K,L) h /\ free_basis (K,L) h n g /\
        (!z. ring_nilpotent L z ==> z = ring_0 L) /\
        x IN ring_carrier L /\ ~(x = ring_0 L)
        ==> ?m j. maximal_ideal L m /\ ~(x IN m) /\ ring_ideal L j /\
                  ring_setadd L m j = ring_carrier L /\
                  m INTER j = {ring_0 L}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~trivial_ring (L:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[trivial_ring; IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_algebra (K,L) (h:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_FINITE_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `g:num->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `noetherian_ring (L:B ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`K:A ring`; `L:B ring`; `h:A->B`]
      NOETHERIAN_FINITE_TYPE_ALGEBRA) THEN
    ASM_SIMP_TAC[FIELD_IMP_NOETHERIAN_RING; FINITE_IMP_FINITE_TYPE_ALGEBRA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN INTERS {p | minimal_prime_ideal L p} ==> z = ring_0 L`
  (LABEL_TAC "nil") THENL
   [ASM_SIMP_TAC[GSYM NILRADICAL_EQ_INTERS_MINIMAL_PRIMES] THEN
    REWRITE_TAC[radical; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[ring_nilpotent];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime_ideal L p ==> maximal_ideal (L:B ring) p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `L:B ring`; `h:A->B`; `p:B->bool`]
      MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
    ASM_SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`K:A ring`; `L:B ring`; `h:A->B`; `p:B->bool`]
      PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:A ring`;
                   `{a | a IN ring_carrier K /\ (h:A->B) a IN p}`]
      FIELD_PRIME_IDEAL_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[MAXIMAL_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {p:B->bool | minimal_prime_ideal L p}` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{p:B->bool | minimal_prime_ideal L p} =
      {p | minimal_prime_over L {ring_0 L} p}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; minimal_prime_ideal;
                  minimal_prime_over; SING_SUBSET] THEN
      MESON_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL];
      MATCH_MP_TAC FINITE_MINIMAL_PRIMES_OVER THEN
      ASM_REWRITE_TAC[RING_IDEAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?p. minimal_prime_ideal L p /\ ~((x:B) IN p)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "nil" (MP_TAC o SPEC `x:B`) THEN
    REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal L (p:B->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[minimal_prime_ideal]; ALL_TAC] THEN
  ABBREV_TAC `s = {q | minimal_prime_ideal L q /\ ~(q = (p:B->bool))}` THEN
  SUBGOAL_THEN
   `FINITE(s:(B->bool)->bool) /\
    !q. q IN s ==> ring_ideal L q /\ ring_setadd L p q = ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{p:B->bool | minimal_prime_ideal L p}` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SET_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `maximal_ideal L (q:B->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[minimal_prime_ideal]; ALL_TAC] THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; MAXIMAL_IDEAL_COMAXIMAL] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(q:B->bool) PSUBSET p` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[PSUBSET]; ALL_TAC] THEN
    ASM_SMT_TAC[maximal_ideal];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`p:B->bool`; `ideal_product L s (\q:B->bool. q)`] THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_PRODUCT; COMAXIMAL_IDEAL_PRODUCT;
               MAXIMAL_IMP_RING_IDEAL] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:B` THEN
  REWRITE_TAC[IN_INTER; IN_SING] THEN EQ_TAC THENL
   [STRIP_TAC THEN USE_THEN "nil" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN X_GEN_TAC `q:B->bool` THEN
    DISCH_TAC THEN ASM_CASES_TAC `q:B->bool = p` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`L:B ring`; `s:(B->bool)->bool`; `\q:B->bool. q`;
                   `q:B->bool`] IDEAL_PRODUCT_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_PRODUCT;
                 MAXIMAL_IMP_RING_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* The trace form in characteristic 0. If K has characteristic 0, the trace  *)
(* of 1 in the field L/m is its degree, nonzero in K                         *)
(* (ALGEBRA_TRACE_NORM_BASE_FREE_BASIS); with y in j and x y = 1 modulo m    *)
(* (MAXIMAL_IDEAL_COMAXIMAL_MUL), Tr(x y) = Tr_{L/m}(1) + Tr_{L/j}(0) is     *)
(* nonzero (ALGEBRA_TRACE_CHINESE_REMAINDER):                                *)
(* TRACE_FORM_NONDEGENERATE_REDUCED_CHAR_0, as                               *)
(* TRACE_FORM_NONDEGENERATE_FINITE over finite fields. So the discriminant   *)
(* is nonzero (BASIS_DISCRIMINANT_EQ_0):                                     *)
(* BASIS_DISCRIMINANT_NONZERO_REDUCED_CHAR_0.                                *)
(* ------------------------------------------------------------------------- *)

let TRACE_FORM_NONDEGENERATE_REDUCED_CHAR_0 = prove
 (`!(K:A ring) (L:B ring) (h:A->B) n g x.
        field K /\ ring_char K = 0 /\
        ring_homomorphism(K,L) h /\ free_basis (K,L) h n g /\
        (!z. ring_nilpotent L z ==> z = ring_0 L) /\
        x IN ring_carrier L /\ ~(x = ring_0 L)
        ==> ?y. y IN ring_carrier L /\
                ~(algebra_trace (K,L) h (ring_mul L x y) = ring_0 K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `L:B ring`; `h:A->B`; `n:num`; `g:num->B`;
                 `x:B`] FREE_REDUCED_ALGEBRA_FIELD_SPLIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:B->bool`; `j:B->bool`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `ring_spanning (K,L) (h:A->B) (IMAGE (g:num->B) {i | i < n})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `K:A ring`; `L:B ring`; `n:num`; `g:num->B`]
      FREE_BASIS_FIELD) THEN
    ASM_REWRITE_TAC[ring_basis] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:B->bool.
        ring_ideal L t
        ==> ring_homomorphism(K,quotient_ring L t)
                             (ring_coset L t o (h:A->B)) /\
            ?n' g'. free_basis (K,quotient_ring L t) (ring_coset L t o h)
                               n' g'`
  (fun th -> MP_TAC(SPEC `m:B->bool` th) THEN MP_TAC(SPEC `j:B->bool` th))
  THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `L:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      DISCH_TAC] THEN
    EXISTS_TAC
     `extension_degree (K,quotient_ring L t) (ring_coset L t o (h:A->B))` THEN
    MATCH_MP_TAC FREE_BASIS_EXISTS THEN
    EXISTS_TAC `IMAGE (ring_coset L t) (IMAGE (g:num->B) {i | i < n})` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_spanning]) THEN
    REWRITE_TAC[ring_spanning] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `ring_coset L (t:B->bool)`; `K:A ring`;
                   `L:B ring`; `quotient_ring L (t:B->bool)`;
                   `IMAGE (g:num->B) {i | i < n}`]
      RING_SPAN_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN MESON_TAC[];
    ASM_REWRITE_TAC[RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`n2:num`; `g2:num->B->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n1:num`; `g1:num->B->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `m:B->bool`; `j:B->bool`; `x:B`; `ring_1 L:B`]
    MAXIMAL_IDEAL_COMAXIMAL_MUL) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier L` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:B ring`; `h:A->B`; `n:num`; `g:num->B`;
                 `m:B->bool`; `j:B->bool`; `n1:num`; `g1:num->B->bool`;
                 `n2:num`; `g2:num->B->bool`; `ring_mul L x y:B`]
                ALGEBRA_TRACE_CHINESE_REMAINDER) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_coset L m (ring_mul L x y) = ring_coset L m (ring_1 L:B) /\
    ring_coset L j (ring_mul L x y) = ring_0(quotient_ring L (j:B->bool))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[RING_COSET_EQ; QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
                 RING_MUL; RING_1; IN_RING_IDEAL_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_trace (K,quotient_ring L j) (ring_coset L j o (h:A->B))
                    (ring_0(quotient_ring L j)) = ring_0 K`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ALGEBRA_TRACE_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset L m (ring_1 L:B) = (ring_coset L m o (h:A->B)) (ring_1 K)`
  SUBST1_TAC THENL
   [REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_coset L m o (h:A->B)`; `K:A ring`;
                 `quotient_ring L (m:B->bool)`; `n1:num`;
                 `g1:num->B->bool`; `ring_1 K:A`]
    ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL_RID; RING_OF_NUM] THEN
  FIRST_X_ASSUM((fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) o
    check (fun th -> concl th = `ring_char (K:A ring) = 0`)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `field(quotient_ring L (m:B->bool))` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  REWRITE_TAC[field] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `ring_1(quotient_ring L (m:B->bool))` o
    CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [free_basis] o
    check (fun th -> can (term_match [] `free_basis (K:A ring,
      quotient_ring L (m:B->bool)) (ring_coset L m o (h:A->B)) n1 g1`)
      (concl th))) THEN
  ASM_REWRITE_TAC[RING_1; LT; EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
  MESON_TAC[]);;

let BASIS_DISCRIMINANT_NONZERO_REDUCED_CHAR_0 = prove
 (`!(K:A ring) (L:B ring) (h:A->B) n g.
        field K /\ ring_char K = 0 /\
        ring_homomorphism(K,L) h /\ free_basis (K,L) h n g /\
        (!z. ring_nilpotent L z ==> z = ring_0 L)
        ==> ~(basis_discriminant (K,L) h n g = ring_0 K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `K:A ring`; `L:B ring`; `n:num`; `g:num->B`]
    BASIS_DISCRIMINANT_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`K:A ring`; `L:B ring`; `h:A->B`; `n:num`; `g:num->B`;
                 `x:B`] TRACE_FORM_NONDEGENERATE_REDUCED_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Base change to the rationals. The fraction field fraction_ring            *)
(* integer_ring is a field of characteristic 0 whose elements have integer   *)
(* denominators: FRACTION_RING_INTEGER_RING. For such a field Q and HA       *)
(* reduced with a free Z-basis w, every z in Q (x) HA = hecke_base_algebra Q *)
(* HA has a nonzero integer d with d z in the image of HA (its coordinates   *)
(* in the base-changed basis are fractions; RING_SUM_CLOSED), the map HA ->  *)
(* Q (x) HA is injective (the coordinates of the image of a are those of a,  *)
(* and Z -> Q is injective), and d is a unit, so Q (x) HA is reduced:        *)
(* HECKE_BASE_ALGEBRA_FIELD_REDUCED.                                         *)
(* ------------------------------------------------------------------------- *)

let FRACTION_RING_INTEGER_RING = prove
 (`field(fraction_ring integer_ring) /\
   ring_char(fraction_ring integer_ring) = 0 /\
   (!c. c IN ring_carrier(fraction_ring integer_ring)
        ==> ?a b. ~(b = &0) /\
                  ring_mul (fraction_ring integer_ring)
                    (ring_of_int (fraction_ring integer_ring) b) c =
                  ring_of_int (fraction_ring integer_ring) a)`,
  SUBGOAL_THEN
   `ring_fractionate integer_ring {x | ring_regular integer_ring x} =
    ring_of_int (fraction_ring integer_ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:int` THEN
    MP_TAC(ISPECL [`integer_ring`; `fraction_ring integer_ring`;
                   `ring_fractionate integer_ring
                      {x | ring_regular integer_ring x}`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    REWRITE_TAC[fraction_ring; INTEGER_RING_OF_INT; I_THM] THEN
    SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; RING_MULTSYS_REGULAR];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FRACTION_FIELD; INTEGRAL_DOMAIN_INTEGER_RING];
    REWRITE_TAC[GSYM RING_MONOMORPHISM_INTEGER_RING_OF_INT] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[fraction_ring] THEN
  SIMP_TAC[RING_LOCALIZATION_CARRIER; RING_MULTSYS_REGULAR] THEN
  REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ring_regular integer_ring b` THEN
    SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; INTEGRAL_DOMAIN_INTEGER_RING;
             INTEGER_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_SPLIT; RING_MULTSYS_REGULAR; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`integer_ring`; `{x | ring_regular integer_ring x}`;
                 `b:int`] RING_UNIT_FRACTIONATE) THEN
  ASM_REWRITE_TAC[RING_MULTSYS_REGULAR; IN_ELIM_THM] THEN
  ABBREV_TAC
   `Q = ring_localization integer_ring {x | ring_regular integer_ring x}` THEN
  ABBREV_TAC
   `u = ring_fractionate integer_ring {x | ring_regular integer_ring x} b` THEN
  ABBREV_TAC
   `v = ring_fractionate integer_ring {x | ring_regular integer_ring x} a` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(v:int#int->bool) IN ring_carrier Q` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["v"; "Q"] THEN
    ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; RING_MULTSYS_REGULAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Q:(int#int->bool)ring`; `u:int#int->bool`]
    RING_MUL_RINV) THEN
  ASM_REWRITE_TAC[ring_div] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  TRANS_TAC EQ_TRANS
   `ring_mul Q v (ring_mul Q u (ring_inv Q u)):int#int->bool` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul (r:(int#int->bool)ring) u (ring_mul r v t) =
      ring_mul r v (ring_mul r u t)`) THEN
    ASM_SIMP_TAC[RING_INV];
    ASM_SIMP_TAC[RING_MUL_RID]]);;

let HECKE_BASE_ALGEBRA_FIELD_REDUCED = prove
 (`!(Q:B ring) (HA:A ring) n (w:num->A).
        field Q /\ ring_char Q = 0 /\
        (!c. c IN ring_carrier Q
             ==> ?a b. ~(b = &0) /\
                       ring_mul Q (ring_of_int Q b) c = ring_of_int Q a) /\
        free_basis (integer_ring,HA) (ring_of_int HA) n w /\
        (!x. ring_nilpotent HA x ==> x = ring_0 HA)
        ==> !z. ring_nilpotent (hecke_base_algebra Q HA) z
                ==> z = ring_0 (hecke_base_algebra Q HA)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "den")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "red"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  MP_TAC(ISPECL [`Q:B ring`; `HA:A ring`; `n:num`; `w:num->A`]
    HECKE_BASE_ALGEBRA_FREE_BASIS) THEN
  ASM_REWRITE_TAC[hecke_base_algebra] THEN
  ABBREV_TAC
   `L = tensor_ring (integer_ring,Q:B ring,HA:A ring)
                    (ring_of_int Q,ring_of_int HA)` THEN
  ABBREV_TAC
   `inl = tensor_ring_inl (integer_ring,Q:B ring,HA:A ring)
                          (ring_of_int Q,ring_of_int HA)` THEN
  ABBREV_TAC
   `inr = tensor_ring_inr (integer_ring,Q:B ring,HA:A ring)
                          (ring_of_int Q,ring_of_int HA)` THEN
  DISCH_THEN(LABEL_TAC "fbL") THEN
  SUBGOAL_THEN
   `ring_homomorphism(Q,L) (inl:B->(B#A->int)->bool) /\
    ring_homomorphism(HA,L) (inr:A->(B#A->int)->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "inl"; "inr"] THEN
    SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
             RING_HOMOMORPHISM_TENSOR_RING_INR;
             RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0
   (ASSUME `ring_homomorphism(HA,L) (inr:A->(B#A->int)->bool)`)) THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_ADD
   (ASSUME `ring_homomorphism(HA,L) (inr:A->(B#A->int)->bool)`)) THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
   (ASSUME `ring_homomorphism(HA,L) (inr:A->(B#A->int)->bool)`)) THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_POW
   (ASSUME `ring_homomorphism(HA,L) (inr:A->(B#A->int)->bool)`)) THEN
  ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
   (ASSUME `ring_homomorphism(HA,L) (inr:A->(B#A->int)->bool)`)) THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
   (ASSUME `ring_homomorphism(Q,L) (inl:B->(B#A->int)->bool)`)) THEN
  ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
   (ASSUME `ring_homomorphism(Q,L) (inl:B->(B#A->int)->bool)`)) THEN
  SUBGOAL_THEN
   `!d. (inl:B->(B#A->int)->bool) (ring_of_int Q d) = ring_of_int L d /\
        (inr:A->(B#A->int)->bool) (ring_of_int HA d) = ring_of_int L d`
  (LABEL_TAC "compat") THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier L
        ==> ?d a. ~(d = &0) /\ a IN ring_carrier HA /\
                  ring_mul L (ring_of_int L d) z = (inr:A->(B#A->int)->bool) a`
  (LABEL_TAC "dz") THENL
   [X_GEN_TAC `z:(B#A->int)->bool` THEN DISCH_TAC THEN
    USE_THEN "fbL" (MP_TAC o SPEC `z:(B#A->int)->bool` o CONJUNCT1 o
      CONJUNCT2 o GEN_REWRITE_RULE I [free_basis]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`L:((B#A->int)->bool)ring`;
      `\z:(B#A->int)->bool. ?d a. ~(d = &0) /\ a IN ring_carrier HA /\
                     ring_mul L (ring_of_int L d) z =
                     (inr:A->(B#A->int)->bool) a`]
     RING_SUM_CLOSED)) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&1:int`; `ring_0 HA:A`] THEN
      ASM_SIMP_TAC[RING_0; RING_OF_INT; RING_MUL_RZERO] THEN
      CONV_TAC INT_REDUCE_CONV;
      MAP_EVERY X_GEN_TAC [`x:(B#A->int)->bool`; `y:(B#A->int)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `d1:int` (X_CHOOSE_THEN `a1:A` STRIP_ASSUME_TAC))
         (X_CHOOSE_THEN `d2:int` (X_CHOOSE_THEN `a2:A` STRIP_ASSUME_TAC)))))
      THEN
      MAP_EVERY EXISTS_TAC
       [`d1 * d2:int`;
        `ring_add HA (ring_mul HA (ring_of_int HA d2) a1)
                     (ring_mul HA (ring_of_int HA d1) a2):A`] THEN
      ASM_SIMP_TAC[INT_ENTIRE; RING_ADD; RING_MUL; RING_OF_INT] THEN
      REMOVE_THEN "compat" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(rand(concl th)) &&
        rator(rand(concl th)) = `inr:A->(B#A->int)->bool`))) THEN
      REWRITE_TAC[RING_OF_INT_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:((B#A->int)->bool)ring) (ring_mul r p q) (ring_add r x y) =
        ring_add r (ring_mul r q (ring_mul r p x))
                   (ring_mul r p (ring_mul r q y))`) THEN
      ASM_REWRITE_TAC[RING_OF_INT];
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(c:num->B) i IN ring_carrier Q` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "den" (MP_TAC o C MATCH_MP
        (ASSUME `(c:num->B) i IN ring_carrier Q`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`q:int`; `ring_mul HA (ring_of_int HA p) ((w:num->A) i)`] THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_INT] THEN
      SUBGOAL_THEN
       `ring_mul L (ring_of_int L q)
                 ((inl:B->(B#A->int)->bool) ((c:num->B) i)) =
        ring_of_int L p`
      ASSUME_TAC THENL
       [TRANS_TAC EQ_TRANS
         `(inl:B->(B#A->int)->bool)
            (ring_mul Q (ring_of_int Q q) ((c:num->B) i))` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_OF_INT];
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier HA /\ (inr:A->(B#A->int)->bool) a = ring_0 L
        ==> a = ring_0 HA`
  (LABEL_TAC "inj") THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `a:A` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [free_basis] o
      check (fun th -> concl th =
        `free_basis (integer_ring,HA) (ring_of_int HA) n (w:num->A)`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num->int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!i. i < n ==> (e:num->int) i = &0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`inl:B->(B#A->int)->bool`; `Q:B ring`;
                     `L:((B#A->int)->bool)ring`;
                     `n:num`; `(inr:A->(B#A->int)->bool) o (w:num->A)`;
                     `\i. ring_of_int (Q:B ring) ((e:num->int) i)`]
        FREE_BASIS_INDEPENDENT) THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_EQ_0_CHAR_0] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(inr:A->(B#A->int)->bool) a = ring_0 L`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
      MP_TAC(ISPECL
       [`\i. ring_mul HA (ring_of_int HA ((e:num->int) i)) ((w:num->A) i)`;
        `{i:num | i < n}`]
       (MATCH_MP RING_HOMOMORPHISM_SUM
         (ASSUME `ring_homomorphism(HA,L) (inr:A->(B#A->int)->bool)`))) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RING_MUL; RING_OF_INT];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[RING_OF_INT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; RING_MUL_LZERO];
    ALL_TAC] THEN
  X_GEN_TAC `z:(B#A->int)->bool` THEN REWRITE_TAC[ring_nilpotent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "dz" (MP_TAC o C MATCH_MP
    (ASSUME `(z:(B#A->int)->bool) IN ring_carrier L`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `a = ring_0 HA:A` ASSUME_TAC THENL
   [USE_THEN "red" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ring_nilpotent] THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(inr:A->(B#A->int)->bool) a`)) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_OF_INT; RING_POW; RING_MUL_RZERO];
    ALL_TAC] THEN
  REMOVE_THEN "red" (K ALL_TAC) THEN REMOVE_THEN "inj" (K ALL_TAC) THEN
  REMOVE_THEN "dz" (K ALL_TAC) THEN
  SUBGOAL_THEN `ring_unit L (ring_of_int L d:(B#A->int)->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_int L d = (inl:B->(B#A->int)->bool) (ring_of_int Q d)`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `Q:B ring` THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_INT; RING_OF_INT_EQ_0_CHAR_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`L:((B#A->int)->bool)ring`;
                       `ring_of_int L d:(B#A->int)->bool`]
    RING_MUL_LCANCEL) THEN
  ASM_SIMP_TAC[RING_0; RING_UNIT_IMP_REGULAR; RING_MUL_RZERO; RING_OF_INT] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A reduced HA has a nonzero discriminant. The discriminant of Q (x) HA is  *)
(* the image of that of HA (HECKE_BASE_ALGEBRA_DISCRIMINANT), nonzero by     *)
(* BASIS_DISCRIMINANT_NONZERO_REDUCED_CHAR_0:                                *)
(* INTEGER_FREE_BASIS_REDUCED_DISCRIMINANT. So T_m is reduced                *)
(* (HECKE_LOCAL_ALGEBRA_REDUCED_OF_REDUCED) and                              *)
(* HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE holds with HA reduced in     *)
(* place of its discriminant hypothesis:                                     *)
(* HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED.                     *)
(* ------------------------------------------------------------------------- *)

let INTEGER_FREE_BASIS_REDUCED_DISCRIMINANT = prove
 (`!(HA:A ring) n (w:num->A).
        free_basis (integer_ring,HA) (ring_of_int HA) n w /\
        (!x. ring_nilpotent HA x ==> x = ring_0 HA)
        ==> ~(basis_discriminant (integer_ring,HA) (ring_of_int HA) n w = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring integer_ring`;
    `hecke_base_algebra (fraction_ring integer_ring) (HA:A ring)`;
    `tensor_ring_inl (integer_ring,fraction_ring integer_ring,HA:A ring)
       (ring_of_int (fraction_ring integer_ring),ring_of_int HA)`;
    `n:num`;
    `tensor_ring_inr (integer_ring,fraction_ring integer_ring,HA:A ring)
       (ring_of_int (fraction_ring integer_ring),ring_of_int HA) o
     (w:num->A)`]
   BASIS_DISCRIMINANT_NONZERO_REDUCED_CHAR_0) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FRACTION_RING_INTEGER_RING] THEN
    ASM_SIMP_TAC[HECKE_BASE_ALGEBRA_FREE_BASIS] THEN CONJ_TAC THENL
     [REWRITE_TAC[hecke_base_algebra] THEN
      SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
               RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
      MATCH_MP_TAC(ISPECL [`fraction_ring integer_ring`; `HA:A ring`;
                           `n:num`; `w:num->A`]
        HECKE_BASE_ALGEBRA_FIELD_REDUCED) THEN
      ASM_REWRITE_TAC[FRACTION_RING_INTEGER_RING]];
    ASM_SIMP_TAC[HECKE_BASE_ALGEBRA_DISCRIMINANT; RING_OF_INT_EQ_0_CHAR_0;
                 FRACTION_RING_INTEGER_RING]]);;

let HECKE_LOCAL_ALGEBRA_REDUCED_OF_REDUCED = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) (pl:B->K) (theta:A->K) n (w:num->A).
        residue_map (O,k) pl /\ ring_homomorphism(HA,k) theta /\
        integral_domain O /\ ring_char O = 0 /\
        free_basis (integer_ring,HA) (ring_of_int HA) n w /\
        (!x. ring_nilpotent HA x ==> x = ring_0 HA)
        ==> radical (hecke_local_algebra O HA k pl theta)
                    {ring_0 (hecke_local_algebra O HA k pl theta)} =
            {ring_0 (hecke_local_algebra O HA k pl theta)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`;
                       `theta:A->K`; `n:num`; `w:num->A`]
    HECKE_LOCAL_ALGEBRA_REDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGER_FREE_BASIS_REDUCED_DISCRIMINANT THEN
  ASM_REWRITE_TAC[]);;

let HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) (pl:B->K) (theta:A->K) m w.
        residue_map (O,k) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,k) pl) /\
        FINITE(ring_carrier k) /\ ring_char O = 0 /\
        ring_homomorphism(HA,k) theta /\
        free_basis (integer_ring,HA) (ring_of_int HA) m w /\
        (!x. ring_nilpotent HA x ==> x = ring_0 HA)
        ==> ?n (A:num->(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
                        ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)
                        ->bool) ring) hA chi.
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
                       ring_homomorphism
                        (hecke_local_algebra O HA k pl theta,A i) (chi i) /\
                       (!c. c IN ring_carrier O
                            ==> chi i
                                  (hecke_local_structure O HA k pl theta c) =
                                hA i c) /\
                       (!x. x IN ring_carrier
                                   (hecke_local_algebra O HA k pl theta) /\
                            ring_unit (A i) (chi i x)
                            ==> ring_unit (hecke_local_algebra O HA k pl theta)
                                          x)) /\
              (!x. x IN ring_carrier(hecke_local_algebra O HA k pl theta) /\
                   (!i. i < n ==> chi i x = ring_0 (A i))
                   ==> x = ring_0 (hecke_local_algebra O HA k pl theta))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`;
                       `theta:A->K`; `m:num`; `w:num->A`]
    HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGER_FREE_BASIS_REDUCED_DISCRIMINANT THEN
  ASM_REWRITE_TAC[]);;
