(* ========================================================================= *)
(* Shlapentokh's theorem (A. Shlapentokh, Elliptic curves retaining their    *)
(* rank in finite extensions and Hilbert's Tenth Problem for rings of        *)
(* algebraic numbers, Trans. AMS 360 (2008); B. Poonen, ANTS-V (2002), for   *)
(* rank one): if h: k -> l is an extension of number fields and E is an      *)
(* elliptic curve over k with rank E(l) = rank E(k) > 0, then h(O_k) is a    *)
(* diophantine subset of O_l (SHLAPENTOKH_DIOPHANTINE). For k = Q: Z is      *)
(* diophantine over O_l when rank E(Q) = rank E(l) > 0                       *)
(* (SHLAPENTOKH_INTEGERS_DIOPHANTINE), Poonen's theorem of poonen.ml for     *)
(* every positive rank.                                                      *)
(*                                                                           *)
(* The argument of poonen.ml, over k. Some r <> 0 has r E(l) inside          *)
(* h(E(k)), so the x-coordinates of r-fold multiples lie in h(k). The        *)
(* formula shl_fm has chains for the r-fold multiples of three points with   *)
(* x-coordinates t0, t1, t2 and says den(1/g) | den(t0),                     *)
(* den(n!/(mu+1)...(mu+n)) | den(t0), den(t0^(2e)) | den(t1),                *)
(* den(t1) | den(t2) and mu = t1/t2 to precision den(t1)^(1/2), with         *)
(* n = [l:Q]. Soundness: the conjugates of mu are bounded by a power of the  *)
(* norm of den(t0) (NF_CONJUGATES_DIVISOR_BOUND), and an algebraic integer   *)
(* of l with bounded conjugates that is congruent to an element of h(k) to   *)
(* a high power of den(t0) lies in h(O_k) (NF_RELATIVE_MEMBERSHIP: its       *)
(* coordinates over h(k) are bounded at every complex embedding and highly   *)
(* divisible at every pole of t0, product formula). Completeness: as in      *)
(* poonen.ml, with the filtration at the primes of O_k of nfreduce.ml for    *)
(* denominators of multiples and x(Q)/x(mQ) = m^2 (NF_EC_XRATIO), moved to   *)
(* l by v_Q(h a) = e v_P(a) for P the contraction of Q                       *)
(* (NF_VALUATION_CONTRACT).                                                  *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nftwist.ml";;
needs "Elliptic/poonen.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_shlapentokh_iface = !the_interface;;
let ellport_shlapentokh_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Coordinates in a free basis, in the combined form used below.             *)
(* ------------------------------------------------------------------------- *)

let BASIS_COORDINATES_WORKS = prove
 (`!(h:A->B) k l n g x.
        free_basis (k,l) h n g /\ x IN ring_carrier l
        ==> (!i. i < n ==> basis_coordinates (k,l) h n g x i IN
                           ring_carrier k) /\
            x = ring_sum l {i | i < n}
                  (\i. ring_mul l (h(basis_coordinates (k,l) h n g x i))
                                 (g i))`,
  SIMP_TAC[BASIS_COORDINATES_IN_CARRIER; BASIS_COORDINATES_EXPAND]);;

(* The contraction of a prime Q of O_l to O_k along h.                       *)

let nf_contract = new_definition
 `nf_contract (k:A ring) (l:B ring) (h:A->B) Q =
        {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q}`;;

(* The norm of the denominator ideal of t in l: the product of               *)
(* N(Q)^(-v_Q(t)) over the nonzero primes Q of O_l with v_Q(t) < 0.          *)

let nf_dennorm = new_definition
 `nf_dennorm (l:B ring) t =
        nproduct {Q | prime_ideal (ring_of_integers l) Q /\
                      ~(Q = {ring_0 l}) /\
                      dedekind_valuation (ring_of_integers l,l) I Q t < &0}
                 (\Q. ideal_norm (ring_of_integers l) Q EXP
                      num_of_int(--(dedekind_valuation
                                    (ring_of_integers l,l) I Q t)))`;;

(* The Shlapentokh formula over l. Variable 0 is mu; the variables          *)
(* pidx 4 0 s (s = 0, 1, 2) hold the coefficients a, b, c of the curve       *)
(* (pinned to h a, h b, h c when the set is formed); chain q (q = 0, 1, 2)   *)
(* has variables pidx q i s for point i, offsets s = 0, 1 for the            *)
(* coordinates and 2 for the slope; t_q = x of point SUC R of chain q. The   *)
(* auxiliary variables pidx 3 0 s are 1/g, n!/(mu+1)...(mu+n), t_1/t_2 and   *)
(* 1/zz with zz = (t_1/t_2 - mu)^2. The conditions: den(1/g) | den(t_0),     *)
(* (mu+1)...(mu+n) <> 0, den(n!/(mu+1)...(mu+n)) | den(t_0),                 *)
(* den(t_0^(2e)) | den(t_1), den(t_1) | den(t_2), and zz = 0 or              *)
(* den(t_1) | den(1/zz).                                                     *)

let shl_fm = new_definition
 `shl_fm g n e R =
    Pand (qchain (Pvar(pidx 4 0 0)) (Pvar(pidx 4 0 1)) (Pvar(pidx 4 0 2))
                 (pidx 0) R)
    (Pand (qchain (Pvar(pidx 4 0 0)) (Pvar(pidx 4 0 1)) (Pvar(pidx 4 0 2))
                  (pidx 1) R)
    (Pand (qchain (Pvar(pidx 4 0 0)) (Pvar(pidx 4 0 1)) (Pvar(pidx 4 0 2))
                  (pidx 2) R)
    (Pand (Peq (Pmul (Pconst(&g)) (Pvar(pidx 3 0 0))) (Pconst(&1)))
    (Pand (Pdd (Pvar(pidx 3 0 0)) (Pvar(pidx 0 (SUC R) 0)))
    (Pand (Pnz (pprod n))
    (Pand (Peq (Pmul (Pvar(pidx 3 0 1)) (pprod n)) (Pconst(&(FACT n))))
    (Pand (Pdd (Pvar(pidx 3 0 1)) (Pvar(pidx 0 (SUC R) 0)))
    (Pand (Pdd (ppow (Pvar(pidx 0 (SUC R) 0)) (2 * e))
               (Pvar(pidx 1 (SUC R) 0)))
    (Pand (Pdd (Pvar(pidx 1 (SUC R) 0)) (Pvar(pidx 2 (SUC R) 0)))
    (Pand (Peq (Pmul (Pvar(pidx 3 0 2)) (Pvar(pidx 2 (SUC R) 0)))
               (Pvar(pidx 1 (SUC R) 0)))
          (Por (Peq (Pmul (Psub (Pvar(pidx 3 0 2)) (Pvar 0))
                          (Psub (Pvar(pidx 3 0 2)) (Pvar 0)))
                    (Pconst(&0)))
               (Pand (Peq (Pmul (Pvar(pidx 3 0 3))
                                (Pmul (Psub (Pvar(pidx 3 0 2)) (Pvar 0))
                                      (Psub (Pvar(pidx 3 0 2)) (Pvar 0))))
                          (Pconst(&1)))
                     (Pdd (Pvar(pidx 1 (SUC R) 0))
                          (Pvar(pidx 3 0 3)))))))))))))))`;;

(* ------------------------------------------------------------------------- *)
(* Primes of O_l over primes of O_k, and the valuations of elements of k.    *)
(* ------------------------------------------------------------------------- *)

(* Integrality along a homomorphism of number fields                         *)
(* (RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE, ANT/relative_split.ml).           *)

let NF_HOM_INTEGRAL = prove
 (`!k:A ring l:B ring h a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a IN ring_carrier k
        ==> (h a IN ring_carrier(ring_of_integers l) <=>
             a IN ring_carrier(ring_of_integers k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING]);;

(* The contraction of a nonzero prime is a nonzero prime (lying over:        *)
(* RING_OF_INTEGERS_PRIME_IDEAL_BELOW, ANT/relative_split.ml).               *)

let NF_CONTRACT_PRIME = prove
 (`!k:A ring l:B ring h Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> prime_ideal (ring_of_integers k) (nf_contract k l h Q) /\
            ~(nf_contract k l h Q = {ring_0 k})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC o EXISTENCE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; nf_contract]);;

(* v_Q(h a) = e v_P(a) for P the contraction of Q, with e the ramification   *)
(* index (IDEAL_VALUATION_HOMOMORPHIC_IMAGE, ANT/relative_split.ml).         *)

let NF_VALUATION_CONTRACT = prove
 (`!k:A ring l:B ring h Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> ?e. 1 <= e /\
                !a. a IN ring_carrier k /\ ~(a = ring_0 k)
                    ==> dedekind_valuation (ring_of_integers l,l) I Q (h a) =
                        &e *
                        dedekind_valuation (ring_of_integers k,k) I
                          (nf_contract k l h Q) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NF_CONTRACT_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  EXISTS_TAC `ramification_index (ring_of_integers k,ring_of_integers l)
                (h:A->B) Q` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `nf_contract (k:A ring) (l:B ring) h Q`; `Q:B->bool`]
      NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[nf_contract] THEN SET_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
          ==> dedekind_valuation (ring_of_integers l,l) I Q (h a) =
              &(ramification_index (ring_of_integers k,ring_of_integers l)
                  (h:A->B) Q) *
              dedekind_valuation (ring_of_integers k,k) I
                (nf_contract k l h Q) a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
      RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nf_contract (k:A ring) (l:B ring) h Q`;
                   `a:A`] NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
    MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`; `(h:A->B) a`]
      NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `{a:A}`]
      IDEAL_GENERATED_IMAGE_IDEAL_GENERATED) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS; SING_SUBSET;
                 IMAGE_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[nf_contract] THEN
    MATCH_MP_TAC IDEAL_VALUATION_HOMOMORPHIC_IMAGE THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_IDEAL_IDEAL_GENERATED;
                 RING_MONOMORPHISM_RING_OF_INTEGERS; IDEAL_GENERATED_EQ_0] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    ASM_REWRITE_TAC[GSYM nf_contract];
    ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RING_OF_INTEGERS_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul k d a = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `ring_mul k d a:A` th) THEN MP_TAC(SPEC `d:A` th)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  SUBGOAL_THEN
   `(h:A->B) d IN ring_carrier l /\ ~(h d = ring_0 l) /\
    h a IN ring_carrier l /\ ~(h a = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t]
        RING_MONOMORPHISM_EQ_0) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t]
        RING_HOMOMORPHISM_IN_CARRIER))
     [`d:A`; `a:A`] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `nf_contract (k:A ring) (l:B ring) h Q`;
                 `d:A`; `a:A`] NUMBER_FIELD_VALUATION_MUL) THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`; `(h:A->B) d`; `(h:A->B) a`]
    NUMBER_FIELD_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Complex embeddings: bounded conjugates from divisibility, a basis of l    *)
(* over h(k) and bounds for its coordinates.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Bounded conjugates from divisibility.                                     *)
(* ------------------------------------------------------------------------- *)

let SEM_PIGEON = prove
 (`!(f:K->complex) s N.
        FINITE s /\ CARD s < N
        ==> ?j. 1 <= j /\ j <= N /\
                !x. x IN s ==> &1 / &2 <= norm(f x + Cx(&j))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(X_CHOOSE_TAC `X:num->K` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    REWRITE_RULE[NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE;
                 TAUT `~(a /\ b /\ c) <=> a /\ b ==> ~c`]) THEN
  SUBGOAL_THEN `N <= CARD(s:K->bool)` MP_TAC THENL
   [ALL_TAC; ASM_ARITH_TAC] THEN
  TRANS_TAC LE_TRANS `CARD(IMAGE (X:num->K) (1..N))` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`X:num->K`; `1..N`] CARD_IMAGE_INJ) THEN
    REWRITE_TAC[CARD_NUMSEG_1; FINITE_NUMSEG; IN_NUMSEG] THEN
    ANTS_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `a:num` th) THEN MP_TAC(SPEC `b:num` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o CONJUNCT2) THEN MP_TAC th) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NORM_ARITH
     `norm(z + b) < &1 / &2 /\ norm(z + a) < &1 / &2
      ==> norm(a - b:complex) < &1`)) THEN
    REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC(TAUT `(~p ==> ~q) ==> q ==> p`) THEN
    DISCH_TAC THEN REWRITE_TAC[REAL_NOT_LT] THEN
    MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
    ASM_SIMP_TAC[INTEGER_CLOSED; REAL_SUB_0; REAL_OF_NUM_EQ];
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG]]);;

let SEM_EMBEDDING_CLAUSES = prove
 (`!k:A ring g.
        g IN complex_embeddings k
        ==> (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> g(ring_add k x y) = g x + g y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> g(ring_mul k x y) = g x * g y) /\
            (!n. g(ring_of_num k n) = Cx(&n)) /\
            (!n. g(ring_of_int k n) = Cx(real_of_int n)) /\
            g(ring_0 k) = Cx(&0) /\ g(ring_1 k) = Cx(&1) /\
            (!x. x IN ring_carrier k ==> g(ring_neg k x) = --(g x)) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> g(ring_sub k x y) = g x - g y) /\
            (!x n. x IN ring_carrier k ==> g(ring_pow k x n) = g x pow n)`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let h = CONJUNCT1 th in
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM h;
                MATCH_MP RING_HOMOMORPHISM_RING_OF_INT h;
                MATCH_MP RING_HOMOMORPHISM_0 h;
                MATCH_MP RING_HOMOMORPHISM_1 h] THEN
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD h;
             MATCH_MP RING_HOMOMORPHISM_MUL h;
             MATCH_MP RING_HOMOMORPHISM_NEG h;
             MATCH_MP RING_HOMOMORPHISM_SUB h;
             MATCH_MP RING_HOMOMORPHISM_POW h]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM; COMPLEX_RING_POW;
              COMPLEX_RING_OF_INT; ring_sub; complex_sub]);;

let NF_CONJUGATES_DIVISOR_BOUND = prove
 (`!l:B ring.
        number_field l
        ==> ?C. !mu M g.
                  mu IN ring_carrier(ring_of_integers l) /\ ~(M = &0) /\
                  (!j. 1 <= j /\
                       j <= extension_degree
                              (subfield_generated l {},l) I
                       ==> ring_divides (ring_of_integers l)
                            (ring_add l mu (ring_of_num l j))
                            (ring_of_int l M)) /\
                  g IN complex_embeddings l
                  ==> norm(g mu) <=
                      C * abs(real_of_int M) pow
                          extension_degree
                            (subfield_generated l {},l) I`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (l:B ring) {},l) I` THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  EXISTS_TAC `&N + &2 pow N` THEN
  MAP_EVERY X_GEN_TAC [`mu:B`; `M:int`; `g:B->complex`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(mu:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\h:B->complex. h mu`;
                 `complex_embeddings l DELETE (g:B->complex)`; `N:num`]
    SEM_PIGEON) THEN
  ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `product (complex_embeddings l) (\h:B->complex. norm(h mu + Cx(&j))) <=
    abs(real_of_int M) pow N`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_add l mu (ring_of_num l j):B`;
                   `M:int`] NF_NORM_DIVIDES_INT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `product (complex_embeddings l) (\h:B->complex. norm(h mu + Cx(&j))) =
      product (complex_embeddings l)
              (\h. norm(h(ring_add l mu (ring_of_num l j))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `h:B->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SEM_EMBEDDING_CLAUSES) THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_add l mu (ring_of_num l j):B`;
                   `g:B->complex`] NF_EMBEDDINGS_NORM) THEN
    ASM_SIMP_TAC[RING_ADD; RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SEM_EMBEDDING_CLAUSES) THEN
    DISCH_THEN(fun th -> SIMP_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; GSYM int_abs_th; GSYM int_pow_th;
                GSYM int_le] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `X = abs(real_of_int M) pow N` THEN
  SUBGOAL_THEN `&1 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((g:B->complex) mu + Cx(&j)) * (&1 / &2) pow (N - 1) <= X`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `product (complex_embeddings l) (\h:B->complex. norm(h mu + Cx(&j)))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\h:B->complex. norm(h mu + Cx(&j))`;
                   `complex_embeddings l:(B->complex)->bool`; `g:B->complex`]
      PRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS
     `product (complex_embeddings l DELETE g) (\h:B->complex. &1 / &2)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[PRODUCT_CONST; FINITE_DELETE; CARD_DELETE; REAL_LE_REFL];
      MATCH_MP_TAC PRODUCT_LE THEN
      ASM_SIMP_TAC[FINITE_DELETE] THEN CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  ABBREV_TAC `F0 = norm((g:B->complex) mu + Cx(&j))` THEN
  SUBGOAL_THEN `F0 <= &2 pow N * X` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&2 pow (N - 1) * X` THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `F0 = &2 pow (N - 1) * (F0 * (&1 / &2) pow (N - 1))`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ARITH `a * b * c = b * (a * c)`] THEN
        REWRITE_TAC[GSYM REAL_POW_MUL] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN
        REWRITE_TAC[REAL_POW_ONE; REAL_MUL_RID];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&N * &1 <= &N * X` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&j <= &N` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  MP_TAC(NORM_ARITH `norm((g:B->complex) mu) <=
                     norm(g mu + Cx(&j)) + norm(Cx(&j))`) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A basis of l over h(k) through 1 and a denominator for O_l.               *)
(* ------------------------------------------------------------------------- *)

let SEM_PRIME_SUBFIELD_LIFT = prove
 (`!k:A ring l:B ring h q.
        field k /\ ring_char k = 0 /\ field l /\ ring_char l = 0 /\
        ring_homomorphism(k,l) h /\
        q IN ring_carrier(subfield_generated l {})
        ==> ?r. r IN ring_carrier(subfield_generated k {}) /\
                h r = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
               FIELD_IMP_NONTRIVIAL_RING] THEN
  ASM SET_TAC[]);;

let SEM_RELATIVE_BASIS_ONE = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ?n bs. 1 <= n /\ free_basis (k,l) h n bs /\ bs 0 = ring_1 l /\
                   (!i. i < n ==> bs i IN ring_carrier(ring_of_integers l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\
    ring_char k = 0 /\ ring_char l = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_FREE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (l:B ring) {},l) I` THEN
  DISCH_THEN(X_CHOOSE_TAC `w:num->B`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  MP_TAC(ISPECL [`l:B ring`; `N:num`; `w:num->B`]
    RING_OF_INTEGERS_FREE_BASIS_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. j < N ==> (w:num->B) j IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET]
     (ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `S = ring_1 l INSERT IMAGE (w:num->B) {j | j < N}` THEN
  SUBGOAL_THEN `FINITE(S:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN S ==> x IN ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `ring_of_integers l:B ring` RING_1) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET]
     (ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_spanning (k,l) (h:A->B) S` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_SPANNING_ALT] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated (l:B ring) {}`; `l:B ring`;
                   `N:num`; `w:num->B`; `x:B`]
      BASIS_COORDINATES_WORKS) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    ABBREV_TAC
     `c = basis_coordinates (subfield_generated l {},l) (I:B->B)
            N w x` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MATCH_MP_TAC RING_SPAN_SUM THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(c:num->B) j`]
      SEM_PRIME_SUBFIELD_LIFT) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:A`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    SUBGOAL_THEN `(r:A) IN ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      EXISTS_TAC `{}:A->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_matroid (k,l) (h:A->B)`; `{ring_1 l:B}`; `S:B->bool`]
    MATROID_INTERMEDIATE_BASIS) THEN
  ASM_SIMP_TAC[RING_MATROID_INDEPENDENT; RING_MATROID_SPANNING;
               RING_MATROID_BASIS; RING_INDEPENDENT_ONE;
               FIELD_IMP_NONTRIVIAL_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(bb:B->bool) SUBSET S` ASSUME_TAC THENL
   [UNDISCH_TAC `(bb:B->bool) SUBSET {ring_1 l} UNION S` THEN
    EXPAND_TAC "S" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(bb:B->bool) /\ ring_1 l IN bb` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bb DELETE (ring_1 l:B)`; `CARD(bb DELETE (ring_1 l:B))`]
    HAS_SIZE_INDEX) THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE] THEN
  ABBREV_TAC `m = CARD(bb DELETE (ring_1 l:B))` THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->B` (CONJUNCTS_THEN2 (LABEL_TAC "g")
    (LABEL_TAC "u"))) THEN
  SUBGOAL_THEN `!a b. a < m /\ b < m /\ (g:num->B) a = g b ==> a = b`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    REMOVE_THEN "u" (MP_TAC o SPEC `(g:num->B) a`) THEN
    ASM_SIMP_TAC[EXISTS_UNIQUE_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `bs = \i. if i = 0 then ring_1 l else (g:num->B)(i - 1)` THEN
  SUBGOAL_THEN `IMAGE (bs:num->B) {i | i < m + 1} = bb` ASSUME_TAC THENL
   [EXPAND_TAC "bs" THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "g" (MP_TAC o SPEC `i - 1`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SET_TAC[]];
      DISCH_TAC THEN ASM_CASES_TAC `x:B = ring_1 l` THENL
       [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      REMOVE_THEN "u" (MP_TAC o SPEC `x:B`) THEN
      ASM_REWRITE_TAC[IN_DELETE; EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
      EXISTS_TAC `j + 1` THEN
      ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`m + 1`; `bs:num->B`] THEN
  REWRITE_TAC[ARITH_RULE `1 <= m + 1`] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FREE_BASIS_FIELD] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    MP_TAC(ARITH_RULE `a < m + 1 /\ b < m + 1 /\ ~(a = 0) /\ ~(b = 0)
                       ==> a - 1 < m /\ b - 1 < m`) THEN
    UNDISCH_TAC `(bs:num->B) a = bs b` THEN EXPAND_TAC "bs" THEN
    ASM_CASES_TAC `a = 0` THEN ASM_CASES_TAC `b = 0` THEN
    ASM_REWRITE_TAC[] THENL
     [DISCH_THEN(ASSUME_TAC o SYM) THEN
      USE_THEN "g" (MP_TAC o SPEC `b - 1`) THEN ANTS_TAC THENL
       [UNDISCH_TAC `b < m + 1` THEN UNDISCH_TAC `~(b = 0)` THEN ARITH_TAC;
        ASM_REWRITE_TAC[IN_DELETE]];
      DISCH_TAC THEN
      USE_THEN "g" (MP_TAC o SPEC `a - 1`) THEN ANTS_TAC THENL
       [UNDISCH_TAC `a < m + 1` THEN UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC;
        ASM_REWRITE_TAC[IN_DELETE]];
      REPEAT STRIP_TAC THEN
      REMOVE_THEN "inj" (MP_TAC o SPECL [`a - 1`; `b - 1`]) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(a = 0)` THEN UNDISCH_TAC `~(b = 0)` THEN ARITH_TAC];
    EXPAND_TAC "bs" THEN REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(bs:num->B) i IN bb` MP_TAC THENL
     [UNDISCH_TAC `IMAGE (bs:num->B) {i | i < m + 1} = bb` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(bb:B->bool) SUBSET S` THEN REWRITE_TAC[SUBSET] THEN
      ASM_SMT_TAC[]]]);;

let SEM_IN_SUBRING_MUL_SWAP = prove
 (`!r:A ring s a b c.
        s subring_of r /\ a IN ring_carrier r /\ b IN s /\
        c IN ring_carrier r /\ ring_mul r a c IN s
        ==> ring_mul r a (ring_mul r b c) IN s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r a (ring_mul r b c) = ring_mul r b (ring_mul r (a:A) c)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul (r:A ring) a (ring_mul r b c) =
      ring_mul r b (ring_mul r a c)`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

let SEM_COORD_DENOMINATOR = prove
 (`!k:A ring l:B ring h n bs.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        free_basis (k,l) h n bs
        ==> ?d. ~(d = 0) /\
                !y i. y IN ring_carrier(ring_of_integers l) /\ i < n
                      ==> ring_mul k (ring_of_num k d)
                            (basis_coordinates (k,l) h n bs y i) IN
                          ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_FREE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (l:B ring) {},l) I` THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` (MP_TAC o
    ONCE_REWRITE_RULE[GSYM(CONJUNCT2 RING_OF_INTEGERS_SUBRING)])) THEN
  SIMP_TAC[FREE_BASIS_INTEGER_RING_SUBRING_GENERATED;
           RING_OF_INTEGERS_SUBRING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span") (K ALL_TAC))) THEN
  SUBGOAL_THEN `!j. j < N ==> (w:num->B) j IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_INTEGRAL_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Nk = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  DISCH_THEN(X_CHOOSE_THEN `gk:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `Nk:num`; `gk:num->A`;
    `IMAGE (\(i,j). basis_coordinates (k,l) (h:A->B) n bs ((w:num->B) j) i)
           ({i:num | i < n} CROSS {j:num | j < N})`]
    FREE_BASIS_PRIME_SUBFIELD_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < N
          ==> ring_mul k (ring_of_int k D)
                (basis_coordinates (k,l) (h:A->B) n bs ((w:num->B) j) i) IN
              ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBRING; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; IN_SUBRING_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(num_of_int(D * D)):int = D * D` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN REWRITE_TAC[INT_LE_SQUARE];
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int(D * D)` THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[INT_ENTIRE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `i:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_OF_INT_MUL] THEN
  REMOVE_THEN "span" (MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                 `{j:num | j < N}`; `\j. ring_of_int k ((c:num->int) j):A`;
                 `w:num->B`; `i:num`] BASIS_COORDINATES_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_OF_INT] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!j. j < N
        ==> basis_coordinates (k,l) (h:A->B) n bs ((w:num->B) j) i IN
            ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_INT; RING_SUM] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN
  REWRITE_TAC[RING_OF_INTEGERS_SUBRING; RING_OF_INT_IN_RING_OF_INTEGERS] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG_LT; IN_ELIM_THM;
               RING_OF_INT; RING_MUL] THEN
  MATCH_MP_TAC IN_SUBRING_SUM THEN
  REWRITE_TAC[RING_OF_INTEGERS_SUBRING; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC SEM_IN_SUBRING_MUL_SWAP THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; RING_OF_INT;
               RING_OF_INT_IN_RING_OF_INTEGERS]);;

let NF_RELATIVE_BASIS = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ?n bs d.
              1 <= n /\ free_basis (k,l) h n bs /\ bs 0 = ring_1 l /\
              (!i. i < n ==> bs i IN ring_carrier(ring_of_integers l)) /\
              ~(d = 0) /\
              !y i. y IN ring_carrier(ring_of_integers l) /\ i < n
                    ==> ring_mul k (ring_of_num k d)
                          (basis_coordinates (k,l) h n bs y i) IN
                        ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] SEM_RELATIVE_BASIS_ONE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `bs:num->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; `bs:num->B`]
    SEM_COORD_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `bs:num->B`; `d:num`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Bounds for the coordinates in a basis of l over h(k).                     *)
(* ------------------------------------------------------------------------- *)

let SEM_SUM_TERM_LE = prove
 (`!s (f:K->real) a.
        FINITE s /\ a IN s /\ (!x. x IN s ==> &0 <= f x) ==> f a <= sum s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{a:K}`; `s:K->bool`; `f:K->real`] SUM_SUBSET_SIMPLE) THEN
  ASM_SIMP_TAC[SUM_SING; SING_SUBSET; IN_DIFF]);;

let SEM_EMBEDDING_SUM = prove
 (`!k:A ring s t (f:K->A).
        s IN complex_embeddings k /\ FINITE t /\
        (!j. j IN t ==> f j IN ring_carrier k)
        ==> s(ring_sum k t f) = vsum t (\j. s(f j))`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  DISCH_THEN(MP_TAC o ISPECL [`f:K->A`; `t:K->bool`]) THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; o_DEF]);;

let SEM_CRAMER = prove
 (`!N (A:num->num->complex) v x p.
        (!a. a < N ==> v a = vsum {j | j < N} (\j. x j * A a j)) /\ p < N
        ==> vsum {a | a < N}
              (\a. ring_cofactor complex_ring {i | i < N} A a p * v a) =
            x p * ring_det complex_ring {i | i < N} A`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum {a | a < N}
      (\a. ring_cofactor complex_ring {i | i < N} (A:num->num->complex) a p *
           vsum {j | j < N} (\j. x j * A a j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `{a:num | a < N}`; `{j:num | j < N}`;
                 `\a. ring_cofactor complex_ring {i | i < N}
                        (A:num->num->complex) a p`;
                 `x:num->complex`; `A:num->num->complex`]
    RING_SUM_MUL_SWAP) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; FINITE_NUMSEG_LT] THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `{i:num | i < N}`; `A:num->num->complex`;
                 `p:num`] RING_DET_ADJUGATE_COLUMNS) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV;
               COMPLEX_RING_SUM] THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum {j | j < N}
      (\j. if j = p
           then x p * ring_det complex_ring {i | i < N} (A:num->num->complex)
           else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_CASES_TAC `j:num = p` THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO];
    ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]]);;

let SEM_EMBEDDING_QLINCOMB = prove
 (`!l:B ring (N:num) b (q:num->B) e g.
        field l /\ e IN complex_embeddings l /\ g IN complex_embeddings l /\
        (!i. i < N
             ==> q i IN ring_carrier(subfield_generated l {}) /\
                 b i IN ring_carrier l)
        ==> e(ring_sum l {i | i < N} (\i. ring_mul l (q i) (b i))) =
            vsum {i | i < N} (\i. g(q i) * e(b i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < N ==> (q:num->B) i IN ring_carrier l` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    EXISTS_TAC `{}:B->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `e:B->complex`; `{i:num | i < N}`;
                 `\i. ring_mul l ((q:num->B) i) (b i)`] SEM_EMBEDDING_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SEM_EMBEDDING_CLAUSES o
    check (fun th -> concl th = `(e:B->complex) IN complex_embeddings l`)) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NFPF_EMBEDDINGS_AGREE THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `complex_ring`] THEN
  ASM_SIMP_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[]);;

let SEM_QCOORD_BOUND = prove
 (`!l:B ring N b.
        number_field l /\
        free_basis (subfield_generated l {},l) I N b
        ==> ?C. &0 <= C /\
                !y B p g.
                  y IN ring_carrier l /\
                  (!g. g IN complex_embeddings l ==> norm(g y) <= B) /\
                  p < N /\ g IN complex_embeddings l
                  ==> norm(g(basis_coordinates
                               (subfield_generated l {},l)
                               I N b y p)) <= C * B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  MP_TAC(ISPECL [`l:B ring`; `N:num`; `b:num->B`]
    NUMBER_FIELD_FREE_BASIS_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPEC `l:B ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->B->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "e") (LABEL_TAC "eu"))) THEN
  MP_TAC(ISPEC `l:B ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `g0:B->complex`) THEN
  MP_TAC(ISPECL [`l:B ring`; `N:num`; `b:num->B`; `g0:B->complex`;
                 `e:num->B->complex`] NFPF_EMBEDDINGS_DET_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `a':num`] THEN STRIP_TAC THEN
    REMOVE_THEN "eu" (MP_TAC o SPEC `(e:num->B->complex) a`) THEN
    ASM_SIMP_TAC[EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  ABBREV_TAC `A = \a j. (e:num->B->complex) a ((b:num->B) j)` THEN
  ABBREV_TAC `D = ring_det complex_ring {i | i < N} (A:num->num->complex)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < norm(D:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  EXISTS_TAC
   `sum {j | j < N}
      (\j. sum {a | a < N}
             (\a. norm(ring_cofactor complex_ring {i | i < N}
                                     (A:num->num->complex) a j))) /
    norm(D:complex)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC SUM_POS_LE THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `B:real`; `p:num`; `g:B->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `norm((g:B->complex) y)` THEN
    ASM_SIMP_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (l:B ring) {}`; `l:B ring`;
                 `N:num`; `b:num->B`; `y:B`] BASIS_COORDINATES_WORKS) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  ABBREV_TAC
   `q = basis_coordinates (subfield_generated l {},l) (I:B->B)
          N b y` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "y" o SYM)) THEN
  SUBGOAL_THEN
   `!a. a < N
        ==> (e:num->B->complex) a y =
            vsum {j | j < N} (\j. g((q:num->B) j) * A a j)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN EXPAND_TAC "A" THEN
    REWRITE_TAC[] THEN
    USE_THEN "y" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    MATCH_MP_TAC SEM_EMBEDDING_QLINCOMB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `A:num->num->complex`;
                 `\a. (e:num->B->complex) a y`;
                 `\j. (g:B->complex)((q:num->B) j)`; `p:num`] SEM_CRAMER) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `a / d * b = (a * b) / d`; REAL_LE_RDIV_EQ] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {a | a < N}
      (\a. norm(ring_cofactor complex_ring {i | i < N}
                              (A:num->num->complex) a p) * B)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ETA_AX] THEN USE_THEN "e" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`{j:num | j < N}`;
                 `\j. sum {a | a < N}
                        (\a. norm(ring_cofactor complex_ring {i | i < N}
                                    (A:num->num->complex) a j))`;
                 `p:num`] SEM_SUM_TERM_LE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[NORM_POS_LE]);;

let NF_RELATIVE_COORD_BOUND = prove
 (`!k:A ring l:B ring h n bs.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        free_basis (k,l) h n bs
        ==> ?C. !y B s i.
                  y IN ring_carrier l /\
                  (!g. g IN complex_embeddings l ==> norm(g y) <= B) /\
                  s IN complex_embeddings k /\ i < n
                  ==> norm(s(basis_coordinates (k,l) h n bs y i)) <= C * B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\
    ring_char k = 0 /\ ring_char l = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` NUMBER_FIELD_FREE_BASIS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (l:B ring) {},l) I` THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num->B`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  MP_TAC(ISPECL [`l:B ring`; `N:num`; `b:num->B`] SEM_QCOORD_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "C1"))) THEN
  MP_TAC(ISPEC `l:B ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `g0:B->complex`) THEN
  EXISTS_TAC
   `C1 * sum (complex_embeddings k)
              (\s. sum {i | i < n}
                     (\i. sum {j | j < N}
                            (\j. norm((s:A->complex)
                                   (basis_coordinates (k,l) (h:A->B) n bs
                                                    ((b:num->B) j) i)))))` THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `B:real`; `s:A->complex`; `i:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `norm((g0:B->complex) y)` THEN
    ASM_SIMP_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,complex_ring) (s:A->complex) /\
    ring_homomorphism(k,complex_ring) ((g0:B->complex) o (h:A->B))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (l:B ring) {}`; `l:B ring`;
                 `N:num`; `b:num->B`; `y:B`] BASIS_COORDINATES_WORKS) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q") (LABEL_TAC "y" o SYM)) THEN
  SUBGOAL_THEN
   `?r. !j. j < N
            ==> (r:num->A) j IN
                ring_carrier(subfield_generated k {}) /\
                (h:A->B)(r j) =
                basis_coordinates (subfield_generated l {},l)
                  I N b y j`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SEM_PRIME_SUBFIELD_LIFT THEN EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < N ==> (r:num->A) j IN ring_carrier k` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    EXISTS_TAC `{}:A->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < N
        ==> basis_coordinates (k,l) (h:A->B) n bs ((b:num->B) j) i IN
            ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < N ==> norm((s:A->complex)((r:num->A) j)) <= C1 * B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `s:A->complex`;
                   `(g0:B->complex) o (h:A->B)`; `(r:num->A) j`]
      NFPF_EMBEDDINGS_AGREE) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "C1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `basis_coordinates (k,l) (h:A->B) n bs y i =
    ring_sum k {j | j < N}
      (\j. ring_mul k ((r:num->A) j)
                      (basis_coordinates (k,l) h n bs ((b:num->B) j) i))`
  SUBST1_TAC THENL
   [USE_THEN "y" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [GSYM th]) THEN
    SUBGOAL_THEN
     `ring_sum l {j | j < N}
        (\j. ring_mul l
              (basis_coordinates (subfield_generated l {},l) I N b y j)
              ((b:num->B) j)) =
      ring_sum l {j | j < N} (\j. ring_mul l ((h:A->B)((r:num->A) j)) (b j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BASIS_COORDINATES_SUM THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`; `{j:num | j < N}`;
                 `\j. ring_mul k ((r:num->A) j)
                        (basis_coordinates (k,l) (h:A->B) n bs
                           ((b:num->B) j) i)`]
    SEM_EMBEDDING_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SEM_EMBEDDING_CLAUSES o
    check (fun th -> concl th = `(s:A->complex) IN complex_embeddings k`)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {j | j < N}
      (\j. (C1 * B) *
           norm((s:A->complex)
                 (basis_coordinates (k,l) (h:A->B) n bs
                    ((b:num->B) j) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!c b u w. (c * b) * u <= (c * b) * w ==> (c * b) * u <= (c * w) * b`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {i | i < n}
      (\i. sum {j | j < N}
             (\j. norm((s:A->complex)
                        (basis_coordinates (k,l) (h:A->B) n bs ((b:num->B) j)
                                         i))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`{i:num | i < n}`;
      `\i. sum {j | j < N}
             (\j. norm((s:A->complex)
                        (basis_coordinates (k,l) (h:A->B) n bs ((b:num->B) j)
                                         i)))`;
      `i:num`] SEM_SUM_TERM_LE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_embeddings (k:A ring)`;
    `\s. sum {i | i < n}
           (\i. sum {j | j < N}
                  (\j. norm((s:A->complex)
                             (basis_coordinates (k,l) (h:A->B) n bs
                                              ((b:num->B) j) i))))`;
    `s:A->complex`] SEM_SUM_TERM_LE) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUM_POS_LE THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Denominators of multiples on y^2 = x^3 + a x^2 + b x + c over k.          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The filtration E_nu at a nonzero prime P (nf_ec_filt of nfreduce.ml):     *)
(* monotonicity, and raising the level by multiplication: if Q is in E_nu    *)
(* and v_P(m) >= d then mQ is in E_mu for mu <= min(nu + d,3 nu).            *)
(* ------------------------------------------------------------------------- *)

let SEK_FILT_MONO = prove
 (`!k:A ring P m n Q.
        m <= n /\ nf_ec_filt k P n Q ==> nf_ec_filt k P m Q`,
  REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; nf_ec_filt] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NF_PMULT_MONO THENL
   [EXISTS_TAC `n:num`; EXISTS_TAC `3 * n`] THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL]);;

let SEK_FILT_TCOORD = prove
 (`!k:A ring P nu Q.
        nf_ec_filt k P nu Q ==> nf_pmult k P nu (nf_ec_tcoord k Q)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; nf_ec_filt;
              nf_ec_tcoord; NF_PMULT_ZERO] THEN
  SIMP_TAC[]);;

let SEK_FILT_RAISE = prove
 (`!k:A ring P nu d mu a b c Q m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P nu Q /\
        nf_pmult k P d (ring_of_num k m) /\ mu <= nu + d /\ mu <= 3 * nu
        ==> nf_ec_filt k P mu
              (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `m:num`] NFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `Q:(A#A)option`]
    SEK_FILT_TCOORD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `nf_ec_tcoord k (Q:(A#A)option) IN ring_carrier k` MP_TAC THENL
   [MATCH_MP_TAC NFF_TCOORD_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`nf_ec_tcoord k (Q:(A#A)option)`,`t:A`) THEN
  SPEC_TAC(`group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
              (Q:(A#A)option) m`,`R:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; CONJUNCT1 nf_ec_filt] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `t:A`] THEN
  REWRITE_TAC[nf_ec_tcoord] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NF_EC_FILT_LEVEL THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SEK_FILT_MONO THEN EXISTS_TAC `nu:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE] o
    check (fun th -> concl th =
     `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y))`)) THEN
  SUBGOAL_THEN
   `ring_div k x y =
    ring_add k (ring_sub k (ring_div k x y)
                           (ring_mul k (ring_of_num k m) t))
               (ring_mul k (ring_of_num k m) (t:A))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_div k x y IN ring_carrier (k:A ring)` MP_TAC THENL
     [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:num`] RING_OF_NUM) THEN
    UNDISCH_TAC `(t:A) IN ring_carrier k` THEN
    SPEC_TAC(`ring_div k x y:A`,`u:A`) THEN
    SPEC_TAC(`ring_of_num k m:A`,`w:A`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NF_PMULT_MONO THENL
   [EXISTS_TAC `3 * nu` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `d + nu:num` THEN CONJ_TAC THENL
     [UNDISCH_TAC `mu <= nu + d:num` THEN ARITH_TAC;
      MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[]]]);;

let SEK_FILT_RAISE_POW = prove
 (`!k:A ring P nu a b c Q m j.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P nu Q /\
        nf_pmult k P nu (ring_of_num k m)
        ==> nf_ec_filt k P ((j + 1) * nu)
              (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q (m EXP j))`,
  REPLICATE_TAC 8 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[EXP; ADD_CLAUSES; MULT_CLAUSES] THEN
    MP_TAC(ISPECL [`ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)`;
                   `Q:(A#A)option`] GROUP_POW_1) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `m EXP SUC j = m EXP j * m` SUBST1_TAC THENL
   [REWRITE_TAC[EXP] THEN MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)`;
                 `Q:(A#A)option`; `m EXP j`; `m:num`] GROUP_POW_MUL) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `(j + 1) * nu`; `nu:num`;
                 `(SUC j + 1) * nu`; `a:A`; `b:A`; `c:A`;
                 `group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                    (Q:(A#A)option) (m EXP j)`; `m:num`] SEK_FILT_RAISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_POW THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC]] THEN
  REWRITE_TAC[ARITH_RULE `SUC j + 1 = (j + 1) + 1`] THEN
  REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
  UNDISCH_TAC `1 <= nu` THEN ARITH_TAC);;

let SEK_FILT_MULTIPLE = prove
 (`!k:A ring P nu a b c Q n m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
        nf_ec_filt k P nu
         (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n)
        ==> nf_ec_filt k P nu
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q (n * m)) /\
            nf_ec_filt k P nu
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q (m * n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_ec_filt k P nu
     (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option)
                (n * m))`
   (fun th -> REWRITE_TAC[th] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
              REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)`;
                 `Q:(A#A)option`; `n:num`; `m:num`] GROUP_POW_MUL) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
     `group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) n`;
     `m:num`] NF_EC_FILT_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_CURVE_POW THEN
    ASM_REWRITE_TAC[RING_0];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Points of E_1: v_P(x) = -2 v_P(x / y), so E_nu means v_P(x) <= -2 nu,     *)
(* and a point with x <> 0 and v_P(x) < 0 lies in E_nu for nu = v_P(x / y).  *)
(* ------------------------------------------------------------------------- *)

let SEK_POINT_LEVEL = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P 1 (SOME(x,y))
        ==> ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
            ~(ring_div k x y = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P x =
            --(&2 * dedekind_valuation (ring_of_integers k,k) I P
               (ring_div k x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NF_EC_FILT_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NFF_POINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE] o
    check (fun th -> concl th =
     `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y))`)) THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_0; NUMBER_FIELD_VALUATION_DIV] THEN
  ASM_INT_ARITH_TAC);;

let SEK_FILT_XVAL = prove
 (`!k:A ring P nu a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        1 <= nu /\ nf_ec_filt k P nu (SOME(x,y))
        ==> ~(x = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P x <= --(&2 * &nu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    SEK_POINT_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEK_FILT_MONO THEN
    EXISTS_TAC `nu:num` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
    `&nu <= dedekind_valuation (ring_of_integers k,k) I P (ring_div k x (y:A))`
  MP_TAC THENL
   [UNDISCH_TAC `nf_ec_filt k P nu (SOME(x:A,y))` THEN
    REWRITE_TAC[nf_ec_filt; nf_pmult] THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    UNDISCH_TAC
     `dedekind_valuation (ring_of_integers k,k) I P x =
      --(&2 * dedekind_valuation (ring_of_integers k,k) I P
         (ring_div k x (y:A)))` THEN
    INT_ARITH_TAC]);;

let SEK_EXACT_LEVEL = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        ~(x = ring_0 k) /\ dedekind_valuation (ring_of_integers k,k) I P x < &0
        ==> ?nu. 1 <= nu /\ nf_ec_filt k P nu (SOME(x,y)) /\
                 dedekind_valuation (ring_of_integers k,k) I P
                   (ring_div k x y) = &nu /\
                 dedekind_valuation (ring_of_integers k,k) I P x =
                 --(&2 * &nu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~nf_pint k P (x:A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nf_pint; GSYM INT_NOT_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NF_EC_FILT_POINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    SEK_POINT_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `&1 <= dedekind_valuation (ring_of_integers k,k) I P (ring_div k x (y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `nf_ec_filt k P 1 (SOME(x:A,y))` THEN
    REWRITE_TAC[nf_ec_filt; nf_pmult] THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. dedekind_valuation (ring_of_integers k,k) I P
                (ring_div k x (y:A)) = &n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NF_EC_FILT_LEVEL THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE] o
    check (fun th -> concl th =
     `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y))`)) THEN
  ASM_SIMP_TAC[nf_pmult; RING_DIV; INT_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* At a prime of good reduction some multiple lies in E_1 (the reduction is  *)
(* a homomorphism into a finite group with kernel E_1), and multiplying by   *)
(* powers of the residue characteristic raises the level; finitely many      *)
(* primes are handled together by taking products of the multipliers. Among  *)
(* Q and 2Q for Q of infinite order, one has x <> 0.                         *)
(* ------------------------------------------------------------------------- *)

let SEK_LOCAL = prove
 (`!k:A ring P a b c Q j.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q
        ==> ?n. ~(n = 0) /\
                nf_ec_filt k P j
                 (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_pmult k P 1 (ring_of_num k (ring_char(nf_residue_field (k:A ring) P)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char(nf_residue_field (k:A ring) P) = 0)`
  ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NF_EC_REDUCE_GROUP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NFR_EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)` THEN
  ABBREV_TAC `H = ec_group(nf_residue_field (k:A ring) P,
                           ring_0(nf_residue_field k P),nf_residue k P a,
                           ring_0(nf_residue_field k P),nf_residue k P b,
                           nf_residue k P c)` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(H:(((A->bool)#(A->bool))option)group))`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC EC_GROUP_FINITE THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
    ASM_SIMP_TAC[RING_0; NF_RESIDUE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Q:(A#A)option) IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_ec_reduce k P (Q:(A#A)option) IN
    group_carrier(H:(((A->bool)#(A->bool))option)group)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,H) (nf_ec_reduce (k:A ring) P)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `n0 = group_element_order H
                    (nf_ec_reduce (k:A ring) P (Q:(A#A)option))` THEN
  SUBGOAL_THEN `~(n0 = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n0" THEN MATCH_MP_TAC FINITE_GROUP_ELEMENT_ORDER_NONZERO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (group_pow G (Q:(A#A)option) n0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:((A#A)option)group`; `Q:(A#A)option`; `n0:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_ec_filt k P 1 (group_pow G (Q:(A#A)option) n0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                   `group_pow G (Q:(A#A)option) n0`]
      NF_EC_REDUCE_EQ_NONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`G:((A#A)option)group`;
                   `H:(((A->bool)#(A->bool))option)group`;
                   `nf_ec_reduce (k:A ring) P`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`Q:(A#A)option`; `n0:num`]) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "n0" THEN ASM_SIMP_TAC[GROUP_POW_ELEMENT_ORDER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                 `group_pow G (Q:(A#A)option) n0`;
                 `ring_char(nf_residue_field (k:A ring) P)`; `j:num`]
    SEK_FILT_RAISE_POW) THEN
  ASM_REWRITE_TAC[LE_REFL; MULT_CLAUSES] THEN DISCH_TAC THEN
  EXISTS_TAC `n0 * ring_char(nf_residue_field (k:A ring) P) EXP j` THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `Q:(A#A)option`; `n0:num`;
                 `ring_char(nf_residue_field (k:A ring) P) EXP j`]
    GROUP_POW_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SEK_FILT_MONO THEN EXISTS_TAC `j + 1` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let SEK_COMBINE = prove
 (`!k:A ring a b c Q f S.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
        FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 1 <= f P /\
                 ?n. ~(n = 0) /\
                     nf_ec_filt k P (f P)
                      (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
        ==> ?n. ~(n = 0) /\
                !P. P IN S
                    ==> nf_ec_filt k P (f P)
                         (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                                    Q n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th))) THEN
  UNDISCH_TAC `FINITE (S:(A->bool)->bool)` THEN
  SPEC_TAC(`S:(A->bool)->bool`,`S:(A->bool)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `1` THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P0:A->bool`; `S:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "hs")) THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [USE_THEN "hs" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n * n1:num` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P0:A->bool`; `(f:(A->bool)->num) P0`;
                   `a:A`; `b:A`; `c:A`; `Q:(A#A)option`; `n:num`; `n1:num`]
      SEK_FILT_MULTIPLE) THEN
    ASM_SIMP_TAC[NF_PINT_INTEGER];
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "hs" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `(f:(A->bool)->num) P`;
                   `a:A`; `b:A`; `c:A`; `Q:(A#A)option`; `n1:num`; `n:num`]
      SEK_FILT_MULTIPLE) THEN
    ASM_SIMP_TAC[NF_PINT_INTEGER]]);;

let SEK_SQRT_CASES = prove
 (`!f a b c y1 y2:A.
        integral_domain f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        y1 IN ring_carrier f /\ y2 IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f (ring_0 f) 3)
         (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2))
                     (ring_add f (ring_mul f b (ring_0 f)) c)) /\
        ring_pow f y2 2 =
        ring_add f (ring_pow f (ring_0 f) 3)
         (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2))
                     (ring_add f (ring_mul f b (ring_0 f)) c))
        ==> y2 = y1 \/ y2 = ring_neg f y1`,
  INTEGRAL_DOMAIN_TAC);;

let SEK_GROUP_SQ = prove
 (`!G x:A.
        x IN group_carrier G
        ==> (group_mul G x x = x <=> x = group_id G) /\
            (group_mul G x x = group_inv G x <=>
             group_mul G x (group_mul G x x) = group_id G)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `!G x:A. x IN group_carrier G
              ==> (group_mul G x x = x <=> x = group_id G)`);
    MATCH_MP_TAC(GROUP_RULE
     `!G x:A. x IN group_carrier G
              ==> (group_mul G x x = group_inv G x <=>
                   group_mul G x (group_mul G x x) = group_id G)`)] THEN
  ASM_REWRITE_TAC[]);;

let SEK_XNZ_MULTIPLE = prove
 (`!k:A ring a b c Q n.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n =
                   NONE)) /\
        ~(n = 0)
        ==> ?m x y. (m = 1 \/ m = 2) /\
                    group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q (n * m) =
                    SOME(x,y) /\ ~(x = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!j. ~(j = 0)
        ==> ?x y. group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                            (Q:(A#A)option) j = SOME(x,y)`
  (LABEL_TAC "some") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC POONEN_OPTION_SOME THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "some" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A` ASSUME_TAC)) THEN
  ASM_CASES_TAC `x1:A = ring_0 k` THENL
   [POP_ASSUM SUBST_ALL_TAC;
    EXISTS_TAC `1` THEN MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN
    ASM_REWRITE_TAC[MULT_CLAUSES]] THEN
  USE_THEN "some" (MP_TAC o SPEC `n * 2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A` ASSUME_TAC)) THEN
  ASM_CASES_TAC `x2:A = ring_0 k` THENL
   [POP_ASSUM SUBST_ALL_TAC;
    EXISTS_TAC `2` THEN MAP_EVERY EXISTS_TAC [`x2:A`; `y2:A`] THEN
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `n:num`] EC_CURVE_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `n * 2`] EC_CURVE_POW) THEN
  ASM_REWRITE_TAC[RING_0] THEN REWRITE_TAC[NFF_CURVE] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `SOME(ring_0 k:A,y1) IN group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN; NFF_CURVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (SOME(ring_0 k:A,y1))
              (SOME(ring_0 k,y1)) = SOME(ring_0 k,y2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)`;
                   `Q:(A#A)option`; `n:num`; `2`] GROUP_POW_MUL) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_POW_2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)`;
                 `SOME(ring_0 k:A,y1:A)`] SEK_GROUP_SQ) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `y1:A`; `y2:A`]
    SEK_SQRT_CASES) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  REWRITE_TAC[ec_neg] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_0] THEN
  SUBGOAL_THEN
   `group_mul (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (SOME(ring_0 k:A,y1))
              (SOME(ring_0 k,ring_neg k y1)) =
    group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q (n * 3)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)`;
                   `Q:(A#A)option`; `n:num`; `3`] GROUP_POW_MUL) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[num_CONV `3`; CONJUNCT2 group_pow] THEN
    ASM_SIMP_TAC[GROUP_POW_2];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n * 3` o check (fun th ->
    is_forall(concl th) &&
    is_neg(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The x-ratio: x t^2 = 1 mod P^(2 nu) for t = x / y in E_nu, and with       *)
(* t' = m t mod P^(3 nu) and v_P(t) = nu, x / x' = m^2 mod P^(2 nu).         *)
(* ------------------------------------------------------------------------- *)

let SEK_UNIT_VAL = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ u IN ring_carrier k /\
        nf_pmult k P 1 (ring_sub k u (ring_1 k))
        ==> ~(u = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P u = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_sub k u (ring_1 k):A`]
    NF_PMULT_ONE_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_add k (ring_1 k) (ring_sub k u (ring_1 k)) = (u:A)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(u:A) IN ring_carrier k` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN RING_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_SIMP_TAC[]);;

let SEK_XT2_IDENTITY = prove
 (`!r a b c x y s:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ s IN ring_carrier r /\
        ring_pow r y 2 =
        ring_add r (ring_pow r x 3)
         (ring_add r (ring_mul r a (ring_pow r x 2))
                     (ring_add r (ring_mul r b x) c)) /\
        ring_mul r y s = ring_1 r
        ==> ring_sub r (ring_mul r x (ring_pow r (ring_mul r x s) 2))
                       (ring_1 r) =
            ring_neg r
             (ring_add r (ring_mul r a (ring_pow r (ring_mul r x s) 2))
               (ring_add r (ring_mul r b (ring_mul r (ring_mul r x s) s))
                           (ring_mul r c (ring_pow r s 2))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SEK_XT2 = prove
 (`!k:A ring P nu a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P nu (SOME(x,y))
        ==> nf_pmult k P (2 * nu)
             (ring_sub k (ring_mul k x (ring_pow k (ring_div k x y) 2))
                         (ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFF_POINT_SETUP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_div]) THEN REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN `ring_inv k y IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`;
                 `ring_inv k y:A`] SEK_XT2_IDENTITY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; DISCH_THEN SUBST1_TAC] THEN
  NFF_PMULT_ASM_TAC `nu:num`);;

let SEK_XRATIO_RING = prove
 (`!r t t' u u' w:A.
        t IN ring_carrier r /\ t' IN ring_carrier r /\
        u IN ring_carrier r /\ u' IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_sub r (ring_mul r u (ring_pow r t' 2))
                       (ring_mul r (ring_mul r (ring_pow r w 2) u')
                                   (ring_pow r t 2)) =
            ring_sub r
             (ring_add r
               (ring_mul r (ring_sub r t' (ring_mul r w t))
                           (ring_add r t' (ring_mul r w t)))
               (ring_mul r (ring_sub r u (ring_1 r)) (ring_pow r t' 2)))
             (ring_mul r (ring_mul r (ring_pow r w 2)
                                     (ring_sub r u' (ring_1 r)))
                         (ring_pow r t 2))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SEK_XRATIO_NUM = prove
 (`!k:A ring P nu t t' u u' w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        t IN ring_carrier k /\ t' IN ring_carrier k /\
        u IN ring_carrier k /\ u' IN ring_carrier k /\ w IN ring_carrier k /\
        nf_pmult k P nu t /\ nf_pmult k P nu t' /\ nf_pmult k P 0 w /\
        nf_pmult k P (3 * nu) (ring_sub k t' (ring_mul k w t)) /\
        nf_pmult k P (2 * nu) (ring_sub k u (ring_1 k)) /\
        nf_pmult k P (2 * nu) (ring_sub k u' (ring_1 k))
        ==> nf_pmult k P (4 * nu)
             (ring_sub k (ring_mul k u (ring_pow k t' 2))
                         (ring_mul k (ring_mul k (ring_pow k w 2) u')
                                     (ring_pow k t 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`; `t':A`; `u:A`; `u':A`; `w:A`]
    SEK_XRATIO_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  NFF_PMULT_ASM_TAC `nu:num`);;

let SEK_XRATIO_FIELD = prove
 (`!f x x' t t' w:A.
        field f /\ x IN ring_carrier f /\ x' IN ring_carrier f /\
        t IN ring_carrier f /\ t' IN ring_carrier f /\ w IN ring_carrier f /\
        ~(x' = ring_0 f) /\ ~(t = ring_0 f) /\ ~(t' = ring_0 f)
        ==> ring_sub f (ring_div f x x') (ring_pow f w 2) =
            ring_mul f
             (ring_sub f
               (ring_mul f (ring_mul f x (ring_pow f t 2)) (ring_pow f t' 2))
               (ring_mul f (ring_mul f (ring_pow f w 2)
                                       (ring_mul f x' (ring_pow f t' 2)))
                           (ring_pow f t 2)))
             (ring_inv f (ring_mul f (ring_pow f t 2)
                                     (ring_mul f x' (ring_pow f t' 2))))`,
  FIELD_TAC);;

let SEK_VAL_QUOT = prove
 (`!k:A ring P nu z t u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        z IN ring_carrier k /\ t IN ring_carrier k /\ u IN ring_carrier k /\
        ~(t = ring_0 k) /\ ~(u = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P t = &nu /\
        dedekind_valuation (ring_of_integers k,k) I P u = &0 /\
        nf_pmult k P (4 * nu) z
        ==> ring_mul k z (ring_inv k (ring_mul k (ring_pow k t 2) u)) =
            ring_0 k \/
            &2 * &nu <=
            dedekind_valuation (ring_of_integers k,k) I P
             (ring_mul k z (ring_inv k (ring_mul k (ring_pow k t 2) u)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_pow k t 2 IN ring_carrier k /\ ~(ring_pow k t 2 = ring_0 k) /\
    ring_mul k (ring_pow k t 2) u IN ring_carrier k /\
    ~(ring_mul k (ring_pow k t 2) u = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0;
                 INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (ring_mul k (ring_pow k t 2) u) IN ring_carrier k /\
    ~(ring_inv k (ring_mul k (ring_pow k t 2) u) = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `z:A = ring_0 k` THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO]; DISJ2_TAC] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_INV;
               NUMBER_FIELD_VALUATION_POW] THEN
  UNDISCH_TAC `nf_pmult k P (4 * nu) (z:A)` THEN
  ASM_REWRITE_TAC[nf_pmult; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC);;

let SEK_XRATIO_VAL = prove
 (`!k:A ring P nu x x' t t' w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= nu /\
        x IN ring_carrier k /\ x' IN ring_carrier k /\
        t IN ring_carrier k /\ t' IN ring_carrier k /\ w IN ring_carrier k /\
        ~(x' = ring_0 k) /\ ~(t = ring_0 k) /\ ~(t' = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P t = &nu /\
        nf_pmult k P nu t /\ nf_pmult k P nu t' /\ nf_pmult k P 0 w /\
        nf_pmult k P (3 * nu) (ring_sub k t' (ring_mul k w t)) /\
        nf_pmult k P (2 * nu)
         (ring_sub k (ring_mul k x (ring_pow k t 2)) (ring_1 k)) /\
        nf_pmult k P (2 * nu)
         (ring_sub k (ring_mul k x' (ring_pow k t' 2)) (ring_1 k))
        ==> ring_div k x x' = ring_pow k w 2 \/
            &2 * &nu <=
            dedekind_valuation (ring_of_integers k,k) I P
             (ring_sub k (ring_div k x x') (ring_pow k w 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_div k x x':A`; `ring_pow k w 2:A`]
    RING_SUB_EQ_0) THEN
  ANTS_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `x':A`; `t:A`; `t':A`; `w:A`]
    SEK_XRATIO_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k x' (ring_pow k t' 2):A`] SEK_UNIT_VAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2 * nu` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= nu` THEN ARITH_TAC;
    STRIP_TAC] THEN
  MATCH_MP_TAC SEK_VAL_QUOT THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SEK_XRATIO_NUM THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

let NF_EC_DENOM_MULTIPLE_EXISTS = prove
 (`!k:A ring a b c P W.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) P /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P n =
                   NONE)) /\
        ~(W = 0) /\
        (!Pr. prime_ideal (ring_of_integers k) Pr /\ ~(Pr = {ring_0 k}) /\
              ring_of_num k W IN Pr
              ==> ~nf_pmult k Pr 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)))
        ==> ?n x y.
              ~(n = 0) /\
              group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P n =
              SOME(x,y) /\ ~(x = ring_0 k) /\
              !Pr. prime_ideal (ring_of_integers k) Pr /\ ~(Pr = {ring_0 k}) /\
                   ring_of_num k W IN Pr
                   ==> dedekind_valuation (ring_of_integers k,k) I Pr x <=
                       --(&2 *
                          dedekind_valuation (ring_of_integers k,k) I Pr
                            (ring_of_num k W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[NFV_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k W IN ring_carrier(ring_of_integers k) /\
    ~(ring_of_num k W = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NFV_INTEGERS] THEN ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field] o
      check (fun th -> concl th = `number_field (k:A ring)`)) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Pr. prime_ideal (ring_of_integers k) Pr /\ ~(Pr = {ring_0 k}) /\
         ring_of_num k W IN Pr
         ==> 1 <= num_of_int(dedekind_valuation (ring_of_integers k,k) I Pr
                               (ring_of_num k W:A)) /\
             &(num_of_int(dedekind_valuation (ring_of_integers k,k) I Pr
                          (ring_of_num k W))) =
             dedekind_valuation (ring_of_integers k,k) I Pr (ring_of_num k W)`
  (LABEL_TAC "lev") THENL
   [X_GEN_TAC `Pr:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `ring_of_num k W:A`]
      NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPEC
           `dedekind_valuation (ring_of_integers k,k) I Pr (ring_of_num k W:A)`
      INT_OF_NUM_OF_INT) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `P:(A#A)option`;
    `\Pr. num_of_int(dedekind_valuation (ring_of_integers k,k) I Pr
                     (ring_of_num k W:A))`;
    `{Pr:A->bool | prime_ideal (ring_of_integers k) Pr /\
                   ~(Pr = {ring_0 k}) /\ ring_of_num (k:A ring) W IN Pr}`]
    SEK_COMBINE) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{Pr:A->bool | prime_ideal (ring_of_integers k) Pr /\
                      ~(Pr = {ring_0 k}) /\
                      ~(dedekind_valuation (ring_of_integers k,k) I Pr
                          (ring_of_num (k:A ring) W) = &0)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NUMBER_FIELD_VALUATION_FINITE THEN
        ASM_REWRITE_TAC[RING_OF_NUM];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `Pr:A->bool` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `ring_of_num k W:A`]
          NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
      X_GEN_TAC `Pr:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "lev" (MP_TAC o SPEC `Pr:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        MATCH_MP_TAC SEK_LOCAL THEN ASM_SIMP_TAC[NF_PINT_INTEGER]]];
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `P:(A#A)option`; `n:num`]
    SEK_XNZ_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `n * m:num` THEN MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(m:num) = 1 \/ m = 2` THEN ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `Pr:A->bool` THEN STRIP_TAC THEN
  USE_THEN "lev" (MP_TAC o SPEC `Pr:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`;
                 `num_of_int(dedekind_valuation (ring_of_integers k,k) I Pr
                             (ring_of_num k W:A))`;
                 `a:A`; `b:A`; `c:A`; `P:(A#A)option`; `n:num`; `m:num`]
    SEK_FILT_MULTIPLE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NF_PINT_INTEGER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`;
                 `P:(A#A)option`; `n * m:num`] EC_CURVE_POW) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`;
                 `num_of_int(dedekind_valuation (ring_of_integers k,k) I Pr
                             (ring_of_num k W:A))`;
                 `a:A`; `b:A`; `c:A`; `x:A`; `y:A`] SEK_FILT_XVAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NF_PINT_INTEGER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let NF_EC_DENOM_POWER_MULTIPLE = prove
 (`!k:A ring a b c x y e.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        ~(x = ring_0 k) /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                             (SOME(x,y)) n = NONE)) /\
        1 <= e
        ==> ?s x' y'.
              ~(s = 0) /\
              group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (SOME(x,y)) s =
              SOME(x',y') /\ ~(x' = ring_0 k) /\
              !Pr. prime_ideal (ring_of_integers k) Pr /\ ~(Pr = {ring_0 k}) /\
                   dedekind_valuation (ring_of_integers k,k) I Pr x < &0
                   ==> dedekind_valuation (ring_of_integers k,k) I Pr x' <=
                       &e * dedekind_valuation (ring_of_integers k,k) I Pr x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[NFV_INTEGERS]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE] o
    check (fun th -> concl th =
     `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y))`)) THEN
  ASM_CASES_TAC
   `?Pr. prime_ideal (ring_of_integers k) Pr /\ ~(Pr = {ring_0 k}) /\
         dedekind_valuation (ring_of_integers k,k) I Pr (x:A) < &0` THENL
   [ALL_TAC;
    EXISTS_TAC `1` THEN MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_POW_1 THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                     `c:A`] EC_GROUP_CURVE) THEN
      ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[IN];
      ASM_MESON_TAC[]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Pr0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] NFHT_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN `~(ring_of_num k M = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field] o
      check (fun th -> concl th = `number_field (k:A ring)`)) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x' y'. group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (SOME(x:A,y))
                      (M EXP (e - 1)) = SOME(x',y')`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC POONEN_OPTION_SOME THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Pr. prime_ideal (ring_of_integers k) Pr /\ ~(Pr = {ring_0 k}) /\
         dedekind_valuation (ring_of_integers k,k) I Pr x < &0
         ==> ~(x' = ring_0 k) /\
             dedekind_valuation (ring_of_integers k,k) I Pr x' <=
             &e * dedekind_valuation (ring_of_integers k,k) I Pr (x:A)`
  ASSUME_TAC THENL
   [X_GEN_TAC `Pr:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `nf_pint k Pr a /\ nf_pint k Pr b /\ nf_pint k Pr (c:A)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC NF_PINT_INTEGER THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`;
                   `y:A`] SEK_EXACT_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nf_pmult k Pr nu (ring_of_num k M:A)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_mul k (ring_of_num k M) x:A`]
        NUMBER_FIELD_VALUATION_INTEGRAL) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN] THEN
      DISCH_THEN(MP_TAC o SPEC `Pr:A->bool`) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; RING_OF_NUM] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[nf_pmult; RING_OF_NUM] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                   `SOME(x:A,y:A)`; `M:num`; `e - 1`] SEK_FILT_RAISE_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `e - 1 + 1 = e` SUBST1_TAC THENL
     [UNDISCH_TAC `1 <= e` THEN ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                   `c:A`; `SOME(x:A,y:A)`; `M EXP (e - 1)`] EC_CURVE_POW) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `e * nu:num`; `a:A`; `b:A`;
                   `c:A`; `x':A`; `y':A`] SEK_FILT_XVAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
      MAP_EVERY UNDISCH_TAC [`1 <= e`; `1 <= nu`] THEN ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `dedekind_valuation (ring_of_integers k,k) I Pr (x':A) <=
      --(&2 * &(e * nu))` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `M EXP (e - 1)` THEN MAP_EVERY EXISTS_TAC [`x':A`; `y':A`] THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `Pr0:A->bool`) THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let NF_EC_DENOM_MULTIPLE_MONO = prove
 (`!k:A ring a b c x y n x' y' Pr.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        ~(x = ring_0 k) /\
        group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (SOME(x,y)) n =
        SOME(x',y') /\
        prime_ideal (ring_of_integers k) Pr /\ ~(Pr = {ring_0 k}) /\
        dedekind_valuation (ring_of_integers k,k) I Pr x < &0
        ==> ~(x' = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I Pr x' <=
            dedekind_valuation (ring_of_integers k,k) I Pr x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pint k Pr a /\ nf_pint k Pr b /\ nf_pint k Pr (c:A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NF_PINT_INTEGER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    SEK_EXACT_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `SOME(x:A,y:A)`; `n:num`] NFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `x':A`; `y':A`] SEK_FILT_XVAL) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let NF_EC_XRATIO = prove
 (`!k:A ring a b c x y m x' y' Pr.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        ~(x = ring_0 k) /\
        group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (SOME(x,y)) m =
        SOME(x',y') /\
        prime_ideal (ring_of_integers k) Pr /\ ~(Pr = {ring_0 k}) /\
        dedekind_valuation (ring_of_integers k,k) I Pr x < &0
        ==> ~(x' = ring_0 k) /\
            (ring_div k x x' = ring_of_num k (m EXP 2) \/
             --(dedekind_valuation (ring_of_integers k,k) I Pr x) <=
             dedekind_valuation (ring_of_integers k,k) I Pr
               (ring_sub k (ring_div k x x') (ring_of_num k (m EXP 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pint k Pr a /\ nf_pint k Pr b /\ nf_pint k Pr (c:A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NF_PINT_INTEGER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    SEK_EXACT_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `SOME(x:A,y:A)`; `m:num`] NFF_MUL) THEN
  ASM_REWRITE_TAC[nf_ec_tcoord] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_ec_filt k Pr 1 (SOME(x:A,y)) /\ nf_ec_filt k Pr 1 (SOME(x':A,y'))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SEK_FILT_MONO THEN EXISTS_TAC `nu:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `a:A`; `b:A`; `c:A`;
                 `x':A`; `y':A`] SEK_POINT_LEVEL) THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `a:A`; `b:A`; `c:A`;
                 `x:A`; `y:A`] SEK_POINT_LEVEL) THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `x:A`; `y:A`] SEK_XT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `x':A`; `y':A`] SEK_XT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `nu:num`; `SOME(x:A,y:A)`]
    SEK_FILT_TCOORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `nu:num`; `SOME(x':A,y':A)`]
    SEK_FILT_TCOORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `m:num`] NF_PMULT_NUM) THEN
  ASM_REWRITE_TAC[nf_ec_tcoord] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[INT_NEG_NEG; RING_OF_NUM_EXP] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [NFF_CURVE] o check (fun th -> concl th = t)))
   [`ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y))`;
    `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x':A,y'))`] THEN
  MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `nu:num`; `x:A`; `x':A`;
                 `ring_div k x y:A`; `ring_div k x' y':A`;
                 `ring_of_num k m:A`] SEK_XRATIO_VAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Subgroups of full rank, curves of stable rank, integral short models      *)
(* and Q as a number field.                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Subgroups of full rank contain a fixed multiple of every element.         *)
(* ------------------------------------------------------------------------- *)

let SRK_ZPOW_IN_SUBGROUP = prove
 (`!G h (a:A) z.
        h subgroup_of G /\ a IN group_carrier G /\ ~(z = &0) /\
        group_zpow G a z IN h
        ==> ?m. ~(m = 0) /\ group_pow G a m IN h`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
    (SPEC `z:int` INT_IMAGE) THEN
  REWRITE_TAC[GROUP_ZPOW_POW; INT_NEG_EQ_0; INT_OF_NUM_EQ] THEN
  STRIP_TAC THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_pow G (a:A) m = group_inv G (group_inv G (group_pow G a m))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_INV; GROUP_POW];
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]]);;

let SRK_COMMON_POW = prove
 (`!G h (g:num->A) n.
        h subgroup_of G /\
        (!k. k < n ==> g k IN group_carrier G /\
                       ?m. ~(m = 0) /\ group_pow G (g k) m IN h)
        ==> ?r. ~(r = 0) /\ !k. k < n ==> group_pow G (g k) r IN h`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `1` THEN REWRITE_TAC[LT; ARITH_EQ];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:num->A) n IN group_carrier G /\
    ?m. ~(m = 0) /\ group_pow G (g n) m IN h`
  (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC))
  THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `(k:num) < n ==> k < SUC n`];
    DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `r * m:num` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
  X_GEN_TAC `k:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL] THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(g:num->A) k IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `(k:num) < n ==> k < SUC n`]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL] THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
    ASM_SIMP_TAC[]]);;

let GROUP_RANK_EQ_MULTIPLE = prove
 (`!G h:A->bool.
        abelian_group G /\ finitely_generated_group G /\ h subgroup_of G /\
        group_rank(subgroup_generated G h) = group_rank G
        ==> ?r. ~(r = 0) /\
                !x. x IN group_carrier G ==> group_pow G x r IN h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:A. a IN group_carrier G ==> ?m. ~(m = 0) /\ group_pow G a m IN h`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`] QRK_RANK_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:num->A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPEC `G:A group` QRK_RANK_FINITELY_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`G:A group`; `group_carrier G:A->bool`; `P:num->A`;
                   `group_rank(G:A group)`; `a:A`] QRK_MAXIMAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
      ASM_SMT_TAC[group_independent];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:int` (X_CHOOSE_THEN `c:num->int`
      STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC SRK_ZPOW_IN_SUBGROUP THEN EXISTS_TAC `z:int` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QRK_LINCOMB_IN_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `G:A group` RANKEX_FINITELY_GENERATED_LINCOMB) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `g:num->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `g:num->A`; `n:num`]
    SRK_COMMON_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?c. x = group_lincomb G (g:num->A) c n`
  (X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_LINCOMB_POW] THEN
  MP_TAC(ISPECL [`G:A group`; `g:num->A`; `\i:num. &r:int`; `c:num->int`;
                 `n:num`] QRK_LINCOMB_ZPOW_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC QRK_LINCOMB_IN_SUBGROUP THEN ASM_SIMP_TAC[GROUP_ZPOW_POW]);;

(* ------------------------------------------------------------------------- *)
(* Curves whose rank does not grow from k to l, and positive rank.           *)
(* ------------------------------------------------------------------------- *)

let NF_EC_RANK_STABLE_MULTIPLE = prove
 (`!k:A ring l:B ring h a1 a2 a3 a4 a6.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        group_rank(ec_group(l,h a1,h a2,h a3,h a4,h a6)) =
        group_rank(ec_group(k,a1,a2,a3,a4,a6))
        ==> ?r. ~(r = 0) /\
                !Q. ec_curve(l,h a1,h a2,h a3,h a4,h a6) Q
                    ==> ?P. ec_curve(k,a1,a2,a3,a4,a6) P /\
                            group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                                      Q r =
                            ec_map h P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
    h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
    h a6 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(l,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_monomorphism(ec_group(k,a1,a2,a3,a4,a6),
                       ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
                      (ec_map h)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[EC_GROUP; IN] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map;
                option_DISTINCT; option_INJ; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE)
     (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE)
                      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                 `group_image(ec_group(k,a1,a2,a3,a4,a6),
                              ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
                             (ec_map h)`]
    GROUP_RANK_EQ_MULTIPLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_EC_GROUP];
      MATCH_MP_TAC MORDELL_WEIL_NUMBER_FIELD THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN
      ASM_SMT_TAC[group_monomorphism];
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_RANK_ISOMORPHIC THEN
      REWRITE_TAC[isomorphic_group] THEN EXISTS_TAC `ec_map (h:A->B)` THEN
      ASM_REWRITE_TAC[GROUP_ISOMORPHISM_ONTO_IMAGE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:(B#B)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:(B#B)option`) THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; group_image;
               IN_IMAGE] THEN
  REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let NF_EC_RANK_POS_POINT = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        0 < group_rank(ec_group(k,a1,a2,a3,a4,a6))
        ==> ?P. ec_curve(k,a1,a2,a3,a4,a6) P /\
                !n. ~(n = 0)
                    ==> ~(group_pow (ec_group(k,a1,a2,a3,a4,a6)) P n = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `ec_group(k:A ring,a1,a2,a3,a4,a6)`
    FINITELY_GENERATED_GROUP_RANK) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_EC_GROUP; MORDELL_WEIL_NUMBER_FIELD]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `R:num->(A#A)option` o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_independent (ec_group(k:A ring,a1,a2,a3,a4,a6)) R 1`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_INDEPENDENT_MONO THEN
    EXISTS_TAC `group_rank(ec_group(k:A ring,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[group_independent; ARITH_RULE `i < 1 <=> i = 0`;
              FORALL_UNWIND_THM2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[QRK_LINCOMB_1] THEN DISCH_TAC THEN
  EXISTS_TAC `(R:num->(A#A)option) 0` THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(R:num->(A#A)option) 0 IN
      group_carrier(ec_group(k:A ring,a1,a2,a3,a4,a6))` THEN
    ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
    REWRITE_TAC[IN];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. &n:int`) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_POW; EC_GROUP; INT_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Integral short models y^2 = x^3 + a x^2 + b x + c.                        *)
(* ------------------------------------------------------------------------- *)

let SRK_COMMON_DENOMINATOR3 = prove
 (`!k:A ring x y z.
        number_field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        z IN ring_carrier k
        ==> ?d. d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
                ring_mul k d x IN ring_carrier(ring_of_integers k) /\
                ring_mul k d y IN ring_carrier(ring_of_integers k) /\
                ring_mul k d z IN ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{x:A,y,z}`; `\a:A. a`]
    RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY]);;

let SRK_INTEGRAL_POW_MUL = prove
 (`!k:A ring c x n.
        c IN ring_carrier(ring_of_integers k) /\ x IN ring_carrier k /\
        ring_mul k c x IN ring_carrier(ring_of_integers k) /\ ~(n = 0)
        ==> ring_mul k (ring_pow k c n) x IN ring_carrier(ring_of_integers k)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[NOT_SUC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (c:A) n IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k c (SUC n)) x =
    ring_mul k (ring_pow k c n) (ring_mul k c (x:A))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_pow] THEN RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; IN_SUBRING_POW]);;

let SRK_EC_MODEL_COMPOSE = prove
 (`!k:A ring a1 a2 a3 a4 a6 c b.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) b /\ nf_ec_model k b c
        ==> nf_ec_model k (a1,a2,a3,a4,a6) c`,
  REPLICATE_TAC 7 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_MODEL_TRANS) THEN
  ASM_MESON_TAC[]);;

let NF_EC_INTEGRAL_SHORT_MODEL = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?a b c. a IN ring_carrier(ring_of_integers k) /\
                    b IN ring_carrier(ring_of_integers k) /\
                    c IN ring_carrier(ring_of_integers k) /\
                    ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
                    nf_ec_model k (a1,a2,a3,a4,a6) (ring_0 k,a,ring_0 k,b,c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_TWO_NONZERO) THEN
  SUBGOAL_THEN
   `ec_b2(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_b4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_b6(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT CONJ_TAC THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ec_b2(k:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b4(k:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b6(k:A ring,a1,a2,a3,a4,a6)`]
    SRK_COMMON_DENOMINATOR3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_ec_model k (a1,a2,a3,a4,a6)
      (ec_twist k (ring_mul k (ring_pow k d 2) (ring_1 k))
                (a1:A,a2,a3,a4,a6))`
  MP_TAC THENL
   [MATCH_MP_TAC SRK_EC_MODEL_COMPOSE THEN
    EXISTS_TAC `ec_twist k (ring_1 k) (a1:A,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[EC_TWIST_MODEL; EC_TWIST_SQUARE; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_POW; RING_POW_POW; ec_twist] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k (ring_pow k d 2) (ec_b2(k:A ring,a1,a2,a3,a4,a6))`;
    `ring_mul k (ring_of_num k 8)
       (ring_mul k (ring_pow k d 4) (ec_b4(k:A ring,a1,a2,a3,a4,a6)))`;
    `ring_mul k (ring_of_num k 16)
       (ring_mul k (ring_pow k d 6) (ec_b6(k:A ring,a1,a2,a3,a4,a6)))`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ_ALT] NF_EC_MODEL_DISC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SRK_INTEGRAL_POW_MUL THEN ASM_REWRITE_TAC[ARITH_EQ];
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; IN_SUBRING_NUM;
                 SRK_INTEGRAL_POW_MUL; ARITH_EQ];
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; IN_SUBRING_NUM;
                 SRK_INTEGRAL_POW_MUL; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Formulas with pinned constants, and O_k from a diophantine set between    *)
(* Z and h(O_k).                                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Formulas with finitely many variables pinned to constants of O_k.         *)
(* ------------------------------------------------------------------------- *)

let SFC_DIO_CONST = prove
 (`!k:A ring (J:num->bool) (cs:num->A).
        FINITE J /\
        (!i. i IN J ==> cs i IN ring_carrier(ring_of_integers k))
        ==> diophantine (ring_of_integers k)
             {ab:(num+num)->A |
                (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                !i. i IN J ==> ab(INL i) = ring_mul k (cs i) (ab(INR i))}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:K`; `:num`,`:W`] DIOPHANTINE_SYSTEM) THEN
  MAP_EVERY EXISTS_TAC
   [`J:num->bool`;
    `\i (c:((num+num)+num)->A).
       ring_sub (ring_of_integers k) (c(INL(INL i)))
                (ring_mul (ring_of_integers k) (cs i) (c(INL(INR i))))`;
    `\w:num. w`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; dio_join] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POLYFUN_SUB THEN
    REWRITE_TAC[RING_POLYFUN_VAR] THEN MATCH_MP_TAC RING_POLYFUN_MUL THEN
    ASM_SIMP_TAC[RING_POLYFUN_CONST; RING_POLYFUN_VAR];
    ALL_TAC] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN
  ASM_CASES_TAC
   `!x. (ab:(num+num)->A) x IN ring_carrier(ring_of_integers k)` THEN
  ASM_REWRITE_TAC[LEFT_EXISTS_AND_THM] THEN
  SUBGOAL_THEN `?x:num->A. !w. x w IN ring_carrier(ring_of_integers k)`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXISTS_TAC `\w:num. ring_0(ring_of_integers k):A` THEN
    REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
  MATCH_MP_TAC RING_SUB_EQ_0 THEN
  ASM_MESON_TAC[RING_MUL; RING_OF_INTEGERS_ELEMENT]);;

let PSEM_DIOPHANTINE_CONST = prove
 (`!k:A ring p (I:num->bool) (cs:num->A).
        number_field k /\ FINITE I /\ ~(0 IN I) /\
        (!i. i IN I ==> cs i IN ring_carrier(ring_of_integers k))
        ==> diophantine (ring_of_integers k)
             {a:1->A | a one IN ring_carrier(ring_of_integers k) /\
                       ?z. (!i. z i IN ring_carrier k) /\ z 0 = a one /\
                           (!i. i IN I ==> z i = cs i) /\
                           psem k p z}`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `p:pfm`; `J:num->bool`; `cs:num->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `FINITE(pvars p UNION (J:num->bool))` MP_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; PFORM_FINITE_PVARS]; ALL_TAC] THEN
  REWRITE_TAC[num_FINITE; IN_UNION] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN
   `diophantine (ring_of_integers k)
     {ab:(num+num)->A |
        (!x. ab x IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= N ==> ~(ab(INR i) = ring_0 k)) /\
        (!i. i IN J ==> ab(INL i) = ring_mul k (cs i) (ab(INR i))) /\
        psem k p (\i. ring_div k (ab(INL i)) (ab(INR i)))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:pfm`] PFORM_FORMULA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:((num+num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s"))) THEN
    SUBGOAL_THEN
     `{ab:(num+num)->A |
        (!x. ab x IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= N ==> ~(ab(INR i) = ring_0 k)) /\
        (!i. i IN J ==> ab(INL i) = ring_mul k (cs i) (ab(INR i))) /\
        psem k p (\i. ring_div k (ab(INL i)) (ab(INR i)))} =
      ({ab:(num+num)->A |
         (!x. ab x IN ring_carrier(ring_of_integers k)) /\
         (!i. i <= N ==> ~(ab(INR i) = ring_0 k))} INTER
       {ab:(num+num)->A |
         (!x. ab x IN ring_carrier(ring_of_integers k)) /\
         (!i. i IN J ==> ab(INL i) = ring_mul k (cs i) (ab(INR i)))}) INTER
      s`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `ab:(num+num)->A` THEN
      ASM_CASES_TAC
       `!x. (ab:(num+num)->A) x IN ring_carrier(ring_of_integers k)` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `!i. i <= N ==> ~((ab:(num+num)->A)(INR i) = ring_0 k)`
      THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "s" MATCH_MP_TAC THEN
      ASM_SMT_TAC[];
      REPEAT(MATCH_MP_TAC DIOPHANTINE_INTER THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[PFORM_DENOMS; SFC_DIO_CONST]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `{c:(1+(num+num))->A |
        (!v. c v IN ring_carrier(ring_of_integers k)) /\
        (\w. if w = INL 0 then c(INL one)
             else if w = INR 0 then ring_1(ring_of_integers k)
             else c(INR w)) IN
        {ab:(num+num)->A |
           (!x. ab x IN ring_carrier(ring_of_integers k)) /\
           (!i. i <= N ==> ~(ab(INR i) = ring_0 k)) /\
           (!i. i IN J ==> ab(INL i) = ring_mul k (cs i) (ab(INR i))) /\
           psem k p (\i. ring_div k (ab(INL i)) (ab(INR i)))}}`]
   DIOPHANTINE_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIOPHANTINE_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:num+num` THEN
      ASM_CASES_TAC `w:num+num = INL 0` THEN
      ASM_REWRITE_TAC[RING_POLYFUN_VAR] THEN
      ASM_CASES_TAC `w:num+num = INR 0` THEN
      ASM_REWRITE_TAC[RING_POLYFUN_VAR] THEN
      MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[RING_1];
      EXISTS_TAC `dio_join (NUMSUM F) (NUMSUM T)` THEN
      REWRITE_TAC[FORALL_SUM_THM; dio_join; NUMSUM_INJ; sum_INJECTIVE;
                  sum_DISTINCT; GSYM sum_DISTINCT]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC] THEN
  REWRITE_TAC[PFORM_JOIN_IN] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; FORALL_ONE_THM; dio_join;
              RING_OF_INTEGERS] THEN
  X_GEN_TAC `a:1->A` THEN
  ASM_CASES_TAC `(a:1->A) one IN ring_carrier(ring_of_integers k)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:1->A) one IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_1(k:A ring) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MESON_TAC[RING_1; RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[sum_INJECTIVE; sum_DISTINCT; GSYM sum_DISTINCT] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:(num+num)->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `\i. ring_div k
           (if i = 0 then (a:1->A) one else (b:(num+num)->A)(INL i))
           (if i = 0 then ring_1 k else b(INR i))` THEN
    ASM_SIMP_TAC[RING_DIV_1] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN
      MATCH_MP_TAC RING_DIV THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_1; RING_OF_INTEGERS_ELEMENT];
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(j = 0) /\ j <= N` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check
     (fun th -> is_imp(snd(dest_forall(concl th))) &&
                is_eq(rand(snd(dest_forall(concl th)))))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check
     (fun th -> is_imp(snd(dest_forall(concl th))) &&
                is_neg(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_ELEMENT; RING_MUL];
    DISCH_THEN(X_CHOOSE_THEN `z:num->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `?d:num->A. !j. d j IN ring_carrier(ring_of_integers k) /\
                   ~(d j = ring_0 k) /\
                   ring_mul k (d j) (z j) IN
                   ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_DENOMINATOR];
    ALL_TAC] THEN
  EXISTS_TAC
   `dio_join (\j. ring_mul k ((d:num->A) j) ((z:num->A) j)) d` THEN
  SUBGOAL_THEN
   `!x. dio_join (\j. ring_mul k ((d:num->A) j) ((z:num->A) j)) d x IN
        ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FORALL_SUM_THM; dio_join]; ALL_TAC] THEN
  ASM_REWRITE_TAC[dio_join] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\i. ring_div k (if i = 0 then (a:1->A) one
                     else ring_mul k ((d:num->A) i) ((z:num->A) i))
                    (if i = 0 then ring_1 k else d i)) = z`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_DIV_1] THEN
  MATCH_MP_TAC PFORM_FIELD_MUL_DIV THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_ELEMENT]);;

(* ------------------------------------------------------------------------- *)
(* O_k from a diophantine subset of O_l between Z and h(O_k).                *)
(* ------------------------------------------------------------------------- *)

let SFC_DIO_PREIMAGES = prove
 (`!(r:A ring) (s:(1->A)->bool) n.
        diophantine r s
        ==> diophantine r
             {c:(1+num)->A | (!u. c u IN ring_carrier r) /\
                             !i. i < n ==> (\v:1. c(INR i)) IN s}`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT; DIOPHANTINE_UNIV] THEN
  SUBGOAL_THEN
   `{c:(1+num)->A | (!u. c u IN ring_carrier r) /\
                    !i. i = n \/ i < n ==> (\v:1. c(INR i)) IN s} =
    {c | (!u. c u IN ring_carrier r) /\
         !i. i < n ==> (\v:1. c(INR i)) IN s} INTER
    {c | (!u. c u IN ring_carrier r) /\ (\v:1. c(INR n)) IN s}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC DIOPHANTINE_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIOPHANTINE_PREIMAGE THEN
    ASM_REWRITE_TAC[RING_POLYFUN_VAR]]);;

let NF_SUBRING_DIOPHANTINE_FROM_INTEGERS = prove
 (`!k:A ring l:B ring h s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        diophantine (ring_of_integers l) s /\
        (!x. x IN s
             ==> ?w. w IN ring_carrier(ring_of_integers k) /\ x one = h w) /\
        (!n. (\v:1. ring_of_int l n) IN s)
        ==> diophantine (ring_of_integers l)
             {x:1->B | ?w. w IN ring_carrier(ring_of_integers k) /\
                           x one = h w}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hom") THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  DISCH_THEN(X_CHOOSE_TAC `w:num->A`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP FREE_BASIS_INTEGER_RING_COORDINATES o
    ONCE_REWRITE_RULE[GSYM(ISPEC `k:A ring`
                       (last(CONJUNCTS RING_OF_INTEGERS)))]) THEN
  MP_TAC(ISPECL
   [`ring_of_integers l:B ring`;
    `{c:(1+num)->B |
        (!u. c u IN ring_carrier(ring_of_integers l)) /\
        (!i. i < n ==> (\v:1. c(INR i)) IN s) /\
        c(INL one) = ring_sum (ring_of_integers l) {i | i < n}
                       (\i. ring_mul (ring_of_integers l) (c(INR i))
                                     (h((w:num->A) i)))}`]
   DIOPHANTINE_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `\i:num. i` THEN MESON_TAC[]] THEN
    SUBGOAL_THEN
     `{c:(1+num)->B |
        (!u. c u IN ring_carrier(ring_of_integers l)) /\
        (!i. i < n ==> (\v:1. c(INR i)) IN s) /\
        c(INL one) = ring_sum (ring_of_integers l) {i | i < n}
                       (\i. ring_mul (ring_of_integers l) (c(INR i))
                                     (h((w:num->A) i)))} =
      {c | (!u. c u IN ring_carrier(ring_of_integers l)) /\
           (!i. i < n ==> (\v:1. c(INR i)) IN s)} INTER
      {c | (!u. c u IN ring_carrier(ring_of_integers l)) /\
           ring_sub (ring_of_integers l) (c(INL one))
            (ring_sum (ring_of_integers l) {i | i < n}
              (\i. ring_mul (ring_of_integers l) (c(INR i))
                            (h((w:num->A) i)))) =
           ring_0 (ring_of_integers l)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `c:(1+num)->B` THEN
      ASM_CASES_TAC
       `!u. (c:(1+num)->B) u IN ring_carrier(ring_of_integers l)` THEN
      ASM_REWRITE_TAC[] THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_SUB_EQ_0 THEN ASM_REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    MATCH_MP_TAC DIOPHANTINE_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC SFC_DIO_PREIMAGES THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIOPHANTINE_POLYFUN] THEN
    MATCH_MP_TAC RING_POLYFUN_SUB THEN REWRITE_TAC[RING_POLYFUN_VAR] THEN
    MATCH_MP_TAC RING_POLYFUN_RING_SUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_POLYFUN_MUL THEN REWRITE_TAC[RING_POLYFUN_VAR] THEN
    MATCH_MP_TAC RING_POLYFUN_CONST THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ring_of_integers k:A ring` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; dio_join; FORALL_SUM_THM;
              FORALL_ONE_THM] THEN
  X_GEN_TAC `x:1->B` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:num->B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `?u:num->A. !i. i < n ==> u i IN ring_carrier(ring_of_integers k) /\
                               (b:num->B) i = h(u i)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `\v:1. (b:num->B) i` o
        check (is_imp o snd o dest_forall o concl)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_sum (ring_of_integers k) {i | i < n}
       (\i. ring_mul (ring_of_integers k) ((u:num->A) i) ((w:num->A) i))` THEN
    REWRITE_TAC[RING_SUM] THEN
    USE_THEN "hom" (MP_TAC o ISPECL
     [`\i. ring_mul (ring_of_integers k) ((u:num->A) i) ((w:num->A) i)`;
      `{i:num | i < n}`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ring_of_integers k:A ring` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o check (is_imp o snd o dest_forall o
    concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->int` (SUBST1_TAC o SYM o CONJUNCT2)) THEN
  EXISTS_TAC `\i. ring_of_int (ring_of_integers l) ((z:num->int) i):B` THEN
  REWRITE_TAC[RING_OF_INT] THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "hom" (MP_TAC o ISPECL
   [`\i. ring_mul (ring_of_integers k)
          (ring_of_int (ring_of_integers k) ((z:num->int) i))
          ((w:num->A) i)`;
    `{i:num | i < n}`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`] RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_SIMP_TAC[RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Algebraic integers close to h(k) lie in h(O_k).                           *)
(* ------------------------------------------------------------------------- *)

let SKM_VAL_NOTIN = prove
 (`!k:A ring P b.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        b IN ring_carrier(ring_of_integers k) /\ ~(b IN P)
        ==> ~(b = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P b = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_0 k IN (P:A->bool))` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b:A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b:A`]
    NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_LT; INT_OF_NUM_EQ] THEN ARITH_TAC);;

let SKM_CONTRACT_AVOID = prove
 (`!k:A ring l:B ring h P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
        ~(nf_contract k l h Q = P)
        ==> ?t. t IN ring_carrier(ring_of_integers k) /\ h t IN Q /\
                ~(t IN P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NF_CONTRACT_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `nf_contract k l (h:A->B) Q`]
    DEDEKIND_KRULL_DIMENSION_ONE) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  REWRITE_TAC[SUBSET; nf_contract; IN_ELIM_THM] THEN MESON_TAC[]);;

let SKM_HOM_NZ = prove
 (`!k:A ring l:B ring h x.
        field k /\ field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier k
        ==> (h x = ring_0 l <=> x = ring_0 k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]);;

let SKM_AVOID = prove
 (`!k:A ring l:B ring h P S m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        FINITE S /\
        (!Q. Q IN S
             ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
                 ~(nf_contract k l h Q = P))
        ==> ?b. b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
                !Q. Q IN S ==> &(m Q) <=
                dedekind_valuation (ring_of_integers l,l) I Q (h b)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`m:(B->bool)->num`,`m:(B->bool)->num`) THEN
  SPEC_TAC(`S:(B->bool)->bool`,`S:(B->bool)->bool`) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_PRIME) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN GEN_TAC THEN EXISTS_TAC `ring_1 k:A` THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` RING_1) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Q:B->bool`; `S:(B->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "s")) THEN
  X_GEN_TAC `m:(B->bool)->num` THEN
  USE_THEN "s" (fun th -> REMOVE_THEN "ih"
    (MP_TAC o SPEC `m:(B->bool)->num` o C MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                 `Q:B->bool`] SKM_CONTRACT_AVOID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul k b (ring_pow k t (m(Q:B->bool))):A` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (k:A ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (l:B ring)`)) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k /\ (t:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k t (m(Q:B->bool)) IN ring_carrier(ring_of_integers k) /\
    ring_mul k b (ring_pow k t (m(Q:B->bool))) IN
    ring_carrier(ring_of_integers k):A->bool`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:A`; `m(Q:B->bool):num`]
      RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `b:A`;
                   `ring_pow k t (m(Q:B->bool)):A`] RING_MUL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `t:A`;
                   `m(Q:B->bool):num`] RING_POW_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) b IN ring_carrier(ring_of_integers l) /\
    h t IN ring_carrier(ring_of_integers l) /\
    h b IN ring_carrier l /\ h t IN ring_carrier l /\
    ~(h b = ring_0 l) /\ ~(h t = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; DISCH_TAC] THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE; SKM_HOM_NZ] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q'. prime_ideal (ring_of_integers l) Q' /\ ~(Q' = {ring_0 l})
         ==> dedekind_valuation (ring_of_integers l,l) I Q'
              ((h:A->B) (ring_mul k b (ring_pow k t (m(Q:B->bool))))) =
             dedekind_valuation (ring_of_integers l,l) I Q' (h b) +
             &(m Q) * dedekind_valuation (ring_of_integers l,l) I Q' (h t) /\
             &0 <= dedekind_valuation (ring_of_integers l,l) I Q' (h b) /\
             &0 <= dedekind_valuation (ring_of_integers l,l) I Q' (h t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NF_VALUATION_INTEGRAL_POS] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[RING_POW; MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW;
                 RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`; `(h:A->B) t`]
      NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`&(m(Q:B->bool)):int`; `&1:int`;
      `dedekind_valuation (ring_of_integers l,l) I Q ((h:A->B) t)`]
        INT_LE_LMUL) THEN
    INT_ARITH_TAC;
    X_GEN_TAC `Q':B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "s" (MP_TAC o SPEC `Q':B->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q':B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q':B->bool`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`&(m(Q:B->bool)):int`;
      `dedekind_valuation (ring_of_integers l,l) I Q' ((h:A->B) t)`]
        INT_LE_MUL) THEN
    INT_ARITH_TAC]);;

let SKM_CLEAR = prove
 (`!k:A ring l:B ring h P z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        z IN ring_carrier l /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             nf_contract k l h Q = P
             ==> z = ring_0 l \/ &0 <=
                 dedekind_valuation (ring_of_integers l,l) I Q z)
        ==> ?b. b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
                ring_mul l (h b) z IN ring_carrier(ring_of_integers l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (k:A ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (l:B ring)`)) THEN
  ASM_CASES_TAC `z:B = ring_0 l` THENL
   [EXISTS_TAC `ring_1 k:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    SIMP_TAC[RING_MUL_RZERO; RING_1] THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` RING_1) THEN
    MP_TAC(ISPEC `ring_of_integers l:B ring` RING_0) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
    `{Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
          dedekind_valuation (ring_of_integers l,l) I Q (z:B) < &0}`;
    `\Q. num_of_int(--(dedekind_valuation (ring_of_integers l,l) I Q (z:B)))`]
      SKM_AVOID) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             ~(dedekind_valuation (ring_of_integers l,l) I Q (z:B) = &0)}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_FINITE] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[INT_LT_REFL];
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `dedekind_valuation (ring_of_integers l,l) I Q (z:B)
                   < &0` THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b:A`] SKM_VAL_NOTIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) b IN ring_carrier(ring_of_integers l) /\
    h b IN ring_carrier l /\ ~(h b = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; DISCH_TAC] THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE; SKM_HOM_NZ] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_mul l ((h:A->B) b) z`]
    NUMBER_FIELD_VALUATION_INTEGRAL) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`; `(h:A->B) b`]
    NF_VALUATION_INTEGRAL_POS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
    `dedekind_valuation (ring_of_integers l,l) I Q (z:B) < &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `x:int < &0 ==> &0 <= --x`] THEN
    INT_ARITH_TAC;
    UNDISCH_TAC `~(dedekind_valuation (ring_of_integers l,l) I Q (z:B) < &0)`
      THEN
    INT_ARITH_TAC]);;

let SKM_PINT_FROM_MUL = prove
 (`!k:A ring P b x.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
        x IN ring_carrier k /\
        ring_mul k b x IN ring_carrier(ring_of_integers k)
        ==> nf_pint k P x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b:A`] SKM_VAL_NOTIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[nf_pint] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_mul k b x:A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               NUMBER_FIELD_VALUATION_MUL] THEN
  INT_ARITH_TAC);;

let SKM_COORD_PINT = prove
 (`!k:A ring l:B ring h n bs d P z i.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        free_basis (k,l) h n bs /\
        (!y i. y IN ring_carrier(ring_of_integers l) /\ i < n
               ==> ring_mul k (ring_of_num k d)
                     (basis_coordinates (k,l) h n bs y i) IN
                   ring_carrier(ring_of_integers k)) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        z IN ring_carrier l /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             nf_contract k l h Q = P
             ==> z = ring_0 l \/ &0 <=
                 dedekind_valuation (ring_of_integers l,l) I Q z) /\
        i < n
        ==> nf_pint k P
              (ring_mul k (ring_of_num k d)
                 (basis_coordinates (k,l) h n bs z i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `z:B`]
    SKM_CLEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SKM_PINT_FROM_MUL THEN EXISTS_TAC `b:A` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(b:A) IN ring_carrier k /\
    basis_coordinates (k,l) (h:A->B) n bs z i IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET;
                  BASIS_COORDINATES_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_mul l ((h:A->B) b) z`; `i:num`]) THEN
  ASM_SIMP_TAC[BASIS_COORDINATES_LMUL] THEN
  MATCH_MP_TAC(MESON[] `(x:A) = y ==> x IN s ==> y IN s`) THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (k:A ring) a (ring_mul k b c) =
    ring_mul k b (ring_mul k a c)`) THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

let SKM_INT_NEG_MUL = prove
 (`!a:num v:int. 1 <= a /\ v < &0 ==> &a * v < &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&a:int`; `--v:int`] INT_LT_MUL) THEN
  UNDISCH_TAC `1 <= a` THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
  UNDISCH_TAC `v:int < &0` THEN INT_ARITH_TAC);;

let SKM_COORD_SUB_CONST = prove
 (`!k:A ring l:B ring h n bs mu c i.
        ring_homomorphism(k,l) h /\ free_basis (k,l) h n bs /\
        bs 0 = ring_1 l /\ mu IN ring_carrier l /\ c IN ring_carrier k /\
        ~(i = 0) /\ i < n
        ==> basis_coordinates (k,l) h n bs (ring_sub l mu (h c)) i =
            basis_coordinates (k,l) h n bs mu i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL
   [UNDISCH_TAC `i:num < n` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                 `ring_sub l mu ((h:A->B) c)`; `(h:A->B) c`; `i:num`]
    BASIS_COORDINATES_ADD) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                 `c:A`; `(bs:num->B) 0`; `i:num`] BASIS_COORDINATES_LMUL) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                 `i:num`; `0`] BASIS_COORDINATES_BASIS) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL_RID; RING_MUL_RZERO;
               BASIS_COORDINATES_IN_CARRIER;
               RING_ADD_RZERO; RING_RULE
   `(x:A) IN ring_carrier r /\ y IN ring_carrier r
    ==> ring_add r (ring_sub r x y) y = x`]);;

let SKM_PADIC_LOCAL = prove
 (`!k:A ring l:B ring h n bs d mu c x0 e i P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        free_basis (k,l) h n bs /\ bs 0 = ring_1 l /\
        (!y i. y IN ring_carrier(ring_of_integers l) /\ i < n
               ==> ring_mul k (ring_of_num k d)
                     (basis_coordinates (k,l) h n bs y i) IN
                   ring_carrier(ring_of_integers k)) /\
        mu IN ring_carrier l /\ c IN ring_carrier k /\
        x0 IN ring_carrier k /\ ~(x0 = ring_0 k) /\ ~(mu = h c) /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             dedekind_valuation (ring_of_integers l,l) I Q (h x0) < &0
             ==> &e * --(dedekind_valuation (ring_of_integers l,l) I Q
                         (h x0)) <=
                 dedekind_valuation (ring_of_integers l,l) I Q
                   (ring_sub l mu (h c))) /\
        ~(i = 0) /\ i < n /\
        ~(ring_mul k (ring_of_num k d) (basis_coordinates (k,l) h n bs mu i) =
          ring_0 k) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        dedekind_valuation (ring_of_integers k,k) I P x0 < &0
        ==> &e * --(dedekind_valuation (ring_of_integers k,k) I P x0) <=
            dedekind_valuation (ring_of_integers k,k) I P
             (ring_mul k (ring_of_num k d)
                (basis_coordinates (k,l) h n bs mu i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "H" o check
    (can (find_term ((=) `ring_sub l mu ((h:A->B) c)`)) o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (k:A ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (l:B ring)`)) THEN
  ABBREV_TAC
   `A = e * num_of_int(--(dedekind_valuation (ring_of_integers k,k) I P
                          (x0:A)))` THEN
  SUBGOAL_THEN `&A:int = &e *
                --(dedekind_valuation (ring_of_integers k,k) I P (x0:A))`
  ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    UNDISCH_TAC `dedekind_valuation (ring_of_integers k,k) I P (x0:A)
                 < &0` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier k /\ ~(w = ring_0 k) /\
          dedekind_valuation (ring_of_integers k,k) I P w = --(&A)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_UNIFORMIZER_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`nf_uniformizer k (P:A->bool)`,`p0:A`) THEN
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(p0:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    EXISTS_TAC `ring_pow k (ring_inv k p0) A:A` THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_POW_EQ_0; FIELD_INV_EQ_0;
                 NUMBER_FIELD_VALUATION_POW; NUMBER_FIELD_VALUATION_INV] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((h:A->B) w = ring_0 l) /\
    ring_sub l mu (h c) IN ring_carrier l /\
    ~(ring_sub l mu (h c) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SKM_HOM_NZ; RING_SUB_EQ_0; RING_SUB]; ALL_TAC] THEN
  ABBREV_TAC `z = ring_mul l ((h:A->B) w) (ring_sub l mu (h c))` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; `bs:num->B`;
                 `d:num`; `P:A->bool`; `z:B`; `i:num`] SKM_COORD_PINT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      NF_VALUATION_CONTRACT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `dedekind_valuation (ring_of_integers l,l) I Q ((h:A->B) x0) =
      &q * dedekind_valuation (ring_of_integers k,k) I P x0 /\
      dedekind_valuation (ring_of_integers l,l) I Q ((h:A->B) w) =
      &q * dedekind_valuation (ring_of_integers k,k) I P w`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "H" (MP_TAC o SPEC `Q:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SKM_INT_NEG_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "z" THEN ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `basis_coordinates (k,l) (h:A->B) n bs z i =
    ring_mul k w (basis_coordinates (k,l) h n bs mu i)`
  SUBST1_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[BASIS_COORDINATES_LMUL] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SKM_COORD_SUB_CONST THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `basis_coordinates (k,l) (h:A->B) n bs mu i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k d)
      (ring_mul k w (basis_coordinates (k,l) (h:A->B) n bs mu i)) =
    ring_mul k w (ring_mul k (ring_of_num k d)
      (basis_coordinates (k,l) (h:A->B) n bs mu i))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul (k:A ring) a (ring_mul k b c) =
      ring_mul k b (ring_mul k a c)`) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC
   `y0 = ring_mul k (ring_of_num k d)
           (basis_coordinates (k,l) (h:A->B) n bs mu i)` THEN
  SUBGOAL_THEN `(y0:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "y0" THEN ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[nf_pint; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; NUMBER_FIELD_VALUATION_MUL] THEN
  INT_ARITH_TAC);;

let SKM_PADIC = prove
 (`!k:A ring l:B ring h n bs d mu c x0 e i Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        free_basis (k,l) h n bs /\ bs 0 = ring_1 l /\
        (!y i. y IN ring_carrier(ring_of_integers l) /\ i < n
               ==> ring_mul k (ring_of_num k d)
                     (basis_coordinates (k,l) h n bs y i) IN
                   ring_carrier(ring_of_integers k)) /\
        mu IN ring_carrier l /\ c IN ring_carrier k /\
        x0 IN ring_carrier k /\ ~(x0 = ring_0 k) /\ ~(mu = h c) /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             dedekind_valuation (ring_of_integers l,l) I Q (h x0) < &0
             ==> &e * --(dedekind_valuation (ring_of_integers l,l) I Q
                         (h x0)) <=
                 dedekind_valuation (ring_of_integers l,l) I Q
                   (ring_sub l mu (h c))) /\
        ~(i = 0) /\ i < n /\
        ~(ring_mul k (ring_of_num k d) (basis_coordinates (k,l) h n bs mu i) =
          ring_0 k) /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
        dedekind_valuation (ring_of_integers l,l) I Q (h x0) < &0
        ==> &e * --(dedekind_valuation (ring_of_integers l,l) I Q (h x0)) <=
            dedekind_valuation (ring_of_integers l,l) I Q
             (h(ring_mul k (ring_of_num k d)
                  (basis_coordinates (k,l) h n bs mu i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NF_CONTRACT_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NF_VALUATION_CONTRACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `basis_coordinates (k,l) (h:A->B) n bs mu i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; `bs:num->B`;
    `d:num`; `mu:B`; `c:A`; `x0:A`; `e:num`; `i:num`;
    `nf_contract k l (h:A->B) Q`] SKM_PADIC_LOCAL) THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
  SUBGOAL_THEN
   `&q * dedekind_valuation (ring_of_integers k,k) I
    (nf_contract k l (h:A->B) Q) x0 < &0`
  MP_TAC THENL
   [UNDISCH_TAC
    `dedekind_valuation (ring_of_integers l,l) I Q ((h:A->B) x0) < &0` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&q:int`;
    `dedekind_valuation (ring_of_integers k,k) I
     (nf_contract k l (h:A->B) Q) x0`]
    INT_LE_MUL) THEN
  MP_TAC(ISPECL [`&q:int`;
    `&e * --dedekind_valuation (ring_of_integers k,k) I
     (nf_contract k l (h:A->B) Q) x0`;
    `dedekind_valuation (ring_of_integers k,k) I (nf_contract k l (h:A->B) Q)
       (ring_mul k (ring_of_num k d)
          (basis_coordinates (k,l) (h:A->B) n bs mu i))`] INT_LE_LMUL) THEN
  REWRITE_TAC[INT_POS] THEN INT_ARITH_TAC);;

let SKM_LOG_NPRODUCT = prove
 (`!l:B ring s n.
        number_field l /\ FINITE s /\
        (!Q. Q IN s
             ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}))
        ==> log(&(nproduct s
                   (\Q. ideal_norm (ring_of_integers l) Q EXP n Q))) =
            sum s (\Q. &(n Q) * log(&(ideal_norm (ring_of_integers l) Q)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT] THEN
  SUBGOAL_THEN
   `!Q. Q IN s ==> &0 < &(ideal_norm (ring_of_integers l) (Q:B->bool))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[NFPF_IDEAL_NORM_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\Q:B->bool. &(ideal_norm (ring_of_integers (l:B ring)) Q EXP
                      (n:(B->bool)->num) Q):real`;
    `s:(B->bool)->bool`] LOG_PRODUCT) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_POW; REAL_POW_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[LOG_POW]);;

let SKM_NORM_LOWER = prove
 (`!l:B ring y t e.
        number_field l /\
        y IN ring_carrier(ring_of_integers l) /\ ~(y = ring_0 l) /\
        t IN ring_carrier l /\ ~(t = ring_0 l) /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             dedekind_valuation (ring_of_integers l,l) I Q t < &0
             ==> &e * --(dedekind_valuation (ring_of_integers l,l) I Q t) <=
                 dedekind_valuation (ring_of_integers l,l) I Q y)
        ==> &(nf_dennorm l t) pow e <=
            product (complex_embeddings l) (\g. norm(g y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[nf_dennorm] THEN
  SUBGOAL_THEN
   `FINITE {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
                dedekind_valuation (ring_of_integers l,l) I Q (t:B) < &0}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
           ~(dedekind_valuation (ring_of_integers l,l) I Q (t:B) = &0)}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_FINITE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             dedekind_valuation (ring_of_integers l,l) I Q (t:B) < &0}` THEN
  SUBGOAL_THEN
   `!Q. Q IN s
        ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
            dedekind_valuation (ring_of_integers l,l) I Q (t:B) < &0`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `D = nproduct s (\Q. ideal_norm (ring_of_integers l) Q EXP
                        num_of_int(--(dedekind_valuation
                                      (ring_of_integers l,l) I Q (t:B))))` THEN
  ABBREV_TAC
   `Y = product (complex_embeddings l) (\g. norm((g:B->complex) y))` THEN
  SUBGOAL_THEN `&0 < &D` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
    MATCH_MP_TAC NFHT_NPRODUCT_NZ THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN complex_embeddings l ==> &0 < norm((g:B->complex) y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `g:B->complex`; `y:B`]
      NFPF_EMBEDDING_NORM_POS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Y` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN MATCH_MP_TAC PRODUCT_POS_LT THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&D pow e`; `Y:real`] LOG_MONO_LE) THEN
  ASM_SIMP_TAC[REAL_POW_LT; LOG_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`l:B ring`; `s:(B->bool)->bool`;
    `\Q. num_of_int(--(dedekind_valuation (ring_of_integers l,l) I Q (t:B)))`]
    SKM_LOG_NPRODUCT) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `log Y =
    sum {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             ~(dedekind_valuation (ring_of_integers l,l) I Q (y:B) = &0)}
        (\Q. real_of_int(dedekind_valuation (ring_of_integers l,l) I Q y) *
             log(&(ideal_norm (ring_of_integers l) Q)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "Y" THEN
    MP_TAC(ISPECL [`\g:B->complex. norm(g(y:B))`;
                   `complex_embeddings (l:B ring)`] LOG_PRODUCT) THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NFPF_PRODUCT_FORMULA_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  MP_TAC(ISPECL [`l:B ring`; `y:B`;
    `s UNION
     {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
          ~(dedekind_valuation (ring_of_integers l,l) I Q (y:B) = &0)}`]
    NFPF_VALUATION_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum s (\Q. real_of_int(dedekind_valuation (ring_of_integers l,l) I
                           Q (y:B)) *
               log(&(ideal_norm (ring_of_integers l) Q)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
      dedekind_valuation (ring_of_integers l,l) I Q (t:B) < &0`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&e * --(dedekind_valuation (ring_of_integers l,l) I Q (t:B)) <=
      dedekind_valuation (ring_of_integers l,l) I Q y`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `&(num_of_int(--(dedekind_valuation (ring_of_integers l,l) I Q
                        (t:B)))):real =
        real_of_int(--(dedekind_valuation (ring_of_integers l,l) I Q t))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM int_of_num_th] THEN AP_TERM_TAC THEN
        MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
        UNDISCH_TAC `dedekind_valuation (ring_of_integers l,l) I Q (t:B)
                     < &0` THEN
        INT_ARITH_TAC;
        REWRITE_TAC[GSYM int_of_num_th; GSYM int_mul_th; GSYM int_le] THEN
        ASM_REWRITE_TAC[]];
      ASM_SMT_TAC[NFHT_NORM_POS]];
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[FINITE_UNION; NUMBER_FIELD_VALUATION_FINITE;
                 SUBSET_UNION] THEN
    X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[IN_DIFF; IN_UNION; IN_ELIM_THM] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers (l:B ring)) Q /\ ~(Q = {ring_0 l})`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_le] THEN
      MATCH_MP_TAC NF_VALUATION_INTEGRAL_POS THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[NFHT_NORM_POS]]]);;

let SKM_COORD_CONST = prove
 (`!k:A ring l:B ring h n bs a i.
        ring_homomorphism(k,l) h /\ free_basis (k,l) h n bs /\
        bs 0 = ring_1 l /\ a IN ring_carrier k /\ i < n
        ==> basis_coordinates (k,l) h n bs (h a) i =
            if i = 0 then a else ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL
   [UNDISCH_TAC `i:num < n` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                 `a:A`; `(bs:num->B) 0`; `i:num`] BASIS_COORDINATES_LMUL) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                 `i:num`; `0`] BASIS_COORDINATES_BASIS) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN DISCH_THEN(K ALL_TAC) THEN
  DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]);;

let NF_RELATIVE_MEMBERSHIP = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ?C. !mu c x0 e B.
              mu IN ring_carrier(ring_of_integers l) /\ c IN ring_carrier k /\
              x0 IN ring_carrier k /\ ~(x0 = ring_0 k) /\
              (!g. g IN complex_embeddings l ==> norm(g mu) <= B) /\
              (~(mu = h c)
               ==> !Q. prime_ideal (ring_of_integers l) Q /\
                       ~(Q = {ring_0 l}) /\
                       dedekind_valuation (ring_of_integers l,l) I Q
                         (h x0) < &0
                       ==> &e * --(dedekind_valuation (ring_of_integers l,l) I
                                   Q (h x0)) <=
                           dedekind_valuation (ring_of_integers l,l) I Q
                             (ring_sub l mu (h c))) /\
              C * B pow
                  (extension_degree (subfield_generated l {},l) I) <
              &(nf_dennorm l (h x0)) pow e
              ==> ?w. w IN ring_carrier(ring_of_integers k) /\ mu = h w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (k:A ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (l:B ring)`)) THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NF_RELATIVE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `bs:num->B`
    (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; `bs:num->B`]
    NF_RELATIVE_COORD_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (LABEL_TAC "C3")) THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated l {},l:B ring) I` THEN
  EXISTS_TAC `(&d * C3) pow N` THEN
  MAP_EVERY X_GEN_TAC [`mu:B`; `c:A`; `x0:A`; `e:num`; `B:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(mu:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `mu = (h:A->B) c` THENL
   [EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(mu:B) IN ring_carrier(ring_of_integers l)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
      RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. ~(i = 0) /\ i < n
        ==> basis_coordinates (k,l) (h:A->B) n bs mu i = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ABBREV_TAC
     `y0 = ring_mul k (ring_of_num k d)
             (basis_coordinates (k,l) (h:A->B) n bs mu i)` THEN
    SUBGOAL_THEN
     `basis_coordinates (k,l) (h:A->B) n bs mu i IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(y0:A) IN ring_carrier(ring_of_integers k) /\ y0 IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "y0" THEN ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
    ASM_CASES_TAC
     `basis_coordinates (k,l) (h:A->B) n bs mu i = ring_0 k` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(y0:A = ring_0 k)` ASSUME_TAC THENL
     [EXPAND_TAC "y0" THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) y0 IN ring_carrier(ring_of_integers l) /\
      ~(h y0 = ring_0 l) /\
      h x0 IN ring_carrier l /\ ~(h x0 = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SKM_HOM_NZ] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y0:A`]
          RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE) THEN
        ASM_REWRITE_TAC[];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) y0`; `(h:A->B) x0`; `e:num`]
      SKM_NORM_LOWER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
        `bs:num->B`; `d:num`; `mu:B`; `c:A`; `x0:A`; `e:num`; `i:num`;
        `Q:B->bool`] SKM_PADIC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `product (complex_embeddings l) (\g. norm(g((h:A->B) y0))) <=
      (&d * C3) pow N * B pow N`
    MP_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC
       `(&d * C3) pow N * B pow N < &(nf_dennorm l ((h:A->B) x0)) pow e`
      THEN REAL_ARITH_TAC] THEN
    MP_TAC(ISPEC `l:B ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `product (complex_embeddings l) (\g:B->complex. &d * C3 * B)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[PRODUCT_CONST; REAL_MUL_ASSOC; REAL_LE_REFL]] THEN
    MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(g:B->complex) o (h:A->B)`]
      COMPLEX_EMBEDDINGS_RESTRICTION) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->complex` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y0:A`) THEN ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `y0:A` o rhs o concl)) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`] NFHT_EMBEDDING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_OF_NUM; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                 REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    REMOVE_THEN "C3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `g0 = basis_coordinates (k,l) (h:A->B) n bs mu 0` THEN
  SUBGOAL_THEN `(g0:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "g0" THEN MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `mu = (h:A->B) g0` ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:A->B) g0 IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                   `mu:B`] BASIS_COORDINATES_EXPAND) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                   `(h:A->B) g0`] BASIS_COORDINATES_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM th]) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[SKM_COORD_CONST] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `g0:A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(mu:B) IN ring_carrier(ring_of_integers l)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g0:A`]
    RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Soundness of the formula.                                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The norm nu of the denominator ideal of t: v_Q(nu) >= max(0,-v_Q(t)), so  *)
(* den(s) | den(t) gives nu s in O_l and s a = m gives a | m nu.             *)
(* ------------------------------------------------------------------------- *)

let SSN_DENNORM = prove
 (`!l:B ring t.
        number_field l /\ t IN ring_carrier l /\ ~(t = ring_0 l)
        ==> ~(nf_dennorm l t = 0) /\
            !Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
                ==> --(min (&0)
                       (dedekind_valuation (ring_of_integers l,l) I Q t)) <=
                    dedekind_valuation (ring_of_integers l,l) I Q
                     (ring_of_num l (nf_dennorm l t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_dennorm] THEN
  ABBREV_TAC
   `s = {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             dedekind_valuation (ring_of_integers l,l) I Q (t:B) < &0}` THEN
  SUBGOAL_THEN `FINITE(s:(B->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
           ~(dedekind_valuation (ring_of_integers l,l) I Q (t:B) = &0)}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_FINITE] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN s
        ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 (l:B ring)})`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`;
                 `\Q. num_of_int(--(dedekind_valuation (ring_of_integers l,l) I
                                    Q (t:B)))`;
                 `s:(B->bool)->bool`] NFHT_NPRODUCT_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`;
                 `\Q. num_of_int(--(dedekind_valuation (ring_of_integers l,l) I
                                    Q (t:B)))`;
                 `s:(B->bool)->bool`] NFHT_VALUATION_NPRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(Q:B->bool) IN s <=>
                dedekind_valuation (ring_of_integers l,l) I Q (t:B) < &0`
  SUBST1_TAC THENL
   [EXPAND_TAC "s" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `x:int < &0 ==> &0 <= --x`] THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC]);;

let SSN_DENDIV_INTEGRAL = prove
 (`!l:B ring s t.
        number_field l /\ s IN ring_carrier l /\ t IN ring_carrier l /\
        ~(s = ring_0 l) /\ ~(t = ring_0 l) /\ nf_dendiv l s t
        ==> ring_mul l (ring_of_num l (nf_dennorm l t)) s IN
            ring_carrier(ring_of_integers l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`l:B ring`; `t:B`] SSN_DENNORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "v")) THEN
  SUBGOAL_THEN `~(ring_of_num l (nf_dennorm l t) = ring_0 (l:B ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NFHT_RING_OF_NUM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `ring_mul l (ring_of_num l (nf_dennorm l t)) s:B`]
   NUMBER_FIELD_VALUATION_INTEGRAL) THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; FIELD_MUL_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; RING_OF_NUM] THEN
  REMOVE_THEN "v" (MP_TAC o SPEC `Q:B->bool`) THEN
  UNDISCH_TAC `nf_dendiv l (s:B) t` THEN REWRITE_TAC[nf_dendiv] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let SSN_DENDIV_DIVIDES = prove
 (`!l:B ring a m s t.
        number_field l /\ a IN ring_carrier(ring_of_integers l) /\
        s IN ring_carrier l /\ t IN ring_carrier l /\ ~(t = ring_0 l) /\
        ~(m = 0) /\ ring_mul l s a = ring_of_num l m /\ nf_dendiv l s t
        ==> ring_divides (ring_of_integers l) a
             (ring_of_num l (m * nf_dennorm l t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(s:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul l (ring_0 l) a = ring_of_num l m:B` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[NFHT_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B`; `t:B`] SSN_DENDIV_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  ASM_SIMP_TAC[NFHT_RING_OF_NUM] THEN
  EXISTS_TAC `ring_mul l (ring_of_num l (nf_dennorm l t)) s:B` THEN
  ASM_REWRITE_TAC[RING_OF_NUM_MUL] THEN
  UNDISCH_TAC `ring_mul l s a = ring_of_num l m:B` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The last point of a chain is r times a point of E(l), so in h(k).        *)
(* ------------------------------------------------------------------------- *)

let SSN_CHAIN = prove
 (`!k:A ring l:B ring h a b c r R v z.
        number_field l /\ (!i. z i IN ring_carrier l) /\
        (!Q. ec_curve(l,ring_0 l,h a,ring_0 l,h b,h c) Q
             ==> ?P. ec_curve(k,ring_0 k,a,ring_0 k,b,c) P /\
                     group_pow (ec_group(l,ring_0 l,h a,ring_0 l,h b,h c))
                               Q r =
                     ec_map h P) /\
        r = SUC R /\
        z(pidx 4 0 0) = h a /\ z(pidx 4 0 1) = h b /\ z(pidx 4 0 2) = h c /\
        psem l (qchain (Pvar(pidx 4 0 0)) (Pvar(pidx 4 0 1))
                       (Pvar(pidx 4 0 2)) v R) z
        ==> ?x. x IN ring_carrier k /\ h x = z(v (SUC R) 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `Pvar(pidx 4 0 0)`; `Pvar(pidx 4 0 1)`;
                 `Pvar(pidx 4 0 2)`; `v:num->num->num`; `R:num`;
                 `z:num->B`] QCHAIN_SOUND) THEN
  ASM_REWRITE_TAC[pev] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `SUC R`)) THEN
  REWRITE_TAC[LE_REFL; ARITH_RULE `1 <= SUC R`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `SOME((z:num->B)((v:num->num->num) 1 0),z(v 1 1))`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP POONEN_EC_MAP_SOME o SYM) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (P:(A#A)option)` THEN
  ASM_SIMP_TAC[ec_curve]);;

(* ------------------------------------------------------------------------- *)
(* The final inequality and the valuation of mu - t1/t2.                     *)
(* ------------------------------------------------------------------------- *)

let SSN_BOUND = prove
 (`!C1 C2 m nu g G1 N e.
        abs(C2:real) * abs C1 pow N * &m pow (N * N) <= &G1 /\
        G1 + 1 <= g /\ g <= nu /\ N * N + 1 <= e
        ==> C2 * (abs C1 * &(m * nu) pow N) pow N < &nu pow e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_POW_MUL; REAL_POW_POW; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&1 <= &nu /\ &G1 < &nu` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &nu pow (N * N)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs C1 pow N * &m pow (N * N)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[REAL_POW_LE; REAL_ABS_POS; REAL_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC
   `(abs C2 * abs C1 pow N * &m pow (N * N)) * &nu pow (N * N)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[REAL_ABS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&nu * &nu pow (N * N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&G1` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let SSN_INT_CONG = prove
 (`!e:num v:int a b c.
        1 <= e /\ v < &0 /\ a + &2 * b = &0 /\
        min (&0) a <= min (&0) c /\ min (&0) c <= min (&0) (&(2 * e) * v)
        ==> &e * --v <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0:int < &e * --v` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LT_MUL THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
    CONJ_TAC THENL
     [ASM_ARITH_TAC; UNDISCH_TAC `v < &0:int` THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(2 * e) * v:int = --(&2 * (&e * --v))` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`min (&0) a <= min (&0) (c:int)`;
    `min (&0) c <= min (&0) (--(&2 * (&e * --v))):int`;
    `a + &2 * b = &0:int`] THEN
  SPEC_TAC(`&e * --v:int`,`y:int`) THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Soundness of the formula.                                                 *)
(* ------------------------------------------------------------------------- *)

let SHL_FM_SOUND = prove
 (`!k:A ring l:B ring h a b c r.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        ~(r = 0) /\
        (!Q. ec_curve(l,ring_0 l,h a,ring_0 l,h b,h c) Q
             ==> ?P. ec_curve(k,ring_0 k,a,ring_0 k,b,c) P /\
                     group_pow (ec_group(l,ring_0 l,h a,ring_0 l,h b,h c))
                               Q r =
                     ec_map h P)
        ==> ?G0 E0. !g e R z.
              G0 <= g /\ E0 <= e /\ r = SUC R /\
              (!i. z i IN ring_carrier l) /\
              z 0 IN ring_carrier(ring_of_integers l) /\
              z(pidx 4 0 0) = h a /\ z(pidx 4 0 1) = h b /\
              z(pidx 4 0 2) = h c /\
              psem l (shl_fm g
                       (extension_degree (subfield_generated l {},l) I)
                       e R) z
              ==> ?w. w IN ring_carrier(ring_of_integers k) /\ z 0 = h w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (l:B ring) {},l) I` THEN
  MP_TAC(ISPEC `l:B ring` NF_CONJUGATES_DIVISOR_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (LABEL_TAC "em")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    NF_RELATIVE_MEMBERSHIP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (LABEL_TAC "km")) THEN
  MP_TAC(SPEC `abs(C2:real) * abs(C1:real) pow N * &(FACT N) pow (N * N)`
    REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `G1:num`) THEN
  MAP_EVERY EXISTS_TAC [`G1 + 1:num`; `N * N + 1:num`] THEN
  MAP_EVERY X_GEN_TAC [`g:num`; `e:num`; `R:num`; `z:num->B`] THEN
  REWRITE_TAC[shl_fm; psem; pev; PEV_PPOW] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INT_OF_NUM]) THEN
  UNDISCH_TAC `r = SUC R` THEN DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY (fun q -> MP_TAC(ISPECL
    [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`; `SUC R`;
     `R:num`; mk_comb(`pidx`,q); `z:num->B`] SSN_CHAIN)) [`2`; `1`; `0`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN `(z:num->B) 0 IN ring_carrier l` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `pev l (pprod N) z =
    ring_product l (1..N) (\j. ring_add l ((z:num->B) 0) (ring_of_num l j))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC PEV_PPROD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) x0 IN ring_carrier l /\ h x1 IN ring_carrier l /\
    h x2 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x0 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((h:A->B) (ring_0 k) = ring_0 l)` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= e /\ ~(g = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(G1:num) + 1 <= g`; `(N:num) * N + 1 <= e`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nf_dennorm l ((h:A->B) x0) = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) x0`] SSN_DENNORM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `g <= nf_dennorm l ((h:A->B) x0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `ring_of_num l g:B`; `1`;
                   `(z:num->B)(pidx 3 0 0)`; `(h:A->B) x0`]
      SSN_DENDIV_DIVIDES) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ARITH_EQ; NFHT_RING_OF_NUM] THEN
      SUBGOAL_THEN
       `ring_mul l ((z:num->B)(pidx 3 0 0)) (ring_of_num l g) =
        ring_mul l (ring_of_num l g) (z(pidx 3 0 0))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[RING_OF_NUM];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MULT_CLAUSES; NF_RING_DIVIDES_NUM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_add l ((z:num->B) 0) (ring_of_num l j) IN
        ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_ADD THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GSYM RING_OF_INT_OF_NUM;
                    RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product l (1..N) (\j. ring_add l ((z:num->B) 0) (ring_of_num l j))
    IN ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= N
        ==> ring_divides (ring_of_integers l)
             (ring_add l ((z:num->B) 0) (ring_of_num l j))
             (ring_of_int l (&(FACT N * nf_dennorm l ((h:A->B) x0))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
    MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC
     `ring_product l (1..N)
       (\j. ring_add l ((z:num->B) 0) (ring_of_num l j))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `1..N`;
                     `\j. ring_add l ((z:num->B) 0) (ring_of_num l j)`;
                     `j:num`] NF_PRODUCT_FACTOR_DIVIDES) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG];
      MATCH_MP_TAC SSN_DENDIV_DIVIDES THEN
      EXISTS_TAC `(z:num->B)(pidx 3 0 1)` THEN
      ASM_REWRITE_TAC[FACT_NZ]];
    ALL_TAC] THEN
  REMOVE_THEN "em" (MP_TAC o SPECL
   [`(z:num->B) 0`; `&(FACT N * nf_dennorm l ((h:A->B) x0)):int`]) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0; FACT_NZ; int_of_num_th;
                  REAL_ABS_NUM] THEN
  DISCH_THEN(LABEL_TAC "bd") THEN
  SUBGOAL_THEN `(h:A->B)(ring_div k x1 x2) = z(pidx 3 0 2)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC POONEN_FIELD_SOLVE_R THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((z:num->B) 0 = h(ring_div k x1 x2))
    ==> !Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
            dedekind_valuation (ring_of_integers l,l) I Q ((h:A->B) x0) < &0
            ==> &e * --(dedekind_valuation (ring_of_integers l,l) I Q
                        (h x0)) <=
                dedekind_valuation (ring_of_integers l,l) I Q
                 (ring_sub l (z 0) (h(ring_div k x1 x2)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `Q:B->bool` THEN
    STRIP_TAC THEN
    ABBREV_TAC `w = ring_sub l ((z:num->B)(pidx 3 0 2)) (z 0)` THEN
    SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
      check (is_disj o concl)) THENL
     [UNDISCH_TAC `~((z:num->B) 0 = z(pidx 3 0 2))` THEN
      POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[RING_OF_NUM_0; FIELD_MUL_EQ_0] THEN
      EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_SUB_EQ_0] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `ring_mul l ((z:num->B)(pidx 3 0 3)) (ring_mul l (ring_0 l) (ring_0 l))
        = ring_of_num l 1` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0; RING_OF_NUM_1] THEN
      DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l ((z:num->B) 0) (z(pidx 3 0 2)) = ring_neg l w`
    SUBST1_TAC THENL
     [EXPAND_TAC "w" THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_NEG_SUB THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_NEG] THEN
    MATCH_MP_TAC SSN_INT_CONG THEN
    EXISTS_TAC `dedekind_valuation (ring_of_integers l,l) I Q
                ((z:num->B)(pidx 3 0 3))` THEN
    EXISTS_TAC `dedekind_valuation (ring_of_integers l,l) I Q
                ((h:A->B) x1)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`; `(z:num->B)(pidx 3 0 3)`;
                     `ring_mul l w w:B`] NUMBER_FIELD_VALUATION_MUL) THEN
      MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`; `w:B`; `w:B`]
        NUMBER_FIELD_VALUATION_MUL) THEN
      ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; RING_OF_NUM_1;
                   NUMBER_FIELD_VALUATION_1] THEN
      INT_ARITH_TAC;
      UNDISCH_TAC `nf_dendiv l ((h:A->B) x1) (z(pidx 3 0 3))` THEN
      REWRITE_TAC[nf_dendiv] THEN DISCH_THEN(MP_TAC o SPEC `Q:B->bool`) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `nf_dendiv l (ring_pow l ((h:A->B) x0) (2 * e)) (h x1)` THEN
      REWRITE_TAC[nf_dendiv] THEN DISCH_THEN(MP_TAC o SPEC `Q:B->bool`) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW]];
    ALL_TAC] THEN
  REMOVE_THEN "km" (MP_TAC o SPECL
    [`(z:num->B) 0`; `ring_div k x1 x2:A`; `x0:A`; `e:num`;
     `abs C1 * &(FACT N * nf_dennorm l ((h:A->B) x0)) pow N`]) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[RING_DIV] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `C1 * &(FACT N * nf_dennorm l ((h:A->B) x0)) pow N` THEN
    CONJ_TAC THENL
     [REMOVE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_ABS_LE; REAL_POW_LE; REAL_POS]];
    MATCH_MP_TAC SSN_BOUND THEN
    MAP_EVERY EXISTS_TAC [`g:num`; `G1:num`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Completeness of the formula.                                              *)
(* ------------------------------------------------------------------------- *)

let SCM_DENDIV_HOM = prove
 (`!k:A ring l:B ring h t u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        t IN ring_carrier k /\ u IN ring_carrier k /\
        ~(t = ring_0 k) /\ ~(u = ring_0 k) /\ nf_dendiv k t u
        ==> nf_dendiv l (h t) (h u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_dendiv] THEN
  X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NF_CONTRACT_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NF_VALUATION_CONTRACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INT_MIN_0_LMUL] THEN
  MATCH_MP_TAC INT_LE_LMUL THEN REWRITE_TAC[INT_POS] THEN
  UNDISCH_TAC `nf_dendiv k (t:A) u` THEN REWRITE_TAC[nf_dendiv] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let SCM_NUM_VALUATION = prove
 (`!k:A ring P n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(n = 0)
        ==> ring_of_num k n IN ring_carrier k /\
            ~(ring_of_num k n = ring_0 k) /\
            &0 <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_num k n) /\
            (ring_of_num k n IN P <=>
             &0 < dedekind_valuation (ring_of_integers k,k) I P
               (ring_of_num k n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
  ASM_SIMP_TAC[RING_OF_INT; NF_RING_OF_INT_EQ_0; INT_OF_NUM_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k (&n):A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k (&n):A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; NF_RING_OF_INT_EQ_0;
               INT_OF_NUM_EQ]);;

let SCM_NUM_VALUATION_MUL = prove
 (`!k:A ring P m n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(m = 0) /\ ~(n = 0)
        ==> dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_num k (m * n)) =
            dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k m) +
            dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_OF_NUM_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `m:num`] SCM_NUM_VALUATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `n:num`] SCM_NUM_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_VALUATION_MUL THEN ASM_REWRITE_TAC[]);;

let SCM_NUM_VALUATION_DIVIDES = prove
 (`!k:A ring P m n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(n = 0) /\ m divides n
        ==> dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k m) <=
            dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((m:num) = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `0 divides (n:num)` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `&m:int`; `&n:int`] NF_VALUATION_INT_DIVIDES) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; GSYM num_divides; RING_OF_INT_OF_NUM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[]);;

let SCM_NUM_PRIME_EXISTS = prove
 (`!k:A ring n.
        number_field k /\ 2 <= n
        ==> ?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ring_of_num k n IN P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `&n:int`; `&1:int`] NF_VALUATION_INT_DIVIDES) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; GSYM num_divides; DIVIDES_ONE;
                  RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= (n:num) ==> ~(n = 1)`;
               NUMBER_FIELD_VALUATION_1; NOT_FORALL_THM; NOT_IMP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `n:num`] SCM_NUM_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(dedekind_valuation (ring_of_integers k,k) I P
                 (ring_of_num k n:A) <= &0)` THEN
  INT_ARITH_TAC);;

let SCM_GOOD_REDUCTION = prove
 (`!k:A ring P g U D.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        coprime(g,D) /\ coprime(U,D) /\ ~(g = 0) /\ ~(U = 0) /\ ~(D = 0) /\
        ring_of_num k (g * U) IN P
        ==> ~(ring_of_num k D IN P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `g:num`; `U:num`]
    SCM_NUM_VALUATION_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `&g:int`; `&D:int`]
    NF_VALUATION_INT_COPRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `&U:int`; `&D:int`]
    NF_VALUATION_INT_COPRIME) THEN
  ASM_REWRITE_TAC[GSYM num_coprime; INT_OF_NUM_EQ; RING_OF_INT_OF_NUM] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; t] SCM_NUM_VALUATION))
   [`g:num`; `U:num`; `D:num`; `g * U:num`] THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN INT_ARITH_TAC);;

(* Linear arithmetic on the int facts among the assumptions. *)

let SCM_INT_ASM_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    is_binary "int_le" c || is_binary "int_lt" c ||
    is_eq c && type_of(lhs c) = `:int`))) THEN
  INT_ARITH_TAC;;

let SCM_DENDIV_X0 = prove
 (`!k:A ring g U M PR x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k) /\
        ~(g = 0) /\ ~(U = 0) /\ ~(M = 0) /\ PR divides U * M /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k (g * U) IN P
             ==> dedekind_valuation (ring_of_integers k,k) I P x <=
                 --(&2 * dedekind_valuation (ring_of_integers k,k) I P
                    (ring_of_num k (g * U))))
        ==> nf_dendiv k (ring_inv k (ring_of_num k g)) x /\
            nf_dendiv k (ring_div k (ring_of_num k M) (ring_of_num k PR)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~((PR:num) = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides (U:num) * M` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; MULT_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[nf_dendiv; AND_FORALL_THM] THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[TAUT `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; t] SCM_NUM_VALUATION))
   [`g:num`; `U:num`; `M:num`; `PR:num`; `g * U:num`] THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `g:num`; `U:num`]
    SCM_NUM_VALUATION_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `PR:num`; `U * M:num`]
    SCM_NUM_VALUATION_DIVIDES) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `U:num`; `M:num`]
    SCM_NUM_VALUATION_MUL) THEN
  ASM_SIMP_TAC[MULT_EQ_0; NUMBER_FIELD_VALUATION_INV;
               NUMBER_FIELD_VALUATION_DIV] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  SCM_INT_ASM_TAC);;

let SCM_POW_ARITH = prove
 (`(!e w v:int.
        (w < &0 ==> v <= &(2 * e + 1) * w)
        ==> min (&0) v <= min (&0) (&(2 * e) * w)) /\
   (!e w v:int. w < &0 /\ v <= &(2 * e + 1) * w ==> v < &0)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ADD_RDISTRIB; INT_MUL_LID] THEN
  ASM_CASES_TAC `w:int < &0` THEN ASM_REWRITE_TAC[] THEN
  (MP_TAC(ISPECL [`&(2 * e):int`; `--w:int`] INT_LE_MUL) THEN
   MP_TAC(ISPECL [`&(2 * e):int`; `w:int`] INT_LE_MUL) THEN
   REWRITE_TAC[INT_POS; INT_MUL_RNEG] THEN
   POP_ASSUM MP_TAC THEN INT_ARITH_TAC));;

let SCM_DENDIV_POW = prove
 (`!k:A ring x y e.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             dedekind_valuation (ring_of_integers k,k) I P x < &0
             ==> dedekind_valuation (ring_of_integers k,k) I P y <=
                 &(2 * e + 1) *
                 dedekind_valuation (ring_of_integers k,k) I P x)
        ==> nf_dendiv k (ring_pow k x (2 * e)) y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_dendiv] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW] THEN
  MATCH_MP_TAC(CONJUNCT1 SCM_POW_ARITH) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[]);;

let SCM_DENDIV_MONO = prove
 (`!k:A ring x y.
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             dedekind_valuation (ring_of_integers k,k) I P x < &0
             ==> dedekind_valuation (ring_of_integers k,k) I P y <=
                 dedekind_valuation (ring_of_integers k,k) I P x)
        ==> nf_dendiv k x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_dendiv] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let SCM_DENDIV_RATIO = prove
 (`!k:A ring x w.
        number_field k /\ w IN ring_carrier k /\ ~(w = ring_0 k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             dedekind_valuation (ring_of_integers k,k) I P x < &0
             ==> --(dedekind_valuation (ring_of_integers k,k) I P x) <=
                 dedekind_valuation (ring_of_integers k,k) I P w)
        ==> nf_dendiv k x (ring_inv k (ring_mul k w w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[nf_dendiv] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k w w IN ring_carrier k /\ ~(ring_mul k w w = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_INV; NUMBER_FIELD_VALUATION_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let SCM_EC_MAP_HOM = prove
 (`!k:A ring l:B ring h a b c.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k)
        ==> group_homomorphism
             (ec_group(k,ring_0 k,a,ring_0 k,b,c),
              ec_group(l,ring_0 l,h a,ring_0 l,h b,h c)) (ec_map h) /\
            ~(ec_disc(l,ring_0 l,h a,ring_0 l,h b,h c) = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ec_group(l,ring_0 l,(h:A->B) a,ring_0 l,h b,h c) =
      ec_group(l,h(ring_0 k),h a,h(ring_0 k),h b,h c)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM THEN ASM_REWRITE_TAC[RING_0];
    SUBGOAL_THEN
     `ec_disc(l,ring_0 l,(h:A->B) a,ring_0 l,h b,h c) =
      ec_disc(l,h(ring_0 k),h a,h(ring_0 k),h b,h c)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_0 k:A`; `a:A`;
                   `ring_0 k:A`; `b:A`; `c:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[RING_0]]);;

let SCM_MULTIPLE_COORDS = prove
 (`!k:A ring a b c P n.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) P /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P n =
                   NONE)) /\
        ~(n = 0)
        ==> ?xs ys. !j. xs j IN ring_carrier k /\ ys j IN ring_carrier k /\
                        (1 <= j
                         ==> group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                                       P (n * j) =
                             SOME(xs j,ys j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `1 <= (j:num)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_0 k:A`] THEN
    REWRITE_TAC[RING_0]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n * j:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_TAC `y:A`) o
    MATCH_MP POONEN_OPTION_SOME) THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y))`
  MP_TAC THENL [ALL_TAC; SIMP_TAC[ec_curve]] THEN
  MP_TAC(ISPECL [`ec_group(k,ring_0 k,a,ring_0 k,b,c:A)`;
                 `P:(A#A)option`; `n * j:num`] GROUP_POW) THEN
  ASM_REWRITE_TAC[IN]);;

let SCM_CHAIN_COMPLETE = prove
 (`!k:A ring l:B ring h a b c P n R A B C v z xs ys.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) P /\
        (!i. z i IN ring_carrier l) /\
        pev l A z = h a /\ pev l B z = h b /\ pev l C z = h c /\
        (!j. 1 <= j /\ j <= SUC R
             ==> group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P (n * j) =
                 SOME(xs j,ys j) /\
                 z(v j 0) = h(xs j) /\ z(v j 1) = h(ys j) /\
                 z(v j 2) = qslope l (h a) (h b) (z(v 1 0)) (z(v 1 1))
                                     (z(v j 0)) (z(v j 1)))
        ==> psem l (qchain A B C v R) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
                       LABEL_TAC "j" (last(CONJUNCTS th))) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`]
    SCM_EC_MAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l /\
    h c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP_CURVE) THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_0 l:B`; `(h:A->B) a`; `ring_0 l:B`;
                 `(h:A->B) b`; `(h:A->B) c`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_0] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `GK = ec_group(k,ring_0 k,a,ring_0 k,b,c:A)` THEN
  ABBREV_TAC `GL = ec_group(l,ring_0 l,(h:A->B) a,ring_0 l,h b,h c)` THEN
  SUBGOAL_THEN `(P:(A#A)option) IN group_carrier GK` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SOME((z:num->B)((v:num->num->num) 1 0),z(v 1 1)) =
    ec_map (h:A->B) (group_pow GK (P:(A#A)option) n)`
  ASSUME_TAC THENL
   [USE_THEN "j" (MP_TAC o SPEC `1:num`) THEN
    REWRITE_TAC[LE_REFL; ARITH_RULE `1 <= SUC R`; MULT_CLAUSES] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ec_map];
    ALL_TAC] THEN
  MATCH_MP_TAC QCHAIN_COMPLETE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ec_map (h:A->B) (group_pow GK (P:(A#A)option) n) IN
                  group_carrier GL`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism] o
        check (can (find_term ((=) `ec_map:(A->B)->(A#A)option->(B#B)option`))
               o concl)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_POW];
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  USE_THEN "j" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`group_pow GK (P:(A#A)option) n`; `i:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM((fun th -> SIMP_TAC[GROUP_POW; th; GSYM GROUP_POW_MUL]) o
    check (fun th -> concl th = `(P:(A#A)option) IN group_carrier GK`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ec_map]);;

let SCM_POINTS = prove
 (`!k:A ring a b c P g D m e R N.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) P /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P n =
                   NONE)) /\
        2 <= g /\ 2 <= D /\ coprime(g,D) /\
        (!Pr. prime_ideal (ring_of_integers k) Pr /\ ~(Pr = {ring_0 k}) /\
              ~(ring_of_num k D IN Pr)
              ==> ~nf_pmult k Pr 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c))) /\
        ~(m = 0) /\ (D * FACT N) divides m
        ==> ?n0 n1 n2 x0 y0 x1 y1 x2 y2.
              ~(n0 = 0) /\ ~(n1 = 0) /\ ~(n2 = 0) /\
              group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P
                        (n0 * SUC R) = SOME(x0,y0) /\
              group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P
                        (n1 * SUC R) = SOME(x1,y1) /\
              group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P
                        (n2 * SUC R) = SOME(x2,y2) /\
              x0 IN ring_carrier k /\ x1 IN ring_carrier k /\
              x2 IN ring_carrier k /\
              ~(x0 = ring_0 k) /\ ~(x1 = ring_0 k) /\ ~(x2 = ring_0 k) /\
              nf_dendiv k (ring_inv k (ring_of_num k g)) x0 /\
              nf_dendiv k (ring_div k (ring_of_num k (FACT N))
                 (ring_of_num k (nproduct(1..N) (\j. m EXP 2 + j)))) x0 /\
              nf_dendiv k (ring_pow k x0 (2 * e)) x1 /\
              nf_dendiv k x1 x2 /\
              (ring_sub k (ring_div k x1 x2) (ring_of_num k (m EXP 2)) =
               ring_0 k \/
               nf_dendiv k x1
                (ring_inv k
                  (ring_mul k
                    (ring_sub k (ring_div k x1 x2) (ring_of_num k (m EXP 2)))
                    (ring_sub k (ring_div k x1 x2)
                                (ring_of_num k (m EXP 2))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~((g:num) = 0) /\ ~((D:num) = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= (g:num)` THEN UNDISCH_TAC `2 <= (D:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  ABBREV_TAC `GK = ec_group(k,ring_0 k,a,ring_0 k,b,c:A)` THEN
  SUBGOAL_THEN
   `(!Q n. ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q
           ==> ec_curve(k,ring_0 k,a,ring_0 k,b,c) (group_pow GK Q n)) /\
    (!Q i j. ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q
             ==> group_pow GK (group_pow GK Q i) j =
                 group_pow GK (Q:(A#A)option) (i * j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`GK:((A#A)option)group`; `Q:(A#A)option`; `n:num`]
        GROUP_POW) THEN
      ASM_REWRITE_TAC[IN];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_POW_MUL THEN
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?B0. ec_curve(k,ring_0 k,a,ring_0 k,b,c) B0 /\
         (!n. ~(n = 0) ==> ~(group_pow GK B0 n = NONE)) /\
         (!n. group_pow GK P (n * SUC R) = group_pow GK (B0:(A#A)option) n)`
  (X_CHOOSE_THEN `B0:(A#A)option` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `group_pow GK (P:(A#A)option) (SUC R)` THEN
    ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[MULT_SYM]] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC R * n` o check
     (can (find_term ((=) `NONE:(A#A)option`)) o concl)) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; NOT_SUC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:num`; `N:num`; `m:num`] PRODUCT_SHIFT_SQUARE_BAD_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~((U:num) = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `coprime(0,(D:num))` THEN
    REWRITE_TAC[COPRIME_0] THEN UNDISCH_TAC `2 <= (D:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `B0:(A#A)option`;
                 `g * U:num`] NF_EC_DENOM_MULTIPLE_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN
    X_GEN_TAC `Pr:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SCM_GOOD_REDUCTION THEN
    MAP_EVERY EXISTS_TAC [`g:num`; `U:num`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (X_CHOOSE_THEN `x0:A`
    (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x0:A,y0)) /\
    (!n. ~(n = 0) ==> ~(group_pow GK (SOME(x0:A,y0:A)) n = NONE))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_pow GK (B0:(A#A)option) n0 = SOME(x0,y0)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x0:A`; `y0:A`;
                 `2 * e + 1:num`] NF_EC_DENOM_POWER_MULTIPLE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= 2 * (e:num) + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `x1:A`
    (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `group_pow GK (B0:(A#A)option) (n0 * s) = SOME(x1,y1)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_pow GK (SOME(x0:A,y0:A)) s = SOME(x1,y1)` THEN
    UNDISCH_TAC `group_pow GK (B0:(A#A)option) n0 = SOME(x0,y0)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1:A,y1)) /\
    ~(group_pow GK (SOME(x1:A,y1:A)) m = NONE)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_pow GK (SOME(x0:A,y0:A)) s = SOME(x1,y1)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x2:A` (X_CHOOSE_TAC `y2:A`) o
    MATCH_MP POONEN_OPTION_SOME) THEN
  SUBGOAL_THEN `group_pow GK (B0:(A#A)option) ((n0 * s) * m) = SOME(x2,y2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_pow GK (SOME(x1:A,y1:A)) m = SOME(x2,y2)` THEN
    UNDISCH_TAC `group_pow GK (B0:(A#A)option) (n0 * s) = SOME(x1,y1)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x2:A,y2))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_pow GK (SOME(x1:A,y1:A)) m = SOME(x2,y2)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier k /\ (x1:A) IN ring_carrier k /\
    (x2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `ec_curve(k,ring_0 k,a,ring_0 k,b,c)
                            (SOME(x:A,y))`) (concl th)))) THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x2:A = ring_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g * U:num`] SCM_NUM_PRIME_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `2 <= (n:num) <=> ~(n = 0) /\ ~(n = 1)`;
                      MULT_EQ_0; MULT_EQ_1] THEN
      UNDISCH_TAC `2 <= (g:num)` THEN ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `Pr:A->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `g * U:num`]
      SCM_NUM_VALUATION) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_valuation (ring_of_integers k,k) I Pr (x1:A) < &0`
      ASSUME_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2 SCM_POW_ARITH) THEN
      MAP_EVERY EXISTS_TAC
       [`e:num`; `dedekind_valuation (ring_of_integers k,k) I Pr (x0:A)`] THEN
      SUBGOAL_THEN `dedekind_valuation (ring_of_integers k,k) I Pr (x0:A) < &0`
        ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `Pr:A->bool` o check (fun th ->
          can (find_term ((=) `ring_of_num k (g * U):A`)) (concl th) &&
          is_forall(concl th))) THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC
         `&0 < dedekind_valuation (ring_of_integers k,k) I Pr
          (ring_of_num k (g * U):A)` THEN
        INT_ARITH_TAC;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`; `m:num`;
                   `x2:A`; `y2:A`; `Pr:A->bool`]
      NF_EC_DENOM_MULTIPLE_MONO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_dendiv k (ring_inv k (ring_of_num k g)) (x0:A) /\
    nf_dendiv k (ring_div k (ring_of_num k (FACT N))
       (ring_of_num k (nproduct(1..N) (\j. m EXP 2 + j)))) x0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SCM_DENDIV_X0 THEN EXISTS_TAC `U:num` THEN
    ASM_REWRITE_TAC[FACT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_dendiv k (ring_pow k x0 (2 * e)) (x1:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC SCM_DENDIV_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nf_dendiv k (x1:A) x2` ASSUME_TAC THENL
   [MATCH_MP_TAC SCM_DENDIV_MONO THEN
    X_GEN_TAC `Pr:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`; `m:num`;
                   `x2:A`; `y2:A`; `Pr:A->bool`]
      NF_EC_DENOM_MULTIPLE_MONO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n0:num`; `n0 * s:num`; `(n0 * s) * m:num`; `x0:A`; `y0:A`;
    `x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  ASM_CASES_TAC
   `ring_sub k (ring_div k x1 x2) (ring_of_num k (m EXP 2)) =
    ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SCM_DENDIV_RATIO THEN
  ASM_SIMP_TAC[RING_SUB; RING_DIV; RING_OF_NUM] THEN
  X_GEN_TAC `Pr:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_div k x1 x2 = ring_of_num k (m EXP 2):A)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(ring_sub k (ring_div k x1 x2) (ring_of_num k (m EXP 2)) =
        ring_0 (k:A ring))` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`; `m:num`;
                 `x2:A`; `y2:A`; `Pr:A->bool`] NF_EC_XRATIO) THEN
  ASM_REWRITE_TAC[]);;

(* Apply ttac to the conversion pushing the field homomorphism of the      *)
(* assumptions into ring expressions (FIELD_HOMOMORPHISM_IMAGE_CONV).       *)

let SCM_HOM_TAC (ttac:conv->tactic) : tactic =
  FIRST_ASSUM(fun hth ->
    FIRST_ASSUM(fun fth ->
      let _ = MATCH_MP FIELD_HOMOMORPHISM_INV (CONJ fth hth) in
      ttac(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)));;

let SHL_FM_COMPLETE =
  let transfer_tac t u =
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t; u]
      SCM_DENDIV_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    SCM_HOM_TAC(CONV_TAC o LAND_CONV o ONCE_DEPTH_CONV) THEN DISCH_TAC in
  prove
 (`!k:A ring l:B ring h a b c P g D m e R.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) P /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P n =
                   NONE)) /\
        2 <= g /\ 2 <= D /\ coprime(g,D) /\
        (!Pr. prime_ideal (ring_of_integers k) Pr /\ ~(Pr = {ring_0 k}) /\
              ~(ring_of_num k D IN Pr)
              ==> ~nf_pmult k Pr 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c))) /\
        ~(m = 0) /\
        (D * FACT(extension_degree (subfield_generated l {},l) I))
        divides m
        ==> ?z. (!i. z i IN ring_carrier l) /\
                z 0 = ring_of_num l (m EXP 2) /\
                z(pidx 4 0 0) = h a /\ z(pidx 4 0 1) = h b /\
                z(pidx 4 0 2) = h c /\
                psem l (shl_fm g
                         (extension_degree (subfield_generated l {},l)
                                           I)
                         e R) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (l:B ring) {},l) I` THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `P:(A#A)option`; `g:num`;
                 `D:num`; `m:num`; `e:num`; `R:num`; `N:num`] SCM_POINTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (X_CHOOSE_THEN `n1:num`
   (X_CHOOSE_THEN `n2:num` (X_CHOOSE_THEN `X0:A` (X_CHOOSE_THEN `Y0:A`
   (X_CHOOSE_THEN `X1:A` (X_CHOOSE_THEN `Y1:A` (X_CHOOSE_THEN `X2:A`
   (X_CHOOSE_THEN `Y2:A` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))))))) THEN
  MAP_EVERY (fun (n,xs,ys) ->
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `P:(A#A)option`; n]
      SCM_MULTIPLE_COORDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN xs (X_CHOOSE_TAC ys)))
   [`n0:num`,`xs0:num->A`,`ys0:num->A`;
    `n1:num`,`xs1:num->A`,`ys1:num->A`;
    `n2:num`,`xs2:num->A`,`ys2:num->A`] THEN
  SUBGOAL_THEN
   `xs0(SUC R) = X0:A /\ ys0(SUC R) = Y0:A /\
    xs1(SUC R) = X1:A /\ ys1(SUC R) = Y1:A /\
    xs2(SUC R) = X2:A /\ ys2(SUC R) = Y2:A`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun xs ->
      FIRST_ASSUM(MP_TAC o SPEC `SUC R` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) xs)) (concl th))))
     [`xs2:num->A`; `xs1:num->A`; `xs0:num->A`] THEN
    REWRITE_TAC[ARITH_RULE `1 <= SUC R`] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = \i. if i = 0 then ring_of_num l (m EXP 2)
            else if NUMFST i = 4 then
              (if NUMSND(NUMSND i) = 0 then (h:A->B) a
               else if NUMSND(NUMSND i) = 1 then h b else h c)
            else if NUMFST i = 3 then
              (if NUMSND(NUMSND i) = 0
               then ring_inv l (ring_of_num l g)
               else if NUMSND(NUMSND i) = 1
               then ring_div l (ring_of_num l (FACT N))
                     (ring_of_num l (nproduct(1..N) (\j. m EXP 2 + j)))
               else if NUMSND(NUMSND i) = 2
               then ring_div l (h X1) (h X2)
               else ring_inv l
                     (ring_mul l
                       (ring_sub l (ring_div l (h X1) (h X2))
                                   (ring_of_num l (m EXP 2)))
                       (ring_sub l (ring_div l (h X1) (h X2))
                                   (ring_of_num l (m EXP 2)))))
            else if NUMFST i = 0 then
              (if NUMSND(NUMSND i) = 0 then h(xs0(NUMFST(NUMSND i)))
               else if NUMSND(NUMSND i) = 1 then h(ys0(NUMFST(NUMSND i)))
               else qslope l (h a) (h b) (h(xs0 1)) (h(ys0 1))
                          (h(xs0(NUMFST(NUMSND i))))
                          (h(ys0(NUMFST(NUMSND i)))))
            else if NUMFST i = 1 then
              (if NUMSND(NUMSND i) = 0 then h(xs1(NUMFST(NUMSND i)))
               else if NUMSND(NUMSND i) = 1 then h(ys1(NUMFST(NUMSND i)))
               else qslope l (h a) (h b) (h(xs1 1)) (h(ys1 1))
                          (h(xs1(NUMFST(NUMSND i))))
                          (h(ys1(NUMFST(NUMSND i)))))
            else
              (if NUMSND(NUMSND i) = 0 then h(xs2(NUMFST(NUMSND i)))
               else if NUMSND(NUMSND i) = 1 then h(ys2(NUMFST(NUMSND i)))
               else qslope l (h a) (h b) (h(xs2 1)) (h(ys2 1))
                          (h(xs2(NUMFST(NUMSND i))))
                          (h(ys2(NUMFST(NUMSND i)))))` THEN
  SUBGOAL_THEN
   `(z:num->B) 0 = ring_of_num l (m EXP 2) /\
    z(pidx 4 0 0) = (h:A->B) a /\ z(pidx 4 0 1) = h b /\
    z(pidx 4 0 2) = h c /\
    z(pidx 3 0 0) = ring_inv l (ring_of_num l g) /\
    z(pidx 3 0 1) = ring_div l (ring_of_num l (FACT N))
                     (ring_of_num l (nproduct(1..N) (\j. m EXP 2 + j))) /\
    z(pidx 3 0 2) = ring_div l (h X1) (h X2) /\
    z(pidx 3 0 3) = ring_inv l
                     (ring_mul l
                       (ring_sub l (ring_div l (h X1) (h X2))
                                   (ring_of_num l (m EXP 2)))
                       (ring_sub l (ring_div l (h X1) (h X2))
                                   (ring_of_num l (m EXP 2)))) /\
    (!j. z(pidx 0 j 0) = h(xs0 j) /\ z(pidx 0 j 1) = h(ys0 j) /\
         z(pidx 0 j 2) = qslope l (h a) (h b) (h(xs0 1)) (h(ys0 1))
                                (h(xs0 j)) (h(ys0 j))) /\
    (!j. z(pidx 1 j 0) = h(xs1 j) /\ z(pidx 1 j 1) = h(ys1 j) /\
         z(pidx 1 j 2) = qslope l (h a) (h b) (h(xs1 1)) (h(ys1 1))
                                (h(xs1 j)) (h(ys1 j))) /\
    (!j. z(pidx 2 j 0) = h(xs2 j) /\ z(pidx 2 j 1) = h(ys2 j) /\
         z(pidx 2 j 2) = qslope l (h a) (h b) (h(xs2 1)) (h(ys2 1))
                                (h(xs2 j)) (h(ys2 j)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[PIDX_DECODE] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  (LABEL_TAC "hc") THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. (z:num->B) i IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN GEN_TAC THEN BETA_TAC THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[qslope] THEN
    REPEAT COND_CASES_TAC THEN
    REPEAT(FIRST [CONJ_TAC; MATCH_ACCEPT_TAC RING_OF_NUM;
                  MATCH_ACCEPT_TAC RING_OF_INT; MATCH_MP_TAC RING_INV;
                  MATCH_MP_TAC RING_POW; MATCH_MP_TAC RING_SUB;
                  MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_MUL;
                  MATCH_MP_TAC RING_DIV; USE_THEN "hc" MATCH_MP_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k ==> ((h:A->B) x = ring_0 l <=> x = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      MESON_TAC[RING_MONOMORPHISM_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. ~(n = 0) ==> ~(ring_of_num k n = ring_0 (k:A ring))) /\
    (!n. ~(n = 0) ==> ~(ring_of_num l n = ring_0 (l:B ring)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[NF_RING_OF_INT_EQ_0; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((g:num) = 0) /\ ~(FACT N = 0) /\
    ~(nproduct(1..N) (\j. m EXP 2 + j) = 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FACT_NZ; NPRODUCT_EQ_0_NUMSEG] THEN
    UNDISCH_TAC `2 <= (g:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (ring_of_num k g) IN ring_carrier k /\
    ~(ring_inv k (ring_of_num k g) = ring_0 (k:A ring)) /\
    ring_div k (ring_of_num k (FACT N))
      (ring_of_num k (nproduct(1..N) (\j. m EXP 2 + j))) IN
    ring_carrier k /\
    ~(ring_div k (ring_of_num k (FACT N))
       (ring_of_num k (nproduct(1..N) (\j. m EXP 2 + j))) = ring_0 k) /\
    ring_pow k X0 (2 * e) IN ring_carrier k /\
    ~(ring_pow k X0 (2 * e) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_DIV; RING_POW; RING_OF_NUM; FIELD_INV_EQ_0;
                 FIELD_DIV_EQ_0; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  transfer_tac `ring_inv k (ring_of_num k g):A` `X0:A` THEN
  transfer_tac `ring_div k (ring_of_num k (FACT N))
                  (ring_of_num k (nproduct(1..N) (\j. m EXP 2 + j))):A`
               `X0:A` THEN
  transfer_tac `ring_pow k X0 (2 * e):A` `X1:A` THEN
  transfer_tac `X1:A` `X2:A` THEN
  SUBGOAL_THEN
   `~((h:A->B) X0 = ring_0 l) /\ ~(h X1 = ring_0 l) /\ ~(h X2 = ring_0 l) /\
    (h:A->B) X0 IN ring_carrier l /\ h X1 IN ring_carrier l /\
    h X2 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_of_num l g) (ring_inv l (ring_of_num l g)) =
    ring_1 (l:B ring) /\
    ~(ring_inv l (ring_of_num l g) = ring_0 l) /\
    ring_mul l (ring_div l (ring_of_num l (FACT N))
                 (ring_of_num l (nproduct(1..N) (\j. m EXP 2 + j))))
               (ring_of_num l (nproduct(1..N) (\j. m EXP 2 + j))) =
    ring_of_num l (FACT N) /\
    ~(ring_div l (ring_of_num l (FACT N))
       (ring_of_num l (nproduct(1..N) (\j. m EXP 2 + j))) = ring_0 l) /\
    ~(ring_of_num l (nproduct(1..N) (\j. m EXP 2 + j)) = ring_0 l) /\
    ~(ring_pow l ((h:A->B) X0) (2 * e) = ring_0 l) /\
    ring_mul l (ring_div l (h X1) (h X2)) (h X2) = h X1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV; FIELD_DIV_RMUL; FIELD_INV_EQ_0;
                 FIELD_DIV_EQ_0; FIELD_POW_EQ_0; RING_OF_NUM; RING_DIV];
    ALL_TAC] THEN
  EXISTS_TAC `z:num->B` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[shl_fm; psem; pev] THEN
  MAP_EVERY (fun (n,v,xs,ys) ->
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`;
        `P:(A#A)option`; n; `R:num`; `Pvar(pidx 4 0 0)`;
        `Pvar(pidx 4 0 1)`; `Pvar(pidx 4 0 2)`; v; `z:num->B`; xs; ys]
       SCM_CHAIN_COMPLETE) THEN
      ASM_REWRITE_TAC[pev] THEN ASM_SIMP_TAC[];
      ALL_TAC])
   [`n0:num`,`pidx 0`,`xs0:num->A`,`ys0:num->A`;
    `n1:num`,`pidx 1`,`xs1:num->A`,`ys1:num->A`;
    `n2:num`,`pidx 2`,`xs2:num->A`,`ys2:num->A`] THEN
  SUBGOAL_THEN
   `pev l (pprod N) z =
    ring_of_num l (nproduct(1..N) (\j. m EXP 2 + j)):B`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[PEV_PPROD; POONEN_PRODUCT_NUM]; ALL_TAC] THEN
  REWRITE_TAC[PEV_PPOW; pev] THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)) IN
    ring_carrier (k:A ring) /\
    ring_sub l (ring_div l ((h:A->B) X1) (h X2)) (ring_of_num l (m EXP 2)) IN
    ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_DIV; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_div l ((h:A->B) X1) (h X2)) (ring_of_num l (m EXP 2)) =
    h(ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)))`
  MP_TAC THENL [SCM_HOM_TAC(CONV_TAC o RAND_CONV) THEN REFL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)) =
    ring_0 (k:A ring)`
  THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    DISCH_THEN SUBST1_TAC THEN DISJ1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_0];
    DISCH_THEN(fun th ->
      SUBGOAL_THEN
       `~(ring_sub l (ring_div l ((h:A->B) X1) (h X2))
                     (ring_of_num l (m EXP 2)) = ring_0 l)`
      ASSUME_TAC THENL [REWRITE_TAC[th] THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN
    DISJ2_TAC] THEN
  SUBGOAL_THEN
   `nf_dendiv k X1
     (ring_inv k (ring_mul k
       (ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)))
       (ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)):A)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (ring_mul k
      (ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)))
      (ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)))) IN
    ring_carrier k /\
    ~(ring_inv k (ring_mul k
       (ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)))
       (ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)))) =
      ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL; FIELD_INV_EQ_0; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  transfer_tac `X1:A`
   `ring_inv k (ring_mul k
      (ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)))
      (ring_sub k (ring_div k X1 X2) (ring_of_num k (m EXP 2)))):A` THEN

  SUBGOAL_THEN
   `ring_mul l
     (ring_sub l (ring_div l ((h:A->B) X1) (h X2)) (ring_of_num l (m EXP 2)))
     (ring_sub l (ring_div l (h X1) (h X2)) (ring_of_num l (m EXP 2))) IN
    ring_carrier l /\
    ~(ring_mul l
       (ring_sub l (ring_div l (h X1) (h X2)) (ring_of_num l (m EXP 2)))
       (ring_sub l (ring_div l (h X1) (h X2)) (ring_of_num l (m EXP 2))) =
      ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_LINV; FIELD_INV_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The diophantine set and Shlapentokh's theorem.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The pinned coefficient variables.                                         *)
(* ------------------------------------------------------------------------- *)

let SAS_PIDX_DISTINCT = prove
 (`~(pidx 4 0 1 = pidx 4 0 0) /\ ~(pidx 4 0 2 = pidx 4 0 0) /\
   ~(pidx 4 0 2 = pidx 4 0 1)`,
  REWRITE_TAC[pidx; NUMPAIR_INJ; ARITH_EQ]);;

let SAS_PIN = prove
 (`!(z:num->A) u v w.
        (!i. i IN {pidx 4 0 0, pidx 4 0 1, pidx 4 0 2}
             ==> z i = if i = pidx 4 0 0 then u
                       else if i = pidx 4 0 1 then v else w) <=>
        z(pidx 4 0 0) = u /\ z(pidx 4 0 1) = v /\ z(pidx 4 0 2) = w`,
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; SAS_PIDX_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* A positive integer D such that every prime of O_k not containing D is     *)
(* prime to a given nonzero d in O_k: twice the norm of the ideal (d).       *)
(* ------------------------------------------------------------------------- *)

let SAS_DISC_INTEGRAL = prove
 (`!k:A ring a b c.
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k)
        ==> ec_disc(k,ring_0 k,a,ring_0 k,b,c) IN
            ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_disc(k:A ring,ring_0 k,a,ring_0 k,b,c) =
    ec_disc(ring_of_integers k,ring_0 k,a,ring_0 k,b,c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RING_OF_INTEGERS];
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_0 k:A`; `a:A`;
                   `ring_0 k:A`; `b:A`; `c:A`] NTS_INVARIANTS_CARRIER) THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` RING_0) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS]]);;

let SAS_BAD_INTEGER = prove
 (`!k:A ring d.
        number_field k /\ d IN ring_carrier(ring_of_integers k) /\
        ~(d = ring_0 k)
        ==> ?D. 2 <= D /\
                !Pr. prime_ideal (ring_of_integers k) Pr /\
                     ~(Pr = {ring_0 k}) /\ ~(ring_of_num k D IN Pr)
                     ==> ~nf_pmult k Pr 1 d`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `J = ideal_generated (ring_of_integers k) {d:A}` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k) (J:A->bool) /\ ~(J = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `d:A`]
      IDEAL_GENERATED_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers k) (J:A->bool)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `2 * ideal_norm (ring_of_integers k) (J:A->bool)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`]
      IDEAL_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `Pr:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[nf_pmult] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `~(ring_of_num k (2 * ideal_norm (ring_of_integers k) J) IN
      (Pr:A->bool))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(d:A) IN Pr` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `Pr:A->bool`; `d:A`]
      NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(J:A->bool) SUBSET Pr` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_MUL] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `Pr:A->bool`;
                 `ring_of_num k 2:A`;
                 `ring_of_num k (ideal_norm (ring_of_integers k)
                                 (J:A->bool)):A`]
    IN_RING_IDEAL_LMUL) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_IN_RING_OF_INTEGERS];
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`]
      IDEAL_NORM_IN_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The diophantine set: values mu of the solutions of the Shlapentokh        *)
(* formula with pinned coefficients, together with 0. It lies in h(O_k)     *)
(* and contains (B m)^2 for every m.                                         *)
(* ------------------------------------------------------------------------- *)

let SHL_SET = prove
 (`!k:A ring l:B ring h a b c.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        0 < group_rank(ec_group(k,ring_0 k,a,ring_0 k,b,c)) /\
        group_rank(ec_group(l,ring_0 l,h a,ring_0 l,h b,h c)) =
        group_rank(ec_group(k,ring_0 k,a,ring_0 k,b,c))
        ==> ?B s. ~(B = 0) /\ diophantine (ring_of_integers l) s /\
                  (!x. x IN s
                       ==> ?w. w IN ring_carrier(ring_of_integers k) /\
                               x one = h w) /\
                  (!m. (\v:1. ring_of_num l ((B * m) EXP 2)) IN s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field(k:A ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field(l:B ring)`)) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
                c IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_0 k:A`; `a:A`;
                 `ring_0 k:A`; `b:A`; `c:A`] NF_EC_RANK_STABLE_MULTIPLE) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] NF_EC_RANK_POS_POINT) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`;
                 `r:num`] SHL_FM_SOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G0:num`
    (X_CHOOSE_THEN `E0:num` (LABEL_TAC "snd"))) THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (l:B ring) {},l) I` THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier(ring_of_integers l) /\
                h b IN ring_carrier(ring_of_integers l) /\
                h c IN ring_carrier(ring_of_integers l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                                  rand(lhand w)]
                     RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l /\
                h c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ec_disc(k:A ring,ring_0 k,a,ring_0 k,b,c)`]
    SAS_BAD_INTEGER) THEN
  ASM_SIMP_TAC[SAS_DISC_INTEGRAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `g = D * G0 + D + 1` THEN
  SUBGOAL_THEN `2 <= g /\ coprime(g,D) /\ G0 <= g` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[NUMBER_RULE `!D G:num. coprime(D * G + D + 1,D)`];
      MATCH_MP_TAC(ARITH_RULE `(G0:num) <= x ==> G0 <= x + D + 1`) THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(G0:num) = 1 * G0`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `SUC(r - 1) = r` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `D * FACT N` THEN
  EXISTS_TAC
   `{x:1->B | x one IN ring_carrier(ring_of_integers l) /\
              ?z. (!i. z i IN ring_carrier l) /\ z 0 = x one /\
                  (!i. i IN {pidx 4 0 0, pidx 4 0 1, pidx 4 0 2}
                       ==> z i = if i = pidx 4 0 0 then (h:A->B) a
                                 else if i = pidx 4 0 1 then h b else h c) /\
                  psem l (Por (Peq (Pvar 0) (Pconst(&0)))
                              (shl_fm g N E0 (r - 1))) z}` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MULT_EQ_0; FACT_NZ] THEN ASM_ARITH_TAC;
    MP_TAC(ISPECL [`l:B ring`;
                   `Por (Peq (Pvar 0) (Pconst(&0))) (shl_fm g N E0 (r - 1))`;
                   `{pidx 4 0 0, pidx 4 0 1, pidx 4 0 2}`;
                   `\i. if i = pidx 4 0 0 then (h:A->B) a
                        else if i = pidx 4 0 1 then h b else h c`]
      PSEM_DIOPHANTINE_CONST) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                    NOT_IN_EMPTY; SAS_PIDX_DISTINCT; IN_INSERT] THEN
    MESON_TAC[PIDX_DECODE];
    X_GEN_TAC `x:1->B` THEN REWRITE_TAC[IN_ELIM_THM; SAS_PIN] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `z:num->B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(z:num->B) 0 IN ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(z:num->B) 0`)) THEN
    UNDISCH_TAC `psem l (Por (Peq (Pvar 0) (Pconst(&0)))
                             (shl_fm g N E0 (r - 1))) (z:num->B)` THEN
    REWRITE_TAC[psem; pev] THEN STRIP_TAC THENL
     [EXISTS_TAC `ring_0 k:A` THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[RING_OF_INT_0] THEN
      MP_TAC(ISPEC `ring_of_integers k:A ring` RING_0) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      USE_THEN "snd" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`g:num`; `E0:num`; `r - 1`] THEN
      ASM_REWRITE_TAC[LE_REFL]];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_ELIM_THM; SAS_PIN] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    EXISTS_TAC `\i. if i = 0 then ring_0 l
                    else if i = pidx 4 0 0 then (h:A->B) a
                    else if i = pidx 4 0 1 then h b else h c` THEN
    REWRITE_TAC[psem; pev; RING_OF_INT_0; RING_OF_NUM_0; PIDX_DECODE;
                SAS_PIDX_DISTINCT] THEN
    GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`;
                 `P:(A#A)option`; `g:num`; `D:num`; `(D * FACT N) * m`;
                 `E0:num`; `r - 1`] SHL_FM_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; FACT_NZ] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:num->B` THEN ASM_REWRITE_TAC[psem]);;

(* ------------------------------------------------------------------------- *)
(* Shlapentokh's theorem for integral short models.                          *)
(* ------------------------------------------------------------------------- *)

let SAS_RING_STEP = prove
 (`!r x c:A.
        x IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r x (ring_mul r (ring_of_num r 2) c) =
            ring_sub r
             (ring_sub r
               (ring_mul r c (ring_pow r (ring_add r x (ring_1 r)) 2))
               (ring_mul r c (ring_pow r x 2)))
             c`,
  RING_TAC);;

(* If B^2 x^2 and B^2 (x + 1)^2 are in h(k), so is x.                       *)

let SAS_SQUARE_STEP = prove
 (`!k:A ring l:B ring h B x w1 w2.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ~(B = 0) /\ x IN ring_carrier l /\
        w1 IN ring_carrier k /\ w2 IN ring_carrier k /\
        ring_mul l (ring_of_num l (B EXP 2)) (ring_pow l x 2) = h w1 /\
        ring_mul l (ring_of_num l (B EXP 2))
                   (ring_pow l (ring_add l x (ring_1 l)) 2) = h w2
        ==> ?u. u IN ring_carrier k /\ x = h u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  EXISTS_TAC
   `ring_div k (ring_sub k (ring_sub k w2 w1) (ring_of_num k (B EXP 2)))
               (ring_of_num k (2 * B EXP 2)):A` THEN
  ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_SUB; RING_OF_NUM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_SUB; RING_OF_NUM]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(rhs(concl th)) &&
    rator(rhs(concl th)) = `h:A->B`))) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
  ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO; MULT_EQ_0;
                  EXP_EQ_0; ARITH_EQ] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_MUL] THEN MATCH_MP_TAC SAS_RING_STEP THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

let SHLAPENTOKH_INTEGRAL_DIOPHANTINE = prove
 (`!k:A ring l:B ring h a b c.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        0 < group_rank(ec_group(k,ring_0 k,a,ring_0 k,b,c)) /\
        group_rank(ec_group(l,ring_0 l,h a,ring_0 l,h b,h c)) =
        group_rank(ec_group(k,ring_0 k,a,ring_0 k,b,c))
        ==> diophantine (ring_of_integers l)
             {x:1->B | ?w. w IN ring_carrier(ring_of_integers k) /\
                           x one = h w}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SHL_SET) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num`; `s:(1->B)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sound") (LABEL_TAC "full")))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field(k:A ring)`)) THEN
  MATCH_MP_TAC NF_SUBRING_DIOPHANTINE_FROM_INTEGERS THEN
  EXISTS_TAC
   `{x:1->B | (!v. x v IN ring_carrier(ring_of_integers l)) /\
              (\v:1. ring_mul (ring_of_integers l)
                       (ring_of_num (ring_of_integers l) (B EXP 2))
                       (ring_pow (ring_of_integers l) (x one) 2)) IN s}
    INTER
    {x:1->B | (!v. x v IN ring_carrier(ring_of_integers l)) /\
              (\v:1. ring_mul (ring_of_integers l)
                       (ring_of_num (ring_of_integers l) (B EXP 2))
                       (ring_pow (ring_of_integers l)
                         (ring_add (ring_of_integers l) (x one)
                                   (ring_1 (ring_of_integers l))) 2)) IN s}`
  THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DIOPHANTINE_INTER THEN CONJ_TAC THEN
    MATCH_MP_TAC DIOPHANTINE_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC RING_POLYFUN_MUL THEN CONJ_TAC THEN
    TRY(MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[RING_OF_NUM] THEN
        NO_TAC) THEN
    MATCH_MP_TAC RING_POLYFUN_POW THEN
    TRY(MATCH_MP_TAC RING_POLYFUN_ADD THEN CONJ_TAC) THEN
    REWRITE_TAC[RING_POLYFUN_VAR] THEN
    MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[RING_1];
    X_GEN_TAC `x:1->B` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; RING_OF_INTEGERS; FORALL_ONE_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(x:1->B) one IN ring_carrier l` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "sound" (fun th ->
      MP_TAC(BETA_RULE(SPEC
       `\v:1. ring_mul l (ring_of_num l (B EXP 2))
                         (ring_pow l ((x:1->B) one) 2)` th)) THEN
      MP_TAC(BETA_RULE(SPEC
       `\v:1. ring_mul l (ring_of_num l (B EXP 2))
                (ring_pow l (ring_add l ((x:1->B) one) (ring_1 l)) 2)` th)))
    THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w2:A` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `B:num`;
                   `(x:1->B) one`; `w1:A`; `w2:A`] SAS_SQUARE_STEP) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_ELEMENT] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:A`]
      RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `n:int` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; RING_OF_INTEGERS;
                RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    REWRITE_TAC[GSYM RING_OF_INT_1; GSYM RING_OF_INT_ADD;
                POONEN_SQUARE_NUM] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General Weierstrass models, through an integral short model.              *)
(* ------------------------------------------------------------------------- *)

let SHLAPENTOKH_DIOPHANTINE = prove
 (`!k:A ring l:B ring h a1 a2 a3 a4 a6.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        0 < group_rank(ec_group(k,a1,a2,a3,a4,a6)) /\
        group_rank(ec_group(l,h a1,h a2,h a3,h a4,h a6)) =
        group_rank(ec_group(k,a1,a2,a3,a4,a6))
        ==> diophantine (ring_of_integers l)
             {x:1->B | ?w. w IN ring_carrier(ring_of_integers k) /\
                           x one = h w}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field(k:A ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field(l:B ring)`)) THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN
    REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_INTEGRAL_SHORT_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`]
    SHLAPENTOKH_INTEGRAL_DIOPHANTINE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
                c IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`]
    QTW_NF_EC_MODEL_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP GROUP_RANK_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`]
    QTW_NF_EC_MODEL_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `ring_0 l:B`; `(h:A->B) a`;
                 `ring_0 l:B`; `(h:A->B) b`; `(h:A->B) c`]
    QTW_NF_EC_MODEL_ISOMORPHIC) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP GROUP_RANK_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The case k = Q: the integers are diophantine over O_l.                   *)
(* ------------------------------------------------------------------------- *)

let SHLAPENTOKH_INTEGERS_DIOPHANTINE = prove
 (`!l:B ring a b c.
        number_field l /\
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0) /\
        0 < group_rank(ec_group(rational_field,&0,real_of_int a,&0,
                                real_of_int b,real_of_int c)) /\
        group_rank(ec_group(l,ring_0 l,ring_of_int l a,ring_0 l,
                            ring_of_int l b,ring_of_int l c)) =
        group_rank(ec_group(rational_field,&0,real_of_int a,&0,
                            real_of_int b,real_of_int c))
        ==> diophantine (ring_of_integers l)
                        {x:1->B | ?n. x one = ring_of_int l n}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:real->B` STRIP_ASSUME_TAC o
    MATCH_MP RATIONAL_FIELD_EMBEDDING) THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`;
                 `real_of_int a`; `real_of_int b`; `real_of_int c`]
    SHLAPENTOKH_INTEGRAL_DIOPHANTINE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT;
               RATIONAL_FIELD_CLAUSES] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; INTEGER_AS_REAL_OF_INT] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM] THEN
  ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; UNWIND_THM2] THEN ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_shlapentokh_iface;;
type_invention_error := ellport_shlapentokh_tie;;
