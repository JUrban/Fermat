(* ========================================================================= *)
(* Weil heights on a number field k (relative to k, not divided by [k:Q]).   *)
(* For a point (u:w) of the projective line over k, nf_pheight k (u,w) is    *)
(* the sum over the complex embeddings g of k of log max(|g u|,|g w|) minus  *)
(* the sum over the nonzero primes P of O_k of v_P(u,w) log N(P), where      *)
(* v_P(u,w) is the least valuation of a nonzero entry; the Weil height of x  *)
(* in k is nf_height k x = nf_pheight k (x,1).                               *)
(*                                                                           *)
(* The product formula: prod_g |g x| = N(x O_k) for x in O_k                 *)
(* (NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_EMBEDDINGS of the ANT library) and the *)
(* factorization of x O_k give sum_g log|g x| = sum_P v_P(x) log N(P) for    *)
(* x <> 0 (NF_PRODUCT_FORMULA). Also prod_g |g x| = |N(x)| with N the        *)
(* algebra norm over the prime subfield (NF_EMBEDDINGS_NORM).                *)
(*                                                                           *)
(* Basic properties: invariance under scaling (NF_PHEIGHT_SCALE),            *)
(* h(u:w) = h(u/w) (NF_PHEIGHT_DIV), positivity (NF_HEIGHT_POS) and the      *)
(* Northcott property (NF_HEIGHT_NORTHCOTT: finitely many elements of k of   *)
(* bounded height).                                                          *)
(*                                                                           *)
(* Maps given by binary forms with integral coefficients:                    *)
(* h(F(x,z):F'(x,z)) <= d h(x:z) + C (NF_BINFORM_UPPER), the reverse         *)
(* inequality given Bezout identities (NF_BINFORM_LOWER), and the Gauss      *)
(* bound for the two roots of a quadratic form given by forms of bidegree    *)
(* (d,d) (NF_KUMMER_GAUSS). Each is a sum of local inequalities over all     *)
(* places.                                                                   *)
(*                                                                           *)
(* Uses the ANT library (complex embeddings, valuations, ideal norms,        *)
(* determinants, the independence of characters).                            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "ANT/sunits.ml";;
needs "ANT/finite_field_trace.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/ectors.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfheight_iface = !the_interface;;
let ellport_nfheight_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The valuation of a nonzero pair (u,w) at a nonzero prime P of O_k: the    *)
(* minimum over the nonzero entries.                                         *)

let nf_pairval = define
 `nf_pairval (k:A ring) P (u,w) =
        if u = ring_0 k then dedekind_valuation (ring_of_integers k,k) I P w
        else if w = ring_0 k then
          dedekind_valuation (ring_of_integers k,k) I P u
        else min (dedekind_valuation (ring_of_integers k,k) I P u)
                 (dedekind_valuation (ring_of_integers k,k) I P w)`;;

(* The logarithmic height of the point (u:w) of the projective line over k:  *)
(* the sum over the complex embeddings g of log max(|g u|,|g w|), minus the  *)
(* sum over the nonzero primes P of v_P(u,w) log N(P).                       *)

let nf_pheight = define
 `nf_pheight (k:A ring) (u,w) =
        sum (complex_embeddings k) (\g. log(max (norm(g u)) (norm(g w)))) -
        sum {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(nf_pairval k P (u,w) = &0)}
            (\P. real_of_int(nf_pairval k P (u,w)) *
                 log(&(ideal_norm (ring_of_integers k) P)))`;;

(* The logarithmic Weil height of an element of k.                           *)

let nf_height = new_definition
 `nf_height (k:A ring) x = nf_pheight k (x,ring_1 k)`;;

(* Binary forms of degree d with coefficients c 0, ..., c d, and forms of    *)
(* bidegree (d,d) in two pairs of variables, over any ring.                  *)

let ring_binform = define
 `ring_binform (r:A ring) d (c:num->A) (x,z) =
        ring_sum r (0..d)
         (\i. ring_mul r (c i) (ring_mul r (ring_pow r x i)
                                           (ring_pow r z (d - i))))`;;

let ring_bibinform = define
 `ring_bibinform (r:A ring) d (c:num->num->A) (x1,z1,x2,z2) =
        ring_sum r (0..d)
         (\i. ring_sum r (0..d)
               (\j. ring_mul r (c i j)
                     (ring_mul r
                       (ring_mul r (ring_pow r x1 i) (ring_pow r z1 (d - i)))
                       (ring_mul r (ring_pow r x2 j)
                                   (ring_pow r z2 (d - j))))))`;;

(* ------------------------------------------------------------------------- *)
(* The product formula: the norm is the product of the conjugates            *)
(* (NF_EMBEDDINGS_NORM) and NF_PRODUCT_FORMULA.                              *)
(* ------------------------------------------------------------------------- *)

let NFPF_EMBEDDINGS_AGREE = prove
 (`!k:A ring l:B ring g h y.
        field k /\ ring_homomorphism(k,l) g /\ ring_homomorphism(k,l) h /\
        y IN ring_carrier(subfield_generated k {})
        ==> g y = h y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:A->B`; `h:A->B`; `k:A ring`; `l:B ring`; `{}:A->bool`]
    RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_SIMP_TAC[IN_SING;
               NOT_IN_EMPTY] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let NFPF_EMBEDDINGS_DET_NONZERO = prove
 (`!k:A ring n b g (e:num->A->complex).
        field k /\
        free_basis (subfield_generated k {},k) I n b /\
        g IN complex_embeddings k /\
        (!i. i < n ==> e i IN complex_embeddings k) /\
        (!i j. i < n /\ j < n /\ e i = e j ==> i = j)
        ==> ~(ring_det complex_ring {i | i < n} (\i j. e i (b j)) =
              ring_0 complex_ring)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "inj"))))) THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ ~(i = j)
          ==> ?y. y IN ring_carrier k /\
                  ~((e:num->A->complex) i y = e j y)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`; GSYM NOT_FORALL_THM] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(i:num = j)` THEN REWRITE_TAC[] THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier k:A->bool` THEN
    ASM_SIMP_TAC[];
    REMOVE_THEN "inj" (K ALL_TAC)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_EQ_0_ROWS o rand o snd) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; FINITE_NUMSEG_LT;
              CONJUNCT1 COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  X_GEN_TAC `c:num->complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `(q ==> ~p) ==> ~(p /\ q)`) THEN DISCH_TAC THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  MP_TAC(ISPECL [`e:num->A->complex`; `k:A ring`; `complex_ring`;
                 `{i:num | i < n}`; `c:num->complex`]
    RING_HOMOMORPHISMS_INDEPENDENT) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING;
               FINITE_NUMSEG_LT; CONJUNCT1 COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `n:num`; `b:num->A`; `y:A`] BASIS_COORDINATES_EXPAND) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `n:num`; `b:num->A`; `y:A`] BASIS_COORDINATES_IN_CARRIER) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  ABBREV_TAC `q = basis_coordinates (subfield_generated k {},k)
                    (I:A->A) n b y` THEN
  DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum complex_ring {i | i < n}
      (\i. ring_mul complex_ring (c i)
             (ring_sum complex_ring {t | t < n}
                (\t. ring_mul complex_ring (g((q:num->A) t))
                       ((e:num->A->complex) i (b t)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,complex_ring) ((e:num->A->complex) i)`
    (LABEL_TAC "ei") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!t. t < n ==> (q:num->A) t IN ring_carrier k /\
                                (b:num->A) t IN ring_carrier k`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[SUBSET]
          RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
        EXISTS_TAC `{}:A->bool` THEN ASM_SIMP_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "ei" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
    USE_THEN "ei" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `(e:num->A->complex) i`;
                   `g:A->complex`; `(q:num->A) t`] NFPF_EMBEDDINGS_AGREE) THEN
    ASM_SIMP_TAC[];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_MUL_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CONJUNCT1 COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `t:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; CONJUNCT1 COMPLEX_RING_CLAUSES; IN_UNIV]]);;

let NF_EMBEDDINGS_NORM = prove
 (`!k:A ring x g.
        number_field k /\ x IN ring_carrier k /\ g IN complex_embeddings k
        ==> product (complex_embeddings k) (\h. norm(h x)) =
            norm(g(algebra_norm (subfield_generated k {},k) I x))`,
  SIMP_TAC[NUMBER_FIELD_NORM_COMPLEX_EMBEDDINGS; NORM_CPRODUCT;
           FINITE_COMPLEX_EMBEDDINGS]);;

let NFPF_EMBEDDING_NORM_POS = prove
 (`!k:A ring g y.
        field k /\ g IN complex_embeddings k /\
        y IN ring_carrier k /\ ~(y = ring_0 k)
        ==> &0 < norm(g y)`,
  SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_POS]);;

let NFPF_IDEAL_NORM_POS = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> &0 < &(ideal_norm (ring_of_integers k) P)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < (n:num) <=> 1 <= n`] THEN
  MATCH_MP_TAC IDEAL_NORM_POS THEN
  MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]);;

let NFPF_VALUATION_SUM_SUPERSET = prove
 (`!k:A ring x u.
        (!P. P IN u
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(dedekind_valuation (ring_of_integers k,k) I P x = &0)
             ==> P IN u)
        ==> sum {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ~(dedekind_valuation (ring_of_integers k,k) I P x = &0)}
                (\P. real_of_int(dedekind_valuation
                                 (ring_of_integers k,k) I P x) *
                     log(&(ideal_norm (ring_of_integers k) P))) =
            sum u (\P. real_of_int(dedekind_valuation
                                   (ring_of_integers k,k) I P x) *
                       log(&(ideal_norm (ring_of_integers k) P)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u") (LABEL_TAC "s")) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [USE_THEN "s" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> USE_THEN "u"
    (STRIP_ASSUME_TAC o C MATCH_MP th)) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO]);;

let NFPF_PRODUCT_FORMULA_INTEGRAL = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier(ring_of_integers k) /\
        ~(x = ring_0 k)
        ==> sum (complex_embeddings k) (\g. log(norm(g x))) =
            sum {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ~(dedekind_valuation (ring_of_integers k,k) I P x = &0)}
                (\P. real_of_int(dedekind_valuation
                                 (ring_of_integers k,k) I P x) *
                     log(&(ideal_norm (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[SUBSET] (SPEC `k:A ring` RING_OF_INTEGERS_SUBSET))) THEN
  W(MP_TAC o PART_MATCH (rand o rand) LOG_PRODUCT o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; COMPLEX_EMBEDDINGS_NORM_POS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_EMBEDDINGS] THEN
  SUBGOAL_THEN `~(ideal_generated (ring_of_integers k) {x:A} = {ring_0 k})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `x:A`]
      IDEAL_GENERATED_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k) {x:A}`]
    IDEAL_NORM_FACTORIZATION) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_IDEAL_IDEAL_GENERATED;
               RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_QUOTIENT] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
         ideal_generated (ring_of_integers k) {x} SUBSET p} =
    {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(dedekind_valuation (ring_of_integers k,k) I P (x:A) = &0)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers k) (P:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `P = {ring_0 k:A}` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_RING_OF_INTEGERS; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[IDEAL_VALUATION_EQ_0; DEDEKIND_RING_OF_INTEGERS;
                 RING_IDEAL_IDEAL_GENERATED; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] NUMBER_FIELD_VALUATION_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LOG_PRODUCT o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC NFPF_IDEAL_NORM_POS THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_RING_OF_INTEGERS; int_of_num_th;
               GSYM REAL_OF_NUM_POW; LOG_POW; NFPF_IDEAL_NORM_POS]);;

let NF_PRODUCT_FORMULA = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> sum (complex_embeddings k) (\g. log(norm(g x))) =
            sum {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                     ~(dedekind_valuation (ring_of_integers k,k) I P x = &0)}
                (\P. real_of_int(dedekind_valuation
                                 (ring_of_integers k,k) I P x) *
                     log(&(ideal_norm (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] NUMBER_FIELD_INTEGRAL_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `c = ring_of_int k d:A` THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier(ring_of_integers k) /\ c IN ring_carrier k /\
    ~(c = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; RING_OF_INT;
                RING_OF_INT_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN
    ASM_REWRITE_TAC[INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul k c x:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k c x:A`]
    NFPF_PRODUCT_FORMULA_INTEGRAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] NFPF_PRODUCT_FORMULA_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!fc gc fx gx fcx gcx:real.
        fcx = fc + fx /\ gcx = gc + gx
        ==> fc = gc ==> fcx = gcx ==> fx = gx`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_ADD; FINITE_COMPLEX_EMBEDDINGS] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `h:A->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (h:A->complex)`
    (LABEL_TAC "h") THENL
     [UNDISCH_TAC `(h:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "h" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC LOG_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC NFPF_EMBEDDING_NORM_POS THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] NUMBER_FIELD_VALUATION_FINITE) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] NUMBER_FIELD_VALUATION_FINITE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; t;
     `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(dedekind_valuation (ring_of_integers k,k) I P (c:A) = &0)} UNION
      {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(dedekind_valuation (ring_of_integers k,k) I P (x:A) = &0)}`]
     NFPF_VALUATION_SUM_SUPERSET) THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN MATCH_ACCEPT_TAC(TAUT
         `(a /\ b /\ c) \/ (a /\ b /\ d) ==> a /\ b`);
        ALL_TAC] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(dedekind_valuation (ring_of_integers k,k) I P
                     (ring_mul k c x:A) = &0)` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC])
   [`x:A`; `c:A`; `ring_mul k c x:A`] THEN
  ASM_SIMP_TAC[GSYM SUM_ADD; FINITE_UNION] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP (TAUT
   `(a /\ b /\ c) \/ (a /\ b /\ d) ==> a /\ b`)) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; int_add_th; REAL_ADD_RDISTRIB]);;

(* ------------------------------------------------------------------------- *)
(* Supports, scaling, quotients, positivity and the Northcott property.      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Embeddings, valuations of pairs and norms of primes.                      *)
(* ------------------------------------------------------------------------- *)

let NFHT_EMBEDDING = prove
 (`!k:A ring g.
        g IN complex_embeddings k
        ==> g(ring_0 k) = Cx(&0) /\ g(ring_1 k) = Cx(&1) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> g(ring_mul k x y) = g x * g y) /\
            (!n. g(ring_of_num k n) = Cx(&n))`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let h = CONJUNCT1 th in
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 h; MATCH_MP RING_HOMOMORPHISM_1 h;
                MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM h] THEN
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL h]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM]);;

let NFHT_EMBEDDING_EQ_0 = prove
 (`!k:A ring g x.
        field k /\ g IN complex_embeddings k /\ x IN ring_carrier k
        ==> (g x = Cx(&0) <=> x = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x:A`]
    COMPLEX_EMBEDDINGS_NORM_POS) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN CONV_TAC TAUT);;

let NFHT_LOGMAX_SCALE = prove
 (`!k:A ring g c u w.
        field k /\ g IN complex_embeddings k /\
        c IN ring_carrier k /\ u IN ring_carrier k /\ w IN ring_carrier k /\
        ~(c = ring_0 k) /\ ~(u = ring_0 k /\ w = ring_0 k)
        ==> log(max (norm(g(ring_mul k c u))) (norm(g(ring_mul k c w)))) =
            log(norm(g c)) + log(max (norm(g u)) (norm(g w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN `&0 < norm((g:A->complex) c)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_NORM_NZ; NFHT_EMBEDDING_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < max (norm((g:A->complex) u)) (norm(g w))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MAX; COMPLEX_NORM_NZ; NFHT_EMBEDDING_EQ_0] THEN
    ASM_REWRITE_TAC[GSYM DE_MORGAN_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`norm((g:A->complex) c)`;
                 `max (norm((g:A->complex) u)) (norm(g w))`] LOG_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[real_max; REAL_LE_LMUL_EQ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let NFHT_PAIRVAL_SCALE = prove
 (`!k:A ring P c u w.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        c IN ring_carrier k /\ u IN ring_carrier k /\ w IN ring_carrier k /\
        ~(c = ring_0 k) /\ ~(u = ring_0 k /\ w = ring_0 k)
        ==> nf_pairval k P (ring_mul k c u,ring_mul k c w) =
            dedekind_valuation (ring_of_integers k,k) I P c +
            nf_pairval k P (u,w)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `u = ring_0 (k:A ring)` THEN
  ASM_CASES_TAC `w = ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ASM_SIMP_TAC[nf_pairval; INTEGRAL_DOMAIN_MUL_EQ_0; RING_0;
               NUMBER_FIELD_VALUATION_MUL] THEN
  INT_ARITH_TAC);;

let NFHT_PAIRVAL_1 = prove
 (`!k:A ring P x.
        field k
        ==> nf_pairval k P (x,ring_1 k) =
            if x = ring_0 k then &0
            else min (dedekind_valuation (ring_of_integers k,k) I P x) (&0)`,
  SIMP_TAC[nf_pairval; FIELD_NONTRIVIAL; NUMBER_FIELD_VALUATION_1]);;

let NFHT_NORM_POS = prove
 (`!k:A ring P.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> 1 <= ideal_norm (ring_of_integers k) P /\
            &0 <= log(&(ideal_norm (ring_of_integers k) P))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_NORM_POS THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_RESIDUE_FIELD];
    DISCH_TAC THEN MATCH_MP_TAC LOG_POS THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE]]);;

let NFHT_RING_OF_NUM = prove
 (`!k:A ring n.
        number_field k
        ==> ring_of_num k n IN ring_carrier(ring_of_integers k) /\
            (ring_of_num k n = ring_0 k <=> n = 0)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `n:num`] RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
                GEN_REWRITE_RULE I [number_field]) THEN
    REWRITE_TAC[DIVIDES_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Support, supersets and scaling.                                           *)
(* ------------------------------------------------------------------------- *)

let NF_PAIRVAL_FINITE = prove
 (`!k:A ring u w.
        number_field k /\ u IN ring_carrier k /\ w IN ring_carrier k /\
        ~(u = ring_0 k /\ w = ring_0 k)
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\ ~(nf_pairval k P (u,w) = &0)}`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `u = ring_0 (k:A ring)` THEN
  ASM_CASES_TAC `w = ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[nf_pairval] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_FINITE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(dedekind_valuation (ring_of_integers k,k) I P (u:A) = &0)} UNION
    {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(dedekind_valuation (ring_of_integers k,k) I P (w:A) = &0)}` THEN
  ASM_SIMP_TAC[FINITE_UNION; NUMBER_FIELD_VALUATION_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let NF_PHEIGHT_SUPERSET = prove
 (`!k:A ring u w T.
        number_field k /\ u IN ring_carrier k /\ w IN ring_carrier k /\
        ~(u = ring_0 k /\ w = ring_0 k) /\ FINITE T /\
        (!P. P IN T
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(nf_pairval k P (u,w) = &0)
             ==> P IN T)
        ==> nf_pheight k (u,w) =
            sum (complex_embeddings k)
                (\g. log(max (norm(g u)) (norm(g w)))) -
            sum T (\P. real_of_int(nf_pairval k P (u,w)) *
                       log(&(ideal_norm (ring_of_integers k) P)))`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `u:A`; `w:A`; `t:(A->bool)->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[nf_pheight] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pairval k (P:A->bool) (u,w) = &0` SUBST1_TAC THENL
   [UNDISCH_TAC
     `~(prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)}) /\
        ~(nf_pairval k P (u:A,w) = &0))` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO]]);;

let NF_PHEIGHT_SCALE = prove
 (`!k:A ring c u w.
        number_field k /\ c IN ring_carrier k /\ u IN ring_carrier k /\
        w IN ring_carrier k /\ ~(c = ring_0 k) /\
        ~(u = ring_0 k /\ w = ring_0 k)
        ==> nf_pheight k (ring_mul k c u,ring_mul k c w) = nf_pheight k (u,w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `~(ring_mul k c u = ring_0 k /\ ring_mul k c w = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(dedekind_valuation (ring_of_integers k,k) I P (c:A) = &0)} UNION
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(nf_pairval k P (u:A,w) = &0)}` THEN
  SUBGOAL_THEN `FINITE(t:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[FINITE_UNION; NUMBER_FIELD_VALUATION_FINITE;
                 NF_PAIRVAL_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN t
        ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `w:A`; `t:(A->bool)->bool`]
    NF_PHEIGHT_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k c u:A`; `ring_mul k c w:A`;
                 `t:(A->bool)->bool`] NF_PHEIGHT_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(nf_pairval k P (ring_mul k c u,ring_mul k (c:A) w) = &0)` THEN
    ASM_SIMP_TAC[NFHT_PAIRVAL_SCALE] THEN INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings k)
        (\g. log(max (norm(g(ring_mul k c u))) (norm(g(ring_mul k c w))))) =
    sum (complex_embeddings k) (\g. log(norm(g c))) +
    sum (complex_embeddings k)
        (\g. log(max (norm((g:A->complex) u)) (norm(g w))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_ADD; FINITE_COMPLEX_EMBEDDINGS] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NFHT_LOGMAX_SCALE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum t (\P. real_of_int(nf_pairval k P (ring_mul k c u,ring_mul k c w)) *
               log(&(ideal_norm (ring_of_integers k) P))) =
    sum t (\P. real_of_int(dedekind_valuation (ring_of_integers k,k) I P c) *
               log(&(ideal_norm (ring_of_integers k) P))) +
    sum t (\P. real_of_int(nf_pairval k P (u,w)) *
               log(&(ideal_norm (ring_of_integers k) (P:A->bool))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_ADD_RDISTRIB; GSYM int_add_th] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NFHT_PAIRVAL_SCALE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum t (\P. real_of_int(dedekind_valuation (ring_of_integers k,k) I P c) *
               log(&(ideal_norm (ring_of_integers k) P))) =
    sum (complex_embeddings k) (\g. log(norm((g:A->complex) c)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:A`] NF_PRODUCT_FORMULA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET_UNION]; ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `dedekind_valuation (ring_of_integers k,k) I P (c:A) = &0`
      SUBST1_TAC THENL
     [UNDISCH_TAC
       `~(prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)}) /\
          ~(dedekind_valuation (ring_of_integers k,k) I P (c:A) = &0))` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO]];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NF_PHEIGHT_DIV = prove
 (`!k:A ring u w.
        number_field k /\ u IN ring_carrier k /\ w IN ring_carrier k /\
        ~(w = ring_0 k)
        ==> nf_pheight k (u,w) = nf_height k (ring_div k u w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[nf_height] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `ring_div k u w:A`; `ring_1 k:A`]
    NF_PHEIGHT_SCALE) THEN
  ASM_SIMP_TAC[RING_DIV; RING_1; FIELD_NONTRIVIAL; FIELD_DIV_LMUL;
               RING_MUL_RID]);;

let NF_PHEIGHT_INFINITY = prove
 (`!k:A ring u.
        number_field k /\ u IN ring_carrier k /\ ~(u = ring_0 k)
        ==> nf_pheight k (u,ring_0 k) = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `ring_1 k:A`; `ring_0 k:A`]
    NF_PHEIGHT_SCALE) THEN
  ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL; RING_MUL_RID;
               RING_MUL_RZERO] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[nf_pheight; nf_pairval; FIELD_NONTRIVIAL;
               NUMBER_FIELD_VALUATION_1; EMPTY_GSPEC; SUM_CLAUSES] THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN MATCH_MP_TAC SUM_EQ_0 THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING) THEN
  SIMP_TAC[COMPLEX_NORM_CX] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[REAL_ABS_NUM; REAL_ARITH `max (&1) (&0) = &1`; LOG_1]);;

let NF_HEIGHT_POS = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier k ==> &0 <= nf_height k x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[nf_height; nf_pheight] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 <= --b ==> &0 <= a - b`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `g:A->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC LOG_POS THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING) THEN
    SIMP_TAC[COMPLEX_NORM_CX] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[REAL_ABS_NUM] THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM SUM_NEG] THEN MATCH_MP_TAC SUM_POS_LE THEN
    X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ARITH `&0 <= --(a * b) <=> &0 <= --a * b`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[NFHT_NORM_POS] THEN
    REWRITE_TAC[REAL_OF_INT_CLAUSES; GSYM int_le] THEN
    ASM_SIMP_TAC[NFHT_PAIRVAL_1] THEN COND_CASES_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Northcott: the denominator d = prod_P N(P)^(-v_P(x)) of x, with d x in O. *)
(* ------------------------------------------------------------------------- *)

let NFHT_VALUATION_NORM = prove
 (`!k:A ring P Q.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> &(if P = Q then 1 else 0) <=
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_num k (ideal_norm (ring_of_integers k) Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`] NFHT_NORM_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ideal_norm (ring_of_integers k) (Q:A->bool)`]
    NFHT_RING_OF_NUM) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n:num ==> ~(n = 0)`] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `Q:A->bool`]
      IDEAL_NORM_IN_IDEAL) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS_RESIDUE_FIELD] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`;
                   `ring_of_num k (ideal_norm (ring_of_integers k) Q):A`]
      NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`k:A ring`;
                   `ring_of_num k (ideal_norm (ring_of_integers k) Q):A`]
      NUMBER_FIELD_VALUATION_INTEGRAL) THEN
    ASM_SIMP_TAC[RING_OF_NUM]]);;

let NFHT_NPRODUCT_NZ = prove
 (`!k:A ring (e:(A->bool)->num) s.
        number_field k /\ FINITE s /\
        (!Q. Q IN s
             ==> prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}))
        ==> ~(nproduct s (\Q. ideal_norm (ring_of_integers k) Q EXP e Q) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NPRODUCT_EQ_0; EXP_EQ_0; NOT_EXISTS_THM] THEN
  X_GEN_TAC `Q:A->bool` THEN
  ASM_CASES_TAC `(Q:A->bool) IN s` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`] NFHT_NORM_POS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ARITH_TAC);;

let NFHT_VALUATION_NPRODUCT = prove
 (`!k:A ring P (e:(A->bool)->num) s.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        FINITE s /\
        (!Q. Q IN s
             ==> prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}))
        ==> &(if P IN s then e P else 0) <=
            dedekind_valuation (ring_of_integers k,k) I P
             (ring_of_num k
               (nproduct s (\Q. ideal_norm (ring_of_integers k) Q EXP e Q)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e ==> f <=>
                    a /\ b /\ c ==> d ==> e ==> f`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SPEC_TAC(`s:(A->bool)->bool`,`s:(A->bool)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; RING_OF_NUM_1;
                 NUMBER_FIELD_VALUATION_1; INT_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:A->bool`; `s:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:(A->bool)->num`; `s:(A->bool)->bool`]
    NFHT_NPRODUCT_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] NFHT_NORM_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num k (ideal_norm (ring_of_integers k) q) = ring_0 (k:A ring))
    /\ ~(ring_of_num k
          (nproduct s (\Q. ideal_norm (ring_of_integers k) Q EXP e Q)) =
         ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NFHT_RING_OF_NUM; ARITH_RULE `1 <= n:num ==> ~(n = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_pow k (ring_of_num k (ideal_norm (ring_of_integers k) q))
                 (e q) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; RING_OF_NUM_MUL; RING_OF_NUM_EXP] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; RING_POW; RING_OF_NUM;
               NUMBER_FIELD_VALUATION_POW; IN_INSERT] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:A->bool`]
    NFHT_VALUATION_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `P:A->bool = q` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`&((e:(A->bool)->num) q):int`;
                   `dedekind_valuation (ring_of_integers (k:A ring),k) I q
                     (ring_of_num k (ideal_norm (ring_of_integers k) q)) -
                    &1:int`] INT_LE_MUL) THEN
    REWRITE_TAC[INT_POS] THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`&((e:(A->bool)->num) q):int`;
                   `dedekind_valuation (ring_of_integers (k:A ring),k) I P
                     (ring_of_num k (ideal_norm (ring_of_integers k) q))`]
       INT_LE_MUL) THEN
    REWRITE_TAC[INT_POS] THEN INT_ARITH_TAC]);;

let NFHT_DENOMINATOR = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier k
        ==> ?d. ~(d = 0) /\
                ring_mul k (ring_of_num k d) x IN
                ring_carrier(ring_of_integers k) /\
                nf_height k x =
                log(&d) +
                sum (complex_embeddings k) (\g. log(max (norm(g x)) (&1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[nf_height; nf_pheight] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings k)
        (\g. log(max (norm(g x)) (norm(g(ring_1 k))))) =
    sum (complex_embeddings k) (\g. log(max (norm((g:A->complex) x)) (&1)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING) THEN
    SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  ASM_CASES_TAC `x = ring_0 (k:A ring)` THENL
   [EXISTS_TAC `1:num` THEN
    ASM_SIMP_TAC[NFHT_PAIRVAL_1; EMPTY_GSPEC; SUM_CLAUSES; LOG_1; ARITH_EQ;
                 RING_OF_NUM_1; RING_MUL_RZERO; RING_1; REAL_SUB_RZERO;
                 REAL_ADD_LID] THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` RING_0) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(nf_pairval k P (x:A,ring_1 k) = &0)}` THEN
  SUBGOAL_THEN `FINITE(s:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC NF_PAIRVAL_FINITE THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN s
        ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?e:(A->bool)->num. !P. &(e P):int = --(nf_pairval k P (x,ring_1 k))`
  (X_CHOOSE_THEN `e:(A->bool)->num` (LABEL_TAC "e")) THENL
   [EXISTS_TAC `\P. num_of_int(--(nf_pairval k P (x:A,ring_1 k)))` THEN
    GEN_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_SIMP_TAC[NFHT_PAIRVAL_1] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `nproduct s (\Q. ideal_norm (ring_of_integers k) Q EXP
                    (e:(A->bool)->num) Q)` THEN
  MP_TAC(ISPECL [`k:A ring`; `e:(A->bool)->num`; `s:(A->bool)->bool`]
    NFHT_NPRODUCT_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num k (nproduct s (\Q. ideal_norm (ring_of_integers k) Q EXP
                                     e Q)) IN ring_carrier k /\
      ~(ring_of_num k (nproduct s (\Q. ideal_norm (ring_of_integers k) Q EXP
                                       e Q)) = ring_0 (k:A ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_OF_NUM; NFHT_RING_OF_NUM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_mul k (ring_of_num k (nproduct s
         (\Q. ideal_norm (ring_of_integers k) Q EXP e Q))) x:A`]
     NUMBER_FIELD_VALUATION_INTEGRAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `e:(A->bool)->num`;
                   `s:(A->bool)->bool`] NFHT_VALUATION_NPRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(P:A->bool) IN s <=>
      ~(min (dedekind_valuation (ring_of_integers k,k) I P x) (&0) = &0)`
    SUBST1_TAC THENL
     [EXPAND_TAC "s" THEN ASM_SIMP_TAC[IN_ELIM_THM; NFHT_PAIRVAL_1];
      ALL_TAC] THEN
    REMOVE_THEN "e" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_SIMP_TAC[NFHT_PAIRVAL_1] THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN s ==> &0 < &(ideal_norm (ring_of_integers k) (P:A->bool))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> 1 <= n`] THEN
    ASM_SIMP_TAC[NFHT_NORM_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT; GSYM REAL_OF_NUM_POW; LOG_PRODUCT;
               REAL_POW_LT] THEN
  MATCH_MP_TAC(REAL_ARITH `!a b c:real. b = --c ==> a - c = b + a`) THEN
  REWRITE_TAC[GSYM SUM_NEG] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LOG_POW] THEN
  USE_THEN "e" (MP_TAC o AP_TERM `real_of_int` o SPEC `P:A->bool`) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN DISCH_THEN SUBST1_TAC THEN
  REAL_ARITH_TAC);;

let NF_HEIGHT_NORTHCOTT = prove
 (`!k:A ring B.
        number_field k
        ==> FINITE {x | x IN ring_carrier k /\ nf_height k x <= B}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC `exp B` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\p. ring_div k (SND p) (ring_of_num k (FST p)))
          ({n | n <= N} CROSS
           {y | y IN ring_carrier(ring_of_integers k) /\
                !g. g IN complex_embeddings k
                    ==> norm((g:A->complex) y) <= exp B})` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LE;
               RING_OF_INTEGERS_BOUNDED_CONJUGATES_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] NFHT_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`d:num`; `ring_mul k (ring_of_num k d) x:A`] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> &0 <= log(max (norm((g:A->complex) x)) (&1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= sum (complex_embeddings k)
              (\g. log(max (norm((g:A->complex) x)) (&1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 < y /\ log y <= B ==> y <= exp B` (LABEL_TAC "le")
  THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP EXP_LOG) THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num k d IN ring_carrier k /\
                ~(ring_of_num k d = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; NFHT_RING_OF_NUM]; ALL_TAC] THEN
  REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_num k d:A`; `x:A`] RING_MUL_SYM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_MUL_CANCEL THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    TRANS_TAC REAL_LE_TRANS `exp B` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "le" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `nf_height k (x:A) <= B` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `&0 <= sum (complex_embeddings k)
                (\g. log(max (norm((g:A->complex) x)) (&1)))` THEN
    REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING) THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th));
                   CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    TRANS_TAC REAL_LE_TRANS `&d * max (norm((g:A->complex) x)) (&1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "le" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`&d:real`; `max (norm((g:A->complex) x)) (&1)`]
      LOG_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`\g. log(max (norm((g:A->complex) x)) (&1))`;
                   `sum (complex_embeddings k)
                        (\g. log(max (norm((g:A->complex) x)) (&1)))`;
                   `complex_embeddings (k:A ring)`] SUM_POS_BOUND) THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; REAL_LE_REFL] THEN
    DISCH_THEN(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `nf_height k (x:A) <= B` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Heights under maps given by binary forms.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Valuations: sums, pairs, monomials and forms.                             *)
(* ------------------------------------------------------------------------- *)

let NFHB_VALUATION_SUM = prove
 (`!k:A ring P (f:K->A) s m.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        FINITE s /\
        (!i. i IN s
             ==> f i IN ring_carrier k /\
                 (~(f i = ring_0 k)
                  ==> m <= dedekind_valuation (ring_of_integers k,k) I P
                        (f i))) /\
        ~(ring_sum k s f = ring_0 k)
        ==> m <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_sum k s f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(f:K->A) a = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_ADD_LZERO; RING_SUM]; ALL_TAC] THEN
  UNDISCH_TAC `~((f:K->A) a = ring_0 k)
               ==> m <= dedekind_valuation (ring_of_integers k,k) I P
                     (f a)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ring_sum k s (f:K->A) = ring_0 k` THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `(f:K->A) a`;
                 `ring_sum k s (f:K->A)`] NUMBER_FIELD_VALUATION_ADD) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN ASM_INT_ARITH_TAC);;

let NFHB_VALUATION_ADD_GE = prove
 (`!k:A ring P x y m.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        (~(x = ring_0 k) ==> m <=
         dedekind_valuation (ring_of_integers k,k) I P x) /\
        (~(y = ring_0 k) ==> m <=
         dedekind_valuation (ring_of_integers k,k) I P y) /\
        ~(ring_add k x y = ring_0 k)
        ==> m <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_add k x y)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0] THEN
  ASM_CASES_TAC `y:A = ring_0 k` THEN ASM_SIMP_TAC[RING_ADD_RZERO; RING_0] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `y:A`]
    NUMBER_FIELD_VALUATION_ADD) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let NFHB_PAIRVAL_LE = prove
 (`!k:A ring P u w.
        (~(u = ring_0 k)
         ==> nf_pairval k P (u,w) <=
             dedekind_valuation (ring_of_integers k,k) I P u) /\
        (~(w = ring_0 k)
         ==> nf_pairval k P (u,w) <=
             dedekind_valuation (ring_of_integers k,k) I P w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pairval] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let NFHB_PAIRVAL_CASES = prove
 (`!k:A ring P u w.
        ~(u = ring_0 k /\ w = ring_0 k)
        ==> ~(u = ring_0 k) /\
            nf_pairval k P (u,w) =
            dedekind_valuation (ring_of_integers k,k) I P u \/
            ~(w = ring_0 k) /\
            nf_pairval k P (u,w) =
            dedekind_valuation (ring_of_integers k,k) I P w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pairval] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let NFHB_PAIRVAL_GE = prove
 (`!k:A ring P u w m.
        ~(u = ring_0 k /\ w = ring_0 k) /\
        (~(u = ring_0 k) ==> m <=
         dedekind_valuation (ring_of_integers k,k) I P u) /\
        (~(w = ring_0 k) ==> m <=
         dedekind_valuation (ring_of_integers k,k) I P w)
        ==> m <= nf_pairval k P (u,w)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `u:A = ring_0 k` THEN ASM_CASES_TAC `w:A = ring_0 k` THEN
  ASM_REWRITE_TAC[nf_pairval] THEN INT_ARITH_TAC);;

let NFHB_VALUATION_POW_GE = prove
 (`!k:A ring P x n m.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(ring_pow k x n = ring_0 k) /\
        (~(x = ring_0 k) ==> m <=
         dedekind_valuation (ring_of_integers k,k) I P x)
        ==> &n * m <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_pow k x n)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_SIMP_TAC[ring_pow; NUMBER_FIELD_VALUATION_1; NUMBER_FIELD_IMP_FIELD;
                 INT_MUL_LZERO; INT_LE_REFL];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_pow k (ring_0 k:A) n = ring_0 k)` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW] THEN
  MATCH_MP_TAC INT_LE_LMUL THEN ASM_SIMP_TAC[INT_POS]);;

let NFHB_MONO_VALUATION = prove
 (`!k:A ring P x z d i.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(x = ring_0 k /\ z = ring_0 k) /\ i <= d /\
        ~(ring_mul k (ring_pow k x i) (ring_pow k z (d - i)) = ring_0 k)
        ==> &d * nf_pairval k P (x,z) <=
            dedekind_valuation (ring_of_integers k,k) I P
             (ring_mul k (ring_pow k x i) (ring_pow k z (d - i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_pow k x i = ring_0 k) /\ ~(ring_pow k z (d - i) = ring_0 k:A)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(ring_mul k (ring_pow k x i) (ring_pow k z (d - i)) = ring_0 k:A)` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; DE_MORGAN_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; RING_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `i:num`;
                 `nf_pairval k P (x:A,z)`] NFHB_VALUATION_POW_GE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `z:A`; `d - i:num`;
                 `nf_pairval k P (x:A,z)`] NFHB_VALUATION_POW_GE) THEN
  ASM_SIMP_TAC[NFHB_PAIRVAL_LE] THEN
  SUBGOAL_THEN `&d:int = &i + &(d - i)` SUBST1_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    REWRITE_TAC[INT_ADD_RDISTRIB] THEN INT_ARITH_TAC]);;

let NFHB_VALUATION_MUL2_GE = prove
 (`!k:A ring P a m e.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        a IN ring_carrier(ring_of_integers k) /\ m IN ring_carrier k /\
        (~(m = ring_0 k) ==> e <=
         dedekind_valuation (ring_of_integers k,k) I P m) /\
        ~(ring_mul k a m = ring_0 k)
        ==> e <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_mul k a m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_ELEMENT) THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 k) /\ ~(m:A = ring_0 k)` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `~(ring_mul k a m:A = ring_0 k)` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
  UNDISCH_TAC `~(m:A = ring_0 k) ==> e <=
               dedekind_valuation (ring_of_integers k,k) I P m` THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let NFHB_VALUATION_MUL3_GE = prove
 (`!k:A ring P a m1 m2 e1 e2.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        a IN ring_carrier(ring_of_integers k) /\
        m1 IN ring_carrier k /\ m2 IN ring_carrier k /\
        (~(m1 = ring_0 k) ==> e1 <=
         dedekind_valuation (ring_of_integers k,k) I P m1) /\
        (~(m2 = ring_0 k) ==> e2 <=
         dedekind_valuation (ring_of_integers k,k) I P m2) /\
        ~(ring_mul k a (ring_mul k m1 m2) = ring_0 k)
        ==> e1 + e2 <=
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_mul k a (ring_mul k m1 m2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NFHB_VALUATION_MUL2_GE THEN ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
  UNDISCH_TAC `~(m1:A = ring_0 k) ==> e1 <=
               dedekind_valuation (ring_of_integers k,k) I P m1` THEN
  UNDISCH_TAC `~(m2:A = ring_0 k) ==> e2 <=
               dedekind_valuation (ring_of_integers k,k) I P m2` THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let NFHB_BINFORM_VALUATION = prove
 (`!k:A ring P d c x z.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!i. i <= d ==> c i IN ring_carrier(ring_of_integers k)) /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(x = ring_0 k /\ z = ring_0 k) /\
        ~(ring_binform k d c (x,z) = ring_0 k)
        ==> &d * nf_pairval k P (x,z) <=
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_binform k d c (x,z))`,
  REWRITE_TAC[ring_binform] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NFHB_VALUATION_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_INTEGERS_ELEMENT];
    DISCH_TAC] THEN
  MATCH_MP_TAC NFHB_VALUATION_MUL2_GE THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; NFHB_MONO_VALUATION]);;

let NFHB_BIBINFORM_VALUATION = prove
 (`!k:A ring P d c x1 z1 x2 z2.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!i j. i <= d /\ j <= d
               ==> c i j IN ring_carrier(ring_of_integers k)) /\
        x1 IN ring_carrier k /\ z1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ z2 IN ring_carrier k /\
        ~(x1 = ring_0 k /\ z1 = ring_0 k) /\
        ~(x2 = ring_0 k /\ z2 = ring_0 k) /\
        ~(ring_bibinform k d c (x1,z1,x2,z2) = ring_0 k)
        ==> &d * nf_pairval k P (x1,z1) + &d * nf_pairval k P (x2,z2) <=
            dedekind_valuation (ring_of_integers k,k) I P
             (ring_bibinform k d c (x1,z1,x2,z2))`,
  REWRITE_TAC[ring_bibinform] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NFHB_VALUATION_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; RING_SUM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NFHB_VALUATION_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_INTEGERS_ELEMENT];
    DISCH_TAC] THEN
  MATCH_MP_TAC NFHB_VALUATION_MUL3_GE THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; NFHB_MONO_VALUATION]);;

(* ------------------------------------------------------------------------- *)
(* Gauss's lemma for the valuations.                                         *)
(* ------------------------------------------------------------------------- *)

let NFHB_GAUSS_MIXED = prove
 (`!k:A ring P a b c d.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(d = ring_0 k) /\
        (b = ring_0 k \/
         dedekind_valuation (ring_of_integers k,k) I P a <
         dedekind_valuation (ring_of_integers k,k) I P b) /\
        (c = ring_0 k \/
         dedekind_valuation (ring_of_integers k,k) I P d <
         dedekind_valuation (ring_of_integers k,k) I P c)
        ==> ~(ring_add k (ring_mul k a d) (ring_mul k c b) = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P
             (ring_add k (ring_mul k a d) (ring_mul k c b)) =
            dedekind_valuation (ring_of_integers k,k) I P a +
            dedekind_valuation (ring_of_integers k,k) I P d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
     ALL_TAC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_mul k a d:A`;
                 `ring_mul k c b:A`] NF_VALUATION_ADD_DOMINANT) THEN
  (ANTS_TAC THENL
    [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
     ASM_CASES_TAC `b:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
     ASM_CASES_TAC `c:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
     ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN ASM_INT_ARITH_TAC;
     ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL]]));;

let NFHB_DISJ_LT = prove
 (`!p (x:int) y. (~p ==> x <= y) /\ ~(~p /\ x = y) ==> p \/ x < y`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p:bool` THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let NFHB_GAUSS_VALUATION = prove
 (`!k:A ring P a b c d.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        ~(a = ring_0 k /\ b = ring_0 k) /\ ~(c = ring_0 k /\ d = ring_0 k)
        ==> ?w. (w = ring_mul k a c \/
                 w = ring_add k (ring_mul k a d) (ring_mul k c b) \/
                 w = ring_mul k b d) /\
                ~(w = ring_0 k) /\
                dedekind_valuation (ring_of_integers k,k) I P w <=
                nf_pairval k P (a,b) + nf_pairval k P (c,d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`] NFHB_PAIRVAL_LE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A`; `d:A`] NFHB_PAIRVAL_LE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`]
    NFHB_PAIRVAL_CASES) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A`; `d:A`]
    NFHB_PAIRVAL_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`nf_pairval k P (a:A,b)`,`m1:int`) THEN
  SPEC_TAC(`nf_pairval k P (c:A,d)`,`m2:int`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  DISCH_THEN(DISJ_CASES_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THENL
   [EXISTS_TAC `ring_mul k a c:A` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; NUMBER_FIELD_VALUATION_MUL] THEN
    INT_ARITH_TAC;
    ASM_CASES_TAC
     `~(a:A = ring_0 k) /\
      dedekind_valuation (ring_of_integers k,k) I P b =
      dedekind_valuation (ring_of_integers k,k) I P a`
    THENL
     [EXISTS_TAC `ring_mul k a c:A` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; NUMBER_FIELD_VALUATION_MUL] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC
     `~(d:A = ring_0 k) /\
      dedekind_valuation (ring_of_integers k,k) I P c =
      dedekind_valuation (ring_of_integers k,k) I P d`
    THENL
     [EXISTS_TAC `ring_mul k b d:A` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; NUMBER_FIELD_VALUATION_MUL] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_add k (ring_mul k a d) (ring_mul k c b):A` THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A`; `d:A`; `a:A`; `b:A`]
      NFHB_GAUSS_MIXED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NFHB_DISJ_LT THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL; RING_ADD_SYM] THEN INT_ARITH_TAC];
    ASM_CASES_TAC
     `~(b:A = ring_0 k) /\
      dedekind_valuation (ring_of_integers k,k) I P a =
      dedekind_valuation (ring_of_integers k,k) I P b`
    THENL
     [EXISTS_TAC `ring_mul k b d:A` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; NUMBER_FIELD_VALUATION_MUL] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC
     `~(c:A = ring_0 k) /\
      dedekind_valuation (ring_of_integers k,k) I P d =
      dedekind_valuation (ring_of_integers k,k) I P c`
    THENL
     [EXISTS_TAC `ring_mul k a c:A` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; NUMBER_FIELD_VALUATION_MUL] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_add k (ring_mul k a d) (ring_mul k c b):A` THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `d:A`]
      NFHB_GAUSS_MIXED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NFHB_DISJ_LT THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[INT_LE_REFL]];
    EXISTS_TAC `ring_mul k b d:A` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; NUMBER_FIELD_VALUATION_MUL] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Archimedean bounds for forms under a complex embedding.                   *)
(* ------------------------------------------------------------------------- *)

let NFHB_EMBEDDING_HOMOMORPHISM = prove
 (`!k:A ring g.
        g IN complex_embeddings k ==> ring_homomorphism(k,complex_ring) g`,
  SIMP_TAC[complex_embeddings; IN_ELIM_THM]);;

let NFHB_EMBEDDING_CLAUSES = prove
 (`!k:A ring g.
        g IN complex_embeddings k
        ==> (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> g(ring_add k x y) = g x + g y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> g(ring_mul k x y) = g x * g y) /\
            (!x. x IN ring_carrier k ==> g(ring_neg k x) = --(g x)) /\
            (!x n. x IN ring_carrier k ==> g(ring_pow k x n) = g x pow n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP NFHB_EMBEDDING_HOMOMORPHISM) THEN
  DISCH_THEN(fun th -> REWRITE_TAC
   (map (REWRITE_RULE[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW] o
         C MATCH_MP th)
        [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
         RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_POW])));;

let NFHB_EMBEDDING_NORM_POS = prove
 (`!k:A ring g x.
        number_field k /\ g IN complex_embeddings k /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> &0 < norm(g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_NZ] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`]
    COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g:A->complex`; `x:A`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES]);;

let NFHB_EMBEDDING_MAX_POS = prove
 (`!k:A ring g x z.
        number_field k /\ g IN complex_embeddings k /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(x = ring_0 k /\ z = ring_0 k)
        ==> &0 < max (norm(g x)) (norm(g z))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `z:A`]
      NFHB_EMBEDDING_NORM_POS);
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x:A`]
      NFHB_EMBEDDING_NORM_POS)] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NFHB_NORM_RING_SUM = prove
 (`!k:A ring g (f:K->A) b s.
        g IN complex_embeddings k /\ FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier k /\ norm(g(f i)) <= b i)
        ==> norm(g(ring_sum k s f)) <= sum s b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUM o
    MATCH_MP NFHB_EMBEDDING_HOMOMORPHISM) THEN
  DISCH_THEN(MP_TAC o SPECL [`f:K->A`; `s:K->bool`]) THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[o_THM]);;

let NFHB_REAL_MONO = prove
 (`!u w i d.
        &0 <= u /\ &0 <= w /\ i <= d
        ==> u pow i * w pow (d - i) <= max u w pow d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `max u w pow d = max u w pow i * max u w pow (d - i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_POW_LE] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let NFHB_NORM_MONO = prove
 (`!k:A ring g x z i d.
        g IN complex_embeddings k /\
        x IN ring_carrier k /\ z IN ring_carrier k /\ i <= d
        ==> ring_mul k (ring_pow k x i) (ring_pow k z (d - i))
            IN ring_carrier k /\
            norm(g(ring_mul k (ring_pow k x i) (ring_pow k z (d - i)))) <=
            max (norm(g x)) (norm(g z)) pow d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFHB_EMBEDDING_CLAUSES) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
  MATCH_MP_TAC NFHB_REAL_MONO THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

let NFHB_NORM_BINFORM = prove
 (`!k:A ring g d c x z.
        g IN complex_embeddings k /\
        (!i. i <= d ==> c i IN ring_carrier k) /\
        x IN ring_carrier k /\ z IN ring_carrier k
        ==> norm(g(ring_binform k d c (x,z))) <=
            sum(0..d) (\i. norm(g(c i))) * max (norm(g x)) (norm(g z)) pow d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFHB_EMBEDDING_CLAUSES) THEN
  REWRITE_TAC[ring_binform; GSYM SUM_RMUL] THEN
  MATCH_MP_TAC NFHB_NORM_RING_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x:A`; `z:A`; `i:num`; `d:num`]
    NFHB_NORM_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_mul k (ring_pow k x i) (ring_pow k z (d - i)):A`,`m:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

let NFHB_NORM_BIBINFORM = prove
 (`!k:A ring g d c x1 z1 x2 z2.
        g IN complex_embeddings k /\
        (!i j. i <= d /\ j <= d ==> c i j IN ring_carrier k) /\
        x1 IN ring_carrier k /\ z1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ z2 IN ring_carrier k
        ==> norm(g(ring_bibinform k d c (x1,z1,x2,z2))) <=
            sum(0..d) (\i. sum(0..d) (\j. norm(g(c i j)))) *
            max (norm(g x1)) (norm(g z1)) pow d *
            max (norm(g x2)) (norm(g z2)) pow d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFHB_EMBEDDING_CLAUSES) THEN
  REWRITE_TAC[ring_bibinform; GSYM SUM_RMUL] THEN
  MATCH_MP_TAC NFHB_NORM_RING_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; RING_SUM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC NFHB_NORM_RING_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x1:A`; `z1:A`; `i:num`;
                 `d:num`] NFHB_NORM_MONO) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x2:A`; `z2:A`; `j:num`;
                 `d:num`] NFHB_NORM_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_mul k (ring_pow k x1 i) (ring_pow k z1 (d - i)):A`,
           `m1:A`) THEN
  SPEC_TAC(`ring_mul k (ring_pow k x2 j) (ring_pow k z2 (d - j)):A`,
           `m2:A`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Real inequalities for the archimedean places.                             *)
(* ------------------------------------------------------------------------- *)

let NFHB_BINFORM_CARRIER = prove
 (`!r:A ring d c x z. ring_binform r d c (x,z) IN ring_carrier r`,
  REWRITE_TAC[ring_binform; RING_SUM]);;

let NFHB_GAUSS_REAL = prove
 (`!a b c d x.
        &0 <= a /\ &0 <= b /\ &0 <= c /\ &0 <= d /\
        a * d - b * c <= x /\ b * c - a * d <= x
        ==> max a b * max c d <= &2 * max (a * c) (max x (b * d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:real`; `c:real`] REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`b:real`; `d:real`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `a <= b \/ b <= a`) THEN
  DISJ_CASES_TAC(REAL_ARITH `c <= d \/ d <= c`) THEN
  ASM_SIMP_TAC[REAL_ARITH `a <= b ==> max a b = b`;
               REAL_ARITH `b <= a ==> max a b = a`] THENL
   [ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`a:real`; `b:real`; `d:real`] REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`b:real`; `a:real`; `c:real`] REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NFHB_UPPER_REAL = prove
 (`!u w M S S' d.
        &0 < M /\ &0 < max u w /\ &0 <= S /\ &0 <= S' /\
        u <= S * M pow d /\ w <= S' * M pow d
        ==> log(max u w) <= &d * log M + log(&1 + S + S')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < M pow d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + S + S'` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log((&1 + S + S') * M pow d)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LOG_MONO_LE; REAL_LT_MUL] THEN
    MP_TAC(ISPECL [`S:real`; `M pow d`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`S':real`; `M pow d`] REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[LOG_MUL; LOG_POW] THEN REAL_ARITH_TAC]);;

let NFHB_LOWER_REAL = prove
 (`!a b u w Rn S1 S2 d e.
        &0 <= a /\ &0 <= b /\ &0 < max a b /\ &0 < max u w /\
        &0 < Rn /\ &0 <= S1 /\ &0 <= S2 /\
        Rn * a pow (d + e) <= S1 * max a b pow e * max u w /\
        Rn * b pow (d + e) <= S2 * max a b pow e * max u w
        ==> &d * log(max a b) + log Rn <=
            log(max u w) + log(&1 + S1 + S2)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = max a b` THEN ABBREV_TAC `N = max u w` THEN
  SUBGOAL_THEN `&0 < M pow e /\ &0 < M pow d` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + S1 + S2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Rn * M pow d <= (&1 + S1 + S2) * N` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Rn * M pow d`; `(&1 + S1 + S2) * N`; `M pow e`]
      REAL_LE_RMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_POW_ADD] THEN
    MP_TAC(ISPECL [`N:real`; `M pow e`] REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S1:real`; `N * M pow e`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`S2:real`; `N * M pow e`] REAL_LE_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `M:real = a \/ M = b` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [EXPAND_TAC "M" THEN REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(Rn * M pow d) <= log((&1 + S1 + S2) * N)` MP_TAC THENL
   [ASM_SIMP_TAC[LOG_MONO_LE; REAL_LT_MUL];
    ASM_SIMP_TAC[LOG_MUL; LOG_POW] THEN REAL_ARITH_TAC]);;

let NFHB_KUMMER_REAL = prove
 (`!t a3 b3 a4 b4 X M1 M2 S0 S1 S2 d.
        &0 < t /\ &0 <= a3 /\ &0 <= b3 /\ &0 <= a4 /\ &0 <= b4 /\
        &0 < max a3 b3 /\ &0 < max a4 b4 /\ &0 < M1 /\ &0 < M2 /\
        &0 <= S0 /\ &0 <= S1 /\ &0 <= S2 /\
        a3 * b4 - b3 * a4 <= X /\ b3 * a4 - a3 * b4 <= X /\
        t * (a3 * a4) <= S2 * M1 pow d * M2 pow d /\
        t * X <= S1 * M1 pow d * M2 pow d /\
        t * (b3 * b4) <= S0 * M1 pow d * M2 pow d
        ==> log t + log(max a3 b3) + log(max a4 b4) <=
            &d * log M1 + &d * log M2 + log(&2 * (&1 + (S0 + S1 + S2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a3:real`; `b3:real`; `a4:real`; `b4:real`; `X:real`]
    NFHB_GAUSS_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < M1 pow d /\ &0 < M2 pow d` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * (&1 + (S0 + S1 + S2))` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= M1 pow d * M2 pow d /\ &0 <= S0 * M1 pow d * M2 pow d /\
    &0 <= S1 * M1 pow d * M2 pow d /\ &0 <= S2 * M1 pow d * M2 pow d`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `t * max a3 b3 * max a4 b4 <=
    (&2 * (&1 + (S0 + S1 + S2))) * M1 pow d * M2 pow d`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `t * &2 * max (a3 * a4) (max X (b3 * b4))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `max (a3 * a4) (max X (b3 * b4)) = a3 * a4 \/
      max (a3 * a4) (max X (b3 * b4)) = X \/
      max (a3 * a4) (max X (b3 * b4)) = b3 * b4`
    (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
     [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(t * max a3 b3 * max a4 b4) <=
    log((&2 * (&1 + (S0 + S1 + S2))) * M1 pow d * M2 pow d)`
  MP_TAC THENL
   [ASM_SIMP_TAC[LOG_MONO_LE; REAL_LT_MUL];
    ASM_SIMP_TAC[LOG_MUL; LOG_POW; REAL_LT_MUL] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The local inequalities at the primes and at the embeddings.               *)
(* ------------------------------------------------------------------------- *)

let NFHB_LOG_NORM_POS = prove
 (`!k:A ring P.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> &0 <= log(&(ideal_norm (ring_of_integers k) P))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_POS THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC IDEAL_NORM_POS THEN
  MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]);;

let NFHB_VALUATION_MUL_GE = prove
 (`!k:A ring P a b m1 m2.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        (~(a = ring_0 k) ==> m1 <=
         dedekind_valuation (ring_of_integers k,k) I P a) /\
        (~(b = ring_0 k) ==> m2 <=
         dedekind_valuation (ring_of_integers k,k) I P b) /\
        ~(ring_mul k a b = ring_0 k)
        ==> m1 + m2 <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_mul k a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 k) /\ ~(b:A = ring_0 k)` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `~(ring_mul k a b:A = ring_0 k)` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
  UNDISCH_TAC `~(a:A = ring_0 k) ==> m1 <=
               dedekind_valuation (ring_of_integers k,k) I P a` THEN
  UNDISCH_TAC `~(b:A = ring_0 k) ==> m2 <=
               dedekind_valuation (ring_of_integers k,k) I P b` THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let NFHB_UPPER_NONARCH = prove
 (`!k:A ring P d c c' x z.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!i. i <= d ==> c i IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= d ==> c' i IN ring_carrier(ring_of_integers k)) /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(x = ring_0 k /\ z = ring_0 k) /\
        ~(ring_binform k d c (x,z) = ring_0 k /\
          ring_binform k d c' (x,z) = ring_0 k)
        ==> &d * nf_pairval k P (x,z) <=
            nf_pairval k P (ring_binform k d c (x,z),
                            ring_binform k d c' (x,z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NFHB_PAIRVAL_GE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NFHB_BINFORM_VALUATION THEN ASM_REWRITE_TAC[]);;

let NFHB_LOWER_VAL_ONE = prove
 (`!k:A ring P d e c c' ga gb R x z y.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!i. i <= e ==> ga i IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= e ==> gb i IN ring_carrier(ring_of_integers k)) /\
        R IN ring_carrier k /\ ~(R = ring_0 k) /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(x = ring_0 k /\ z = ring_0 k) /\
        ~(ring_binform k d c (x,z) = ring_0 k /\
          ring_binform k d c' (x,z) = ring_0 k) /\
        y IN ring_carrier k /\ ~(y = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P y =
        nf_pairval k P (x,z) /\
        ring_add k
         (ring_mul k (ring_binform k e ga (x,z))
                     (ring_binform k d c (x,z)))
         (ring_mul k (ring_binform k e gb (x,z))
                     (ring_binform k d c' (x,z))) =
        ring_mul k R (ring_pow k y (d + e))
        ==> nf_pairval k P (ring_binform k d c (x,z),
                            ring_binform k d c' (x,z)) <=
            dedekind_valuation (ring_of_integers k,k) I P R + &d *
            nf_pairval k P (x,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul k R (ring_pow k y (d + e)) = ring_0 k:A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                 RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers k,k) I P
    (ring_mul k R (ring_pow k y (d + e))) =
    dedekind_valuation (ring_of_integers k,k) I P R + (&d + &e) *
    nf_pairval k P (x:A,z)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW;
                 RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; INT_OF_NUM_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`;
    `ring_mul k (ring_binform k e ga (x,z)) (ring_binform k d c (x:A,z))`;
    `ring_mul k (ring_binform k e gb (x,z)) (ring_binform k d c' (x:A,z))`;
    `&e * nf_pairval k P (x:A,z) +
     nf_pairval k P (ring_binform k d c (x,z),ring_binform k d c' (x:A,z))`]
   NFHB_VALUATION_ADD_GE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; NFHB_BINFORM_CARRIER] THEN CONJ_TAC THEN
    DISCH_TAC THEN MATCH_MP_TAC NFHB_VALUATION_MUL_GE THEN
    ASM_SIMP_TAC[NFHB_BINFORM_CARRIER; NFHB_PAIRVAL_LE;
                 NFHB_BINFORM_VALUATION];
    INT_ARITH_TAC]);;

let NFHB_LOWER_NONARCH = prove
 (`!k:A ring P d e c c' g1 g2 g3 g4 R x z.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!i. i <= e ==> g1 i IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= e ==> g2 i IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= e ==> g3 i IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= e ==> g4 i IN ring_carrier(ring_of_integers k)) /\
        R IN ring_carrier k /\ ~(R = ring_0 k) /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(x = ring_0 k /\ z = ring_0 k) /\
        ~(ring_binform k d c (x,z) = ring_0 k /\
          ring_binform k d c' (x,z) = ring_0 k) /\
        ring_add k
         (ring_mul k (ring_binform k e g1 (x,z))
                     (ring_binform k d c (x,z)))
         (ring_mul k (ring_binform k e g2 (x,z))
                     (ring_binform k d c' (x,z))) =
        ring_mul k R (ring_pow k z (d + e)) /\
        ring_add k
         (ring_mul k (ring_binform k e g3 (x,z))
                     (ring_binform k d c (x,z)))
         (ring_mul k (ring_binform k e g4 (x,z))
                     (ring_binform k d c' (x,z))) =
        ring_mul k R (ring_pow k x (d + e))
        ==> nf_pairval k P (ring_binform k d c (x,z),
                            ring_binform k d c' (x,z)) <=
            dedekind_valuation (ring_of_integers k,k) I P R + &d *
            nf_pairval k P (x,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `z:A`]
    NFHB_PAIRVAL_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NFHB_LOWER_VAL_ONE THENL
   [MAP_EVERY EXISTS_TAC [`e:num`; `g3:num->A`; `g4:num->A`; `x:A`];
    MAP_EVERY EXISTS_TAC [`e:num`; `g1:num->A`; `g2:num->A`; `z:A`]] THEN
  ASM_REWRITE_TAC[]);;

let NFHB_KUMMER_NONARCH = prove
 (`!k:A ring P d c0 c1 c2 x1 z1 x2 z2 x3 z3 x4 z4 t.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!i j. i <= d /\ j <= d
               ==> c0 i j IN ring_carrier(ring_of_integers k)) /\
        (!i j. i <= d /\ j <= d
               ==> c1 i j IN ring_carrier(ring_of_integers k)) /\
        (!i j. i <= d /\ j <= d
               ==> c2 i j IN ring_carrier(ring_of_integers k)) /\
        x1 IN ring_carrier k /\ z1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ z2 IN ring_carrier k /\
        x3 IN ring_carrier k /\ z3 IN ring_carrier k /\
        x4 IN ring_carrier k /\ z4 IN ring_carrier k /\
        t IN ring_carrier k /\ ~(t = ring_0 k) /\
        ~(x1 = ring_0 k /\ z1 = ring_0 k) /\
        ~(x2 = ring_0 k /\ z2 = ring_0 k) /\
        ~(x3 = ring_0 k /\ z3 = ring_0 k) /\
        ~(x4 = ring_0 k /\ z4 = ring_0 k) /\
        ring_bibinform k d c0 (x1,z1,x2,z2) =
        ring_mul k t (ring_mul k z3 z4) /\
        ring_bibinform k d c1 (x1,z1,x2,z2) =
        ring_neg k (ring_mul k t (ring_add k (ring_mul k x3 z4)
                                            (ring_mul k x4 z3))) /\
        ring_bibinform k d c2 (x1,z1,x2,z2) =
        ring_mul k t (ring_mul k x3 x4)
        ==> &d * nf_pairval k P (x1,z1) + &d * nf_pairval k P (x2,z2) <=
            dedekind_valuation (ring_of_integers k,k) I P t +
            nf_pairval k P (x3,z3) + nf_pairval k P (x4,z4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x3:A`; `z3:A`; `x4:A`; `z4:A`]
    NFHB_GAUSS_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A`
   (CONJUNCTS_THEN2 (LABEL_TAC "wcases") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "wcases" (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul k t w:A = ring_0 k) /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_mul k t w) =
    dedekind_valuation (ring_of_integers k,k) I P t +
    dedekind_valuation (ring_of_integers k,k) I P w`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; NUMBER_FIELD_VALUATION_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "wcases" (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:num`; `c2:num->num->A`;
                   `x1:A`; `z1:A`; `x2:A`; `z2:A`]
      NFHB_BIBINFORM_VALUATION);
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:num`; `c1:num->num->A`;
                   `x1:A`; `z1:A`; `x2:A`; `z2:A`]
      NFHB_BIBINFORM_VALUATION);
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:num`; `c0:num->num->A`;
                   `x1:A`; `z1:A`; `x2:A`; `z2:A`]
      NFHB_BIBINFORM_VALUATION)] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; NUMBER_FIELD_VALUATION_NEG; RING_MUL] THEN
  ASM_INT_ARITH_TAC);;

let NFHB_UPPER_ARCH = prove
 (`!k:A ring g d c c' x z.
        number_field k /\ g IN complex_embeddings k /\
        (!i. i <= d ==> c i IN ring_carrier k) /\
        (!i. i <= d ==> c' i IN ring_carrier k) /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(x = ring_0 k /\ z = ring_0 k) /\
        ~(ring_binform k d c (x,z) = ring_0 k /\
          ring_binform k d c' (x,z) = ring_0 k)
        ==> log(max (norm(g(ring_binform k d c (x,z))))
                    (norm(g(ring_binform k d c' (x,z))))) <=
            &d * log(max (norm(g x)) (norm(g z))) +
            log(&1 + sum(0..d) (\i. norm(g(c i))) +
                     sum(0..d) (\i. norm(g(c' i))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NFHB_UPPER_REAL THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x:A`; `z:A`]
    NFHB_EMBEDDING_MAX_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `ring_binform k d c (x:A,z)`;
                 `ring_binform k d c' (x:A,z)`] NFHB_EMBEDDING_MAX_POS) THEN
  ASM_SIMP_TAC[NFHB_BINFORM_CARRIER; NFHB_NORM_BINFORM; SUM_POS_LE_NUMSEG;
               NORM_POS_LE]);;

let NFHB_LOWER_NORM_ONE = prove
 (`!k:A ring g d e c c' ga gb R x z y.
        g IN complex_embeddings k /\
        (!i. i <= e ==> ga i IN ring_carrier k) /\
        (!i. i <= e ==> gb i IN ring_carrier k) /\
        R IN ring_carrier k /\ x IN ring_carrier k /\ z IN ring_carrier k /\
        y IN ring_carrier k /\
        ring_add k
         (ring_mul k (ring_binform k e ga (x,z))
                     (ring_binform k d c (x,z)))
         (ring_mul k (ring_binform k e gb (x,z))
                     (ring_binform k d c' (x,z))) =
        ring_mul k R (ring_pow k y (d + e))
        ==> norm(g R) * norm(g y) pow (d + e) <=
            (sum(0..e) (\i. norm(g(ga i))) + sum(0..e) (\i. norm(g(gb i)))) *
            max (norm(g x)) (norm(g z)) pow e *
            max (norm(g(ring_binform k d c (x,z))))
                (norm(g(ring_binform k d c' (x,z))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFHB_EMBEDDING_CLAUSES) THEN
  SUBGOAL_THEN
   `norm((g:A->complex) R) * norm(g y) pow (d + e) =
    norm(g(ring_mul k R (ring_pow k y (d + e))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_MUL; NFHB_BINFORM_CARRIER] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm((g:A->complex)(ring_binform k e ga (x,z))) *
    norm(g(ring_binform k d c (x,z))) +
    norm(g(ring_binform k e gb (x,z))) *
    norm(g(ring_binform k d c' (x,z)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_MUL; NORM_TRIANGLE]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; NFHB_NORM_BINFORM; REAL_LE_MAX; REAL_LE_REFL]);;

let NFHB_LOWER_ARCH = prove
 (`!k:A ring g d e c c' g1 g2 g3 g4 R x z.
        number_field k /\ g IN complex_embeddings k /\
        (!i. i <= e ==> g1 i IN ring_carrier k) /\
        (!i. i <= e ==> g2 i IN ring_carrier k) /\
        (!i. i <= e ==> g3 i IN ring_carrier k) /\
        (!i. i <= e ==> g4 i IN ring_carrier k) /\
        R IN ring_carrier k /\ ~(R = ring_0 k) /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(x = ring_0 k /\ z = ring_0 k) /\
        ~(ring_binform k d c (x,z) = ring_0 k /\
          ring_binform k d c' (x,z) = ring_0 k) /\
        ring_add k
         (ring_mul k (ring_binform k e g1 (x,z))
                     (ring_binform k d c (x,z)))
         (ring_mul k (ring_binform k e g2 (x,z))
                     (ring_binform k d c' (x,z))) =
        ring_mul k R (ring_pow k z (d + e)) /\
        ring_add k
         (ring_mul k (ring_binform k e g3 (x,z))
                     (ring_binform k d c (x,z)))
         (ring_mul k (ring_binform k e g4 (x,z))
                     (ring_binform k d c' (x,z))) =
        ring_mul k R (ring_pow k x (d + e))
        ==> &d * log(max (norm(g x)) (norm(g z))) + log(norm(g R)) <=
            log(max (norm(g(ring_binform k d c (x,z))))
                    (norm(g(ring_binform k d c' (x,z))))) +
            log(&1 + (sum(0..e) (\i. norm(g(g3 i))) +
                      sum(0..e) (\i. norm(g(g4 i)))) +
                     (sum(0..e) (\i. norm(g(g1 i))) +
                      sum(0..e) (\i. norm(g(g2 i)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NFHB_LOWER_REAL THEN
  EXISTS_TAC `e:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x:A`; `z:A`]
    NFHB_EMBEDDING_MAX_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `ring_binform k d c (x:A,z)`;
                 `ring_binform k d c' (x:A,z)`] NFHB_EMBEDDING_MAX_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `R:A`]
    NFHB_EMBEDDING_NORM_POS) THEN
  ASM_SIMP_TAC[NORM_POS_LE; NFHB_BINFORM_CARRIER; REAL_LE_ADD;
               SUM_POS_LE_NUMSEG] THEN
  REPEAT DISCH_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC NFHB_LOWER_NORM_ONE THEN ASM_REWRITE_TAC[]);;

let NFHB_NORM_GAUSS_SIDE = prove
 (`!a b c d:complex.
        norm a * norm d - norm b * norm c <= norm(a * d + c * b) /\
        norm b * norm c - norm a * norm d <= norm(a * d + c * b)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a * d:complex`; `c * b:complex`]
   (NORM_ARITH `!p q:complex. norm p - norm q <= norm(p + q) /\
                              norm q - norm p <= norm(p + q)`)) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN REAL_ARITH_TAC);;

let NFHB_KUMMER_ARCH = prove
 (`!k:A ring g d c0 c1 c2 x1 z1 x2 z2 x3 z3 x4 z4 t.
        number_field k /\ g IN complex_embeddings k /\
        (!i j. i <= d /\ j <= d ==> c0 i j IN ring_carrier k) /\
        (!i j. i <= d /\ j <= d ==> c1 i j IN ring_carrier k) /\
        (!i j. i <= d /\ j <= d ==> c2 i j IN ring_carrier k) /\
        x1 IN ring_carrier k /\ z1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ z2 IN ring_carrier k /\
        x3 IN ring_carrier k /\ z3 IN ring_carrier k /\
        x4 IN ring_carrier k /\ z4 IN ring_carrier k /\
        t IN ring_carrier k /\ ~(t = ring_0 k) /\
        ~(x1 = ring_0 k /\ z1 = ring_0 k) /\
        ~(x2 = ring_0 k /\ z2 = ring_0 k) /\
        ~(x3 = ring_0 k /\ z3 = ring_0 k) /\
        ~(x4 = ring_0 k /\ z4 = ring_0 k) /\
        ring_bibinform k d c0 (x1,z1,x2,z2) =
        ring_mul k t (ring_mul k z3 z4) /\
        ring_bibinform k d c1 (x1,z1,x2,z2) =
        ring_neg k (ring_mul k t (ring_add k (ring_mul k x3 z4)
                                            (ring_mul k x4 z3))) /\
        ring_bibinform k d c2 (x1,z1,x2,z2) =
        ring_mul k t (ring_mul k x3 x4)
        ==> log(norm(g t)) + log(max (norm(g x3)) (norm(g z3))) +
            log(max (norm(g x4)) (norm(g z4))) <=
            &d * log(max (norm(g x1)) (norm(g z1))) +
            &d * log(max (norm(g x2)) (norm(g z2))) +
            log(&2 *
                (&1 + (sum(0..d) (\i. sum(0..d) (\j. norm(g(c0 i j)))) +
                       sum(0..d) (\i. sum(0..d) (\j. norm(g(c1 i j)))) +
                       sum(0..d) (\i. sum(0..d) (\j. norm(g(c2 i j)))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFHB_EMBEDDING_CLAUSES) THEN
  SUBGOAL_THEN
   `ring_mul k (x3:A) z4 IN ring_carrier k /\
    ring_mul k (x4:A) z3 IN ring_carrier k /\
    ring_mul k (x3:A) x4 IN ring_carrier k /\
    ring_mul k (z3:A) z4 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (x3:A) z4) (ring_mul k x4 z3) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (t:A) (ring_add k (ring_mul k x3 z4) (ring_mul k x4 z3)) IN
    ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `d:num`; `c0:num->num->A`;
                 `x1:A`; `z1:A`; `x2:A`; `z2:A`] NFHB_NORM_BIBINFORM) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `d:num`; `c1:num->num->A`;
                 `x1:A`; `z1:A`; `x2:A`; `z2:A`] NFHB_NORM_BIBINFORM) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `d:num`; `c2:num->num->A`;
                 `x1:A`; `z1:A`; `x2:A`; `z2:A`] NFHB_NORM_BIBINFORM) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NEG] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC NFHB_KUMMER_REAL THEN
  EXISTS_TAC `norm((g:A->complex) x3 * g z4 + g x4 * g z3)` THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x1:A`; `z1:A`]
    NFHB_EMBEDDING_MAX_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x2:A`; `z2:A`]
    NFHB_EMBEDDING_MAX_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x3:A`; `z3:A`]
    NFHB_EMBEDDING_MAX_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x4:A`; `z4:A`]
    NFHB_EMBEDDING_MAX_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `t:A`]
    NFHB_EMBEDDING_NORM_POS) THEN
  ASM_SIMP_TAC[NORM_POS_LE; SUM_POS_LE_NUMSEG; NFHB_NORM_GAUSS_SIDE]);;

(* ------------------------------------------------------------------------- *)
(* Summing the local inequalities.                                           *)
(* ------------------------------------------------------------------------- *)

let NFHB_ASSEMBLE_UPPER = prove
 (`!s t (a0:K->real) a1 b (n0:L->real) n1 l d.
        FINITE s /\ FINITE t /\
        (!g. g IN s ==> a1 g <= d * a0 g + b g) /\
        (!P. P IN t ==> &0 <= l P /\ d * n0 P <= n1 P)
        ==> sum s a1 - sum t (\P. n1 P * l P) <=
            d * (sum s a0 - sum t (\P. n0 P * l P)) + sum s b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `a1 <= d * a0 + b /\ d * n0 <= n1
    ==> a1 - n1 <= d * (a0 - n0) + b`) THEN
  ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[]]);;

let NFHB_ASSEMBLE_LOWER = prove
 (`!s t (a0:K->real) a1 r b (n0:L->real) n1 e l d.
        FINITE s /\ FINITE t /\
        (!g. g IN s ==> d * a0 g + r g <= a1 g + b g) /\
        (!P. P IN t ==> &0 <= l P /\ n1 P <= e P + d * n0 P)
        ==> d * (sum s a0 - sum t (\P. n0 P * l P)) -
            (sum s b - sum s r + sum t (\P. e P * l P)) <=
            sum s a1 - sum t (\P. n1 P * l P)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `d * a0 + r <= a1 + b /\ n1 <= e + d * n0
    ==> d * (a0 - n0) - (b - r + e) <= a1 - n1`) THEN
  ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_MUL_ASSOC; GSYM REAL_ADD_RDISTRIB] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[]]);;

let NFHB_ASSEMBLE_KUMMER = prove
 (`!s t (a1:K->real) a2 a3 a4 r b (n1:L->real) n2 n3 n4 e l d.
        FINITE s /\ FINITE t /\
        (!g. g IN s ==> r g + a3 g + a4 g <= d * a1 g + d * a2 g + b g) /\
        (!P. P IN t
             ==> &0 <= l P /\ d * n1 P + d * n2 P <= e P + n3 P + n4 P) /\
        sum s r = sum t (\P. e P * l P)
        ==> (sum s a3 - sum t (\P. n3 P * l P)) +
            (sum s a4 - sum t (\P. n4 P * l P)) <=
            d * (sum s a1 - sum t (\P. n1 P * l P)) +
            d * (sum s a2 - sum t (\P. n2 P * l P)) + sum s b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a1 a2 a3 a4 b d n1 n2 n3 n4 r.
        r + a3 + a4 <= d * a1 + d * a2 + b /\
        d * n1 + d * n2 <= r + n3 + n4
        ==> (a3 - n3) + (a4 - n4) <= d * (a1 - n1) + d * (a2 - n2) + b`) THEN
  EXISTS_TAC `sum s (r:K->real)` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_MUL_ASSOC; GSYM REAL_ADD_RDISTRIB] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[]]);;

let NFHB_NOT_BOTH_ZERO = prove
 (`!k:A ring R x z n a1 a2 a3 a4 u w.
        integral_domain k /\
        R IN ring_carrier k /\ ~(R = ring_0 k) /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        ~(x = ring_0 k /\ z = ring_0 k) /\
        ring_add k (ring_mul k a1 u) (ring_mul k a2 w) =
        ring_mul k R (ring_pow k z n) /\
        ring_add k (ring_mul k a3 u) (ring_mul k a4 w) =
        ring_mul k R (ring_pow k x n)
        ==> ~(u = ring_0 k /\ w = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k R (ring_pow k z n) = ring_0 k:A /\
    ring_mul k R (ring_pow k x n) = ring_0 k`
  MP_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_add k (ring_mul k a1 u) (ring_mul k a2 w):A`;
      TRANS_TAC EQ_TRANS
       `ring_add k (ring_mul k a3 u) (ring_mul k a4 w):A`] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM(MATCH_ACCEPT_TAC o SYM)) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  UNDISCH_TAC `~(x:A = ring_0 k /\ z = ring_0 k)` THEN
  UNDISCH_TAC `~(R:A = ring_0 k)` THEN
  MP_TAC(ISPECL [`k:A ring`; `R:A`; `ring_pow k x n:A`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `R:A`; `ring_pow k z n:A`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `n:num`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `n:num`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ASM_SIMP_TAC[RING_POW] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The three height inequalities.                                            *)
(* ------------------------------------------------------------------------- *)

let NF_BINFORM_UPPER = prove
 (`!k:A ring d c c'.
        number_field k /\
        (!i. i <= d ==> c i IN ring_carrier(ring_of_integers k) /\
                        c' i IN ring_carrier(ring_of_integers k))
        ==> ?C. !x z. x IN ring_carrier k /\ z IN ring_carrier k /\
                      ~(x = ring_0 k /\ z = ring_0 k) /\
                      ~(ring_binform k d c (x,z) = ring_0 k /\
                        ring_binform k d c' (x,z) = ring_0 k)
                      ==> nf_pheight k (ring_binform k d c (x,z),
                                        ring_binform k d c' (x,z)) <=
                          &d * nf_pheight k (x,z) + C`,
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
              FORALL_AND_THM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. i <= d ==> (c:num->A) i IN ring_carrier k) /\
    (!i. i <= d ==> (c':num->A) i IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `sum (complex_embeddings k)
        (\g. log(&1 + sum(0..d) (\i. norm((g:A->complex)(c i))) +
                     sum(0..d) (\i. norm(g(c' i)))))` THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `ps = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(nf_pairval k P (x:A,z) = &0)} UNION
         {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(nf_pairval k P (ring_binform k d c (x:A,z),
                                ring_binform k d c' (x,z)) = &0)}` THEN
  SUBGOAL_THEN `FINITE(ps:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
    MATCH_MP_TAC NF_PAIRVAL_FINITE THEN
    ASM_REWRITE_TAC[NFHB_BINFORM_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ps
        ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A})`
  (LABEL_TAC "psp") THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `z:A`; `ps:(A->bool)->bool`]
    NF_PHEIGHT_SUPERSET) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_binform k d c (x:A,z)`;
                 `ring_binform k d c' (x:A,z)`; `ps:(A->bool)->bool`]
    NF_PHEIGHT_SUPERSET) THEN
  ASM_REWRITE_TAC[NFHB_BINFORM_CARRIER] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NFHB_ASSEMBLE_UPPER THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC NFHB_UPPER_ARCH THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      USE_THEN "psp" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_SIMP_TAC[NFHB_LOG_NORM_POS] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:num`; `c:num->A`;
                   `c':num->A`; `x:A`; `z:A`] NFHB_UPPER_NONARCH) THEN
    ASM_REWRITE_TAC[int_le; int_mul_th; int_of_num_th]]);;

let NF_BINFORM_LOWER = prove
 (`!k:A ring d e c c' g1 g2 g3 g4 R.
        number_field k /\
        (!i. i <= d ==> c i IN ring_carrier(ring_of_integers k) /\
                        c' i IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= e ==> g1 i IN ring_carrier(ring_of_integers k) /\
                        g2 i IN ring_carrier(ring_of_integers k) /\
                        g3 i IN ring_carrier(ring_of_integers k) /\
                        g4 i IN ring_carrier(ring_of_integers k)) /\
        R IN ring_carrier(ring_of_integers k) /\ ~(R = ring_0 k) /\
        (!x z. x IN ring_carrier k /\ z IN ring_carrier k
               ==> ring_add k
                    (ring_mul k (ring_binform k e g1 (x,z))
                                (ring_binform k d c (x,z)))
                    (ring_mul k (ring_binform k e g2 (x,z))
                                (ring_binform k d c' (x,z))) =
                   ring_mul k R (ring_pow k z (d + e)) /\
                   ring_add k
                    (ring_mul k (ring_binform k e g3 (x,z))
                                (ring_binform k d c (x,z)))
                    (ring_mul k (ring_binform k e g4 (x,z))
                                (ring_binform k d c' (x,z))) =
                   ring_mul k R (ring_pow k x (d + e)))
        ==> ?C. !x z. x IN ring_carrier k /\ z IN ring_carrier k /\
                      ~(x = ring_0 k /\ z = ring_0 k)
                      ==> &d * nf_pheight k (x,z) - C <=
                          nf_pheight k (ring_binform k d c (x,z),
                                        ring_binform k d c' (x,z))`,
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
              FORALL_AND_THM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(R:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i <= d ==> (c:num->A) i IN ring_carrier k) /\
    (!i. i <= d ==> (c':num->A) i IN ring_carrier k) /\
    (!i. i <= e ==> (g1:num->A) i IN ring_carrier k) /\
    (!i. i <= e ==> (g2:num->A) i IN ring_carrier k) /\
    (!i. i <= e ==> (g3:num->A) i IN ring_carrier k) /\
    (!i. i <= e ==> (g4:num->A) i IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `sum (complex_embeddings k)
     (\g. log(&1 + (sum(0..e) (\i. norm((g:A->complex)(g3 i))) +
                    sum(0..e) (\i. norm(g(g4 i)))) +
                   (sum(0..e) (\i. norm(g(g1 i))) +
                    sum(0..e) (\i. norm(g(g2 i)))))) -
    sum (complex_embeddings k) (\g. log(norm((g:A->complex) R))) +
    sum {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(dedekind_valuation (ring_of_integers k,k) I P (R:A) = &0)}
        (\P. real_of_int(dedekind_valuation (ring_of_integers k,k) I P R) *
             log(&(ideal_norm (ring_of_integers k) P)))` THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `z:A`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `z:A`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ring_binform k d c (x:A,z) = ring_0 k /\
      ring_binform k d c' (x,z) = ring_0 k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NFHB_NOT_BOTH_ZERO THEN
    MAP_EVERY EXISTS_TAC
     [`R:A`; `x:A`; `z:A`; `d + e:num`; `ring_binform k e g1 (x:A,z)`;
      `ring_binform k e g2 (x:A,z)`; `ring_binform k e g3 (x:A,z)`;
      `ring_binform k e g4 (x:A,z)`] THEN
    ASM_SIMP_TAC[NFHB_BINFORM_CARRIER; NUMBER_FIELD_IMP_FIELD;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC
   `ps = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(nf_pairval k P (x:A,z) = &0)} UNION
         {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(nf_pairval k P (ring_binform k d c (x:A,z),
                                ring_binform k d c' (x,z)) = &0)} UNION
         {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(dedekind_valuation (ring_of_integers k,k) I P (R:A) =
                &0)}` THEN
  SUBGOAL_THEN `FINITE(ps:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[FINITE_UNION] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NF_PAIRVAL_FINITE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NF_PAIRVAL_FINITE THEN
      ASM_REWRITE_TAC[NFHB_BINFORM_CARRIER];
      MATCH_MP_TAC NUMBER_FIELD_VALUATION_FINITE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ps
        ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A})`
  (LABEL_TAC "psp") THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `z:A`; `ps:(A->bool)->bool`]
    NF_PHEIGHT_SUPERSET) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_binform k d c (x:A,z)`;
                 `ring_binform k d c' (x:A,z)`; `ps:(A->bool)->bool`]
    NF_PHEIGHT_SUPERSET) THEN
  ASM_REWRITE_TAC[NFHB_BINFORM_CARRIER] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `sum {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(dedekind_valuation (ring_of_integers k,k) I P (R:A) = &0)}
        (\P. real_of_int(dedekind_valuation (ring_of_integers k,k) I P R) *
             log(&(ideal_norm (ring_of_integers k) P))) =
    sum ps (\P. real_of_int(dedekind_valuation (ring_of_integers k,k) I P R) *
                log(&(ideal_norm (ring_of_integers k) P)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
    EXPAND_TAC "ps" THEN REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    CONJ_TAC THENL [SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC
      `dedekind_valuation (ring_of_integers k,k) I P (R:A) = &0` THEN
    ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NFHB_ASSEMBLE_LOWER THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC NFHB_LOWER_ARCH THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      USE_THEN "psp" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_SIMP_TAC[NFHB_LOG_NORM_POS] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:num`; `e:num`; `c:num->A`;
                   `c':num->A`; `g1:num->A`; `g2:num->A`; `g3:num->A`;
                   `g4:num->A`; `R:A`; `x:A`; `z:A`] NFHB_LOWER_NONARCH) THEN
    ASM_REWRITE_TAC[int_le; int_add_th; int_mul_th; int_of_num_th]]);;

let NF_KUMMER_GAUSS = prove
 (`!k:A ring d c0 c1 c2.
        number_field k /\
        (!i j. i <= d /\ j <= d
               ==> c0 i j IN ring_carrier(ring_of_integers k) /\
                   c1 i j IN ring_carrier(ring_of_integers k) /\
                   c2 i j IN ring_carrier(ring_of_integers k))
        ==> ?C. !x1 z1 x2 z2 x3 z3 x4 z4 t.
                  x1 IN ring_carrier k /\ z1 IN ring_carrier k /\
                  x2 IN ring_carrier k /\ z2 IN ring_carrier k /\
                  x3 IN ring_carrier k /\ z3 IN ring_carrier k /\
                  x4 IN ring_carrier k /\ z4 IN ring_carrier k /\
                  t IN ring_carrier k /\ ~(t = ring_0 k) /\
                  ~(x1 = ring_0 k /\ z1 = ring_0 k) /\
                  ~(x2 = ring_0 k /\ z2 = ring_0 k) /\
                  ~(x3 = ring_0 k /\ z3 = ring_0 k) /\
                  ~(x4 = ring_0 k /\ z4 = ring_0 k) /\
                  ring_bibinform k d c0 (x1,z1,x2,z2) =
                  ring_mul k t (ring_mul k z3 z4) /\
                  ring_bibinform k d c1 (x1,z1,x2,z2) =
                  ring_neg k (ring_mul k t (ring_add k (ring_mul k x3 z4)
                                                      (ring_mul k x4 z3))) /\
                  ring_bibinform k d c2 (x1,z1,x2,z2) =
                  ring_mul k t (ring_mul k x3 x4)
                  ==> nf_pheight k (x3,z3) + nf_pheight k (x4,z4) <=
                      &d * nf_pheight k (x1,z1) + &d * nf_pheight k (x2,z2) +
                      C`,
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
              FORALL_AND_THM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i j. i <= d /\ j <= d ==> (c0:num->num->A) i j IN ring_carrier k) /\
    (!i j. i <= d /\ j <= d ==> (c1:num->num->A) i j IN ring_carrier k) /\
    (!i j. i <= d /\ j <= d ==> (c2:num->num->A) i j IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `sum (complex_embeddings k)
     (\g. log(&2 *
              (&1 + (sum(0..d) (\i. sum(0..d)
                                     (\j. norm((g:A->complex)(c0 i j)))) +
                     sum(0..d) (\i. sum(0..d) (\j. norm(g(c1 i j)))) +
                     sum(0..d) (\i. sum(0..d) (\j. norm(g(c2 i j))))))))` THEN
  MAP_EVERY X_GEN_TAC
   [`x1:A`; `z1:A`; `x2:A`; `z2:A`; `x3:A`; `z3:A`; `x4:A`; `z4:A`;
    `t:A`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `ps = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(nf_pairval k P (x1:A,z1) = &0)} UNION
         {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(nf_pairval k P (x2:A,z2) = &0)} UNION
         {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(nf_pairval k P (x3:A,z3) = &0)} UNION
         {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(nf_pairval k P (x4:A,z4) = &0)} UNION
         {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(dedekind_valuation (ring_of_integers k,k) I P (t:A) =
                &0)}` THEN
  SUBGOAL_THEN `FINITE(ps:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[FINITE_UNION] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC NF_PAIRVAL_FINITE THEN ASM_REWRITE_TAC[] THEN
        NO_TAC) THEN
    MATCH_MP_TAC NUMBER_FIELD_VALUATION_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ps
        ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A})`
  (LABEL_TAC "psp") THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (u,w) ->
    MP_TAC(ISPECL [`k:A ring`; u; w; `ps:(A->bool)->bool`]
      NF_PHEIGHT_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
      SMT_TAC[];
      DISCH_THEN SUBST1_TAC])
   [`x1:A`,`z1:A`; `x2:A`,`z2:A`; `x3:A`,`z3:A`; `x4:A`,`z4:A`] THEN
  MATCH_MP_TAC NFHB_ASSEMBLE_KUMMER THEN
  MAP_EVERY EXISTS_TAC
   [`\g:A->complex. log(norm(g(t:A)))`;
    `\P. real_of_int(dedekind_valuation (ring_of_integers k,k) I P (t:A))`]
      THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC NFHB_KUMMER_ARCH THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      USE_THEN "psp" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_SIMP_TAC[NFHB_LOG_NORM_POS] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:num`; `c0:num->num->A`;
                   `c1:num->num->A`; `c2:num->num->A`; `x1:A`; `z1:A`;
                   `x2:A`; `z2:A`; `x3:A`; `z3:A`; `x4:A`; `z4:A`; `t:A`]
      NFHB_KUMMER_NONARCH) THEN
    ASM_REWRITE_TAC[int_le; int_add_th; int_mul_th; int_of_num_th];
    MP_TAC(ISPECL [`k:A ring`; `t:A`] NF_PRODUCT_FORMULA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
    EXPAND_TAC "ps" THEN REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    CONJ_TAC THENL [SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC
      `dedekind_valuation (ring_of_integers k,k) I P (t:A) = &0` THEN
    ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO] THEN SMT_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfheight_iface;;
type_invention_error := ellport_nfheight_tie;;
