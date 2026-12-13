(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the Hecke    *)
(* relations of the theta lift at the good primes.                           *)
(*                                                                           *)
(* Setting and notation as in FLT/thetadatum.ml: k inside m number           *)
(* fields on one type, m of degree 2 over k, chi a Hecke character of m of   *)
(* finite order, (S,act,ev,eps,v0,N,s0) a theta kernel datum, R a            *)
(* transversal of the unit ideles of k modulo norms, FX = theta_lift ... v0, *)
(* FF = theta_level_lift ... v0 R, FP = theta_lift_pairs ..., P a nonzero    *)
(* prime of k outside s0. E(x) is the matrix x of GL2 of the completion of k *)
(* at P as an element of GL2 of the adeles (finite_gl_embedding k            *)
(* (local_gl_embedding (ring_of_integers k) P x)); w is the element of the   *)
(* completion with E[w 0; 0 1] = hecke_generator k P, and c a set of         *)
(* representatives of the integers of k modulo P.                            *)
(*                                                                           *)
(* Statements:                                                               *)
(*  QUADRATIC_UNRAMIFIED_PRIME_SPLIT_OR_INERT  over a nonzero prime of k at  *)
(*     which m is unramified there are exactly two primes, of residue degree *)
(*     1, or exactly one, of residue degree 2.                               *)
(*  THETA_LEVEL_LIFT_HECKE_SPLIT  for P1 <> P2 over P there are reps i, i in *)
(*     0..N(P), a Hecke coset system of the level group adelic_level_one k N *)
(*     INTER finite_adelic_gl_subgroup k at hecke_generator k P (the three   *)
(*     conditions of clause (8) of smooth_cusp_realization_at, FLT/          *)
(*     cusprealization.ml), with sum_i FF(g reps_i) = (chi(P1) + chi(P2)) *  *)
(*     FF(g) for g in GL2 of the adeles; chi(Q) = chi(uniformizer_idele m Q).*)
(*  THETA_LEVEL_LIFT_HECKE_INERT  the same with the sum 0 if a prime of      *)
(*     residue degree 2 lies over P.                                         *)
(*  THETA_LEVEL_LIFT_HECKE_DET_SPLIT, _DET_INERT  FF(sc(det(hecke_generator  *)
(*     k P)) g) = chi(P1) chi(P2) / N(P) * FF(g), resp. - chi(Q) / N(P) *    *)
(*     FF(g) (clause (9) for the raw central normalization).                 *)
(*                                                                           *)
(* Further theorems:                                                         *)
(*  THHK_THETA_LIFT_HECKE_SPLIT  the sum over b in c of                      *)
(*     FX(g E[w b; 0 1]), plus FX(g E[1 0; 0 w]), is (chi(P1) + chi(P2)) *   *)
(*     FX(g), for every g in GL2 of the adeles.                              *)
(*  THHK_THETA_LIFT_HECKE_INERT  the same sum is 0 at an inert P, for        *)
(*     every g.                                                              *)
(*  THHK_HECKE_SPLIT_CORE, THHK_HECKE_INERT_CORE  the two relations from the *)
(*     identities of K10, K11 alone: for any matrices and ideles that        *)
(*     satisfy them.                                                         *)
(*  THHK_THETA_LEVEL_LIFT_TRANSFER  a relation for FX with matrices that     *)
(*     commute with the dg(t), t in R, holds for FF.                         *)
(*  THHK_HECKE_COSET_SYSTEM_NUMSEG  the coset system of GL2_ADELIC_HECKE_    *)
(*     COSET_SYSTEM (FLT/automorphic.ml) with the index set 0..N(P).         *)
(*  THHK_CENTRAL_CHARACTER_SPLIT, _INERT  theta_central_character at         *)
(*     uniformizer_idele k P.                                                *)
(*                                                                           *)
(* Route. (a) h1, h2 = theta_local_idele (k,m) P P1 w, ... P2 w are ideles   *)
(* of m with Nm h1 = Nm h2 = uniformizer_idele k P, the determinant of the   *)
(* matrices E[w b; 0 1] and E[1 0; 0 w] (THHK_THETA_LOCAL_IDELE_NORM: the    *)
(* norm of a local idele, and the local degree e f = 1 at a split prime;     *)
(* DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS, FLT/adele_basechange.ml),      *)
(* of idele norm 1 / N(P) (IDELE_NORM_UNIFORMIZER_IDELE, FLT/                *)
(* heckechar.ml), and chi(hj) = chi(uniformizer_idele m Pj) (HECKE_LOCAL_    *)
(* CHARACTER_EQ_UNIFORMIZER_IDELE, with e = 1 and chi unramified by K13). So *)
(* h1 / h2 has norm 1; the conjugation of m is not used. (b) For g with      *)
(* det g = a Nm h and p = (dg(a)^-1 g,h), and for a pair (y,hy): FX(g y) =   *)
(* sqrt|hy| chi(hy) FP (act (y,hy) v0) p (THHK_THETA_LIFT_RIGHT_PAIR, from   *)
(* THETA_LIFT_EQ_PAIRS and THETA_LIFT_PAIRS_MUL). The three identities of    *)
(* K10 pass to FP by THETA_LIFT_PAIRS_LINEAR (THHK_PAIRS_LINEAR_SUM), the    *)
(* translation by h1 / h2 is removed by THETA_LIFT_PAIRS_NORM_ONE, and the   *)
(* terms add up to (chi(h1) + chi(h2)) FX(g). For the other g all terms are  *)
(* 0 (THHK_THETA_LIFT_RIGHT_ZERO). (c) Inert: E[w b; 0 1] = E[1 0; 0 w] *    *)
(* E[w b; 0 1/w], and K11 at g E[1 0; 0 w], for every g. (d) dg(t), t in R,  *)
(* commutes with the E(x) (t is 1 at P: THHK_TRANSVERSAL_DIAGONAL), the sums *)
(* over R and c are exchanged, and the coset system is indexed by 0..N(P)    *)
(* along a bijection with the matrices (c has N(P) elements). (e) THETA_     *)
(* LEVEL_LIFT_CENTRAL at z = det(hecke_generator k P) = uniformizer_idele k  *)
(* P: the base change of z is h1 h2, resp. the local idele at Q; eps z is 1  *)
(* (z = Nm h1), resp. -1 (K5); the idele norm of z is 1 / N(P).              *)
(*                                                                           *)
(* Of FLT/thetalift.ml the proofs use THETA_LIFT_PAIRS_LINEAR, _MUL,         *)
(* _NORM_ONE, THETA_LIFT_EQ_PAIRS, THETA_LEVEL_LIFT_CENTRAL and the lemmas   *)
(* THLF_IN_PAIRS, THLF_DIAG_PAIR and THLF_LIFT_OUTSIDE. THHK_LOCAL_          *)
(* IDELES_UNIT and THHK_IDELIC_NORM_LOCAL_IDELE are copies of LOCAL_IDELES_  *)
(* UNIT and IDELIC_NORM_LOCAL_IDELE of FLT/idelic_compositum.ml, and         *)
(* THHK_HECKE_GENERATOR_DET is LTHC_HECKE_GENERATOR_DET of FLT/              *)
(* ltheckechar.ml proved again: these two files have long chains and are     *)
(* not loaded.                                                               *)
(*                                                                           *)
(* Loading: the three needs lines below in this order; the file sets its     *)
(* numeral priorities and restores the interface at its end.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetalift.ml comes      *)
(* first (for 100/fourier.ml in its chain: see there).                       *)
(* ------------------------------------------------------------------------- *)

let thetahecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetalift.ml";;
type_invention_error := false;;
needs "FLT/automorphic.ml";;
type_invention_error := false;;
needs "FLT/cusprealization.ml";;
type_invention_error := thetahecke_saved_tie;;

let thetahecke_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The types of an adele of a field on the type A and of a 2 x 2 matrix      *)
(* of adeles (abbreviations for this file only, removed at its end).         *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("thhk_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

new_type_abbrev("thhk_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;

let thhk_spec (l:(string*term) list) th =
  let avs = fst(strip_forall(concl th)) in
  SPECL (map (fun v -> try assoc (fst(dest_var v)) l with Failure _ -> v) avs)
        th;;

let thhk_gen (names:string list) th =
  let th' = SPEC_ALL th in
  GENL (filter (fun v -> mem (fst(dest_var v)) names) (frees(concl th'))) th';;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Sums; rings; GL_N.                                                        *)
(* ------------------------------------------------------------------------- *)

(* The index set 0..n is 0 and 1..n.                                         *)
let THHK_FORALL_IN_NUMSEG_0 = prove
 (`!n P. (!i. i IN 0..n ==> P i) <=> P 0 /\ (!i. i IN 1..n ==> P i)`,
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN
  MESON_TAC[ARITH_RULE `i <= n <=> i = 0 \/ 1 <= i /\ i <= n`]);;

(* A sum over an index set c with two more indices (a case of VSUM_INL_INR   *)
(* of Multivariate/complex_algebra.ml).                                      *)
let THHK_VSUM_SUM_TYPE = prove
 (`!(c:B->bool) (f:B+num->complex).
        FINITE c
        ==> vsum (IMAGE INL c UNION {INR 0, INR 1}) f =
            vsum c (\b. f(INL b)) + f(INR 0) + f(INR 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B+num->complex`; `c:B->bool`; `{0,1}`]
    VSUM_INL_INR) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IMAGE_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ; VECTOR_ADD_RID]);;

(* x u = b n ==> x = b (n / u) for a unit u (from RING_EQ_MUL_RINV of        *)
(* Library/ringtheory.ml).                                                   *)
let THHK_RING_UNIT_CANCEL = prove
 (`!r (x:A) u b n.
        x IN ring_carrier r /\ ring_unit r u /\ b IN ring_carrier r /\
        n IN ring_carrier r /\ ring_mul r x u = ring_mul r b n
        ==> x = ring_mul r b (ring_mul r n (ring_inv r u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_EQ_MUL_RINV; RING_MUL]);;

(* An element of GL_N is a matrix with a unit as determinant.                *)
let THHK_GL_FACTS = prove
 (`!r (g:A^N^N).
        g IN group_carrier(general_linear_group r)
        ==> ring_matrix r g /\ ring_unit r (ring_matrix_det r g) /\
            ring_matrix_det r g IN ring_carrier r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The primes of a quadratic extension over an unramified prime.             *)
(* ------------------------------------------------------------------------- *)

(* Statement: over an unramified prime of k there are two primes of residue  *)
(* degree 1 or one of residue degree 2 (ANT/relative_degree.ml).             *)
let QUADRATIC_UNRAMIFIED_PRIME_SPLIT_OR_INERT = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
             ==> ramification_index
                   (ring_of_integers k,ring_of_integers m) I Q = 1)
        ==> (?P1 P2. prime_ideal (ring_of_integers m) P1 /\
                     IMAGE I P SUBSET P1 /\
                     prime_ideal (ring_of_integers m) P2 /\
                     IMAGE I P SUBSET P2 /\ ~(P1 = P2) /\
                     (!Q. prime_ideal (ring_of_integers m) Q /\
                          IMAGE I P SUBSET Q
                          ==> Q = P1 \/ Q = P2) /\
                     (!Q. prime_ideal (ring_of_integers m) Q /\
                          IMAGE I P SUBSET Q
                          ==> residue_degree
                                (ring_of_integers k,ring_of_integers m) I Q =
                              1)) \/
            (?Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
                 residue_degree (ring_of_integers k,ring_of_integers m) I Q =
                 2 /\
                 (!Q'. prime_ideal (ring_of_integers m) Q' /\
                       IMAGE I P SUBSET Q'
                       ==> Q' = Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
    NUMBER_FIELD_QUADRATIC_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[IN_ELIM_THM; SET_RULE
   `(s = {a:C,b} <=> !x. x IN s <=> x = a \/ x = b) /\
    (s = {a} <=> !x. x IN s <=> x = a)`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`P1:A->bool`; `P2:A->bool`] THEN STRIP_TAC THEN
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`P1:A->bool`; `P2:A->bool`] THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPEC `P1:A->bool` th) THEN MP_TAC(SPEC `P2:A->bool` th)) THEN
    REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC) THEN
    DISJ2_TAC THEN EXISTS_TAC `Q:A->bool` THEN
    FIRST_ASSUM(MP_TAC o SPEC `Q:A->bool`) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC TAUT]);;

(* Two distinct primes over an unramified prime are all the primes over it,  *)
(* of degree 1; a prime of degree 2 is alone (ANT/relative_degree.ml).       *)
let THHK_SPLIT_PRIMES_ABOVE = prove
 (`!(k:A ring) (m:A ring) P P1 P2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
             ==> ramification_index (ring_of_integers k,ring_of_integers m) I
                   Q = 1) /\
        prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
        prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
        ~(P1 = P2)
        ==> (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
                 ==> Q = P1 \/ Q = P2) /\
            (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
                 ==> residue_degree (ring_of_integers k,ring_of_integers m) I
                       Q = 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                 `P1:A->bool`; `P2:A->bool`]
    NUMBER_FIELD_QUADRATIC_SPLIT_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[IN_ELIM_THM; SET_RULE
   `s = {a:C,b} <=> !x. x IN s <=> x = a \/ x = b`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let THHK_INERT_PRIME_ABOVE = prove
 (`!(k:A ring) (m:A ring) P Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
             ==> ramification_index (ring_of_integers k,ring_of_integers m) I
                   Q = 1) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2
        ==> !Q'. prime_ideal (ring_of_integers m) Q' /\ IMAGE I P SUBSET Q'
                 ==> Q' = Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_RESIDUE_DEGREE_EQ_EXTENSION_DEGREE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[IN_ELIM_THM; SET_RULE
   `s = {a:C} <=> !x. x IN s <=> x = a`] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Representatives of the integers modulo an ideal.                          *)
(* ------------------------------------------------------------------------- *)

(* Representatives c of O_k modulo a nonzero prime P: c is finite with N(P)  *)
(* elements and N(P) > 0 (from the theorem for ideals of ANT/ideal_norm.ml). *)
let THHK_RESIDUE_REPRESENTATIVES_FINITE = prove
 (`!(k:A ring) P c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        c SUBSET ring_carrier(ring_of_integers k) /\
        (!y. y IN ring_carrier(ring_of_integers k)
             ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P)
        ==> FINITE c /\ CARD c = ideal_norm (ring_of_integers k) P /\
            (&0:real) < &(ideal_norm (ring_of_integers k) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers (k:A ring)) P /\
    FINITE(ring_carrier(quotient_ring (ring_of_integers k) (P:A->bool)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS_FINITE_QUOTIENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `c:A->bool`]
    CARD_QUOTIENT_RING_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_OF_NUM_LT] THEN
  MATCH_MP_TAC(ARITH_RULE `1 <= n ==> 0 < n`) THEN
  MATCH_MP_TAC IDEAL_NORM_POS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local ideles; the norm and the base change of one; the adele map.         *)
(* ------------------------------------------------------------------------- *)

(* Copy of LOCAL_IDELES_UNIT, FLT/idelic_compositum.ml. *)
let THHK_LOCAL_IDELES_UNIT = prove
 (`!(k:A ring) P (c:(num->A->bool)#(num->A->bool)->bool).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  c
        ==> ring_unit (adele_ring k)
             (ring_1(infinite_adele_ring k),
              RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                               ~(Q = {ring_0 k})}
               (\Q. if Q = P then c
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  REWRITE_TAC[RING_UNIT_1; RING_UNIT_FINITE_ADELE_RING] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_UNIT_1];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC
     `subring_generated
       (fraction_ring (adic_completion_ring (ring_of_integers k) Q))
       (IMAGE
         (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
           {a | ring_regular (adic_completion_ring (ring_of_integers k) Q) a})
         (ring_carrier (adic_completion_ring (ring_of_integers k)
                         (Q:A->bool))))` RING_UNIT_1) THEN
    REWRITE_TAC[SUBRING_GENERATED]]);;

(* The local idele with component 1 is 1.                                    *)
let THHK_LOCAL_IDELE_1 = prove
 (`!(k:A ring) P.
        (ring_1(infinite_adele_ring k),
         RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                          ~(Q = {ring_0 k})}
          (\Q. if Q = P
               then ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P))
               else ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) Q)))) =
        ring_1(adele_ring k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING; RING_OF_INTEGERS;
              PAIR_EQ; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[]);;

(* Copy of IDELIC_NORM_LOCAL_IDELE, FLT/idelic_compositum.ml. *)
let THHK_IDELIC_NORM_LOCAL_IDELE = prove
 (`!k:A ring l:B ring h P Q (z:(num->B->bool)#(num->B->bool)->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        z IN ring_carrier(fraction_ring(adic_completion_ring
                                         (ring_of_integers l) Q))
        ==> idelic_norm (k,l) h
             (ring_1(infinite_adele_ring l),
              RESTRICTION {Q' | prime_ideal (ring_of_integers l) Q' /\
                                ~(Q' = {ring_0 l})}
               (\Q'. if Q' = Q then z
                     else ring_1(fraction_ring(adic_completion_ring
                                                (ring_of_integers l) Q')))) =
            (ring_1(infinite_adele_ring k),
             RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                          ~(Q = {ring_0 k})}
              (\P'. if P' = P
                    then algebra_norm
                          (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P),
                           fraction_ring(adic_completion_ring
                                          (ring_of_integers l) Q))
                          (adic_completion_field_hom
                            (ring_of_integers k,ring_of_integers l) h P Q) z
                    else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P'))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  REWRITE_TAC[idelic_norm; PAIR_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[infinite_idelic_norm; INFINITE_ADELE_RING] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `g:A->complex` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CPRODUCT_EQ_1 THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; complex_embeddings;
                                          IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[finite_idelic_norm; RING_OF_INTEGERS] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `P':A->bool = P` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    W(fun (_,w) -> let tm = lhand w in
      MP_TAC(ISPECL [rand(rator(rator tm)); rand tm; `{Q:B->bool}`;
                     rand(rator tm)] RING_PRODUCT_SUPERSET)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SING_SUBSET; IN_SING; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                     `Q':B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC ALGEBRA_NORM_1 THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_PRODUCT_SING; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Q':B->bool = Q)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                   `Q:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':A->bool`;
                   `Q:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':A->bool`;
                 `Q':B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  MATCH_MP_TAC ALGEBRA_NORM_1 THEN
  MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[]);;

(* The base change of the local idele of k at P with the component t: the    *)
(* image of t at the primes over P, 1 at the others.                         *)
let THHK_ADELE_TRANSPORT_LOCAL_IDELE = prove
 (`!(k:A ring) (m:A ring) P t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> adele_transport (k,m) I
             (ring_1(infinite_adele_ring k),
              RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                               ~(Q = {ring_0 k})}
               (\Q. if Q = P then t
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q)))) =
            (ring_1(infinite_adele_ring m),
             RESTRICTION {Q | prime_ideal (ring_of_integers m) Q /\
                              ~(Q = {ring_0 m})}
              (\Q. if IMAGE I P SUBSET Q
                   then adic_completion_field_hom
                         (ring_of_integers k,ring_of_integers m) I P Q t
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers m) Q))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adele_transport; PAIR_EQ] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
    ALL_TAC] THEN
  REWRITE_TAC[finite_adele_transport; RING_OF_INTEGERS;
              RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `Q:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `p = {x:A | x IN ring_carrier(ring_of_integers k) /\ I x IN Q}` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `p:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1));;

(* The idelic norm on the ideles: units, products, 1, inverses               *)
(* (GROUP_HOMOMORPHISM_IDELIC_NORM in components).                           *)
let THHK_IDELIC_NORM_UNITS = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I
        ==> (!h. ring_unit (adele_ring m) h
                 ==> ring_unit (adele_ring k) (idelic_norm (k,m) I h)) /\
            (!h h'. ring_unit (adele_ring m) h /\ ring_unit (adele_ring m) h'
                    ==> idelic_norm (k,m) I (ring_mul (adele_ring m) h h') =
                        ring_mul (adele_ring k) (idelic_norm (k,m) I h)
                                                (idelic_norm (k,m) I h')) /\
            idelic_norm (k,m) I (ring_1(adele_ring m)) =
            ring_1(adele_ring k) /\
            (!h. ring_unit (adele_ring m) h
                 ==> idelic_norm (k,m) I (ring_inv (adele_ring m) h) =
                     ring_inv (adele_ring k) (idelic_norm (k,m) I h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  SIMP_TAC[]);;

(* The matrix [1/a 0; 0 1] of GL2(k) in GL2 of the adeles, and its           *)
(* determinant.                                                              *)
let THHK_RATIONAL_DIAGONAL = prove
 (`!(k:A ring) a.
        number_field k /\ ring_unit k a
        ==> ring_matrix_map (adele_map k)
              (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_det (adele_ring k)
              (ring_matrix_map (adele_map k)
                (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k))) =
            adele_map k (ring_inv k a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_INV) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring`
      (INST_TYPE [`:2`,`:N`] GROUP_MONOMORPHISM_ADELE_MATRIX_MAP)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_INV; RING_0; RING_1; RING_MUL_RID; RING_MUL_LZERO;
                 RING_SUB_RZERO];
    MP_TAC(ISPECL
     [`k:A ring`; `adele_ring(k:A ring)`; `adele_map (k:A ring)`;
      `ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k):A^2^2`]
     RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MATRIX_MAT2;
                 RING_MATRIX_DET_MAT2; RING_INV; RING_0; RING_1;
                 RING_MUL_RID; RING_MUL_LZERO; RING_SUB_RZERO]]);;

let THHK_FINITE_ADELE_MAP_COMPONENT = prove
 (`!(k:A ring) P b.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ b IN ring_carrier k
        ==> finite_adele_map (ring_of_integers k,k) I b P IN
            ring_carrier
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ADELICGL2_FINITE_ADELE_EVAL THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; ETA_AX] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* The map of k into its completion at P is injective.                       *)
let THHK_FINITE_ADELE_MAP_COMPONENT_INJ = prove
 (`!(k:A ring) P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        finite_adele_map (ring_of_integers k,k) I x P =
        finite_adele_map (ring_of_integers k,k) I y P
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `finite_adele_map (ring_of_integers k,k) I (x:A) P =
    finite_adele_map (ring_of_integers k,k) I y P` THEN
  ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM;
                  RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* GL_N of the completion at P inside GL_N of the adeles.                    *)
(* ------------------------------------------------------------------------- *)

(* The embedding of GL_N of the completion at P is injective. *)
let THHK_LOCAL_EMBED_INJ = prove
 (`!(k:A ring) P (x:((num->A->bool)#(num->A->bool)->bool)^N^N) y.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P x) =
        finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P y)
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
   `ring_matrix_map SND
     :(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N
      ->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`) THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_map
     (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x (P:A->bool))
     :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N
      ->((num->A->bool)#(num->A->bool)->bool)^N^N`) THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT; RING_OF_INTEGERS]);;

(* The determinant of an embedded local matrix. *)
let THHK_LOCAL_EMBED_DET = prove
 (`!(k:A ring) P (x:((num->A->bool)#(num->A->bool)->bool)^N^N).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ring_matrix
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) x
        ==> ring_matrix_det (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P x)) =
            (ring_1(infinite_adele_ring k),
             RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                              ~(Q = {ring_0 k})}
              (\Q. if Q = P
                   then ring_matrix_det
                         (fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)) x
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N =
    local_gl_embedding (ring_of_integers k) P x` THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers k))
     (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC ADELICGL2_LGE_RING_MATRIX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
     (finite_gl_embedding k
       (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELICGL2_FGE_RING_MATRIX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`adele_ring(k:A ring)`; `infinite_adele_ring(k:A ring)`;
      `FST:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
           ->((A->complex)->complex)`;
      `finite_gl_embedding k
        (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)`]
     RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS; RING_MATRIX_DET_1] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring(k:A ring)`; `finite_adele_ring(ring_of_integers(k:A ring))`;
    `SND:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
         ->((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `finite_gl_embedding k
      (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)`]
   RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  EXISTS_TAC
   `{Q:A->bool | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}` THEN
  EXISTS_TAC
   `\Q:A->bool. ring_carrier(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) Q))` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`;
      `ring_matrix_det (finite_adele_ring(ring_of_integers k))
        (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)`]
     ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET; RING_OF_INTEGERS];
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET; RING_1];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) Q)`;
      `\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x (Q:A->bool)`;
      `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`]
     RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[ADELICGL2_RING_HOMOMORPHISM_EVAL; RING_OF_INTEGERS] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT; RING_OF_INTEGERS] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_MATRIX_DET_1]]);;

(* The embedding of GL_N of the completion at P is multiplicative.           *)
let THHK_LOCAL_EMBED_MUL = prove
 (`!(k:A ring) P (x:((num->A->bool)#(num->A->bool)->bool)^N^N) y.
        ring_matrix
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) x /\
        ring_matrix
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) y
        ==> finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P
               (ring_matrix_mul
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 x y)) =
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P x))
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P y))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ADELICGL2_LGE_MUL] THEN
  MATCH_MP_TAC ADELICGL2_FGE_MUL THEN
  ASM_SIMP_TAC[ADELICGL2_LGE_RING_MATRIX]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke generator and the matrices of its coset system.                 *)
(* ------------------------------------------------------------------------- *)

(* The w with dg(w) at P = hecke_generator k P: a unit of valuation 1, and   *)
(* its local idele is uniformizer_idele k P.                                 *)
let THHK_HECKE_LOCAL_UNIFORMIZER = prove
 (`!(k:A ring) P w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) P
            (ring_mat2 w
              (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
              (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
              (ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))))) =
        hecke_generator k P
        ==> ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) w /\
            dedekind_valuation
             (adic_completion_ring (ring_of_integers k) P,
              fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a})
             (ideal_generated (adic_completion_ring (ring_of_integers k) P)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
             w = &1 /\
            (ring_1(infinite_adele_ring k),
             RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                              ~(Q = {ring_0 k})}
              (\Q. if Q = P then w
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q)))) =
            uniformizer_idele k P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [hecke_generator]) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP THHK_LOCAL_EMBED_INJ
   (CONJ (ASSUME `prime_ideal (ring_of_integers k) (P:A->bool)`)
         (CONJ (ASSUME `~(P:A->bool = {ring_0 k})`) th)))) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[uniformizer_idele] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR_CHOICE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  SPEC_TAC(`@w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
               dedekind_valuation (ring_of_integers k,k) I P w = (&1:int)`,
           `u:A`) THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`]
      ADELICGL2_HECKE_MAT_GL) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LZERO; RING_SUB_RZERO; RING_0;
                 RING_1];
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `u:A`] FINITE_ADELE_VALUATION_MAP) THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; finite_adele_valuation] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]]);;

(* The Hecke generator is dg(w) at P for some w.                             *)
let THHK_HECKE_GENERATOR_EXISTS = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?w. w IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
                (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) P
                      (ring_mat2 w
                        (ring_0
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))
                        (ring_0
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))
                        (ring_1
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))))) = hecke_generator k
                  P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_generator] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR_CHOICE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  SPEC_TAC(`@w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
               dedekind_valuation (ring_of_integers k,k) I P w = (&1:int)`,
           `u:A`) THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  EXISTS_TAC `finite_adele_map (ring_of_integers k,k) I (u:A) P` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC THHK_FINITE_ADELE_MAP_COMPONENT THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[]);;

(* det(hecke_generator k P) = uniformizer_idele k P, a unit (the first is    *)
(* LTHC_HECKE_GENERATOR_DET of FLT/ltheckechar.ml, proved again).            *)
let THHK_HECKE_GENERATOR_DET = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_matrix_det (adele_ring k) (hecke_generator k P) =
            uniformizer_idele k P /\
            ring_unit (adele_ring k) (uniformizer_idele k P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] THHK_HECKE_GENERATOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(num->A->bool)#(num->A->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_HECKE_LOCAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_LOCAL_IDELES_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    rand(concl th) = `hecke_generator (k:A ring) P`)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) THHK_LOCAL_EMBED_DET o lhand o snd) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2; RING_0; RING_1;
               RING_MUL_RID; RING_MUL_LZERO; RING_SUB_RZERO]);;

(* The three kinds of matrices at P: [w b; 0 1], [1 0; 0 w] and              *)
(* [w b; 0 1/w], for the w of the Hecke generator and b in k: in GL2 of the  *)
(* completion at P.                                                          *)
let THHK_HECKE_LOCAL_MATRICES = prove
 (`!(k:A ring) P w b.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P
              (ring_mat2 w
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k)
                      P)))))) = hecke_generator k P /\
        b IN ring_carrier k
        ==>
              (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k)
                      P)))) IN
              group_carrier(general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              /\
            (ring_mat2
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                w) IN
              group_carrier(general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              /\
            (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_inv
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  w)) IN
              group_carrier(general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              /\
            ring_matrix_det
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k)
                      P)))) = w /\
            ring_matrix_det
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (ring_mat2
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                w) = w /\
            ring_matrix_det
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_inv
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  w)) =
              (ring_1
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              /\
            ring_matrix_mul
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (ring_mat2
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                w)
              (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_inv
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  w)) =
              (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k)
                      P))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_HECKE_LOCAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b:A`]
    THHK_FINITE_ADELE_MAP_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `bp = finite_adele_map (ring_of_integers k,k) I (b:A) P` THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `kp = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                            P)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_INV) THEN
  SUBGOAL_THEN
   `ring_inv kp (w:(num->A->bool)#(num->A->bool)->bool) IN ring_carrier kp`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MATRIX_DET_MAT2;
               RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_LID;
               RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_SUB_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_MUL_RINV; RING_UNIT_1]);;

(* The same matrices in GL2 of the adeles: determinants and the product.     *)
let THHK_HECKE_MATRICES = prove
 (`!(k:A ring) P w b.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P
              (ring_mat2 w
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k)
                      P)))))) = hecke_generator k P /\
        b IN ring_carrier k
        ==>
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_1
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))))) IN
              group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_det (adele_ring k)
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_1
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))))) = uniformizer_idele k P /\
            (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2
                    (ring_1
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P))) w))) IN
              group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_det (adele_ring k)
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2
                    (ring_1
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P))) w))) = uniformizer_idele k P /\
            (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_inv
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)) w)))) IN
              group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_det (adele_ring k)
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_inv
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)) w)))) = ring_1(adele_ring k) /\
            ring_matrix_mul (adele_ring k)
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2
                    (ring_1
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P))) w)))
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_inv
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)) w)))) =
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                    (ring_0
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P)))
                    (ring_1
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                          P))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_HECKE_LOCAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL THHK_HECKE_LOCAL_MATRICES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP THHK_GL_FACTS th)
    with Failure _ -> ALL_TAC) THEN
  ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL; THHK_LOCAL_EMBED_DET;
               GSYM THHK_LOCAL_EMBED_MUL] THEN
  ASM_REWRITE_TAC[THHK_LOCAL_IDELE_1]);;

(* The matrices [w b; 0 1] are distinct for distinct b, and distinct from    *)
(* [1 0; 0 w].                                                               *)
let THHK_HECKE_MATRIX_INJ = prove
 (`!(k:A ring) P w b b'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ b IN ring_carrier k /\ b' IN ring_carrier k /\
        (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P
              (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k)
                      P)))))) =
          (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P
              (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b' P)
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k)
                      P))))))
        ==> b = b'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC THHK_FINITE_ADELE_MAP_COMPONENT_INJ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `P:A->bool`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP THHK_LOCAL_EMBED_INJ
   (CONJ (ASSUME `prime_ideal (ring_of_integers k) (P:A->bool)`)
         (CONJ (ASSUME `~(P:A->bool = {ring_0 k})`) th)))) THEN
  SIMP_TAC[RING_MAT2_EQ]);;

let THHK_HECKE_MATRIX_DISTINCT = prove
 (`!(k:A ring) P w b.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P
              (ring_mat2 w
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k)
                      P)))))) = hecke_generator k P
        ==>
              ~((finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P
                    (ring_mat2
                      (ring_1
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P))) w))) =
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P
                    (ring_mat2 w
                      (finite_adele_map (ring_of_integers k,k) I b P)
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_1
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_HECKE_LOCAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP THHK_LOCAL_EMBED_INJ
   (CONJ (ASSUME `prime_ideal (ring_of_integers k) (P:A->bool)`)
         (CONJ (ASSUME `~(P:A->bool = {ring_0 k})`) th)))) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  DISCH_THEN(MP_TAC o SYM o CONJUNCT1) THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    FINITE_ADELE_VALUATION_1) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; finite_adele_valuation;
                  FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* A Hecke coset system indexed by its representatives can be indexed by    *)
(* any set in bijection with them.                                          *)
let THHK_HECKE_COSET_SYSTEM_REINDEX = prove
 (`!(G:A group) u g (s:A->bool) (t:L->bool) (f:L->A).
        hecke_coset_system G u g s (\y. y) /\
        (!j. j IN t ==> f j IN s) /\
        (!y. y IN s ==> ?j. j IN t /\ f j = y) /\
        (!j j'. j IN t /\ j' IN t /\ f j = f j' ==> j = j')
        ==> hecke_coset_system G u g t f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

(* The coset system of GL2_ADELIC_HECKE_COSET_SYSTEM with the index set      *)
(* 0..N(P), and the sum over it.                                             *)
let THHK_HECKE_COSET_SYSTEM_NUMSEG = prove
 (`!(k:A ring) P N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ring_ideal (ring_of_integers k) N /\ ~(N SUBSET P)
        ==> ?w c reps.
              w IN ring_carrier
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
              (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P
                    (ring_mat2 w
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_1
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))))) = hecke_generator k
                P /\
              c SUBSET ring_carrier(ring_of_integers k) /\
              (!y. y IN ring_carrier(ring_of_integers k)
                   ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P)
                       /\
              hecke_coset_system (general_linear_group(adele_ring k))
                (adelic_level_one k N INTER finite_adelic_gl_subgroup k)
                  (hecke_generator k P)
                (0..ideal_norm (ring_of_integers k) P) reps /\
              !f:thhk_gl->complex.
                 vsum (0..ideal_norm (ring_of_integers k) P)
                      (\i. f (reps i)) =
                 vsum c
                   (\b. f
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) P
                         (ring_mat2 w
                           (finite_adele_map (ring_of_integers k,k) I b P)
                           (ring_0
                             (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) P)))
                           (ring_1
                             (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) P))))))) + f
                   (finite_gl_embedding k
                     (local_gl_embedding (ring_of_integers k) P
                       (ring_mat2
                         (ring_1
                           (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)))
                         (ring_0
                           (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)))
                         (ring_0
                           (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P))) w)))`,
  let lemma = ONCE_REWRITE_RULE[IMP_CONJ] THHK_HECKE_COSET_SYSTEM_REINDEX in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GL2_ADELIC_HECKE_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:num->A->bool` MP_TAC) THEN
  ABBREV_TAC
   `w = ring_fractionate (adic_completion_ring (ring_of_integers k) P)
          {a | ring_regular
                (adic_completion_ring (ring_of_integers (k:A ring)) P) a}
          w0` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (MP_TAC o SPEC `N:A->bool`))))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_HECKE_LOCAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A->bool`]
    THHK_RESIDUE_REPRESENTATIVES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `c:A->bool` FINITE_INDEX_NUMSEG) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `nn = ideal_norm (ring_of_integers (k:A ring)) P` THEN
  DISCH_THEN(X_CHOOSE_THEN `en:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `!i. i IN 1..nn ==> (en:num->A) i IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?reps:num->thhk_gl.
        reps 0 =
          (finite_gl_embedding (k:A ring)
            (local_gl_embedding (ring_of_integers k) P
              (ring_mat2
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                w))) /\
        (!i. i IN 1..nn ==> reps i =
            (finite_gl_embedding (k:A ring)
              (local_gl_embedding (ring_of_integers k) P
                (ring_mat2 w
                  (finite_adele_map (ring_of_integers k,k) I (en i) P)
                  (ring_0
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                        P)))
                  (ring_1
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                        P)))))))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\i:num. if i = 0 then
       (finite_gl_embedding (k:A ring)
         (local_gl_embedding (ring_of_integers k) P
           (ring_mat2
             (ring_1
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             w))) else
       (finite_gl_embedding (k:A ring)
         (local_gl_embedding (ring_of_integers k) P
           (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I (en i) P)
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_1
               (fraction_ring(adic_completion_ring (ring_of_integers k)
                   P))))))` THEN
    REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; REFL_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w:(num->A->bool)#(num->A->bool)->bool`; `IMAGE (en:num->A) (1..nn)`;
    `reps:num->thhk_gl`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP lemma o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "hecke_coset_system"
      with Failure _ -> false)) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[THHK_FORALL_IN_NUMSEG_0] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_IMAGE; IN_INSERT] THEN SMT_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_INSERT] THEN CONJ_TAC THENL
       [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `i:num` THEN
        ASM_SIMP_TAC[] THEN UNDISCH_TAC `i IN 1..nn` THEN
        REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM;
                  THHK_FORALL_IN_NUMSEG_0] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                     `w:(num->A->bool)#(num->A->bool)->bool`]
        THHK_HECKE_MATRIX_DISTINCT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[th; ONCE_REWRITE_RULE[EQ_SYM_EQ] th]) THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN
      REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `(en:num->A) i = en j` MP_TAC THENL
       [MATCH_MP_TAC THHK_HECKE_MATRIX_INJ THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `P:A->bool`;
          `w:(num->A->bool)#(num->A->bool)->bool`] THEN
        ASM_SIMP_TAC[];
        DISCH_TAC THEN
        UNDISCH_TAC
         `!i j. i IN 1..nn /\ j IN 1..nn /\ (en:num->A) i = en j
                ==> i = j` THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    X_GEN_TAC `f:thhk_gl->complex` THEN
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_ADD_SYM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The Hecke relations of the theta lift.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Step a: the local ideles of m over a prime of k.                          *)
(* ------------------------------------------------------------------------- *)

let THHK_THETA_LOCAL_IDELE_UNIT = prove
 (`!(k:A ring) (m:A ring) P Q t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  t
        ==> ring_unit (adele_ring m) (theta_local_idele (k,m) P Q t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_local_idele] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC THHK_LOCAL_IDELES_UNIT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC
   `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)` THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* chi at it is chi(uniformizer_idele m Q) for t of valuation 1, if Q is     *)
(* unramified over P and chi is unramified at Q.                             *)
let THHK_THETA_LOCAL_IDELE_CHARACTER = prove
 (`!(k:A ring) (m:A ring) chi P Q t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        ramification_index (ring_of_integers k,ring_of_integers m) I Q = 1 /\
        hecke_character m chi /\ hecke_unramified_at m chi Q /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  t /\
        dedekind_valuation
         (adic_completion_ring (ring_of_integers k) P,
          fraction_ring(adic_completion_ring (ring_of_integers k) P))
         (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
           {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
         (ideal_generated (adic_completion_ring (ring_of_integers k) P)
           (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
         t = &1
        ==> chi(theta_local_idele (k,m) P Q t) = chi(uniformizer_idele m Q)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[theta_local_idele; GSYM hecke_local_character] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `t IN ring_carrier
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
    ~(t = ring_0
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                               P)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MATCH_MP_TAC HECKE_LOCAL_CHARACTER_EQ_UNIFORMIZER_IDELE THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[hecke_character];
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`; `ring_of_integers(m:A ring)`; `I:A->A`;
      `Q:A->bool`; `P:A->bool`;
      `t:(num->A->bool)#(num->A->bool)->bool`]
     DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* Its idelic norm is the local idele of k at P with the component t, if Q   *)
(* has ramification index and residue degree 1 over P.                       *)
let THHK_THETA_LOCAL_IDELE_NORM = prove
 (`!(k:A ring) (m:A ring) P Q t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        ramification_index (ring_of_integers k,ring_of_integers m) I Q = 1 /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 1 /\
        t IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        ==> idelic_norm (k,m) I (theta_local_idele (k,m) P Q t) =
            (ring_1(infinite_adele_ring k),
             RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                              ~(Q = {ring_0 k})}
              (\Q. if Q = P then t
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q))))`,
  let lemma = prove
   (`!(h:C->D) k l n g a.
        free_basis (k,l) h n g
        ==> ring_homomorphism(k,l) h /\ a IN ring_carrier k
            ==> algebra_norm(k,l) h (h a) = ring_pow k a n`,
    MESON_TAC[ALGEBRA_TRACE_NORM_BASE_FREE_BASIS]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_local_idele] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (fraction_ring(adic_completion_ring (ring_of_integers k) P),
      fraction_ring(adic_completion_ring (ring_of_integers m) Q))
     (adic_completion_field_hom
       (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I P Q)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I P Q t IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers m) Q))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`;
    `adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I P Q t`]
   THHK_IDELIC_NORM_LOCAL_IDELE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `ring_of_integers(m:A ring)`; `I:A->A`;
    `Q:A->bool`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `fb:num->num->A->bool`
   (MP_TAC o MATCH_MP lemma o CONJUNCT2)) THEN
  DISCH_THEN(MP_TAC o SPEC `t:(num->A->bool)#(num->A->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW_1]);;

(* It is the product of the two local ideles of m if P1, P2 are the primes   *)
(* over P, and the local idele at Q if Q is the only one.                    *)
let THHK_ADELE_TRANSPORT_LOCAL_IDELE_SPLIT = prove
 (`!(k:A ring) (m:A ring) P P1 P2 t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
        prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
        ~(P1 = P2) /\
        (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
             ==> Q = P1 \/ Q = P2) /\
        t IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        ==> adele_transport (k,m) I
             (ring_1(infinite_adele_ring k),
              RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                               ~(Q = {ring_0 k})}
               (\Q. if Q = P then t
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q)))) =
            ring_mul (adele_ring m) (theta_local_idele (k,m) P P1 t)
                                    (theta_local_idele (k,m) P P2 t)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[THHK_ADELE_TRANSPORT_LOCAL_IDELE] THEN
  REWRITE_TAC[theta_local_idele; adele_ring; PROD_RING; PAIR_EQ] THEN
  SIMP_TAC[RING_MUL_LID; RING_1] THEN
  REWRITE_TAC[FINITE_ADELE_RING; RING_OF_INTEGERS; RESTRICTION_EXTENSION;
              IN_ELIM_THM] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
        ==> adic_completion_field_hom
             (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I P Q
             t IN
            ring_carrier(fraction_ring(adic_completion_ring
                                        (ring_of_integers m) Q))`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q':A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                   `Q':A->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_CASES_TAC `Q:A->bool = P1` THENL
   [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
  ASM_CASES_TAC `Q:A->bool = P2` THENL
   [ASM_SIMP_TAC[RING_MUL_LID]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(IMAGE (I:A->A) P SUBSET Q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_1]);;

let THHK_ADELE_TRANSPORT_LOCAL_IDELE_INERT = prove
 (`!(k:A ring) (m:A ring) P Q t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        (!Q'. prime_ideal (ring_of_integers m) Q' /\ IMAGE I P SUBSET Q'
              ==> Q' = Q)
        ==> adele_transport (k,m) I
             (ring_1(infinite_adele_ring k),
              RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                               ~(Q = {ring_0 k})}
               (\Q. if Q = P then t
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q)))) =
            theta_local_idele (k,m) P Q t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    THHK_ADELE_TRANSPORT_LOCAL_IDELE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[theta_local_idele; PAIR_EQ; RESTRICTION_EXTENSION;
              IN_ELIM_THM] THEN
  X_GEN_TAC `Q':A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `Q':A->bool = Q` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(IMAGE (I:A->A) P SUBSET Q')` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The datum; the pairs; linear relations; the lift at a product.            *)
(* ------------------------------------------------------------------------- *)

(* The clauses of the datum that are used here. *)
let THHK_DATUM_ACT,THHK_DATUM_EPS,THHK_DATUM_LEVEL,THHK_DATUM_HECKE_SPLIT,
    THHK_DATUM_HECKE_INERT,THHK_DATUM_VECTOR,THHK_DATUM_UNRAMIFIED =
  let th = UNDISCH(fst(EQ_IMP_RULE(SPEC_ALL theta_kernel_datum))) in
  let cs = CONJUNCTS th in
  let mk l = GEN_ALL(DISCH_ALL(end_itlist CONJ (map (fun i -> el i cs) l))) in
  mk [0;1],mk [5;6;7;8;9],mk [14;15;16;17],mk [19],mk [20],mk [21],mk [25];;

(* A relation "sum over c = two terms" among the functions ev (act p v)      *)
(* passes to the lifts on the pairs.                                         *)
let THHK_PAIRS_LINEAR_SUM = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    (c:B->bool) (wv:B->X) u1 u2 a1 a2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        FINITE c /\ (!b. b IN c ==> wv b IN S) /\ u1 IN S /\ u2 IN S /\
        (!p x. p IN theta_pairs (k,m) /\ x IN ring_carrier(adele_ring m)
               ==> vsum c (\b. ev (act p (wv b)) x) =
                   a1 * ev (act p u1) x + a2 * ev (act p u2) x)
        ==> !p. p IN theta_pairs (k,m)
                ==> vsum c (\b. theta_lift_pairs (k,m) chi s mu d (act,ev)
                                  (wv b) p) =
                    a1 * theta_lift_pairs (k,m) chi s mu d (act,ev) u1 p +
                    a2 * theta_lift_pairs (k,m) chi s mu d (act,ev) u2 p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\b:B. Cx(&1)`; `\n:num. if n = 0 then --a1 else --(a2:complex)`]
   sum_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cf:B+num->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`wv:B->X`; `\n:num. if n = 0 then u1 else (u2:X)`]
   sum_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wf:B+num->X` STRIP_ASSUME_TAC) THEN
  MP_TAC(thhk_spec
   ["t",`IMAGE INL (c:B->bool) UNION {INR 0, INR 1}`;
    "c",`cf:B+num->complex`; "w",`wf:B+num->X`]
   (INST_TYPE [`:B+num`,`:B`] THETA_LIFT_PAIRS_LINEAR)) THEN
  ASM_SIMP_TAC[THHK_VSUM_SUM_TYPE; ARITH_EQ; COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_INSERT; FINITE_EMPTY] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[ARITH_EQ];
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING];
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(COMPLEX_RING
     `!s f1 f2 a1 a2. s + --a1 * f1 + --a2 * f2 = Cx(&0)
                      ==> s = a1 * f1 + a2 * f2`) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* For g with det g = a * Nm h and a pair (y,hy): the pair of g, and the     *)
(* lift at g y through the law c3 on the pairs.                              *)
let THHK_THETA_LIFT_RIGHT_PAIR = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    g a h y hy.
        (y,hy) IN theta_pairs (k,m) /\
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)
        ==> (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k)
                 (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
               g,h) IN theta_pairs (k,m) /\
            theta_lift (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k) g y) =
            Cx(sqrt(idele_norm m hy)) * chi hy *
            theta_lift_pairs (k,m) chi s mu d (act,ev) (act (y,hy) v0)
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_map (adele_map k)
                  (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k)
                             (ring_1 k)))
                g,h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP THHK_DATUM_VECTOR) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THHK_IDELIC_NORM_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] THHK_RATIONAL_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `A0 = ring_matrix_map (adele_map (k:A ring))
           (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k))` THEN
  STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP THHK_GL_FACTS th)
    with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL THLF_DIAG_PAIR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (thhk_gen ["g"]
       (thhk_spec ["h",`ring_mul (adele_ring (m:A ring)) h hy`]
                  THETA_LIFT_EQ_PAIRS)) o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP; RING_UNIT_MUL;
                 RING_MATRIX_DET_MUL] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; APSB_ADELE_MAP_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC] THEN
  REWRITE_TAC[GSYM theta_pair_mul] THEN
  MATCH_MP_TAC(thhk_gen ["v";"p";"g'";"h'"] THETA_LIFT_PAIRS_MUL) THEN
  ASM_REWRITE_TAC[]);;

(* The support of theta_lift (det g in k^x Nm(J(m))): if g y is in it for a  *)
(* pair (y,hy) then so is g; for g outside it theta_lift is 0 at g y.        *)
let THHK_THETA_LIFT_SUPPORT_RIGHT = prove
 (`!(k:A ring) (m:A ring) g y hy.
        (y,hy) IN theta_pairs (k,m) /\
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        (?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
               ring_matrix_det (adele_ring k)
                 (ring_matrix_mul (adele_ring k) g y) =
               ring_mul (adele_ring k) (adele_map k a)
                                       (idelic_norm (k,m) I h))
        ==> ?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                  ring_matrix_det (adele_ring k) g =
                  ring_mul (adele_ring k) (adele_map k a)
                                          (idelic_norm (k,m) I h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THHK_IDELIC_NORM_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP THHK_GL_FACTS th)
    with Failure _ -> ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`a:A`; `ring_mul (adele_ring (m:A ring)) h (ring_inv (adele_ring m) hy)`]
  THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
  MATCH_MP_TAC THHK_RING_UNIT_CANCEL THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_DET_MUL; RING_UNIT_IN_CARRIER;
               APSB_ADELE_MAP_CARRIER]);;

let THHK_THETA_LIFT_RIGHT_ZERO = prove
 (`!(k:A ring) (m:A ring) chi s mu d act ev (v:X) g y hy.
        (y,hy) IN theta_pairs (k,m) /\
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ~(?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                ring_matrix_det (adele_ring k) g =
                ring_mul (adele_ring k) (adele_map k a)
                                        (idelic_norm (k,m) I h))
        ==> theta_lift (k,m) chi s mu d (act,ev) v
              (ring_matrix_mul (adele_ring k) g y) = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_lift] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL THHK_THETA_LIFT_SUPPORT_RIGHT) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Steps b, c: the relations for theta_lift (G3 a, b).                       *)
(* ------------------------------------------------------------------------- *)

(* Split case: the three term identity of K10 gives the eigen-relation.     *)
let THHK_HECKE_SPLIT_CORE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    (c:B->bool) xb x0 h1 h2 (q:real) v1 v2 g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        FINITE c /\
        (!b. b IN c ==> (xb b,h1) IN theta_pairs (k,m)) /\
        (x0,h2) IN theta_pairs (k,m) /\
        ring_unit (adele_ring m) h1 /\
        idelic_norm (k,m) I h1 = idelic_norm (k,m) I h2 /\
        &0 < q /\ idele_norm m h1 = inv q /\ idele_norm m h2 = inv q /\
        v1 IN S /\ v2 IN S /\
        (!p x. p IN theta_pairs (k,m) /\ x IN ring_carrier(adele_ring m)
               ==> vsum c
                    (\b. ev (act (theta_pair_mul (k,m) p (xb b,h1)) v0) x) =
                   Cx(sqrt q) *
                   (ev (act p v0) x +
                    ev (act (theta_pair_mul (k,m) p
                              (ring_matrix_1(adele_ring k),
                               ring_mul (adele_ring m) h1
                                        (ring_inv (adele_ring m) h2)))
                            v1) x) /\
                   ev (act (theta_pair_mul (k,m) p (x0,h2)) v0) x =
                   Cx(sqrt q) * ev (act p v2) x /\
                   ev (act p v1) x + ev (act p v2) x = ev (act p v0) x)
        ==> vsum c (\b. theta_lift (k,m) chi s mu d (act,ev) v0
                          (ring_matrix_mul (adele_ring k) g (xb b))) +
            theta_lift (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k) g x0) =
            (chi h1 + chi h2) * theta_lift (k,m) chi s mu d (act,ev) v0 g`,
  let rp = ONCE_REWRITE_RULE[IMP_CONJ] THHK_THETA_LIFT_RIGHT_PAIR in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP THHK_DATUM_VECTOR) THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP THHK_DATUM_ACT th)) THEN
    ASSUME_TAC(GSYM(CONJUNCT2(MATCH_MP THHK_DATUM_ACT th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THHK_IDELIC_NORM_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_character (m:A ring) chi` MP_TAC THENL
   [ASM_SMT_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP THHK_GL_FACTS th)
    with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring))
      (ring_mul (adele_ring m) h1 (ring_inv (adele_ring m) h2)) /\
    ring_mul (adele_ring m)
      (ring_mul (adele_ring m) h1 (ring_inv (adele_ring m) h2)) h2 = h1 /\
    idelic_norm (k:A ring,m) I
      (ring_mul (adele_ring m) h1 (ring_inv (adele_ring m) h2)) =
    ring_1(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_RINV] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; RING_INV;
                 RING_MUL_LINV; RING_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC
   `r = ring_mul (adele_ring (m:A ring)) h1 (ring_inv (adele_ring m) h2)` THEN
  SUBGOAL_THEN `idele_norm (m:A ring) r = &1` ASSUME_TAC THENL
   [MP_TAC(PART_MATCH (lhand o rand) IDELE_NORM_MUL
     `idele_norm (m:A ring) (ring_mul (adele_ring m) r h2)`) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:thhk_adele->complex) h1 = chi r * chi h2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(chi (ring_mul (adele_ring (m:A ring)) r h2):complex) = chi r * chi h2`
    MP_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_1 (adele_ring k):thhk_gl,r) IN
    theta_pairs (k:A ring,m:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[THLF_IN_PAIRS] THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET_1; GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                    RING_MATRIX_1; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(sqrt(inv q)) * Cx(sqrt q) = Cx(&1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ; SQRT_INV] THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN
    ASM_SIMP_TAC[SQRT_EQ_0; REAL_LT_IMP_LE; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN theta_pairs (k:A ring,m:A ring)
        ==> vsum c (\b:B. theta_lift_pairs (k,m) chi s mu d (act,ev)
                            (act (xb b,h1) (v0:X)) p) =
            Cx(sqrt q) * theta_lift_pairs (k,m) chi s mu d (act,ev) v0 p +
            Cx(sqrt q) *
            theta_lift_pairs (k,m) chi s mu d (act,ev)
              (act (ring_matrix_1 (adele_ring k),r) v1) p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(thhk_gen ["c";"wv";"u1";"u2";"a1";"a2"]
      THHK_PAIRS_LINEAR_SUM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `!b:B. b IN c
              ==> (ev:X->thhk_adele->complex)
                    (act p (act (xb b,h1) v0)) x =
                  ev (act (theta_pair_mul (k:A ring,m:A ring) p (xb b,h1))
                          v0) x`
      (fun th -> REWRITE_TAC[MATCH_MP VSUM_EQ th]) THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN theta_pairs (k:A ring,m:A ring)
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev)
              (act (x0,h2) (v0:X)) p =
            Cx(sqrt q) * theta_lift_pairs (k,m) chi s mu d (act,ev) v2 p`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!p. p IN theta_pairs (k:A ring,m:A ring)
          ==> vsum {0} (\i:num. theta_lift_pairs (k,m) chi s mu d (act,ev)
                                  (act (x0,h2) (v0:X)) p) =
              Cx(sqrt q) * theta_lift_pairs (k,m) chi s mu d (act,ev) v2 p +
              Cx(&0) * theta_lift_pairs (k,m) chi s mu d (act,ev) v2 p`
    MP_TAC THENL
     [MATCH_MP_TAC(thhk_gen ["c";"wv";"u1";"u2";"a1";"a2"]
        (INST_TYPE [`:num`,`:B`] THHK_PAIRS_LINEAR_SUM)) THEN
      ASM_REWRITE_TAC[FINITE_SING; VSUM_SING] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING];
      REWRITE_TAC[VSUM_SING; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN theta_pairs (k:A ring,m:A ring)
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) (v0:X) p =
            theta_lift_pairs (k,m) chi s mu d (act,ev) v1 p +
            theta_lift_pairs (k,m) chi s mu d (act,ev) v2 p`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!p. p IN theta_pairs (k:A ring,m:A ring)
          ==> vsum {0} (\i:num. theta_lift_pairs (k,m) chi s mu d (act,ev)
                                  (v0:X) p) =
              Cx(&1) * theta_lift_pairs (k,m) chi s mu d (act,ev) v1 p +
              Cx(&1) * theta_lift_pairs (k,m) chi s mu d (act,ev) v2 p`
    MP_TAC THENL
     [MATCH_MP_TAC(thhk_gen ["c";"wv";"u1";"u2";"a1";"a2"]
        (INST_TYPE [`:num`,`:B`] THHK_PAIRS_LINEAR_SUM)) THEN
      ASM_REWRITE_TAC[FINITE_SING; VSUM_SING; COMPLEX_MUL_LID] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[VSUM_SING; COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN theta_pairs (k:A ring,m:A ring)
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) (v1:X) p =
            chi r *
            theta_lift_pairs (k,m) chi s mu d (act,ev)
              (act (ring_matrix_1 (adele_ring k),r) v1) p`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`g0:thhk_gl`; `h:thhk_adele`] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
    SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring)) (g0:thhk_gl)`
    ASSUME_TAC THENL [ASM_SMT_TAC[THHK_GL_FACTS]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand)
       (thhk_gen ["v";"g";"h"]
         (thhk_spec ["u",`r:thhk_adele`] THETA_LIFT_PAIRS_NORM_ONE)) o
      lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `(g0:thhk_gl,ring_mul (adele_ring m) h r) =
      theta_pair_mul (k:A ring,m:A ring) (g0,h)
                     (ring_matrix_1 (adele_ring k),r)`
    SUBST1_TAC THENL
     [REWRITE_TAC[theta_pair_mul; PAIR_EQ] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[thhk_gen ["v";"p";"g'";"h'"] THETA_LIFT_PAIRS_MUL;
                 SQRT_1; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
          ring_matrix_det (adele_ring k) (g:thhk_gl) =
          ring_mul (adele_ring k) (adele_map k a)
                   (idelic_norm (k:A ring,m:A ring) I h)`
  THENL
   [POP_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:thhk_adele`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC_ALL(MATCH_MP rp
     (ASSUME `(x0:thhk_gl,h2:thhk_adele) IN
              theta_pairs (k:A ring,m:A ring)`))) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `p0:thhk_gl#thhk_adele =
      (ring_matrix_mul (adele_ring k)
        (ring_matrix_map (adele_map (k:A ring))
          (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
        g,h)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!b:B. b IN c
            ==> theta_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X)
                  (ring_matrix_mul (adele_ring k) g (xb b:thhk_gl)) =
                Cx(sqrt(inv q)) * chi h1 *
                theta_lift_pairs (k,m) chi s mu d (act,ev)
                  (act (xb b,h1) v0) p0`
    (fun th -> REWRITE_TAC[MATCH_MP VSUM_EQ th]) THENL
     [X_GEN_TAC `b:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `((xb:B->thhk_gl) b,h1:thhk_adele) IN theta_pairs (k:A ring,m:A ring)`
      (fun th -> MP_TAC(SPEC_ALL(MATCH_MP rp th))) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL THETA_LIFT_EQ_PAIRS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `Cx(sqrt(inv q)) * Cx(sqrt q) = Cx(&1)`)) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X) g = Cx(&0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC THLF_LIFT_OUTSIDE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X)
      (ring_matrix_mul (adele_ring k) g (x0:thhk_gl)) = Cx(&0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC THHK_THETA_LIFT_RIGHT_ZERO THEN
    EXISTS_TAC `h2:thhk_adele` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:B. b IN c
          ==> theta_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X)
                (ring_matrix_mul (adele_ring k) g (xb b:thhk_gl)) = Cx(&0)`
  (fun th -> REWRITE_TAC[MATCH_MP VSUM_EQ th]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC THHK_THETA_LIFT_RIGHT_ZERO THEN
    EXISTS_TAC `h1:thhk_adele` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_LID; COMPLEX_MUL_RZERO]);;

(* Inert case: the identity of K11 gives the sum 0, for every g.             *)
let THHK_HECKE_INERT_CORE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    (c:B->bool) yb g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        FINITE c /\
        (!b. b IN c ==> (yb b,ring_1(adele_ring m)) IN theta_pairs (k,m)) /\
        (!p x. p IN theta_pairs (k,m) /\ x IN ring_carrier(adele_ring m)
               ==> ev (act p v0) x +
                   vsum c
                    (\b. ev (act (theta_pair_mul (k,m) p
                                   (yb b,ring_1(adele_ring m))) v0) x) =
                   Cx(&0))
        ==> theta_lift (k,m) chi s mu d (act,ev) v0 g +
            vsum c (\b. theta_lift (k,m) chi s mu d (act,ev) v0
                          (ring_matrix_mul (adele_ring k) g (yb b))) =
            Cx(&0)`,
  let rp = ONCE_REWRITE_RULE[IMP_CONJ] THHK_THETA_LIFT_RIGHT_PAIR in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP THHK_DATUM_VECTOR) THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP THHK_DATUM_ACT th)) THEN
    ASSUME_TAC(GSYM(CONJUNCT2(MATCH_MP THHK_DATUM_ACT th)))) THEN
  SUBGOAL_THEN `(chi (ring_1(adele_ring (m:A ring))):complex) = Cx(&1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `hecke_character (m:A ring) chi` MP_TAC THENL
     [ASM_SMT_TAC[finite_order_hecke_character]; ALL_TAC] THEN
    REWRITE_TAC[hecke_character; group_homomorphism; UNIT_GROUP;
                UNIT_GROUP_COMPLEX_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `idele_norm (m:A ring) (ring_1(adele_ring m)) = &1`
  ASSUME_TAC THENL
   [MP_TAC(PART_MATCH (lhand o rand) IDELE_NORM_MUL
     `idele_norm (m:A ring)
       (ring_mul (adele_ring m) (ring_1(adele_ring m))
                                (ring_1(adele_ring m)))`) THEN
    MP_TAC(ISPECL [`m:A ring`; `ring_1(adele_ring (m:A ring))`]
      IDELE_NORM_POS) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN theta_pairs (k:A ring,m:A ring)
        ==> vsum c (\b:B. theta_lift_pairs (k,m) chi s mu d (act,ev)
                            (act (yb b,ring_1(adele_ring m)) (v0:X)) p) =
            --Cx(&1) * theta_lift_pairs (k,m) chi s mu d (act,ev) v0 p +
            Cx(&0) * theta_lift_pairs (k,m) chi s mu d (act,ev) v0 p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(thhk_gen ["c";"wv";"u1";"u2";"a1";"a2"]
      THHK_PAIRS_LINEAR_SUM) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!b:B. b IN c
            ==> (ev:X->thhk_adele->complex)
                  (act p (act (yb b,ring_1(adele_ring m)) v0)) x =
                ev (act (theta_pair_mul (k:A ring,m:A ring) p
                          (yb b,ring_1(adele_ring m))) v0) x`
    (fun th -> REWRITE_TAC[MATCH_MP VSUM_EQ th]) THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `!e v. e + v = Cx(&0) ==> v = --Cx(&1) * e + Cx(&0) * e`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
          ring_matrix_det (adele_ring k) (g:thhk_gl) =
          ring_mul (adele_ring k) (adele_map k a)
                   (idelic_norm (k:A ring,m:A ring) I h)`
  THENL
   [POP_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:thhk_adele`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC_ALL THETA_LIFT_EQ_PAIRS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC_ALL THLF_DIAG_PAIR) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `p0:thhk_gl#thhk_adele =
      (ring_matrix_mul (adele_ring k)
        (ring_matrix_map (adele_map (k:A ring))
          (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
        g,h)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!b:B. b IN c
            ==> theta_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X)
                  (ring_matrix_mul (adele_ring k) g (yb b:thhk_gl)) =
                theta_lift_pairs (k,m) chi s mu d (act,ev)
                  (act (yb b,ring_1(adele_ring m)) v0) p0`
    (fun th -> REWRITE_TAC[MATCH_MP VSUM_EQ th]) THENL
     [X_GEN_TAC `b:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `((yb:B->thhk_gl) b,ring_1(adele_ring m)) IN
        theta_pairs (k:A ring,m:A ring)`
      (fun th -> MP_TAC(SPEC_ALL(MATCH_MP rp th))) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[SQRT_1; COMPLEX_MUL_LID] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X) g = Cx(&0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC THLF_LIFT_OUTSIDE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:B. b IN c
          ==> theta_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X)
                (ring_matrix_mul (adele_ring k) g (yb b:thhk_gl)) = Cx(&0)`
  (fun th -> REWRITE_TAC[MATCH_MP VSUM_EQ th]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC THHK_THETA_LIFT_RIGHT_ZERO THEN
    EXISTS_TAC `ring_1(adele_ring (m:A ring))` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_LID]);;

(* G3 a for theta_lift: the Hecke relation at a split prime.                 *)
let THHK_THETA_LIFT_HECKE_SPLIT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    P P1 P2 w c g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
        prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
        ~(P1 = P2) /\
        w IN ring_carrier
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) P
            (ring_mat2 w
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              (ring_1
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))))
          = hecke_generator k P /\
        c SUBSET ring_carrier(ring_of_integers k) /\
        (!y. y IN ring_carrier(ring_of_integers k)
             ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> vsum c
              (\b. theta_lift (k,m) chi s mu d (act,ev) v0
                (ring_matrix_mul (adele_ring k) g
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) P
                      (ring_mat2 w
                        (finite_adele_map (ring_of_integers k,k) I b P)
                        (ring_0
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))
                        (ring_1
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))))))) +
            theta_lift (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k) g
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P
                    (ring_mat2
                      (ring_1
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P))) w)))) =
            (chi(uniformizer_idele m P1) + chi(uniformizer_idele m P2)) *
            theta_lift (k,m) chi s mu d (act,ev) v0 g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let u = MATCH_MP THHK_DATUM_UNRAMIFIED th in
    MP_TAC(SPECL [`P:A->bool`; `P1:A->bool`] u) THEN
    MP_TAC(SPECL [`P:A->bool`; `P2:A->bool`] u)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `residue_degree
      (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I P1 = 1 /\
    residue_degree (ring_of_integers k,ring_of_integers m) I P2 = 1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      QUADRATIC_UNRAMIFIED_PRIME_SPLIT_OR_INERT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`P:A->bool`; `Q:A->bool`] o
        MATCH_MP THHK_DATUM_UNRAMIFIED) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` (MP_TAC o last o CONJUNCTS)) THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPEC `P1:A->bool` th) THEN MP_TAC(SPEC `P2:A->bool` th)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      UNDISCH_TAC `~(P1:A->bool = P2)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_HECKE_LOCAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_character (m:A ring) chi` ASSUME_TAC THENL
   [UNDISCH_TAC `finite_order_hecke_character (m:A ring) chi` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_NORM) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:thhk_adele->complex`;
                 `P:A->bool`; `P1:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h1 = theta_local_idele (k:A ring,m:A ring) P P1 w` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `P2:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `P2:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_NORM) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:thhk_adele->complex`;
                 `P:A->bool`; `P2:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h2 = theta_local_idele (k:A ring,m:A ring) P P2 w` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `idele_norm (m:A ring) h1 =
    inv(&(ideal_norm (ring_of_integers (k:A ring)) P)) /\
    idele_norm m h2 = inv(&(ideal_norm (ring_of_integers k) P))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `h1:thhk_adele`]
      IDELE_NORM_IDELIC_NORM) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `h2:thhk_adele`]
      IDELE_NORM_IDELIC_NORM) THEN
    ASM_SIMP_TAC[IDELE_NORM_UNIFORMIZER_IDELE] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A->bool`]
    THHK_RESIDUE_REPRESENTATIVES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b:A. b IN c
          ==>
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P
                    (ring_mat2 w
                      (finite_adele_map (ring_of_integers k,k) I b P)
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_1
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P))))),h1:thhk_adele) IN
                theta_pairs (k:A ring,m:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `b:A`]
      THHK_HECKE_MATRICES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[THLF_IN_PAIRS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) P
         (ring_mat2
           (ring_1
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
           (ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
           (ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
           w)),h2:thhk_adele) IN theta_pairs (k:A ring,m:A ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `ring_0 k:A`]
      THHK_HECKE_MATRICES) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    REWRITE_TAC[THLF_IN_PAIRS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o thhk_spec [] o MATCH_MP THHK_DATUM_HECKE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:X` (X_CHOOSE_THEN `v2:X`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(thhk_spec
   ["xb",`\b:A. finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) P
         (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
           (ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
           (ring_1
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)))))`;
    "x0",`finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P
        (ring_mat2
          (ring_1 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
          (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
          (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
          w))`;
    "q",`&(ideal_norm (ring_of_integers (k:A ring)) P):real`]
   (INST_TYPE [`:A`,`:B`] THHK_HECKE_SPLIT_CORE)) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[]);;

(* G3 b for theta_lift: the Hecke relation at an inert prime, for every g.   *)
let THHK_THETA_LIFT_HECKE_INERT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    P Q w c g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2 /\
        w IN ring_carrier
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) P
            (ring_mat2 w
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              (ring_1
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))))
          = hecke_generator k P /\
        c SUBSET ring_carrier(ring_of_integers k) /\
        (!y. y IN ring_carrier(ring_of_integers k)
             ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> theta_lift (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k) g
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P
                    (ring_mat2
                      (ring_1
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P))) w)))) +
            vsum c
              (\b. theta_lift (k,m) chi s mu d (act,ev) v0
                (ring_matrix_mul (adele_ring k) g
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) P
                      (ring_mat2 w
                        (finite_adele_map (ring_of_integers k,k) I b P)
                        (ring_0
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))
                        (ring_1
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))))))) =
            Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A->bool`]
    THHK_RESIDUE_REPRESENTATIVES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THHK_IDELIC_NORM_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b:A. b IN c ==> b IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_gl_embedding k
     (local_gl_embedding (ring_of_integers k) P
       (ring_mat2
         (ring_1 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         w)) IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `ring_0 k:A`]
      THHK_HECKE_MATRICES) THEN
    ASM_REWRITE_TAC[RING_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN c
          ==>
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P
                    (ring_mat2 w
                      (finite_adele_map (ring_of_integers k,k) I b P)
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_inv
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) w))),ring_1(adele_ring m))
                IN
              theta_pairs (k:A ring,m:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `b:A`]
      THHK_HECKE_MATRICES) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[THLF_IN_PAIRS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o thhk_gen ["p";"x"] o
    MATCH_MP THHK_DATUM_HECKE_INERT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(thhk_spec
   ["yb",`\b:A. finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) P
         (ring_mat2 w (finite_adele_map (ring_of_integers k,k) I b P)
           (ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
           (ring_inv
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))
             w)))`;
    "g",`ring_matrix_mul (adele_ring k) (g:thhk_gl)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) P
          (ring_mat2
            (ring_1
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
            (ring_0
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
            (ring_0
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
            w)))`]
   (INST_TYPE [`:A`,`:B`] THHK_HECKE_INERT_CORE)) THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`; `b:A`]
    THHK_HECKE_MATRICES) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP THHK_GL_FACTS th)
    with Failure _ -> ALL_TAC) THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Step d: the level lift and the index set 0..N(P).                         *)
(* ------------------------------------------------------------------------- *)

let THHK_TRANSVERSAL_ELEMENT = prove
 (`!(k:A ring) (m:A ring) s0 R t.
        theta_unit_transversal (k,m) s0 R /\ t IN R
        ==> ring_unit (adele_ring k) t /\
            FST t = ring_1(infinite_adele_ring k) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(P IN s0)
                 ==> SND t P =
                     ring_1(fraction_ring
                             (adic_completion_ring (ring_of_integers k) P)))`,
  REWRITE_TAC[theta_unit_transversal; unit_ideles_outside; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* dg(t), t in the transversal, commutes with the matrices at a prime        *)
(* outside s0.                                                               *)
let THHK_TRANSVERSAL_DIAGONAL = prove
 (`!(k:A ring) (m:A ring) s0 R P t
    (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
        number_field k /\ theta_unit_transversal (k,m) s0 R /\ t IN R /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        x IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (ring_1(adele_ring k)) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P x))
             (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                          (ring_1(adele_ring k))) =
            ring_matrix_mul (adele_ring k)
             (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                          (ring_1(adele_ring k)))
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s0:(A->bool)->bool`;
                 `R:thhk_adele->bool`; `t:thhk_adele`]
    THHK_TRANSVERSAL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `P:A->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring (k:A ring))) =
    finite_gl_embedding k
     (ring_mat2 (SND t)
       (ring_0(finite_adele_ring(ring_of_integers k)))
       (ring_0(finite_adele_ring(ring_of_integers k)))
       (ring_1(finite_adele_ring(ring_of_integers k))))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; finite_gl_embedding;
             LAMBDA_BETA; ARITH; RING_MAT2_COMPONENT] THEN
    REWRITE_TAC[adele_ring; PROD_RING] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN
    PURE_REWRITE_TAC[PAIR_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `dm = ring_mat2 (SND (t:thhk_adele))
          (ring_0(finite_adele_ring(ring_of_integers (k:A ring))))
          (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k)))` THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers (k:A ring)))
      (dm:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) /\
    ring_matrix_map
     (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x (P:A->bool)) dm =
    ring_matrix_1
     (fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dm" THEN
    REWRITE_TAC[RING_MATRIX_MAT2; RING_MATRIX_MAP_MAT2; RING_0; RING_1] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(t:thhk_adele) IN ring_carrier(adele_ring k)` THEN
      REWRITE_TAC[adele_ring; PROD_RING] THEN
      SPEC_TAC(`t:thhk_adele`,`t:thhk_adele`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
                      RING_OF_INTEGERS] THEN
      REWRITE_TAC[GSYM RING_MATRIX_SCALAR_1; RING_MAT2_EQ_SCALAR]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THHK_GL_FACTS) THEN
  ASM_SIMP_TAC[GSYM ADELICGL2_FGE_MUL; ADELICGL2_LGE_RING_MATRIX] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FINITE_ADELE_MATRIX_LOCAL_COMM THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* The level lift at g y for y commuting with the dg(t).                     *)
let THHK_THETA_LEVEL_LIFT_RIGHT = prove
 (`!(k:A ring) (m:A ring) chi s mu d act ev (v:X) R g y.
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        (!t. t IN R
             ==> ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                             (ring_1(adele_ring k)) IN
                 group_carrier(general_linear_group(adele_ring k)) /\
                 ring_matrix_mul (adele_ring k) y
                  (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                               (ring_1(adele_ring k))) =
                 ring_matrix_mul (adele_ring k)
                  (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                               (ring_1(adele_ring k))) y)
        ==> theta_level_lift (k,m) chi s mu d (act,ev) v R
              (ring_matrix_mul (adele_ring k) g y) =
            vsum R (\t. theta_lift (k,m) chi s mu d (act,ev) v
                          (ring_matrix_mul (adele_ring k)
                            (ring_matrix_mul (adele_ring k) g
                              (ring_mat2 t (ring_0(adele_ring k))
                                           (ring_0(adele_ring k))
                                           (ring_1(adele_ring k))))
                            y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_level_lift] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:thhk_adele` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:thhk_adele`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP THHK_GL_FACTS th)
    with Failure _ -> ALL_TAC) THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC]);;

(* A relation for theta_lift with matrices that commute with the dg(t)       *)
(* passes to theta_level_lift.                                               *)
let THHK_THETA_LEVEL_LIFT_TRANSFER = prove
 (`!(k:A ring) (m:A ring) chi s mu d act ev (v:X) R (c:B->bool) xb x0 lam g.
        FINITE R /\ FINITE c /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        x0 IN group_carrier(general_linear_group(adele_ring k)) /\
        (!b. b IN c
             ==> xb b IN group_carrier(general_linear_group(adele_ring k))) /\
        (!t. t IN R
             ==> ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                             (ring_1(adele_ring k)) IN
                 group_carrier(general_linear_group(adele_ring k)) /\
                 ring_matrix_mul (adele_ring k) x0
                  (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                               (ring_1(adele_ring k))) =
                 ring_matrix_mul (adele_ring k)
                  (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                               (ring_1(adele_ring k))) x0 /\
                 (!b. b IN c
                      ==> ring_matrix_mul (adele_ring k) (xb b)
                           (ring_mat2 t (ring_0(adele_ring k))
                                        (ring_0(adele_ring k))
                                        (ring_1(adele_ring k))) =
                          ring_matrix_mul (adele_ring k)
                           (ring_mat2 t (ring_0(adele_ring k))
                                        (ring_0(adele_ring k))
                                        (ring_1(adele_ring k))) (xb b))) /\
        (!g. g IN group_carrier(general_linear_group(adele_ring k))
             ==> vsum c (\b. theta_lift (k,m) chi s mu d (act,ev) v
                               (ring_matrix_mul (adele_ring k) g (xb b))) +
                 theta_lift (k,m) chi s mu d (act,ev) v
                   (ring_matrix_mul (adele_ring k) g x0) =
                 lam * theta_lift (k,m) chi s mu d (act,ev) v g)
        ==> vsum c (\b. theta_level_lift (k,m) chi s mu d (act,ev) v R
                          (ring_matrix_mul (adele_ring k) g (xb b))) +
            theta_level_lift (k,m) chi s mu d (act,ev) v R
              (ring_matrix_mul (adele_ring k) g x0) =
            lam * theta_level_lift (k,m) chi s mu d (act,ev) v R g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(general_linear_group(adele_ring k)) /\
        (!t. t IN R
             ==> ring_matrix_mul (adele_ring k) y
                  (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                               (ring_1(adele_ring k))) =
                 ring_matrix_mul (adele_ring k)
                  (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                               (ring_1(adele_ring k))) y)
        ==> theta_level_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v:X) R
              (ring_matrix_mul (adele_ring k) g y) =
            vsum R (\t. theta_lift (k,m) chi s mu d (act,ev) v
                          (ring_matrix_mul (adele_ring k)
                            (ring_matrix_mul (adele_ring k) g
                              (ring_mat2 t (ring_0(adele_ring k))
                                           (ring_0(adele_ring k))
                                           (ring_1(adele_ring k))))
                            y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC THHK_THETA_LEVEL_LIFT_RIGHT THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:B. b IN c
          ==> theta_level_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v:X) R
                (ring_matrix_mul (adele_ring k) g (xb b)) =
              vsum R (\t. theta_lift (k,m) chi s mu d (act,ev) v
                            (ring_matrix_mul (adele_ring k)
                              (ring_matrix_mul (adele_ring k) g
                                (ring_mat2 t (ring_0(adele_ring k))
                                             (ring_0(adele_ring k))
                                             (ring_1(adele_ring k))))
                              (xb b)))`
  (fun th -> REWRITE_TAC[MATCH_MP VSUM_EQ th]) THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_level_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v:X) R
      (ring_matrix_mul (adele_ring k) g x0) =
    vsum R (\t. theta_lift (k,m) chi s mu d (act,ev) v
                  (ring_matrix_mul (adele_ring k)
                    (ring_matrix_mul (adele_ring k) g
                      (ring_mat2 t (ring_0(adele_ring k))
                                   (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))))
                    x0))`
  SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[theta_level_lift] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD; GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:thhk_adele` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP]);;

(* The relations for theta_level_lift with the matrices E[w b; 0 1], b in c, *)
(* and E[1 0; 0 w].                                                          *)
let THHK_THETA_LEVEL_LIFT_HECKE_SPLIT_EXPLICIT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    P P1 P2 w c g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
        prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
        ~(P1 = P2) /\
        w IN ring_carrier
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P
              (ring_mat2 w
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k)
                      P)))))) = hecke_generator k P /\
        c SUBSET ring_carrier(ring_of_integers k) /\
        (!y. y IN ring_carrier(ring_of_integers k)
             ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> vsum c
              (\b. theta_level_lift (k,m) chi s mu d (act,ev) v0 R
                (ring_matrix_mul (adele_ring k) g
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) P
                      (ring_mat2 w
                        (finite_adele_map (ring_of_integers k,k) I b P)
                        (ring_0
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))
                        (ring_1
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))))))) +
            theta_level_lift (k,m) chi s mu d (act,ev) v0 R
              (ring_matrix_mul (adele_ring k) g
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P
                    (ring_mat2
                      (ring_1
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P))) w)))) =
            (chi(uniformizer_idele m P1) + chi(uniformizer_idele m P2)) *
            theta_level_lift (k,m) chi s mu d (act,ev) v0 R g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A->bool`]
    THHK_RESIDUE_REPRESENTATIVES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (R:thhk_adele->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `theta_unit_transversal (k:A ring,m:A ring) s0 R` THEN
    SIMP_TAC[theta_unit_transversal];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:A. b IN c ==> b IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC THHK_THETA_LEVEL_LIFT_TRANSFER THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `ring_0 k:A`]
      THHK_HECKE_MATRICES) THEN
    ASM_REWRITE_TAC[RING_0] THEN SIMP_TAC[];
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `b:A`]
      THHK_HECKE_MATRICES) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `t:thhk_adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `ring_0 k:A`]
      THHK_HECKE_LOCAL_MATRICES) THEN
    ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `s0:(A->bool)->bool`; `R:thhk_adele->bool`;
      `P:A->bool`; `t:thhk_adele`;
      `(ring_mat2
          (ring_1
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                P)))
          (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
          (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
          w)`]
     THHK_TRANSVERSAL_DIAGONAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `b:A`]
      THHK_HECKE_LOCAL_MATRICES) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `s0:(A->bool)->bool`; `R:thhk_adele->bool`;
      `P:A->bool`; `t:thhk_adele`;
      `(ring_mat2 w (finite_adele_map (ring_of_integers (k:A ring),k) I b P)
          (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
          (ring_1
            (fraction_ring(adic_completion_ring (ring_of_integers k) P))))`]
     THHK_TRANSVERSAL_DIAGONAL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `g':thhk_gl` THEN DISCH_TAC THEN
    MATCH_MP_TAC(thhk_gen ["g"] THHK_THETA_LIFT_HECKE_SPLIT) THEN
    ASM_REWRITE_TAC[]]);;

let THHK_THETA_LEVEL_LIFT_HECKE_INERT_EXPLICIT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    P Q w c g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2 /\
        w IN ring_carrier
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P
              (ring_mat2 w
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers k)
                      P)))))) = hecke_generator k P /\
        c SUBSET ring_carrier(ring_of_integers k) /\
        (!y. y IN ring_carrier(ring_of_integers k)
             ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> vsum c
              (\b. theta_level_lift (k,m) chi s mu d (act,ev) v0 R
                (ring_matrix_mul (adele_ring k) g
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) P
                      (ring_mat2 w
                        (finite_adele_map (ring_of_integers k,k) I b P)
                        (ring_0
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))
                        (ring_1
                          (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)))))))) +
            theta_level_lift (k,m) chi s mu d (act,ev) v0 R
              (ring_matrix_mul (adele_ring k) g
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P
                    (ring_mat2
                      (ring_1
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                      (ring_0
                        (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P))) w)))) =
            Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A->bool`]
    THHK_RESIDUE_REPRESENTATIVES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (R:thhk_adele->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `theta_unit_transversal (k:A ring,m:A ring) s0 R` THEN
    SIMP_TAC[theta_unit_transversal];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:A. b IN c ==> b IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[COMPLEX_MUL_LZERO]
   `!(a:complex) z. a = Cx(&0) * z ==> a = Cx(&0)`) THEN
  EXISTS_TAC
   `theta_level_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X) R g` THEN
  MATCH_MP_TAC THHK_THETA_LEVEL_LIFT_TRANSFER THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `ring_0 k:A`]
      THHK_HECKE_MATRICES) THEN
    ASM_REWRITE_TAC[RING_0] THEN SIMP_TAC[];
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `b:A`]
      THHK_HECKE_MATRICES) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `t:thhk_adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `ring_0 k:A`]
      THHK_HECKE_LOCAL_MATRICES) THEN
    ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `s0:(A->bool)->bool`; `R:thhk_adele->bool`;
      `P:A->bool`; `t:thhk_adele`;
      `(ring_mat2
          (ring_1
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                P)))
          (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
          (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
          w)`]
     THHK_TRANSVERSAL_DIAGONAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `w:(num->A->bool)#(num->A->bool)->bool`; `b:A`]
      THHK_HECKE_LOCAL_MATRICES) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `s0:(A->bool)->bool`; `R:thhk_adele->bool`;
      `P:A->bool`; `t:thhk_adele`;
      `(ring_mat2 w (finite_adele_map (ring_of_integers (k:A ring),k) I b P)
          (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
          (ring_1
            (fraction_ring(adic_completion_ring (ring_of_integers k) P))))`]
     THHK_TRANSVERSAL_DIAGONAL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    ONCE_REWRITE_TAC[COMPLEX_ADD_SYM] THEN
    X_GEN_TAC `g':thhk_gl` THEN DISCH_TAC THEN
    MATCH_MP_TAC(thhk_gen ["g"] THHK_THETA_LIFT_HECKE_INERT) THEN
    ASM_REWRITE_TAC[]]);;

let THETA_LEVEL_LIFT_HECKE_SPLIT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    P P1 P2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
        prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
        ~(P1 = P2)
        ==> ?reps.
              (!i. i IN 0..ideal_norm (ring_of_integers k) P
                   ==> reps i IN
                       group_setmul (general_linear_group (adele_ring k))
                         (right_coset (general_linear_group (adele_ring k))
                             (adelic_level_one k N INTER
                               finite_adelic_gl_subgroup k)
                             (hecke_generator k P))
                         (adelic_level_one k N INTER finite_adelic_gl_subgroup
                             k)) /\
              (!x. x IN group_setmul (general_linear_group (adele_ring k))
                          (right_coset (general_linear_group (adele_ring k))
                              (adelic_level_one k N INTER
                                finite_adelic_gl_subgroup k)
                              (hecke_generator k P))
                          (adelic_level_one k N INTER finite_adelic_gl_subgroup
                              k)
                   ==> ?i. i IN 0..ideal_norm (ring_of_integers k) P /\
                           left_coset (general_linear_group (adele_ring k)) x
                             (adelic_level_one k N INTER
                               finite_adelic_gl_subgroup k) =
                           left_coset (general_linear_group (adele_ring k))
                             (reps i)
                             (adelic_level_one k N INTER
                               finite_adelic_gl_subgroup k)) /\
              (!i j. i IN 0..ideal_norm (ring_of_integers k) P /\
                     j IN 0..ideal_norm (ring_of_integers k) P /\
                     left_coset (general_linear_group (adele_ring k)) (reps i)
                       (adelic_level_one k N INTER finite_adelic_gl_subgroup k)
                       =
                     left_coset (general_linear_group (adele_ring k)) (reps j)
                       (adelic_level_one k N INTER finite_adelic_gl_subgroup k)
                     ==> i = j) /\
              !g. g IN group_carrier(general_linear_group(adele_ring k))
                  ==> vsum (0..ideal_norm (ring_of_integers k) P)
                           (\i. theta_level_lift (k,m) chi s mu d (act,ev) v0 R
                                  (ring_matrix_mul (adele_ring k) g
                                                   (reps i))) =
                      (chi(uniformizer_idele m P1) +
                       chi(uniformizer_idele m P2)) *
                      theta_level_lift (k,m) chi s mu d (act,ev) v0 R g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THHK_DATUM_LEVEL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `N:A->bool`]
    THHK_HECKE_COSET_SYSTEM_NUMSEG) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(num->A->bool)#(num->A->bool)->bool`
   (X_CHOOSE_THEN `c:A->bool` (X_CHOOSE_THEN `reps:num->thhk_gl`
     STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `reps:num->thhk_gl` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_coset_system])
  THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:thhk_gl` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[BETA_RULE(ISPEC
   `\y:thhk_gl. theta_level_lift (k:A ring,m:A ring) chi s mu d (act,ev)
                  (v0:X) R (ring_matrix_mul (adele_ring k) g y)` th)]) THEN
  MATCH_MP_TAC(SPEC_ALL THHK_THETA_LEVEL_LIFT_HECKE_SPLIT_EXPLICIT) THEN
  ASM_REWRITE_TAC[]);;

let THETA_LEVEL_LIFT_HECKE_INERT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    P Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2
        ==> ?reps.
              (!i. i IN 0..ideal_norm (ring_of_integers k) P
                   ==> reps i IN
                       group_setmul (general_linear_group (adele_ring k))
                         (right_coset (general_linear_group (adele_ring k))
                             (adelic_level_one k N INTER
                               finite_adelic_gl_subgroup k)
                             (hecke_generator k P))
                         (adelic_level_one k N INTER finite_adelic_gl_subgroup
                             k)) /\
              (!x. x IN group_setmul (general_linear_group (adele_ring k))
                          (right_coset (general_linear_group (adele_ring k))
                              (adelic_level_one k N INTER
                                finite_adelic_gl_subgroup k)
                              (hecke_generator k P))
                          (adelic_level_one k N INTER finite_adelic_gl_subgroup
                              k)
                   ==> ?i. i IN 0..ideal_norm (ring_of_integers k) P /\
                           left_coset (general_linear_group (adele_ring k)) x
                             (adelic_level_one k N INTER
                               finite_adelic_gl_subgroup k) =
                           left_coset (general_linear_group (adele_ring k))
                             (reps i)
                             (adelic_level_one k N INTER
                               finite_adelic_gl_subgroup k)) /\
              (!i j. i IN 0..ideal_norm (ring_of_integers k) P /\
                     j IN 0..ideal_norm (ring_of_integers k) P /\
                     left_coset (general_linear_group (adele_ring k)) (reps i)
                       (adelic_level_one k N INTER finite_adelic_gl_subgroup k)
                       =
                     left_coset (general_linear_group (adele_ring k)) (reps j)
                       (adelic_level_one k N INTER finite_adelic_gl_subgroup k)
                     ==> i = j) /\
              !g. g IN group_carrier(general_linear_group(adele_ring k))
                  ==> vsum (0..ideal_norm (ring_of_integers k) P)
                           (\i. theta_level_lift (k,m) chi s mu d (act,ev) v0 R
                                  (ring_matrix_mul (adele_ring k) g
                                                   (reps i))) =
                      Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THHK_DATUM_LEVEL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `N:A->bool`]
    THHK_HECKE_COSET_SYSTEM_NUMSEG) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(num->A->bool)#(num->A->bool)->bool`
   (X_CHOOSE_THEN `c:A->bool` (X_CHOOSE_THEN `reps:num->thhk_gl`
     STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `reps:num->thhk_gl` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_coset_system])
  THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:thhk_gl` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[BETA_RULE(ISPEC
   `\y:thhk_gl. theta_level_lift (k:A ring,m:A ring) chi s mu d (act,ev)
                  (v0:X) R (ring_matrix_mul (adele_ring k) g y)` th)]) THEN
  MATCH_MP_TAC(SPEC_ALL THHK_THETA_LEVEL_LIFT_HECKE_INERT_EXPLICIT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Step e: the scalar det(hecke_generator k P).                              *)
(* ------------------------------------------------------------------------- *)

(* The value of theta_central_character at uniformizer_idele k P.            *)
let THHK_CENTRAL_CHARACTER_SPLIT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 P P1 P2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
        prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
        ~(P1 = P2)
        ==> theta_central_character (k,m) chi eps (uniformizer_idele k P) =
            inv(Cx(&(ideal_norm (ring_of_integers k) P))) *
            (chi(uniformizer_idele m P1) * chi(uniformizer_idele m P2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[theta_central_character] THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:A->bool` o
    MATCH_MP THHK_DATUM_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`;
                 `P2:A->bool`] THHK_SPLIT_PRIMES_ABOVE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] THHK_HECKE_GENERATOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(num->A->bool)#(num->A->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_HECKE_LOCAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`;
                 `P2:A->bool`; `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_ADELE_TRANSPORT_LOCAL_IDELE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_NORM) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:thhk_adele->complex`;
                 `P:A->bool`; `P1:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_CHARACTER) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `h1 = theta_local_idele (k:A ring,m:A ring) P P1 w` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `P2:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:thhk_adele->complex`;
                 `P:A->bool`; `P2:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_CHARACTER) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `h2 = theta_local_idele (k:A ring,m:A ring) P P2 w` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(chi (ring_mul (adele_ring (m:A ring)) h1 h2):complex) = chi h1 * chi h2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `hecke_character (m:A ring) chi` THEN
    REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(eps (uniformizer_idele (k:A ring) P):complex) = Cx(&1)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `h1:thhk_adele` o el 3 o CONJUNCTS o
      MATCH_MP THHK_DATUM_EPS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDELE_NORM_UNIFORMIZER_IDELE; CX_INV] THEN
  CONV_TAC COMPLEX_RING);;

let THHK_CENTRAL_CHARACTER_INERT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 P Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2
        ==> theta_central_character (k,m) chi eps (uniformizer_idele k P) =
            inv(Cx(&(ideal_norm (ring_of_integers k) P))) *
            --chi(uniformizer_idele m Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[theta_central_character] THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:A->bool` o
    MATCH_MP THHK_DATUM_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] THHK_HECKE_GENERATOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(num->A->bool)#(num->A->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_HECKE_LOCAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
        ==> ramification_index
              (ring_of_integers (k:A ring),ring_of_integers (m:A ring))
              I Q = 1`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `Q:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_ADELE_TRANSPORT_LOCAL_IDELE_INERT) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `Q:A->bool`]
    THHK_INERT_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:thhk_adele->complex`;
                 `P:A->bool`; `Q:A->bool`;
                 `w:(num->A->bool)#(num->A->bool)->bool`]
    THHK_THETA_LOCAL_IDELE_CHARACTER) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`P:A->bool`; `Q:A->bool`] o el 4 o
    CONJUNCTS o MATCH_MP THHK_DATUM_EPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[IDELE_NORM_UNIFORMIZER_IDELE; CX_INV] THEN
  CONV_TAC COMPLEX_RING);;

let THETA_LEVEL_LIFT_HECKE_DET_SPLIT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    P P1 P2 g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
        prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
        ~(P1 = P2) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> theta_level_lift (k,m) chi s mu d (act,ev) v0 R
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k)
                  (ring_matrix_det (adele_ring k) (hecke_generator k P))) g) =
            inv(Cx(&(ideal_norm (ring_of_integers k) P))) *
            (chi(uniformizer_idele m P1) * chi(uniformizer_idele m P2)) *
            theta_level_lift (k,m) chi s mu d (act,ev) v0 R g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] THHK_HECKE_GENERATOR_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MP_TAC(thhk_spec ["z",`uniformizer_idele (k:A ring) P`]
    THETA_LEVEL_LIFT_CENTRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thhk_adele->complex`; `S:X->bool`;
    `act:thhk_gl#thhk_adele->X->X`; `ev:X->thhk_adele->complex`;
    `eps:thhk_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
    `P:A->bool`; `P1:A->bool`; `P2:A->bool`]
   THHK_CENTRAL_CHARACTER_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `finite_order_hecke_character (m:A ring) chi` THEN
    SIMP_TAC[finite_order_hecke_character];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let THETA_LEVEL_LIFT_HECKE_DET_INERT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    P Q g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2 /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> theta_level_lift (k,m) chi s mu d (act,ev) v0 R
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k)
                  (ring_matrix_det (adele_ring k) (hecke_generator k P))) g) =
            inv(Cx(&(ideal_norm (ring_of_integers k) P))) *
            --chi(uniformizer_idele m Q) * theta_level_lift (k,m) chi s mu d
              (act,ev) v0 R g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] THHK_HECKE_GENERATOR_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MP_TAC(thhk_spec ["z",`uniformizer_idele (k:A ring) P`]
    THETA_LEVEL_LIFT_CENTRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thhk_adele->complex`; `S:X->bool`;
    `act:thhk_gl#thhk_adele->X->X`; `ev:X->thhk_adele->complex`;
    `eps:thhk_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
    `P:A->bool`; `Q:A->bool`]
   THHK_CENTRAL_CHARACTER_INERT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `finite_order_hecke_character (m:A ring) chi` THEN
    SIMP_TAC[finite_order_hecke_character];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The end of the file: the abbreviations and the interface.                 *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "thhk_adele";;
remove_type_abbrev "thhk_gl";;

the_interface := thetahecke_saved_interface;;
