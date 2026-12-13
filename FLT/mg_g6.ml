(* ========================================================================= *)
(* The Galois representation of an eigenform of weight 2 on Gamma_1(M) at a  *)
(* prime q that divides M once and at which the character is ramified: the   *)
(* relations of the inertia group and of the Frobenius elements at q.        *)
(*                                                                           *)
(* Let f be an eigenform of weight 2 on Gamma_1(M) with character chi, o1 a  *)
(* complete discrete valuation ring of characteristic 0 with finite residue  *)
(* field in which the prime lp is not a unit, and b l, e l elements of a     *)
(* ring s, mapped to o1 by ph, that an injective homomorphism toC of s into  *)
(* the complex numbers sends to a_l(f) and to chi l at the primes l outside  *)
(* M and a finite set ps that holds lp; let q be a prime other than lp that  *)
(* divides M once, with 5 <= M / q, such that chi is not trivial on the      *)
(* classes congruent to 1 modulo M / q, and toC (b q) = a_q(f). The file     *)
(* proves for all k, h, o1, s and all such data (the theorem ML_G6) that     *)
(* there are a finite extension o2 of o1 and a representation r of the       *)
(* Galois group in GL_2(o2), adic, unramified outside M lp, with the         *)
(* characteristic polynomials X^2 - b_l X + e_l l at the Frobenius elements, *)
(* such that for sg in the inertia group at a place over q that raises the   *)
(* q-th roots of unity to the power u (a prime outside M and ps, congruent   *)
(* to 1 modulo M / q) and a Frobenius element fq at that place               *)
(*                                                                           *)
(*   (r sg - 1) (r sg - e_u) = 0,       (r fq - b_q) (r sg - e_u) = 0.       *)
(*                                                                           *)
(*   JONE_EIGENFORM_POINT_HECKE_Q   at a point lam of the Hecke algebra of   *)
(*     J_1(M) with the eigenvalues of f, lam (T_q) b_q = q (G6_TIE for       *)
(*     primitive forms, carried to the eigenform f by the primitive form     *)
(*     under it, GAMMA1_EIGENFORM_WITH_PRIMITIVE_FORM);                      *)
(*   JONE_EIGENFORM_FIXED_VECTOR    o2 and r as above with, at every place   *)
(*     over q, a vector x other than 0 that the inertia group fixes and on   *)
(*     which the Frobenius elements act by b_q;                              *)
(*   ML_G6                          o2 and r with the two relations.         *)
(*                                                                           *)
(* The proof of the second: the point lam of f in an algebraic closure om of *)
(* the fraction field of o1 (EXISTS_RING_HOM_RATIONAL_HECKE_ALGEBRA_ONE_MUL_ *)
(* EQ) and its ring of coefficients o2 (COMPLETE_DVR_POINT_RING); lam kills  *)
(* the sum of the diamond operators congruent to 1 modulo M / q (JONE_POINT_ *)
(* DIAMOND_SUM_ZERO); the representation of the point with a vector x fixed  *)
(* by inertia and lam (T_q) (r fq x) = q x is JONE_FIXED_POINT (the fixed    *)
(* vector at a point); with lam (T_q) b_q = q, r fq x = b_q x. The third     *)
(* follows by the determinant of r on the inertia group (MG_DET_INERTIA_F)   *)
(* and the relations RING_MATRIX_FIXED_VECTOR_REL1, _REL3 of FLT/            *)
(* mg_fixed_vector_rel.ml.                                                   *)
(*                                                                           *)
(* No new definitions. The statements are read under prioritize_int,         *)
(* prioritize_complex, prioritize_num, prioritize_real (the order of         *)
(* FLT/ml_inputs.ml) with type_invention_error on; the interface and         *)
(* the flag are restored at the end.                                         *)
(* ========================================================================= *)

let mg_g6_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tate_torsion.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_siegel.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_fixed_vector_rel.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "100/sqrt.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_top_character.ml";;
type_invention_error := false;;
needs "FLT/mg_ops_inputs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_point_ring.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_jone_diamond_sum.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_eigen_primitive.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_jone_fixed_point.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_end.ml";;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_tie_end.ml";;

let mg_g6_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* lam (T_q) b_q = q at the point of an eigenform: from the statement for    *)
(* primitive forms, at the primitive form under the eigenform.               *)
(* ========================================================================= *)

let JONE_EIGENFORM_POINT_HECKE_Q = prove
 (`!(k:B ring) (h:real->B) (om:C ring) (s:A ring)
   (M:num) (chi:num->complex) (f:complex->complex) (p:num) (ps:num->bool)
   io (toC:A->complex) (psi:A->C) (b:num->A) (e:num->A) (q:num) lam.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ dirichlet_character M chi /\
    gamma1_eigenform_with M 2 chi f /\
    prime p /\ FINITE ps /\ field om /\
    ring_homomorphism (padic_number_field p,om) io /\
    ring_homomorphism(s,complex_ring) toC /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ toC x = toC y
           ==> x = y) /\
    ring_homomorphism(s,om) psi /\
    (!n. b n IN ring_carrier s /\ e n IN ring_carrier s) /\
    (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
         ==> toC (b l) = qcoefficient (&1) f l /\ toC (e l) = chi l) /\
    prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
    (?d. coprime(d,M) /\ (d == 1) (mod (M DIV q)) /\ ~(chi d = Cx(&1))) /\
    toC (b q) = qcoefficient (&1) f q
    ==> let ee = hecke_module_one_bar k h M
        and vm = rational_tate_module (jone k h M) p in
        let hk = rational_hecke_algebra_one (jone k h M) p ee
        and dia = rational_diamond_one (jone k h M) p ee
        and tl = rational_hecke_one (jone k h M) p ee in
        ring_homomorphism(hk,om) lam /\
        (!c. c IN ring_carrier(padic_number_field p)
             ==> lam (RESTRICTION (group_carrier(FST vm)) (SND vm c)) =
                 io c) /\
        (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
             ==> ring_mul om (lam (tl l)) (psi (e l)) = psi (b l) /\
                 ring_mul om (lam (dia l)) (psi (e l)) = ring_1 om)
        ==> ring_mul om (lam (tl q)) (psi (b q)) = ring_of_num om q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "vals" (el 13 (CONJUNCTS th))) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lamc") (LABEL_TAC "lamt"))) THEN
  MP_TAC(SPECL [`M:num`; `2`; `chi:num->complex`; `f:complex->complex`]
    GAMMA1_EIGENFORM_WITH_PRIMITIVE_FORM) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `chi0:num->complex`
   (X_CHOOSE_THEN `gf:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c0")
         (CONJUNCTS_THEN2 (LABEL_TAC "a0") (LABEL_TAC "aq"))))))))) THEN
  SUBGOAL_THEN `~(M0 = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `hecke_diamond_inputs_all (k:B ring) (h:real->B) M`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_DIAMOND_INPUTS_ALL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `q divides M0` ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [TAUT `t <=> ~ ~t`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `M0 divides (M DIV q)` ASSUME_TAC THENL
     [MP_TAC(fst(EQ_IMP_RULE(SPECL [`q:num`; `M:num`] DIVIDES_DIV_MULT))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `coprime(q:num,M0)` MP_TAC THENL
       [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
      UNDISCH_TAC `M0 divides M` THEN
      SPEC_TAC(`M DIV q`,`n:num`) THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    UNDISCH_TAC `~((chi:num->complex) d = Cx(&1))` THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(chi0:num->complex) d` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "c0" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(chi0:num->complex) 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `M0:num` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
      EXISTS_TAC `M DIV q` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIRICHLET_CHARACTER_EQ_1 THEN EXISTS_TAC `M0:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M0 DIV q) divides (M DIV q)` ASSUME_TAC THENL
   [UNDISCH_TAC `M0 divides M` THEN UNDISCH_TAC `q divides M0` THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` SUBST1_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST1_TAC) THEN
    EXISTS_TAC `c:num` THEN ASM_SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {l:num | l divides M}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MG_TP_ISPECL
   ["k"; "h"; "om"; "s"; "M0"; "chi0"; "gf"; "p"; "M";
    "ps UNION {l | l divides M}"; "io"; "toC"; "psi"; "b"; "e"; "q"; "b q";
    "lam"] G6_TIE THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
      USE_THEN "vals" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      SUBGOAL_THEN `~(l = 0) /\ coprime(l:num,M)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_COPRIME_EQ]; ALL_TAC] THEN
      CONJ_TAC THEN CONV_TAC SYM_CONV THENL
       [USE_THEN "a0" MATCH_MP_TAC; USE_THEN "c0" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~(q EXP 2 divides M)` THEN
      REWRITE_TAC[] THEN ASM_SMT_TAC[DIVIDES_TRANS];
      EXISTS_TAC `d:num` THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `M0 divides M` THEN UNDISCH_TAC `coprime(d:num,M)` THEN
        CONV_TAC NUMBER_RULE;
        MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `M DIV q` THEN
        ASM_REWRITE_TAC[];
        USE_THEN "c0" (MP_TAC o SPEC `d:num`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      CONV_TAC SYM_CONV THEN USE_THEN "aq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num` THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
  USE_THEN "lamt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The representation with a fixed vector at q.                              *)
(* ========================================================================= *)

let JONE_EIGENFORM_FIXED_VECTOR =
  let lemma = prove
   (`!(f:C ring) x y s z.
          integral_domain f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
          s IN ring_carrier f /\ z IN ring_carrier f /\
          ring_mul f x y = ring_1 f /\ ring_mul f x s = z
          ==> s = ring_mul f y z`,
    REPEAT STRIP_TAC THEN MG_E_DOMAIN_TAC)
  and lemma2 = prove
   (`!(f:C ring) t c y x n.
          integral_domain f /\ t IN ring_carrier f /\ c IN ring_carrier f /\
          y IN ring_carrier f /\ x IN ring_carrier f /\
          n IN ring_carrier f /\ ~(n = ring_0 f) /\
          ring_mul f t c = n /\ ring_mul f t y = ring_mul f n x
          ==> y = ring_mul f c x`,
    REPEAT STRIP_TAC THEN MG_E_DOMAIN_TAC)
  and finlemma = prove
   (`!(G:A group) p (e:(((num+num)->num)->int)->A->A).
          prime p /\ module hecke_alg_one (G,e) /\
          finitely_generated_module (padic_number_field p)
            (rational_tate_module G p)
          ==> finite_algebra
               (padic_number_field p,rational_hecke_algebra_one G p e)
               (\c. RESTRICTION
                     (group_carrier(FST(rational_tate_module G p)))
                     (SND(rational_tate_module G p) c))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `rational_hecke_rep_one (e:(((num+num)->num)->int)->A->A) =
      (\t y n. e t (y n))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; rational_hecke_rep_one]; ALL_TAC] THEN
    ASM_REWRITE_TAC[rational_hecke_algebra_one] THEN
    MATCH_MP_TAC RATIONAL_TATE_MODULE_OPERATOR_ALGEBRA_FINITE THEN
    ASM_REWRITE_TAC[]) in
  prove
 (`!(k:B ring) (h:real->B) (o1:R ring) (s:A ring)
   (M:num) (chi:num->complex) (f:complex->complex) (lp:num) (ps:num->bool)
   (toC:A->complex) (ph:A->R) (b:num->A) (e:num->A) (q:num).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ dirichlet_character M chi /\
    gamma1_eigenform_with M 2 chi f /\
    prime lp /\ FINITE ps /\ lp IN ps /\
    DVR o1 /\ ring_char o1 = 0 /\
    (!j. maximal_ideal o1 j
         ==> adically_complete o1 j /\
             FINITE(ring_carrier(quotient_ring o1 j))) /\
    ~(ring_unit o1 (ring_of_num o1 lp)) /\
    ring_homomorphism(s,complex_ring) toC /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ toC x = toC y
           ==> x = y) /\
    ring_homomorphism(s,o1) ph /\
    (!n. b n IN ring_carrier s /\ e n IN ring_carrier s) /\
    (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
         ==> toC (b l) = qcoefficient (&1) f l /\ toC (e l) = chi l) /\
    prime q /\ q divides M /\ ~(q EXP 2 divides M) /\ 5 <= M DIV q /\
    ~(lp = q) /\
    (?d. coprime(d,M) /\ (d == 1) (mod (M DIV q)) /\ ~(chi d = Cx(&1))) /\
    toC (b q) = qcoefficient (&1) f q
    ==> ?(o2:(num->R) ring) i.
          DVR o2 /\ ring_char o2 = 0 /\
          (!j. maximal_ideal o2 j
               ==> adically_complete o2 j /\
                   FINITE(ring_carrier(quotient_ring o2 j))) /\
          finite_algebra (o1,o2) i /\
          (!x. x IN ring_carrier o1 /\ ring_unit o2 (i x)
               ==> ring_unit o1 x) /\
          (!x y. x IN ring_carrier o1 /\ y IN ring_carrier o1 /\ i x = i y
                 ==> x = y) /\
          ?r:(B->B)->(num->R)^2^2.
            (!j. maximal_ideal o2 j
                 ==> galois_rep_adic (rational_field,k) h o2 j r) /\
            (!l v m sg.
               prime l /\ ~(l divides M) /\ ~(l IN ps) /\
               valuation_lies_over k (v,m) l /\
               is_frobenius_at (rational_field,k) h (v,m) l sg
               ==> ring_matrix_charpoly o2 (r sg) =
                   poly_add o2
                    (poly_sub o2 (poly_pow o2 (poly_var o2 one) 2)
                      (poly_mul o2 (poly_const o2 (i (ph (b l))))
                        (poly_var o2 one)))
                    (poly_const o2
                      (i (ring_mul o1 (ph (e l)) (ring_of_num o1 l))))) /\
            (!l. prime l /\ ~(l divides M) /\ ~(l = lp)
                 ==> galois_rep_unramified_at (rational_field,k) h
                       (general_linear_group o2) r l) /\
            (!v m. valuation_lies_over k (v,m) q
                   ==> ?x:(num->R)^2.
                         ring_vector o2 x /\
                         ~(x = group_id(ring_vector_group o2)) /\
                         (!sg. sg IN group_carrier
                                      (inertia_group (rational_field,k) h
                                         (subring_generated k v) m)
                               ==> ring_matrix_vector_mul o2 (r sg) x = x) /\
                         (!fq. is_frobenius_at (rational_field,k) h
                                 (v,m) q fq
                               ==> ring_matrix_vector_mul o2 (r fq) x =
                                   (lambda n. ring_mul o2 (i (ph (b q)))
                                                (x$n))))`,
  let jz = "(jone k h M)" in
  let vms = "(rational_tate_module " ^ jz ^ " lp)" in
  let hks =
    "(rational_hecke_algebra_one " ^ jz ^ " lp (hecke_module_one_bar k h M))"
  and scs =
    "(\\c. RESTRICTION (group_carrier(FST" ^ vms ^ ")) (SND" ^ vms ^ " c))" in
  let tqs =
    "(rational_hecke_one " ^ jz ^ " lp (hecke_module_one_bar k h M) q)" in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "compl" (el 10 (CONJUNCTS th)) THEN
    LABEL_TAC "toCinj" (el 13 (CONJUNCTS th)) THEN
    LABEL_TAC "vals" (el 16 (CONJUNCTS th)) THEN
    LABEL_TAC "ex" (el 22 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module hecke_alg_one
     (jone (k:B ring) (h:real->B) M,hecke_module_one_bar k h M)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[JONE_HECKE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (o1:R ring) /\ local_ring o1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (o1:R ring)` THEN
    SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j:R->bool. maximal_ideal o1 j`
   (X_CHOOSE_TAC `j:R->bool`) THENL
   [UNDISCH_TAC `local_ring (o1:R ring)` THEN
    SIMP_TAC[local_ring; EXISTS_UNIQUE_THM];
    ALL_TAC] THEN
  USE_THEN "compl" (MP_TAC o SPEC `j:R->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `hecke_diamond_inputs_all (k:B ring) (h:real->B) M`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_DIAMOND_INPUTS_ALL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (fun gl ->
     let ty = hd(snd(dest_type(type_of(mg_tp_term gl hks)))) in
     MP_TAC(ISPECL [`o1:R ring`; `j:R->bool`; `lp:num`]
       (INST_TYPE [ty,`:D`] COMPLETE_DVR_POINT_RING)) gl) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MG_TP_CHOOSE_NAMED ["om"; "ha"; "io"; "ia"]
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ioia")
         (LABEL_TAC "ring")))))))) THEN
  MG_TP_SUBGOAL_THEN "field om" ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "inj0" o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MG_TP_SUBGOAL_THEN "ring_homomorphism (s,om) (ha o ph)" ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `o1:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_TP_ISPECL
   ["k"; "h"; "om"; "s"; "M"; "chi"; "f"; "lp"; "ps"; "io"; "toC";
    "ha o ph"; "b"; "e"]
   EXISTS_RING_HOM_RATIONAL_HECKE_ALGEBRA_ONE_MUL_EQ THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[o_THM] THEN
  DISCH_THEN(MG_TP_CHOOSE_NAMED ["lam"] (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lamc") (LABEL_TAC "lamt")))) THEN
  MG_TP_ISPECL [jz; "lp"; "hecke_module_one_bar k h M"] finlemma THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RATIONAL_TATE_MODULE_JONE_FINITELY_GENERATED THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  USE_THEN "ring" (MG_TP_SPECL [hks; scs; "lam"] MP_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MG_TP_CHOOSE_NAMED ["rb"; "lf"] (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i cs))
      [0; 1; 2; 3; 5; 6; 7; 8; 10; 12; 15] THEN
    LABEL_TAC "unitq" (el 4 cs))) THEN
  MG_TP_SUBGOAL_THEN "ring_homomorphism (o1,rb) ha" ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [finite_algebra]);
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN
   ("!x. x IN ring_carrier o1 ==> ha x IN ring_carrier rb /\\ " ^
    "(ring_unit rb (ha x) <=> ring_unit o1 x)")
   (LABEL_TAC "unitr") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `o1:R ring` THEN ASM_REWRITE_TAC[];
      USE_THEN "unitq" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN
   "!x. x IN ring_carrier o1 /\\ ring_unit rb (ha x) ==> ring_unit o1 x"
   (LABEL_TAC "unit2") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "unitr" (MP_TAC o SPEC `x:R`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN "ring_homomorphism (padic_integer_ring lp,rb) (ha o ia)"
   ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `o1:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_TP_ISPECL
   ["k"; "h"; "om"; "s"; "M"; "chi"; "lp"; "ps"; "q"; "toC"; "ha o ph"; "e";
    "lam"] JONE_POINT_DIAMOND_SUM_ZERO THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THEN X_GEN_TAC `l:num` THEN
    STRIP_TAC THENL
     [USE_THEN "vals" (MP_TAC o SPEC `l:num`);
      USE_THEN "lamt" (MP_TAC o SPEC `l:num`)] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    DISCH_THEN(LABEL_TAC "sum0")] THEN
  MP_TAC(ISPEC `lp:num` PADIC_NUMBER_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MG_TP_ISPECL
   ["k"; "h"; "rb"; "lf"; "I:(num->R)->(num->R)"; "M"; "q"; "lp"; "ha o ia";
    "lam"] JONE_FIXED_POINT THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MG_TP_ISPECL ["o1"; "rb"; "ha"] RING_HOMOMORPHISM_RING_OF_NUM THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "unitr" (fun th -> ASM_SIMP_TAC[th; RING_OF_NUM]);
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[I_THM; o_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:num->int->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `padic_integer_inclusion lp z IN ring_carrier(padic_number_field lp)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_integer_ring lp` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "lamc" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "ioia" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rc:(B->B)->(num->R)^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "radic") (CONJUNCTS_THEN2 (LABEL_TAC "pfrob")
     (CONJUNCTS_THEN2 (LABEL_TAC "punr") (CONJUNCTS_THEN2 (K ALL_TAC)
       (LABEL_TAC "fix")))))) THEN
  MG_TP_SUBGOAL_THEN
   ("!l v m sg. prime l /\\ ~(l divides M) /\\ ~(l IN ps) /\\ " ^
    "valuation_lies_over k (v,m) l /\\ " ^
    "is_frobenius_at (rational_field,k) h (v,m) l sg ==> " ^
    "ring_matrix_charpoly rb (rc sg) = poly_add rb (poly_sub rb " ^
    "(poly_pow rb (poly_var rb one) 2) (poly_mul rb (poly_const rb " ^
    "(ha (ph (b l)))) (poly_var rb one))) (poly_const rb " ^
    "(ha (ring_mul o1 (ph (e l)) (ring_of_num o1 l))))")
   ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hecke_gen_one l IN ring_carrier hecke_alg_one /\
      diamond_gen l IN ring_carrier hecke_alg_one`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[hecke_gen_one; diamond_gen; hecke_alg_one; POLY_VAR;
                  IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(l = lp:num)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(l IN (ps:num->bool))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((l:num) divides M * lp)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
    USE_THEN "vals" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(ph:A->R) (b (l:num)) IN ring_carrier o1 /\
      ph (e l) IN ring_carrier o1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`M:num`; `chi:num->complex`; `s:A ring`; `toC:A->complex`;
      `o1:R ring`; `ph:A->R`; `(e:num->A) l`; `l:num`]
     RING_UNIT_DIRICHLET_CHARACTER_VALUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_COPRIME_EQ; COPRIME_SYM];
      ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `ui:R` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MG_TP_SUBGOAL_THEN
     ("ring_mul rb (ha (ph (e l))) (ha (ring_mul o1 ui (ph (b l)))) = " ^
      "ha (ph (b l)) /\\ " ^
      "ring_mul rb (ha (ph (e l))) (ring_of_num rb l) = " ^
      "ha (ring_mul o1 (ph (e l)) (ring_of_num o1 l))")
     (LABEL_TAC "e12") THENL
     [MG_TP_ISPECL ["o1"; "rb"; "ha"] RING_HOMOMORPHISM_MUL THEN
      MG_TP_ISPECL ["o1"; "rb"; "ha"] RING_HOMOMORPHISM_RING_OF_NUM THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[GSYM th; RING_MUL; RING_OF_NUM]) THEN
      AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
      ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN
     ("ha (ring_mul o1 ui (ph (b l))) IN ring_carrier rb /\\ " ^
      "ha (ph (e l)) IN ring_carrier rb")
     STRIP_ASSUME_TAC THENL
     [USE_THEN "unitr" (fun th -> ASM_SIMP_TAC[th; RING_MUL]); ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN
     ("ha (ph (b l)) IN ring_carrier om /\\ " ^
      "ha (ph (e l)) IN ring_carrier om /\\ " ^
      "ha ui IN ring_carrier om /\\ " ^
      "ring_mul om (ha (ph (e l))) (ha ui) = ring_1 om /\\ " ^
      "ha (ring_mul o1 ui (ph (b l))) = " ^
      "ring_mul om (ha ui) (ha (ph (b l)))")
     STRIP_ASSUME_TAC THENL
     [MG_TP_ISPECL ["o1"; "om"; "ha"] RING_HOMOMORPHISM_MUL THEN
      MG_TP_ISPECL ["o1"; "om"; "ha"] RING_HOMOMORPHISM_1 THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MG_TP_SUBGOAL_THEN
       "!x. x IN ring_carrier o1 ==> ha x IN ring_carrier om"
       ASSUME_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `o1:R ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN
     ("lam (rational_hecke_one (jone k h M) lp " ^
      "(hecke_module_one_bar k h M) l) IN ring_carrier om")
     ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      MG_TP_EXISTS_TAC hks THEN ASM_REWRITE_TAC[rational_hecke_one] THEN
      MG_TP_ISPECL [jz; "lp"; "hecke_module_one_bar k h M"]
        RATIONAL_HECKE_ALGEBRA_ONE_STRUCTURE THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o el 7 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN
     ("lam (rational_hecke_one (jone k h M) lp " ^
      "(hecke_module_one_bar k h M) l) = " ^
      "ring_mul om (ha ui) (ha (ph (b l)))")
     ASSUME_TAC THENL
     [MATCH_MP_TAC lemma THEN MG_TP_EXISTS_TAC "ha (ph (e l))" THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                   ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
      USE_THEN "lamt" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "pfrob" (MG_TP_SPECL
     ["l"; "ha (ring_mul o1 ui (ph (b l)))"; "ha (ph (e l))"; "v"; "m";
      "sg"] MP_TAC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "lamt" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "e12" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN
   ("!l. prime l /\\ ~(l divides M) /\\ ~(l = lp) ==> " ^
    "galois_rep_unramified_at (rational_field,k) h " ^
    "(general_linear_group rb) rc l")
   ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN USE_THEN "punr" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  MG_TP_ISPECL
   ["k"; "h"; "om"; "s"; "M"; "chi"; "f"; "lp"; "ps"; "io"; "toC"; "ha o ph";
    "b"; "e"; "q"; "lam"] JONE_EIGENFORM_POINT_HECKE_Q THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[o_THM] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tq") THEN
  MG_TP_SUBGOAL_THEN
   ("!v m. valuation_lies_over k (v,m) q ==> ?x:(num->R)^2. " ^
    "ring_vector rb x /\\ ~(x = group_id(ring_vector_group rb)) /\\ " ^
    "(!sg. sg IN group_carrier (inertia_group (rational_field,k) h " ^
    "(subring_generated k v) m) ==> " ^
    "ring_matrix_vector_mul rb (rc sg) x = x) /\\ " ^
    "(!fq. is_frobenius_at (rational_field,k) h (v,m) q fq ==> " ^
    "ring_matrix_vector_mul rb (rc fq) x = " ^
    "(lambda n. ring_mul rb (ha (ph (b q))) (x$n)))")
   ASSUME_TAC THENL
   [MG_TP_ISPECL ["rb"; "lf"; "I:(num->R)->(num->R)"]
      FIELD_OF_FRACTIONS_IMP_MONOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MG_TP_SUBGOAL_THEN "integral_domain lf" ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN "!y. y IN ring_carrier rb ==> y IN ring_carrier lf"
     (LABEL_TAC "rblf") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MG_TP_ISPECL ["rb"; "lf"; "I:(num->R)->(num->R)"; "y"]
        RING_HOMOMORPHISM_IN_CARRIER THEN
      ASM_REWRITE_TAC[I_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `hecke_gen_one q IN ring_carrier hecke_alg_one`
    ASSUME_TAC THENL
     [REWRITE_TAC[hecke_gen_one; hecke_alg_one; POLY_VAR;
                  IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN ("lam " ^ tqs ^ " IN ring_carrier lf")
     ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      MG_TP_EXISTS_TAC hks THEN ASM_REWRITE_TAC[rational_hecke_one] THEN
      MG_TP_ISPECL [jz; "lp"; "hecke_module_one_bar k h M"]
        RATIONAL_HECKE_ALGEBRA_ONE_STRUCTURE THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o el 7 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ph:A->R) (b (q:num)) IN ring_carrier o1` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN "ha (ph (b q)) IN ring_carrier rb" ASSUME_TAC THENL
     [USE_THEN "unitr" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN "~(ring_of_num om q = ring_0 om)" ASSUME_TAC THENL
     [MG_TP_ISPECL ["om"] RING_CHAR_EQ_0 THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN
     ("ring_of_num rb q = ring_of_num om q /\\ " ^
      "ring_of_num om q IN ring_carrier rb")
     STRIP_ASSUME_TAC THENL
     [MG_TP_ISPECL ["o1"; "rb"; "ha"] RING_HOMOMORPHISM_RING_OF_NUM THEN
      MG_TP_ISPECL ["o1"; "om"; "ha"] RING_HOMOMORPHISM_RING_OF_NUM THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "unitr" (fun th -> SIMP_TAC[th; RING_OF_NUM]);
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
    USE_THEN "fix" (MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(num->R)^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frob"))))) THEN
    EXISTS_TAC `x:(num->R)^2` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `fq:B->B` THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    MG_TP_SUBGOAL_THEN
     ("ring_matrix_vector_mul rb (rc fq) x$n IN ring_carrier rb /\\ " ^
      "x$n IN ring_carrier rb")
     STRIP_ASSUME_TAC THENL
     [MG_TP_ISPECL ["rb"; "rc fq"; "x"] RING_VECTOR_MATRIX_VECTOR_MUL THEN
      UNDISCH_TAC `ring_vector (rb:(num->R) ring) (x:(num->R)^2)` THEN
      REWRITE_TAC[ring_vector; DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN
     ("ha (ph (b q)) IN ring_carrier lf /\\ " ^
      "ring_matrix_vector_mul rb (rc fq) x$n IN ring_carrier lf /\\ " ^
      "x$n IN ring_carrier lf /\\ ring_of_num om q IN ring_carrier lf")
     STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN USE_THEN "rblf" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "frob" (MP_TAC o SPECL [`fq:B->B`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MG_TP_ISPECL
     ["lf"; "lam " ^ tqs; "ha (ph (b q))";
      "ring_matrix_vector_mul rb (rc fq) x$n"; "x$n"; "ring_of_num om q"]
     lemma2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY MG_TP_EXISTS_TAC ["rb"; "ha"] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MG_TP_EXISTS_TAC "rc" THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* The relations of the inertia group and of the Frobenius elements at q.    *)
(* ========================================================================= *)

let ML_G6 = prove
 (`!(k:B ring) (h:real->B) (o1:R ring) (s:A ring)
   (M:num) (chi:num->complex) (f:complex->complex) (lp:num) (S:num->bool)
   (toC:A->complex) (phi:A->R) (b:num->A) (e:num->A) (q:num).
    algebraically_closed_field k /\ algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ dirichlet_character M chi /\ gamma1_eigenform_with M 2 chi f /\
    prime lp /\ FINITE S /\ lp IN S /\
    DVR o1 /\ ring_char o1 = 0 /\
    (!j. maximal_ideal o1 j
         ==> adically_complete o1 j /\
             FINITE(ring_carrier(quotient_ring o1 j))) /\
    ~(ring_unit o1 (ring_of_num o1 lp)) /\
    ring_homomorphism(s,complex_ring) toC /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ toC x = toC y
           ==> x = y) /\
    ring_homomorphism(s,o1) phi /\
    (!n. b n IN ring_carrier s /\ e n IN ring_carrier s) /\
    (!l. prime l /\ ~(l divides M) /\ ~(l IN S)
         ==> toC (b l) = qcoefficient (&1) f l /\ toC (e l) = chi l) /\
    prime q /\ q divides M /\ ~(q EXP 2 divides M) /\ 5 <= M DIV q /\
    ~(lp = q) /\
    (?d. coprime(d,M) /\ (d == 1) (mod (M DIV q)) /\ ~(chi d = Cx(&1))) /\
    toC (b q) = qcoefficient (&1) f q
    ==> ?(o2:(num->R) ring) i.
          DVR o2 /\ ring_char o2 = 0 /\
          (!j. maximal_ideal o2 j
               ==> adically_complete o2 j /\
                   FINITE(ring_carrier(quotient_ring o2 j))) /\
          finite_algebra (o1,o2) i /\
          (!x. x IN ring_carrier o1 /\ ring_unit o2 (i x)
               ==> ring_unit o1 x) /\
          (!x y. x IN ring_carrier o1 /\ y IN ring_carrier o1 /\ i x = i y
                 ==> x = y) /\
          ?r:(B->B)->(num->R)^2^2.
            (!j. maximal_ideal o2 j
                 ==> galois_rep_adic (rational_field,k) h o2 j r) /\
            (!l v m sg.
               prime l /\ ~(l divides M) /\ ~(l IN S) /\
               valuation_lies_over k (v,m) l /\
               is_frobenius_at (rational_field,k) h (v,m) l sg
               ==> ring_matrix_charpoly o2 (r sg) =
                   poly_add o2
                    (poly_sub o2 (poly_pow o2 (poly_var o2 one) 2)
                      (poly_mul o2 (poly_const o2 (i (phi (b l))))
                        (poly_var o2 one)))
                    (poly_const o2
                      (i (ring_mul o1 (phi (e l)) (ring_of_num o1 l))))) /\
            (!l. prime l /\ ~(l divides M) /\ ~(l = lp)
                 ==> galois_rep_unramified_at (rational_field,k) h
                       (general_linear_group o2) r l) /\
            (!v m sg u.
               valuation_lies_over k (v,m) q /\
               sg IN group_carrier(inertia_group(rational_field,k) h
                                    (subring_generated k v) m) /\
               prime u /\ ~(u divides M) /\ ~(u IN S) /\
               (u == 1) (mod (M DIV q)) /\
               (!z. z IN ring_carrier k /\ ring_pow k z q = ring_1 k
                    ==> sg z = ring_pow k z u)
               ==> ring_matrix_mul o2
                    (ring_matrix_add o2 (r sg)
                      (ring_matrix_scalar o2 (ring_neg o2 (ring_1 o2))))
                    (ring_matrix_add o2 (r sg)
                      (ring_matrix_scalar o2 (ring_neg o2 (i (phi (e u)))))) =
                   ring_matrix_scalar o2 (ring_0 o2)) /\
            (!v m fq sg u.
               valuation_lies_over k (v,m) q /\
               is_frobenius_at (rational_field,k) h (v,m) q fq /\
               sg IN group_carrier(inertia_group(rational_field,k) h
                                    (subring_generated k v) m) /\
               prime u /\ ~(u divides M) /\ ~(u IN S) /\
               (u == 1) (mod (M DIV q)) /\
               (!z. z IN ring_carrier k /\ ring_pow k z q = ring_1 k
                    ==> sg z = ring_pow k z u)
               ==> ring_matrix_mul o2
                    (ring_matrix_add o2 (r fq)
                      (ring_matrix_scalar o2 (ring_neg o2 (i (phi (b q))))))
                    (ring_matrix_add o2 (r sg)
                      (ring_matrix_scalar o2 (ring_neg o2 (i (phi (e u)))))) =
                   ring_matrix_scalar o2 (ring_0 o2))`,
  MAP_EVERY X_GEN_TAC
   [`k:B ring`; `h:real->B`; `o1:R ring`; `s:A ring`; `M:num`;
    `chi:num->complex`; `f:complex->complex`; `lp:num`; `ps:num->bool`;
    `toC:A->complex`; `ph:A->R`; `b:num->A`; `e:num->A`; `q:num`] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL JONE_EIGENFORM_FIXED_VECTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `o2:(num->R) ring`
   (X_CHOOSE_THEN `i:R->num->R` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`o2:(num->R) ring`; `i:R->num->R`] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `r:(B->B)->(num->R)^2^2` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL MG_DET_INERTIA_F) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "det") THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "gamma1_eigenform_with")) (concl th))) THEN
  SUBGOAL_THEN `integral_domain (o2:(num->R) ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group (rational_field,k) (h:real->B))
        ==> ring_matrix o2 ((r:(B->B)->(num->R)^2^2) g)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `?j:(num->R)->bool. maximal_ideal o2 j`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `DVR (o2:(num->R) ring)` THEN
      REWRITE_TAC[DVR; local_ring; EXISTS_UNIQUE_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:(num->R)->bool` o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "galois_rep_adic")) (concl th))) THEN
    ASM_REWRITE_TAC[galois_rep_adic; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v m sg. sg IN group_carrier(inertia_group (rational_field,k)
                (h:real->B) (subring_generated k v) m)
              ==> sg IN group_carrier(galois_group (rational_field,k) h)) /\
    (!v m n f. is_frobenius_at (rational_field,k) (h:real->B) (v,m) n f
               ==> f IN group_carrier(galois_group (rational_field,k) h))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[inertia_group; is_frobenius_at; decomposition_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(i:R->num->R) ((ph:A->R) ((b:num->A) q)) IN ring_carrier o2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_algebra; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `sg:B->B`; `u:num`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`] o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_vector")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(num->R)^2` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC RING_MATRIX_FIXED_VECTOR_REL1 THEN
    EXISTS_TAC `x:(num->R)^2` THEN ASM_SIMP_TAC[] THEN
    USE_THEN "det" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`v:B->bool`; `m:B->bool`; `fq:B->B`; `sg:B->B`; `u:num`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`] o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_vector")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(num->R)^2` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RING_MATRIX_FIXED_VECTOR_REL3 THEN
  EXISTS_TAC `x:(num->R)^2` THEN ASM_SIMP_TAC[] THEN
  USE_THEN "det" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface is restored.                                                *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_saved_interface;;
type_invention_error := mg_g6_saved_tie;;
