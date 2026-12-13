(* ========================================================================= *)
(* Local conditions of rho_{E,p} and T_p(E) in the galrep-form vocabulary:   *)
(*                                                                           *)
(*   the determinant of rho_{E,p} over F_p and of T_p(E) over Z_p is         *)
(*   cyclotomic (EC_GALOIS_REP_DET_CYCLOTOMIC, EC_TATE_REP_DET_CYCLOTOMIC)   *)
(*   local types of a curve force every prime of a level M to be bad and     *)
(*   to divide M once (EC_LOCAL_TYPE_PRIME_DVD_DISC)                         *)
(*   rho_{E,p} and T_p(E) are unipotent on inertia at good and               *)
(*   multiplicative primes q <> p (EC_GALOIS_REP_UNIPOTENT_ON_INERTIA,       *)
(*   EC_TATE_REP_UNIPOTENT_ON_INERTIA(_MULTIPLICATIVE))                      *)
(*   the ordinary filtration at a good ordinary or multiplicative prime      *)
(*   (EC_ORDINARY_FILTRATION, every p)                                       *)
(*   rho_{E,p} is ordinary at p and satisfies the ordinary condition, and    *)
(*   the strict ordinary condition at a multiplicative p                     *)
(*   (EC_GALOIS_REP_ORDINARY_AT, EC_GALOIS_REP_ORDINARY_CONDITION,           *)
(*   EC_GALOIS_REP_STRICT_ORDINARY_CONDITION)                                *)
(*   Deligne's ordinary shape at p (EC_GALOIS_REP_DELIGNE_ORDINARY_SHAPE)    *)
(*   T_p(E) is ordinary at p (EC_TATE_REP_ORDINARY_AT, every p), and after   *)
(*   base change along a local homomorphism f : Z_p -> O it satisfies the    *)
(*   ordinary condition and has the Frobenius charpolys X^2 - a_l X + l      *)
(*   (EC_TATE_REP_ORDINARY_CONDITION,                                        *)
(*   EC_TATE_REP_CHARPOLY_FROBENIUS_BASE_CHANGE)                             *)
(*                                                                           *)
(* FLT/galrepcond.ml loads flatrep.ml, flatcond.ml and finflat.ml;           *)
(* finflat.ml uses V as a variable, so the constants V, Z, PI and FV of      *)
(* arithlib.ml are hidden while they load, if they exist, and                *)
(* type_invention_error is off; both are restored.                           *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgalq.ml";;
needs "Elliptic/ecordinary.ml";;
needs "Elliptic/ecveluzero.ml";;
needs "Elliptic/ecmultline.ml";;
let ecgalcond_tie = !type_invention_error;;
let ecgalcond_hide =
  filter (fun c -> can get_const_type c && not(is_hidden c))
         ["V"; "Z"; "PI"; "FV"];;
type_invention_error := false;;
do_list hide_constant ecgalcond_hide;;
needs "FLT/galrepcond.ml";;
do_list unhide_constant ecgalcond_hide;;
type_invention_error := ecgalcond_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecgalcond_iface = !the_interface;;
let ellport_ecgalcond_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cyclotomic determinants and local types.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The residual determinant.                                                 *)
(* ------------------------------------------------------------------------- *)

let LTD_PRIME_POWER_ROOTS = prove
 (`!(l:B ring) p.
        algebraically_closed_field l /\ ring_char l = 0 /\ prime p
        ==> !n. ?z. z IN ring_carrier l /\ ring_order l z = p EXP n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `p EXP n`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; SIMP_TAC[]]);;

let LTD_CYCLOTOMIC_CHARACTER_REM = prove
 (`!(l:B ring) p n g.
        integral_domain l /\ prime p /\
        (!n. ?z. z IN ring_carrier l /\ ring_order l z = p EXP n) /\
        ring_automorphism l g /\ ~(n = 0)
        ==> cyclotomic_character l (p EXP n) g rem &p =
            cyclotomic_character l p g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC o SPEC `1`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXP_1]) THEN
  REWRITE_TAC[INT_REM_UNIQUE] THEN CONJ_TAC THENL
   [DISJ2_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `p:num`; `w:B`; `g:B->B`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; INT_POS; INT_OF_NUM_LT];
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_CONG THEN EXISTS_TAC `z:B` THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN
    MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[DIVIDES_REFL]]);;

let EC_GALOIS_REP_DET_CYCLOTOMIC = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ algebraically_closed_field l /\ ring_char l = 0 /\
        ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> galois_rep_det_cyclotomic (k,l) h (integer_mod_ring p)
              {ring_0(integer_mod_ring p)}
              (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] LTD_PRIME_POWER_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `integer_mod_ring p`;
                 `{ring_0(integer_mod_ring p)}`;
                 `ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P,Q)`;
                 `p:num`] GALOIS_REP_DET_CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_SING; INTEGER_MOD_RING_OF_NUM; INTEGER_MOD_RING_CLAUSES;
                INT_REM_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `g:B->B`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[EXP; RING_OF_NUM_1] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `ring_1(integer_mod_ring p)`]
      IDEAL_GENERATED_SING_EQ_CARRIER) THEN
    REWRITE_TAC[RING_1; RING_UNIT_1] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[RING_SUB; RING_MATRIX_DET; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (integer_mod_ring p) (p EXP n) = ring_0(integer_mod_ring p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INTEGER_MOD_RING_CLAUSES;
                INT_REM_EQ_0; GSYM num_divides] THEN
    MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[IDEAL_GENERATED_0; IN_SING] THEN
  SIMP_TAC[RING_SUB_EQ_0; RING_MATRIX_DET; RING_OF_INT] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:(B#B)option`; `Q:(B#B)option`;
                 `g:B->B`] EC_GALOIS_REP_DET) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LTD_CYCLOTOMIC_CHARACTER_REM THEN
  ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The determinant of T_p.                                                   *)
(* ------------------------------------------------------------------------- *)

let LTD_PADIC_SUB_IN_IDEAL = prove
 (`!p n x y.
        prime p /\
        x IN ring_carrier(padic_integer_ring p) /\
        y IN ring_carrier(padic_integer_ring p)
        ==> (ring_sub (padic_integer_ring p) x y IN
             ideal_generated (padic_integer_ring p)
              {ring_of_num (padic_integer_ring p) (p EXP n)} <=>
             x n = y n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_of_num (padic_integer_ring p) (p EXP n) =
    ring_pow (padic_integer_ring p) (padic_integer_map p (&p)) n`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EXP] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    REWRITE_TAC[INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `padic_integer_map p (&p) IN ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM IDEAL_POW_PRINCIPAL] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_COSET_EQ o lhand o snd) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[TRB_PADIC_COSET_EQ]);;

let EC_TATE_REP_DET_CYCLOTOMIC = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ algebraically_closed_field l /\ ring_char l = 0 /\
        ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> galois_rep_det_cyclotomic (k,l) h (padic_integer_ring p)
              (ideal_generated (padic_integer_ring p)
                 {padic_integer_map p (&p)})
              (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] LTD_PRIME_POWER_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `padic_integer_ring p`;
                 `ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)}`;
                 `ec_tate_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P,Q)`;
                 `p:num`] GALOIS_REP_DET_CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1 o CONJUNCT2) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `padic_integer_map p (&p) = ring_of_num (padic_integer_ring p) p`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      REWRITE_TAC[INTEGER_RING_OF_NUM];
      REWRITE_TAC[IN_IDEAL_GENERATED_SELF; RING_OF_NUM]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `g:B->B`] THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LTD_PADIC_SUB_IN_IDEAL o snd) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET; RING_OF_INT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g:B->B`] EC_TATE_REP_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
  REWRITE_TAC[INTEGER_RING_OF_INT; I_THM; TRA_PADIC_INTEGER_MAP;
              ladic_cyclotomic_character]);;

(* ------------------------------------------------------------------------- *)
(* Primes of the level divide the discriminant, the level only once.         *)
(* ------------------------------------------------------------------------- *)

let LTD_POLY_EVAL_QUADRATIC = prove
 (`!(a:R ring) b c x.
        b IN ring_carrier a /\ c IN ring_carrier a /\ x IN ring_carrier a
        ==> poly_eval a
             (poly_add a
               (poly_sub a (poly_mul a (poly_var a one) (poly_var a one))
                 (poly_mul a (poly_const a b) (poly_var a one)))
               (poly_const a c)) x =
            ring_add a (ring_sub a (ring_mul a x x) (ring_mul a b x)) c /\
            poly_eval a
             (poly_add a
               (poly_add a (poly_mul a (poly_var a one) (poly_var a one))
                 (poly_mul a (poly_const a b) (poly_var a one)))
               (poly_const a c)) x =
            ring_add a (ring_add a (ring_mul a x x) (ring_mul a b x)) c`,
  SIMP_TAC[POLY_EVAL_ADD; POLY_EVAL_SUB; POLY_EVAL_MUL; POLY_EVAL_VAR;
           POLY_EVAL_CONST; RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_SUB;
           RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST]);;

let LTD_QUADRATIC_X_COEFF = prove
 (`!(a:R ring) b c d e.
        b IN ring_carrier a /\ c IN ring_carrier a /\
        d IN ring_carrier a /\ e IN ring_carrier a
        ==> (poly_add a
              (poly_sub a (poly_mul a (poly_var a one) (poly_var a one))
                (poly_mul a (poly_const a b) (poly_var a one)))
              (poly_const a c) =
             poly_add a
              (poly_sub a (poly_mul a (poly_var a one) (poly_var a one))
                (poly_mul a (poly_const a d) (poly_var a one)))
              (poly_const a e)
             ==> b = d) /\
            (poly_add a
              (poly_add a (poly_mul a (poly_var a one) (poly_var a one))
                (poly_mul a (poly_const a b) (poly_var a one)))
              (poly_const a c) =
             poly_add a
              (poly_sub a (poly_mul a (poly_var a one) (poly_var a one))
                (poly_mul a (poly_const a d) (poly_var a one)))
              (poly_const a e)
             ==> ring_neg a b = d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  DISCH_THEN(fun th ->
    let th' = AP_TERM `poly_eval (a:R ring)` th in
    MP_TAC(AP_THM th' `ring_0 (a:R ring)`) THEN
    MP_TAC(AP_THM th' `ring_1 (a:R ring)`)) THEN
  ASM_SIMP_TAC[LTD_POLY_EVAL_QUADRATIC; RING_0; RING_1] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC);;

let EC_LOCAL_TYPE_PRIME_DVD_DISC = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 M lam (a:R ring) (r:(A->A)->R^N^N).
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(M = 0) /\ ~(lam divides M) /\ ring_char a = 0 /\
        (!q. prime q /\
             ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
             ~(q = lam)
             ==> galois_rep_unramified_at (subfield_generated k {},k)
                   I (general_linear_group a) r q) /\
        (!q. prime q /\
             (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
             ~(q = lam)
             ==> galois_rep_unipotent_on_inertia_at
                   (subfield_generated k {},k) I a r q) /\
        (!q v m f.
            prime q /\
            ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
            ~(q = lam) /\
            valuation_lies_over k (v,m) q /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) q f
            ==> ring_matrix_charpoly a (r f) =
                poly_add a
                 (poly_sub a
                   (poly_mul a (poly_var a one) (poly_var a one))
                   (poly_mul a
                     (poly_const a
                       (ring_of_int a
                         (ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,
                                   A3 rem &q,A4 rem &q,A6 rem &q))))
                     (poly_var a one)))
                 (poly_const a (ring_of_num a q))) /\
        (!q. prime q /\ ~(q = lam) /\ q EXP 2 divides M
             ==> ~galois_rep_unipotent_on_inertia_at
                    (subfield_generated k {},k) I a r q) /\
        (!q v m f.
            prime q /\ ~(q = lam) /\ q divides M /\ ~(q EXP 2 divides M) /\
            valuation_lies_over k (v,m) q /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) q f
            ==> ring_matrix_charpoly a (r f) =
                poly_add a
                 (poly_sub a
                   (poly_mul a (poly_var a one) (poly_var a one))
                   (poly_mul a (poly_const a (ring_of_num a (q + 1)))
                     (poly_var a one)))
                 (poly_const a (ring_of_num a q)) \/
                ring_matrix_charpoly a (r f) =
                poly_add a
                 (poly_add a
                   (poly_mul a (poly_var a one) (poly_var a one))
                   (poly_mul a (poly_const a (ring_of_num a (q + 1)))
                     (poly_var a one)))
                 (poly_const a (ring_of_num a q)))
        ==> !q. prime q /\ q divides M
                ==> (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
                    ~(q EXP 2 divides M)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "unr") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uni") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frob") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sq") (LABEL_TAC "dvd")) THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q:num = lam)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(lam divides M)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_unipotent_on_inertia_at (subfield_generated k {},k) I
      (a:R ring) (r:(A->A)->R^N^N) q`
  ASSUME_TAC THENL
   [ASM_CASES_TAC
     `(&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)` THENL
     [REMOVE_THEN "uni" (MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_OF_UNRAMIFIED_AT THEN
      REMOVE_THEN "unr" (MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q EXP 2 divides M)` ASSUME_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "sq" (MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(ring_of_num (a:R ring) (q + 1) =
      ring_of_int a (ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,
                              A3 rem &q,A4 rem &q,A6 rem &q))) /\
    ~(ring_neg a (ring_of_num (a:R ring) (q + 1)) =
      ring_of_int a (ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,
                              A3 rem &q,A4 rem &q,A6 rem &q)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`]
      EC_TRACE_ABS_LE) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_NEG] THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_CHAR_0] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_VALUATION_OVER_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `f:A->A`)] THEN
  REMOVE_THEN "dvd"
   (MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "frob"
   (MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`; `ring_of_num (a:R ring) (q + 1)`; `ring_of_num (a:R ring) q`;
    `ring_of_int (a:R ring)
      (ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                A4 rem &q,A6 rem &q))`;
    `ring_of_num (a:R ring) q`] LTD_QUADRATIC_X_COEFF) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_INT] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unipotence on inertia.                                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Over an integral domain, a 2x2 matrix m with m^2 + 1 = m + m (that is,    *)
(* (m - 1)^2 = 0) has the characteristic polynomial of 1.                    *)
(* ------------------------------------------------------------------------- *)

let UNI_MATRIX_ADD_MAT2 = prove
 (`!r a b c d a' b' c' d':A.
        ring_matrix_add r (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
        ring_mat2 (ring_add r a a') (ring_add r b b')
                  (ring_add r c c') (ring_add r d d')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2;
           ARITH]);;

let UNI_UNIPOTENT_ALGEBRA = prove
 (`!r x y z w:A.
        integral_domain r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        z IN ring_carrier r /\ w IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r x x) (ring_mul r y z)) (ring_1 r) =
        ring_add r x x /\
        ring_add r (ring_add r (ring_mul r x y) (ring_mul r y w)) (ring_0 r) =
        ring_add r y y /\
        ring_add r (ring_add r (ring_mul r z x) (ring_mul r w z)) (ring_0 r) =
        ring_add r z z /\
        ring_add r (ring_add r (ring_mul r z y) (ring_mul r w w)) (ring_1 r) =
        ring_add r w w
        ==> ring_add r x w = ring_add r (ring_1 r) (ring_1 r) /\
            ring_sub r (ring_mul r x w) (ring_mul r y z) = ring_1 r`,
  CONV_TAC INTEGRAL_DOMAIN_RULE);;

let UNI_CHARPOLY_UNIPOTENT_2 = prove
 (`!(r:A ring) (m:A^2^2).
        integral_domain r /\ ring_matrix r m /\
        ring_matrix_add r (ring_matrix_mul r m m) (ring_matrix_1 r) =
        ring_matrix_add r m m
        ==> ring_matrix_charpoly r m =
            ring_matrix_charpoly r (ring_matrix_1 r:A^2^2)`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ISPEC `m:A^2^2` RING_MAT2_EXPAND) THEN
  SPEC_TAC(`(m:A^2^2)$2$2`,`w:A`) THEN SPEC_TAC(`(m:A^2^2)$2$1`,`z:A`) THEN
  SPEC_TAC(`(m:A^2^2)$1$2`,`y:A`) THEN SPEC_TAC(`(m:A^2^2)$1$1`,`x:A`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_mat2 x y z w:A^2^2`;
                 `ring_matrix_1 r:A^2^2`] RING_MATRIX_CHARPOLY_EQ_2) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_MATRIX_1] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_MATRIX_DET_1] THEN
  UNDISCH_TAC
   `ring_matrix_add r
     (ring_matrix_mul r (ring_mat2 x y z w) (ring_mat2 x y z w))
     (ring_matrix_1 r) =
    ring_matrix_add r (ring_mat2 x y z w) (ring_mat2 (x:A) y z w)` THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; UNI_MATRIX_ADD_MAT2; RING_MAT2_EQ;
               RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_0;
               RING_1] THEN
  STRIP_TAC THEN MATCH_MP_TAC UNI_UNIPOTENT_ALGEBRA THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If g(gR - R) = gR - R on E[n], then the matrix M of g in a basis of E[n]  *)
(* satisfies M^2 + 1 = M + M over Z/n.                                       *)
(* ------------------------------------------------------------------------- *)

let UNI_COORDS_ADD = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q R S.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n /\
        S IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
              (group_mul (ec_group(f,a1,a2,a3,a4,a6)) R S) =
            ((FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) +
              FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S)) MOD n,
             (SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) +
              SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S)) MOD n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!X. X IN ec_tors (f:A ring,a1,a2,a3,a4,a6) n
        ==> X IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R:(A#A)option`; `S:(A#A)option`; `1:num`; `1:num`]
    GRC_COORDS_LINEAR) THEN
  ASM_SIMP_TAC[GROUP_POW_1; MULT_CLAUSES]);;

let UNI_GALOIS_REP_RELATION = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(n = 0) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!R. R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
             ==> ec_map g
                  (ec_add (l,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                    (ec_neg (l,h a1,h a2,h a3,h a4,h a6) R)) =
                 ec_add (l,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                  (ec_neg (l,h a1,h a2,h a3,h a4,h a6) R))
        ==> ring_matrix_add (integer_mod_ring n)
             (ring_matrix_mul (integer_mod_ring n)
               (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g)
               (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g))
             (ring_matrix_1 (integer_mod_ring n)) =
            ring_matrix_add (integer_mod_ring n)
             (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g)
             (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "hyp" o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "hom" o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM)
   (LABEL_TAC "tors")) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                 `Q:(B#B)option`] GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (integer_mod_ring n)
     (ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q) g)
     (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g) =
    ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) (g o g)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `n:num`; `P:(B#B)option`;
                   `Q:(B#B)option`] EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:B->B`; `g:B->B`] o
      MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
        ==> X IN group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6))`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
        ==> (FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
                  (ec_map (g:B->B) (ec_map g R))) +
             FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
                  R)) MOD n =
            (FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
                  (ec_map g R)) +
             FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
                  (ec_map g R))) MOD n /\
            (SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
                  (ec_map (g:B->B) (ec_map g R))) +
             SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
                  R)) MOD n =
            (SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
                  (ec_map g R)) +
             SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
                  (ec_map g R))) MOD n`
  (LABEL_TAC "rel") THENL
   [X_GEN_TAC `R:(B#B)option` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ec_map (g:B->B) R IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n /\
      ec_map g (ec_map g R) IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT(USE_THEN "tors" MATCH_MP_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
        (ec_map (g:B->B) (ec_map g R)) R =
      group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
        (ec_map g R) (ec_map g R)`
    MP_TAC THENL
     [REMOVE_THEN "hyp" (MP_TAC o SPEC `R:(B#B)option`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`;
                     `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`]
        EC_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(el 3 (CONJUNCTS th));
                                       GSYM(el 2 (CONJUNCTS th))]) THEN
      SUBGOAL_THEN
       `R IN group_carrier(ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) /\
        ec_map (g:B->B) R IN
          group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6)) /\
        ec_map g (ec_map g R) IN
          group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6))`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "hom" (fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                     MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_INV]) THEN
      MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                     `ec_map (g:B->B) (ec_map g R)`; `ec_map (g:B->B) R`;
                     `ec_map (g:B->B) R`; `R:(B#B)option`]
        ABELIAN_GROUP_DIV_EQ_DIV) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[ABELIAN_EC_GROUP]; ALL_TAC] THEN
      REWRITE_TAC[group_div] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q)`) THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                   `Q:(B#B)option`] UNI_COORDS_ADD) THEN
    ASM_SIMP_TAC[PAIR_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[ec_galois_rep; GSYM EC_MAP_COMPOSE] THEN
  MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                 `P:(B#B)option`; `Q:(B#B)option`; `n:num`;
                 `ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
                                    (P,Q)`] GRA_MAT_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_TORSION_COORDS_UNIQUE THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[UNI_MATRIX_ADD_MAT2; RING_MAT2_EQ; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
  REMOVE_THEN "rel" (fun th ->
    MP_TAC(SPEC `P:(B#B)option` th) THEN MP_TAC(SPEC `Q:(B#B)option` th)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* rho_{E,p} is unipotent on inertia at good and multiplicative primes       *)
(* q <> p.                                                                   *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_UNIPOTENT_ON_INERTIA = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        prime q /\ ~(q = p) /\
        ((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)))
        ==> galois_rep_unipotent_on_inertia_at
             (subfield_generated k {},k) I (integer_mod_ring p)
             (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p (P,Q)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q divides p)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  ASM_CASES_TAC `(&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)` THENL
   [ALL_TAC;
    MATCH_MP_TAC GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_OF_UNRAMIFIED_AT THEN
    MATCH_MP_TAC EC_GALOIS_REP_UNRAMIFIED THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `g:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QGD_INERTIA_GALOIS) THEN
  MATCH_MP_TAC UNI_CHARPOLY_UNIPOTENT_2 THEN
  ASM_REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_MOD_RING] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[I_THM];
    MATCH_MP_TAC(REWRITE_RULE[I_THM] (ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
      `Q:(A#A)option`; `g:A->A`] UNI_GALOIS_REP_RELATION)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `q:num`; `p:num`; `v:A->bool`; `m:A->bool`; `g:A->A`; `g:A->A`;
      `R:(A#A)option`] EC_INERTIA_UNIPOTENT_MULTIPLICATIVE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The relation M^2 + 1 = M + M passes from the levels Z/p^m to Z_p, so      *)
(* T_p(E) is unipotent on inertia when inertia satisfies g(gR - R) = gR - R  *)
(* on every E[p^n].                                                          *)
(* ------------------------------------------------------------------------- *)

let UNI_ZP_RELATION = prove
 (`!p (A:num->int^2^2).
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (A(SUC m))$i$j rem &(p EXP m) = (A m)$i$j) /\
        (!m. ring_matrix_add (integer_mod_ring (p EXP m))
              (ring_matrix_mul (integer_mod_ring (p EXP m)) (A m) (A m))
              (ring_matrix_1 (integer_mod_ring (p EXP m))) =
             ring_matrix_add (integer_mod_ring (p EXP m)) (A m) (A m))
        ==> ring_matrix_add (padic_integer_ring p)
             (ring_matrix_mul (padic_integer_ring p)
               ((lambda i j. \m.
                   ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    ((A m)$i$j)):(num->int->bool)^2^2)
               ((lambda i j. \m.
                   ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    ((A m)$i$j)):(num->int->bool)^2^2))
             (ring_matrix_1 (padic_integer_ring p)) =
            ring_matrix_add (padic_integer_ring p)
             ((lambda i j. \m.
                 ring_coset integer_ring
                  (ideal_pow integer_ring
                    (ideal_generated integer_ring {&p}) m)
                  ((A m)$i$j)):(num->int->bool)^2^2)
             ((lambda i j. \m.
                 ring_coset integer_ring
                  (ideal_pow integer_ring
                    (ideal_generated integer_ring {&p}) m)
                  ((A m)$i$j)):(num->int->bool)^2^2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lev")) THEN
  ASM_SIMP_TAC[TRA_ZP_MATRIX_MUL] THEN REWRITE_TAC[TRA_ZP_MATRIX_1] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; LAMBDA_BETA; RING_MATRIX_ADD_COMPONENT] THEN
  REWRITE_TAC[TRA_ZP_ARITH; TRA_ZP_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  X_GEN_TAC `m:num` THEN
  USE_THEN "lev" (MP_TAC o AP_TERM `\x:int^2^2. x$i$j` o SPEC `m:num`) THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; DIMINDEX_2;
               INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_REM_EQ]);;

let UNI_TATE_REP_RELATION = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!n R. R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP n)
               ==> ec_map g
                    (ec_add (l,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                      (ec_neg (l,h a1,h a2,h a3,h a4,h a6) R)) =
                   ec_add (l,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                    (ec_neg (l,h a1,h a2,h a3,h a4,h a6) R))
        ==> ring_matrix_add (padic_integer_ring p)
             (ring_matrix_mul (padic_integer_ring p)
               (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)
               (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g))
             (ring_matrix_1 (padic_integer_ring p)) =
            ring_matrix_add (padic_integer_ring p)
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g:B->B`] TRA_EC_TATE_REP_COMPAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. ~(p EXP m = 0) /\
        ec_torsion_basis (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP m)
          ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_tate_rep] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`p:num`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
           (p EXP m) ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)
           (g:B->B)`] UNI_ZP_RELATION)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `p EXP m`; `(P:num->(B#B)option) m`; `(Q:num->(B#B)option) m`;
    `g:B->B`] UNI_GALOIS_REP_RELATION) THEN
  ASM_REWRITE_TAC[]);;

let EC_TATE_REP_UNIPOTENT_ON_INERTIA = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        (!v m g n R.
            valuation_lies_over l (v,m) q /\
            g IN group_carrier
                  (inertia_group(k,l) h (subring_generated l v) m) /\
            R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP n)
            ==> ec_map g
                 (ec_add (l,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                   (ec_neg (l,h a1,h a2,h a3,h a4,h a6) R)) =
                ec_add (l,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                 (ec_neg (l,h a1,h a2,h a3,h a4,h a6) R))
        ==> galois_rep_unipotent_on_inertia_at (k,l) h (padic_integer_ring p)
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "hyp" o check (is_forall o concl)) THEN
  REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `g:B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QGD_INERTIA_GALOIS) THEN
  MATCH_MP_TAC UNI_CHARPOLY_UNIPOTENT_2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DEDEKIND_IMP_INTEGRAL_DOMAIN THEN
    MATCH_MP_TAC DVR_IMP_DEDEKIND THEN ASM_SIMP_TAC[INTEGER_ADIC_COMPLETION];
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
      `a6:A`; `p:num`; `P:num->(B#B)option`; `Q:num->(B#B)option`;
      `g:B->B`] TRA_EC_TATE_REP_MATRIX) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
      `a6:A`; `p:num`; `P:num->(B#B)option`; `Q:num->(B#B)option`;
      `g:B->B`] UNI_TATE_REP_RELATION) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `R:(B#B)option`] THEN DISCH_TAC THEN
    REMOVE_THEN "hyp" (MP_TAC o SPECL
     [`v:B->bool`; `m:B->bool`; `g:B->B`; `n:num`; `R:(B#B)option`]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* T_p(E) is unipotent on inertia at a multiplicative q <> p.                *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_UNIPOTENT_ON_INERTIA_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        prime q /\ ~(q = p) /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))
        ==> galois_rep_unipotent_on_inertia_at
             (subfield_generated k {},k) I (padic_integer_ring p)
             (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p (P,Q)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ~(q divides p EXP n)` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `q:num`; `p:num`] PRIME_DIVEXP) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:num->(A#A)option`; `Q:num->(A#A)option`; `q:num`]
   EC_TATE_REP_UNIPOTENT_ON_INERTIA)) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`v:A->bool`; `m:A->bool`; `g:A->A`; `n:num`; `R:(A#A)option`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `q:num`; `p EXP n`; `v:A->bool`; `m:A->bool`; `g:A->A`; `g:A->A`;
    `R:(A#A)option`] EC_INERTIA_UNIPOTENT_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary filtration at p.                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The two forms of the decomposition group, and Galois conjugates of points *)
(* of the integral model.                                                    *)
(* ------------------------------------------------------------------------- *)

let TOL_DECOMPOSITION_EQ = prove
 (`!(k:A ring) v m p.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_lies_over k (v,m) p
        ==> decomposition_group (subfield_generated k {},k) I
              (m INTER ring_carrier(ring_of_integers k)) =
            decomposition_group (subfield_generated k {},k) I m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]);;

let TOL_CURVE_MAP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 g R.
        ring_homomorphism(k,k) g /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R
        ==> ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (ec_map g R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `ring_of_int k A1:A`;
                 `ring_of_int k A2:A`; `ring_of_int k A3:A`;
                 `ring_of_int k A4:A`; `ring_of_int k A6:A`;
                 `R:(A#A)option`] EC_CURVE_MAP) THEN
  ASM_REWRITE_TAC[RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Good ordinary p: the reduction kernel {R | R = O or x(R) not in v}.       *)
(* ------------------------------------------------------------------------- *)

let TOL_GOOD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~((&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p)) /\
        valuation_lies_over k (v,m) p
        ==> ?L. L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) /\
                (!e. FINITE (L INTER
                             ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) (p EXP e)) /\
                     CARD (L INTER
                           ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) (p EXP e)) = p EXP e) /\
                (!g R. g IN group_carrier
                             (decomposition_group
                               (subfield_generated k {},k) I m) /\
                       R IN L
                       ==> ec_map g R IN L) /\
                (!g e R. g IN group_carrier
                               (inertia_group
                                 (subfield_generated k {},k) I
                                 (subring_generated k v) m) /\
                         R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) (p EXP e)
                         ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6)
                               (ec_map g R)
                               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) R) IN L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_REDUCTION_KERNEL_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iner")) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_TORSION_INTEGRAL_ORDINARY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC
   `{R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                   ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) R /\
         (R = NONE \/ ?x y. R = SOME(x:A,y:A) /\ ~(x IN v))}` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `e:num` THEN
    SUBGOAL_THEN
     `{R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) R /\
           (R = NONE \/ ?x y. R = SOME(x:A,y:A) /\ ~(x IN v))} INTER
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e) =
      {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) (p EXP e) /\
           (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; ec_tors] THEN
      SMT_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `e:num`]
        EC_ATP_FILTRATION_GOOD) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      MP_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
      ZCA_DECOMPOSITION_V) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6)
       (ec_map (g:A->A) R)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TOL_CURVE_MAP THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
    REWRITE_TAC[ec_map; option_DISTINCT; option_INJ; PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC [`(g:A->A) x`; `(g:A->A) y`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `e:num`; `R:(A#A)option`] THEN
    STRIP_TAC THEN USE_THEN "iner" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(R:(A#A)option) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Multiplicative p: the zero component E_0.                                 *)
(* ------------------------------------------------------------------------- *)

let TOL_MULT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p
        ==> ?L. L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) /\
                (!e. FINITE (L INTER
                             ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) (p EXP e)) /\
                     CARD (L INTER
                           ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) (p EXP e)) = p EXP e) /\
                (!g R. g IN group_carrier
                             (decomposition_group
                               (subfield_generated k {},k) I m) /\
                       R IN L
                       ==> ec_map g R IN L) /\
                (!g e R. g IN group_carrier
                               (inertia_group
                                 (subfield_generated k {},k) I
                                 (subring_generated k v) m) /\
                         R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) (p EXP e)
                         ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6)
                               (ec_map g R)
                               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) R) IN L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  EXISTS_TAC
   `{R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                   ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) R /\
         ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) R /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)} =
      {R | R IN group_carrier
                 (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)) /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`] MRE_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; th]) THEN
      REWRITE_TAC[IN];
      MATCH_MP_TAC VCO_ZERO_SUBGROUP THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `e:num` THEN
    SUBGOAL_THEN
     `{R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) R /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}
      INTER
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e) =
      {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) (p EXP e) /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; ec_tors] THEN
      SMT_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `p:num`; `p:num`; `e:num`; `v:A->bool`;
                     `m:A->bool`]
        EC_ZERO_COMPONENT_POWER_TORSION_CARD_EVERY) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
      ZCA_DECOMPOSITION_V) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC TOL_CURVE_MAP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_ZERO_COMPONENT_DECOMPOSITION THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `e:num`; `R:(A#A)option`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) R`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(R:(A#A)option) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `g:A->A`] ORA_INERTIA_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `g:A->A`; `p EXP e`; `R:(A#A)option`]
      ORF_GALOIS_DISPLACEMENT_TORS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EC_INERTIA_ZERO_COMPONENT_SUB THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary filtration at p.                                             *)
(* ------------------------------------------------------------------------- *)

let EC_ORDINARY_FILTRATION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) \/
         ~((&p:int) divides
           ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                    A4 rem &p,A6 rem &p))) /\
        valuation_lies_over k (v,m) p
        ==> ?L. L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) /\
                (!e. FINITE (L INTER
                             ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) (p EXP e)) /\
                     CARD (L INTER
                           ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) (p EXP e)) = p EXP e) /\
                (!g R. g IN group_carrier
                             (decomposition_group
                               (subfield_generated k {},k) I
                               (m INTER ring_carrier(ring_of_integers k))) /\
                       R IN L
                       ==> ec_map g R IN L) /\
                (!g e R. g IN group_carrier
                               (inertia_group
                                 (subfield_generated k {},k) I
                                 (subring_generated k v) m) /\
                         R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) (p EXP e)
                         ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6)
                               (ec_map g R)
                               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) R) IN L)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    TOL_DECOMPOSITION_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `(&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)` THENL
   [MATCH_MP_TAC TOL_MULT THEN ASM_SMT_TAC[];
    MATCH_MP_TAC TOL_GOOD THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Ordinarity of rho_{E,p} at p and the ordinary conditions.                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Vectors over Z/n.                                                         *)
(* ------------------------------------------------------------------------- *)

let ORG_VECTOR_EQ = prove
 (`!a b c d:A. vector[a;b]:A^2 = vector[c;d] <=> a = c /\ b = d`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let ORG_MAT2_COLUMN1 = prove
 (`!a b c d:A. (lambda i. (ring_mat2 a b c d)$i$1):A^2 = vector[a;c]`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ARITH;
           RING_MAT2_COMPONENT; VECTOR_2]);;

let ORG_MAT2_VECTOR = prove
 (`!n a b c d x y.
        a < n /\ b < n /\ c < n /\ d < n /\ x < n /\ y < n
        ==> ring_matrix_vector_mul (integer_mod_ring n)
              (ring_mat2 (&a) (&b) (&c) (&d)) (vector[&x; &y]:int^2) =
            vector[&((a * x + b * y) MOD n); &((c * x + d * y) MOD n)]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z. z < n ==> (&z:int) IN ring_carrier(integer_mod_ring n)`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; RING_MAT2_COMPONENT; VECTOR_2] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let ORG_LINE_SCALAR = prove
 (`!n c u v:int.
        vector[(c * u) rem &n; (c * v) rem &n]:int^2 IN
        ring_vector_line (integer_mod_ring n) (vector[u;v])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  EXISTS_TAC `c rem &n` THEN REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ARITH; VECTOR_2] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let ORG_VECTOR_SUB_MUL = prove
 (`!n a b c d z.
        (lambda i. ring_sub (integer_mod_ring n) ((vector[a;b]:int^2)$i)
                     (ring_mul (integer_mod_ring n) z
                        ((vector[c;d]:int^2)$i))):int^2 =
        vector[(a - z * c) rem &n; (b - z * d) rem &n]`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ARITH; VECTOR_2] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let ORG_VECTOR_SUB = prove
 (`!n a b c d.
        (lambda i. ring_sub (integer_mod_ring n) ((vector[a;b]:int^2)$i)
                     ((vector[c;d]:int^2)$i)):int^2 =
        vector[(a - c) rem &n; (b - d) rem &n]`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ARITH; VECTOR_2] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Coordinate vectors of points of E[n] in a basis (P,Q).                    *)
(* ------------------------------------------------------------------------- *)

let ORG_ZPOW_TORS = prove
 (`!G (x:A) n z.
        x IN group_carrier G /\ group_pow G x n = group_id G /\ ~(n = 0)
        ==> group_zpow G x z = group_pow G x (num_of_int(z rem &n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= z rem &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_REM_POS; INT_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GROUP_ZPOW_EQ] THEN
  SUBGOAL_THEN `group_element_order G (x:A) divides n` MP_TAC THENL
   [ASM_MESON_TAC[GROUP_POW_EQ_ID]; ALL_TAC] THEN
  REWRITE_TAC[num_divides] THEN
  MP_TAC(SPECL [`z:int`; `z:int`; `&n:int`] INT_CONG_RREM) THEN
  REWRITE_TAC[INT_CONG_REFL] THEN CONV_TAC INTEGER_RULE);;

let ORG_VC_MAP = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q m R.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        group_homomorphism (ec_group(f,a1,a2,a3,a4,a6),
                            ec_group(f,a1,a2,a3,a4,a6)) m /\
        (!X. X IN ec_tors (f,a1,a2,a3,a4,a6) n
             ==> m X IN ec_tors (f,a1,a2,a3,a4,a6) n) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> ring_matrix_vector_mul (integer_mod_ring n)
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (m P))))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (m Q))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (m P))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (m Q)))))
             (vector[&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R));
                     &(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R))]) =
            vector
             [&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (m R)));
              &(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (m R)))]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`; `P:(A#A)option`;
                 `Q:(A#A)option`; `m:(A#A)option->(A#A)option`;
                 `R:(A#A)option`] GRC_COORDS_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC ORG_MAT2_VECTOR THEN
  ASM_SIMP_TAC[GRC_COORDS_LT]);;

let ORG_VC_ZLINEAR = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q R S x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n /\
        S IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> vector
             [&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
                     (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                        (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) R x)
                        (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) S y))));
              &(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
                     (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                        (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) R x)
                        (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) S y))))]
            :int^2 =
            vector
             [(x * &(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)) +
               y * &(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S)))
              rem &n;
              (x * &(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)) +
               y * &(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S)))
              rem &n]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!X. X IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> X IN group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) X n =
            group_id(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `R:(A#A)option`;
                 `n:num`; `x:int`] ORG_ZPOW_TORS) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `S:(A#A)option`;
                 `n:num`; `y:int`] ORG_ZPOW_TORS) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GRC_COORDS_LINEAR] THEN
  REWRITE_TAC[ORG_VECTOR_EQ; GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS; INT_OF_NUM_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let ORG_VC_SURJ = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q (x:int^2).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        ring_vector (integer_mod_ring n) x
        ==> ?R. R IN ec_tors (f,a1,a2,a3,a4,a6) n /\
                x = vector
                     [&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R));
                      &(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R))]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= (x:int^2)$1 /\ x$1 < &n /\ &0 <= x$2 /\ x$2 < &n`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_vector (integer_mod_ring n) (x:int^2)` THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_2;
                IN_INTEGER_MOD_RING_CARRIER] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (ec_group(f:A ring,a1,a2,a3,a4,a6))
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P (num_of_int((x:int^2)$1)))
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q (num_of_int(x$2)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`] EC_TORS_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_POW];
    ASM_SIMP_TAC[GRC_COORDS_POWS] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_LT]]);;

(* ------------------------------------------------------------------------- *)
(* A line L of E[p]: an adapted basis and a unit-determinant matrix.         *)
(* ------------------------------------------------------------------------- *)

let ORG_LINE_BASIS = prove
 (`!f a1 a2 a3 a4 a6 p (L:(A#A)option->bool).
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides p) /\ prime p /\
        L subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        L SUBSET ec_tors (f,a1,a2,a3,a4,a6) p /\
        ~(L = {NONE}) /\ ~(L = ec_tors (f,a1,a2,a3,a4,a6) p)
        ==> ?R0 S0. R0 IN L /\ ~(R0 = NONE) /\
                    S0 IN ec_tors (f,a1,a2,a3,a4,a6) p /\ ~(S0 IN L) /\
                    ec_torsion_basis (f,a1,a2,a3,a4,a6) p (R0,S0) /\
                    !R. R IN L
                        ==> ?t. t < p /\
                                R = group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                      R0 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(NONE:(A#A)option) IN L` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `L:(A#A)option->bool`] IN_SUBGROUP_ID) THEN
    ASM_SIMP_TAC[EC_GROUP_CURVE];
    ALL_TAC] THEN
  SUBGOAL_THEN `?R0:(A#A)option. R0 IN L /\ ~(R0 = NONE)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(L = {NONE:(A#A)option})`; `(NONE:(A#A)option) IN L`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?S0:(A#A)option. S0 IN ec_tors (f,a1,a2,a3,a4,a6) p /\ ~(S0 IN L)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`L SUBSET ec_tors (f:A ring,a1,a2,a3,a4,a6) p`;
      `~(L = ec_tors (f:A ring,a1,a2,a3,a4,a6) p)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(R0:(A#A)option) IN ec_tors (f,a1,a2,a3,a4,a6) p`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `p:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_torsion_basis (f:A ring,a1,a2,a3,a4,a6) p (R0,S0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_torsion_basis] THEN
    MATCH_MP_TAC VLC_BASIS_ABSTRACT THEN
    EXISTS_TAC `L:(A#A)option->bool` THEN
    ASM_SIMP_TAC[ABELIAN_EC_GROUP; EC_TORS_GROUP_POW; IN_ELIM_THM;
                 EC_GROUP_CURVE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`R0:(A#A)option`; `S0:(A#A)option`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(R:(A#A)option) IN ec_tors (f,a1,a2,a3,a4,a6) p`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(R0:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
    (S0:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
    group_pow (ec_group(f,a1,a2,a3,a4,a6)) S0 p =
    group_id(ec_group(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(R0:(A#A)option) IN ec_tors (f,a1,a2,a3,a4,a6) p`;
      `(S0:(A#A)option) IN ec_tors (f,a1,a2,a3,a4,a6) p`] THEN
    ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `p:num`;
                 `R0:(A#A)option`; `S0:(A#A)option`; `R:(A#A)option`]
    EC_TORSION_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ec_torsion_coords (f:A ring,a1,a2,a3,a4,a6) p (R0,S0) R`,
           `c:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `j = 0` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPEC `ec_group(f:A ring,a1,a2,a3,a4,a6)`
      VLC_POW_IN_SUBGROUP) THEN
    MAP_EVERY EXISTS_TAC
     [`L:(A#A)option->bool`; `S0:(A#A)option`; `p:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `L:(A#A)option->bool`;
                   `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) R0 i`;
                   `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) S0 j`]
      IN_SUBGROUP_MUL_CANCEL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_POW]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `i:num` THEN
    ASM_SIMP_TAC[GROUP_POW_0; GROUP_MUL_RID; GROUP_POW]]);;

let ORG_LINE_MATRIX = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q R S.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (R,S)
        ==> ring_matrix (integer_mod_ring n)
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S)))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S)))) /\
            ring_unit (integer_mod_ring n)
             (ring_matrix_det (integer_mod_ring n)
               (ring_mat2
                 (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
                 (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S)))
                 (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
                 (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `R:(A#A)option`; `S:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!M:int^2^2. M IN group_carrier(general_linear_group(integer_mod_ring n))
                ==> ring_matrix (integer_mod_ring n) M /\
                    ring_unit (integer_mod_ring n)
                      (ring_matrix_det (integer_mod_ring n) M)`
  MATCH_MP_TAC THENL
   [SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC GRC_GL_RINV THEN
  EXISTS_TAC
   `(ring_mat2
      (&(FST(ec_torsion_coords (f:A ring,a1,a2,a3,a4,a6) n (R,S) P)))
      (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S) Q)))
      (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S) P)))
      (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S) Q))))
    :int^2^2` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                   `R:(A#A)option`; `S:(A#A)option`]
      GRC_RING_MATRIX_COORDS) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `R:(A#A)option`; `S:(A#A)option`;
                   `P:(A#A)option`; `Q:(A#A)option`]
      GRC_RING_MATRIX_COORDS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R:(A#A)option`; `S:(A#A)option`;
                 `P:(A#A)option`; `Q:(A#A)option`;
                 `\x:(A#A)option. x`; `\x:(A#A)option. x`]
                GRC_MAT2_COORDS_MUL) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_COORDS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MATRIX_1_MAT2; INTEGER_MOD_RING_CLAUSES;
                  INT_OF_NUM_REM; FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary data of a line for ec_galois_rep.                            *)
(* ------------------------------------------------------------------------- *)

let ORG_GROUP_ZPOW_SHIFT = prove
 (`!G (x:A) y z e.
        x IN group_carrier G /\ y IN group_carrier G /\
        group_mul G x (group_zpow G y (--e)) = z
        ==> x = group_mul G z (group_zpow G y e)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_ZPOW; GSYM GROUP_ZPOW_ADD] THEN
  ASM_REWRITE_TAC[INT_ADD_LINV; GROUP_ZPOW_0] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID]);;

let ORG_LINE_DATA = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q
    (L:(B#B)option->bool) D J.
        field k /\ algebraically_closed_field l /\ ~(ring_char l divides p) /\
        ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        L subgroup_of ec_group(l,h a1,h a2,h a3,h a4,h a6) /\
        L SUBSET ec_tors (l,h a1,h a2,h a3,h a4,h a6) p /\
        ~(L = {NONE}) /\ ~(L = ec_tors (l,h a1,h a2,h a3,h a4,h a6) p) /\
        D SUBSET group_carrier(galois_group(k,l) h) /\
        J SUBSET group_carrier(galois_group(k,l) h) /\
        (!g R. g IN D /\ R IN L ==> ec_map g R IN L) /\
        (!g R. g IN J /\ R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) p
               ==> ec_add (l,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                     (ec_neg (l,h a1,h a2,h a3,h a4,h a6) R) IN L)
        ==> ?R0 (M:int^2^2).
              R0 IN L /\ ~(R0 = NONE) /\
              (!R. R IN L
                   ==> ?t. t < p /\
                           R = group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                                 R0 t) /\
              (lambda i. M$i$1):int^2 =
              vector[&(FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) p
                             (P,Q) R0));
                     &(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) p
                             (P,Q) R0))] /\
              ring_matrix (integer_mod_ring p) M /\
              ring_unit (integer_mod_ring p)
                (ring_matrix_det (integer_mod_ring p) M) /\
              (!g. g IN D
                   ==> ring_matrix_vector_mul (integer_mod_ring p)
                         (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)
                         (lambda i. M$i$1) IN
                       ring_vector_line (integer_mod_ring p)
                         (lambda i. M$i$1)) /\
              (!g x. g IN J /\ ring_vector (integer_mod_ring p) x
                     ==> (lambda i. ring_sub (integer_mod_ring p)
                                     (ring_matrix_vector_mul
                                       (integer_mod_ring p)
                                       (ec_galois_rep
                                         (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
                                         g) x$i)
                                     (x$i)):int^2 IN
                         ring_vector_line (integer_mod_ring p)
                           (lambda i. M$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`;
                 `L:(B#B)option->bool`] ORG_LINE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:(B#B)option` (X_CHOOSE_THEN `S0:(B#B)option`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pow")))))))) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                 `Q:(B#B)option`; `R0:(B#B)option`; `S0:(B#B)option`]
    ORG_LINE_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`R0:(B#B)option`;
    `ring_mat2
      (&(FST(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P,Q)
               R0)))
      (&(FST(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P,Q)
               S0)))
      (&(SND(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P,Q)
               R0)))
      (&(SND(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P,Q)
               S0))):int^2^2`] THEN
  ASM_REWRITE_TAC[ORG_MAT2_COLUMN1] THEN
  SUBGOAL_THEN
   `(R0:(B#B)option) IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p
        ==> X IN group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6))`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:A ring,l:B ring) h)
        ==> group_homomorphism
             (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6),
              ec_group(l,h a1,h a2,h a3,h a4,h a6)) (ec_map g) /\
            (!X. X IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) p
                 ==> ec_map g X IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) p)`
  (LABEL_TAC "gal") THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o REWRITE_RULE[group_endomorphism] o
      MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM)
     (fun th -> REWRITE_TAC[th])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN L
        ==> vector[&(FST(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6)
                          p (P,Q) R));
                   &(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6)
                          p (P,Q) R))]:int^2 IN
            ring_vector_line (integer_mod_ring p)
             (vector[&(FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6)
                            p (P,Q) R0));
                     &(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6)
                            p (P,Q) R0))])`
  (LABEL_TAC "line") THENL
   [X_GEN_TAC `R:(B#B)option` THEN DISCH_TAC THEN
    USE_THEN "pow" (MP_TAC o SPEC `R:(B#B)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `group_pow (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) R0 t =
      group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
       (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) R0 (&t))
       (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) R0 (&0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GROUP_ZPOW_POW; GROUP_ZPOW_0] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
      MATCH_MP_TAC GROUP_POW THEN USE_THEN "car" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                   `Q:(B#B)option`; `R0:(B#B)option`; `R0:(B#B)option`;
                   `&t:int`; `&0:int`] ORG_VC_ZLINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID; ORG_LINE_SCALAR];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:B->B) IN group_carrier(galois_group(k:A ring,l) h)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "gal" (MP_TAC o SPEC `g:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[ec_galois_rep] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                   `Q:(B#B)option`; `ec_map (g:B->B)`; `R0:(B#B)option`]
      ORG_VC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "line" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:B->B`; `x:int^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:B->B) IN group_carrier(galois_group(k:A ring,l) h)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  USE_THEN "gal" (MP_TAC o SPEC `g:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                 `Q:(B#B)option`; `x:int^2`] ORG_VC_SURJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(B#B)option`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[ec_galois_rep] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                 `Q:(B#B)option`; `ec_map (g:B->B)`; `R:(B#B)option`]
    ORG_VC_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) (ec_map g R)
     (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) R (-- &1)) IN L`
  MP_TAC THENL
   [REWRITE_TAC[GROUP_ZPOW_POW] THEN
    USE_THEN "car" (fun th -> ASM_SIMP_TAC[th; GROUP_POW_1]) THEN
    ASM_SIMP_TAC[EC_GROUP_CURVE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  USE_THEN "pow" (MP_TAC o SPEC
   `group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) (ec_map g R)
     (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) R (-- &1))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                 `ec_map (g:B->B) R`; `R:(B#B)option`;
                 `group_pow (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
                    R0 t`;
                 `&1:int`] ORG_GROUP_ZPOW_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                 `Q:(B#B)option`; `R0:(B#B)option`; `R:(B#B)option`;
                 `&t:int`; `&1:int`] ORG_VC_ZLINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ORG_VECTOR_SUB] THEN
  SUBGOAL_THEN `!a b:int. ((&t * a + &1 * b) rem &p - b) rem &p =
                          (&t * a) rem &p`
  (fun th -> REWRITE_TAC[th; ORG_LINE_SCALAR]) THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* rho_{E,p} is ordinary at p.                                               *)
(* ------------------------------------------------------------------------- *)

let ORG_QBAR_GALOIS_MAP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 g.
        field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> !n R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) n
                  ==> ec_map g R IN
                      ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `g:A->A`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN SIMP_TAC[]);;

let EC_GALOIS_REP_ORDINARY_AT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) \/
         ~((&p:int) divides
           ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                    A4 rem &p,A6 rem &p))) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> galois_rep_ordinary_at (subfield_generated k {},k) I
             (integer_mod_ring p)
             (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p (P,Q)) p`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[galois_rep_ordinary_at] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char (k:A ring) divides p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_ORDINARY_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(A#A)option->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (MP_TAC o SPEC `1`)
     (CONJUNCTS_THEN2 (LABEL_TAC "dec") (LABEL_TAC "ine"))))) THEN
  REWRITE_TAC[EXP_1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`;
                 `L INTER ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int (k:A ring) A6) p`;
                 `group_carrier(decomposition_group
                    (subfield_generated k {},k) I
                    (m INTER ring_carrier(ring_of_integers (k:A ring))))`;
                 `group_carrier(inertia_group
                    (subfield_generated k {},k) I
                    (subring_generated k v) (m:A->bool))`]
    ORG_LINE_DATA) THEN
  REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTER_SUBSET] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o AP_TERM `CARD:((A#A)option->bool)->num`) THEN
      ASM_REWRITE_TAC[CARD_SING] THEN ASM_SMT_TAC[PRIME_1];
      DISCH_THEN(MP_TAC o AP_TERM `CARD:((A#A)option->bool)->num`) THEN
      ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[ARITH_RULE `(p:num) = p EXP 2 <=> p * 1 = p * p`] THEN
      REWRITE_TAC[EQ_MULT_LCANCEL] THEN ASM_SMT_TAC[PRIME_1];
      REWRITE_TAC[DECOMPOSITION_GROUP; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[ORA_INERTIA_FACTS];
      MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN
      REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "dec" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                       `A6:int`; `g:A->A`] ORG_QBAR_GALOIS_MAP) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC
           `(g:A->A) IN group_carrier
              (decomposition_group (subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))` THEN
          SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
          ASM_SIMP_TAC[]]];
      MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
       [USE_THEN "ine" MATCH_MP_TAC THEN EXISTS_TAC `1` THEN
        ASM_REWRITE_TAC[EXP_1];
        MATCH_MP_TAC ORF_GALOIS_DISPLACEMENT_TORS THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ORA_INERTIA_FACTS]]];
    DISCH_THEN(X_CHOOSE_THEN `R0:(A#A)option` MP_TAC) THEN
    MATCH_MP_TAC MONO_EXISTS THEN SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The strict ordinary data of a line with a sign character.                 *)
(* ------------------------------------------------------------------------- *)

let ORG_COLUMN_MUL = prove
 (`!r x (M:A^2^2) a b.
        (lambda i. M$i$1):A^2 = vector[a;b]
        ==> (lambda i. ring_mul r x (M$i$1)):A^2 =
            vector[ring_mul r x a; ring_mul r x b]`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ARITH; VECTOR_2]);;

let ORG_STRICT_DATA = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q
    (L:(B#B)option->bool) D J (psi:(B->B)->int).
        field k /\ algebraically_closed_field l /\ ~(ring_char l divides p) /\
        ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        L subgroup_of ec_group(l,h a1,h a2,h a3,h a4,h a6) /\
        L SUBSET ec_tors (l,h a1,h a2,h a3,h a4,h a6) p /\
        ~(L = {NONE}) /\ ~(L = ec_tors (l,h a1,h a2,h a3,h a4,h a6) p) /\
        D SUBSET group_carrier(galois_group(k,l) h) /\
        J SUBSET group_carrier(galois_group(k,l) h) /\
        (!g R. g IN D /\ R IN L ==> ec_map g R IN L) /\
        (!g R. g IN J /\ R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) p
               ==> ec_add (l,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                     (ec_neg (l,h a1,h a2,h a3,h a4,h a6) R) IN L) /\
        (!g. g IN D ==> psi g = &1 \/ psi g = -- &1) /\
        (!g R. g IN D /\ R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) p
               ==> ec_add (l,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                     (if psi g = &1 then ec_neg (l,h a1,h a2,h a3,h a4,h a6) R
                      else R) IN L) /\
        (!g c R. g IN D /\
                 (!z. z IN ring_carrier l /\ ring_pow l z p = ring_1 l
                      ==> g z = ring_pow l z c) /\
                 R IN L
                 ==> ec_map g R =
                     group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) R
                       (&c * psi g))
        ==> ?M:int^2^2.
              ring_matrix (integer_mod_ring p) M /\
              ring_unit (integer_mod_ring p)
                (ring_matrix_det (integer_mod_ring p) M) /\
              (!g. g IN D
                   ==> ring_matrix_vector_mul (integer_mod_ring p)
                         (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)
                         (lambda i. M$i$1) IN
                       ring_vector_line (integer_mod_ring p)
                         (lambda i. M$i$1)) /\
              (!g x. g IN J /\ ring_vector (integer_mod_ring p) x
                     ==> (lambda i. ring_sub (integer_mod_ring p)
                                     (ring_matrix_vector_mul
                                       (integer_mod_ring p)
                                       (ec_galois_rep
                                         (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
                                         g) x$i)
                                     (x$i)):int^2 IN
                         ring_vector_line (integer_mod_ring p)
                           (lambda i. M$i$1)) /\
              (!g. g IN D
                   ==> ?x z. x IN ring_carrier (integer_mod_ring p) /\
                             z IN ring_carrier (integer_mod_ring p) /\
                             ring_matrix_vector_mul (integer_mod_ring p)
                               (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) p
                                  (P,Q) g)
                               (lambda i. M$i$1) =
                             (lambda i. ring_mul (integer_mod_ring p) x
                                          (M$i$1)) /\
                             (!w. ring_vector (integer_mod_ring p) w
                                  ==> ((lambda i.
                                          ring_sub (integer_mod_ring p)
                                           (ring_matrix_vector_mul
                                             (integer_mod_ring p)
                                             (ec_galois_rep
                                               (l,h a1,h a2,h a3,h a4,h a6)
                                               p (P,Q) g) w$i)
                                           (ring_mul (integer_mod_ring p) z
                                             (w$i))):int^2) IN
                                      ring_vector_line (integer_mod_ring p)
                                        (lambda i. M$i$1)) /\
                             (!n c. (!y. y IN ring_carrier l /\
                                         ring_pow l y (p EXP n) = ring_1 l
                                         ==> g y = ring_pow l y c)
                                    ==> ring_sub (integer_mod_ring p) x
                                          (ring_mul (integer_mod_ring p)
                                            (ring_of_num (integer_mod_ring p)
                                               c) z) IN
                                        ideal_generated (integer_mod_ring p)
                                          {ring_of_num (integer_mod_ring p)
                                             (p EXP n)}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:(B#B)option`; `Q:(B#B)option`;
                 `L:(B#B)option->bool`; `D:(B->B)->bool`; `J:(B->B)->bool`]
    ORG_LINE_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:(B#B)option` (X_CHOOSE_THEN `M:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2 (LABEL_TAC "col")
       STRIP_ASSUME_TAC)))))) THEN
  EXISTS_TAC `M:int^2^2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(R0:(B#B)option) IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p
        ==> X IN group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6))`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM]; ALL_TAC] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:B->B) IN group_carrier(galois_group(k:A ring,l) h)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM)
   ASSUME_TAC) THEN
  USE_THEN "pow" (MP_TAC o SPEC `ec_map (g:B->B) R0`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gt"))) THEN
  EXISTS_TAC `&t:int` THEN EXISTS_TAC `(psi:(B->B)->int) g rem &p` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM];
    REWRITE_TAC[ec_galois_rep] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                   `Q:(B#B)option`; `ec_map (g:B->B)`; `R0:(B#B)option`]
      ORG_VC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "col" (fun th -> REWRITE_TAC[MATCH_MP ORG_COLUMN_MUL th]) THEN
    SUBGOAL_THEN
     `group_pow (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) R0 t =
      group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
       (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) R0 (&t))
       (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) R0 (&0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GROUP_ZPOW_POW; GROUP_ZPOW_0] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
      MATCH_MP_TAC GROUP_POW THEN USE_THEN "car" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                   `Q:(B#B)option`; `R0:(B#B)option`; `R0:(B#B)option`;
                   `&t:int`; `&0:int`] ORG_VC_ZLINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_MUL_LZERO; INT_ADD_RID];
    X_GEN_TAC `w:int^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                   `Q:(B#B)option`; `w:int^2`] ORG_VC_SURJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:(B#B)option`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[ec_galois_rep] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                   `Q:(B#B)option`; `ec_map (g:B->B)`; `R:(B#B)option`]
      ORG_VC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(R:(B#B)option) IN group_carrier(ec_group(l,(h:A->B) a1,h a2,h a3,
                                                 h a4,h a6)) /\
      ec_map (g:B->B) R IN group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) (ec_map g R)
       (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) R (--(psi g)))
      IN L`
    MP_TAC THENL
     [SUBGOAL_THEN `(psi:(B->B)->int) g = &1 \/ psi g = -- &1` MP_TAC THENL
       [UNDISCH_TAC `(g:B->B) IN D` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_THEN (fun th ->
        FIRST_ASSUM(MP_TAC o SPECL [`g:B->B`; `R:(B#B)option`] o
          check (fun th -> is_forall(concl th) &&
                          can (find_term is_cond) (concl th))) THEN
        SUBST1_TAC th)) THEN
      ASM_REWRITE_TAC[INT_NEG_NEG; INT_ARITH `~(-- &1:int = &1)`;
                      GROUP_ZPOW_POW] THEN
      ASM_SIMP_TAC[GROUP_POW_1; EC_GROUP_CURVE];
      ALL_TAC] THEN
    DISCH_TAC THEN
    USE_THEN "pow" (MP_TAC o SPEC
     `group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) (ec_map g R)
       (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) R (--(psi g)))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `ec_map (g:B->B) R`; `R:(B#B)option`;
                   `group_pow (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
                      R0 s`;
                   `psi(g:B->B):int`] ORG_GROUP_ZPOW_SHIFT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                   `Q:(B#B)option`; `R0:(B#B)option`; `R:(B#B)option`;
                   `&s:int`; `psi(g:B->B):int`] ORG_VC_ZLINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ORG_VECTOR_SUB_MUL] THEN
    SUBGOAL_THEN
     `!a b:int. ((&s * a + psi(g:B->B) * b) rem &p - psi g rem &p * b)
                rem &p = (&s * a) rem &p`
    (fun th -> REWRITE_TAC[th; ORG_LINE_SCALAR]) THEN
    REPEAT GEN_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`n:num`; `c:num`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[EXP; RING_OF_NUM_1] THEN
      SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_1; RING_DIVIDES_1] THEN
      MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL THEN
        REWRITE_TAC[RING_OF_NUM; INTEGER_MOD_RING_CARRIER_REM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier l /\ ring_pow l y p = ring_1 l
          ==> (g:B->B) y = ring_pow l y c`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `p EXP n = p * p EXP (n - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN
        ASM_ARITH_TAC;
        ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&t == &c * (psi:(B->B)->int) g) (mod &p)` MP_TAC THENL
     [SUBGOAL_THEN
       `group_element_order (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
          R0 = p`
      (SUBST1_TAC o SYM) THENL
       [MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                       `R0:(B#B)option`; `p:num`]
          GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "car" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[EC_GROUP_CURVE] THEN
        UNDISCH_TAC
         `(R0:(B#B)option) IN
          ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p` THEN
        SIMP_TAC[ec_tors; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                     `R0:(B#B)option`; `&t:int`; `&c * (psi:(B->B)->int) g`]
        GROUP_ZPOW_EQ) THEN
      ANTS_TAC THENL
       [USE_THEN "car" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GROUP_ZPOW_POW] THEN
      USE_THEN "gt" (SUBST1_TAC o SYM) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_of_num (integer_mod_ring p) (p EXP n) =
      ring_0 (integer_mod_ring p)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_EQ_0; INTEGER_MOD_RING_CHAR] THEN
      MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[IDEAL_GENERATED_0; IN_SING; INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ_0] THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The strict ordinary condition and the ordinary condition.                 *)
(* ------------------------------------------------------------------------- *)

let ORG_STRICT_ORDINARY_AT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> galois_rep_strict_ordinary_at (subfield_generated k {},k)
             I (integer_mod_ring p) {ring_0(integer_mod_ring p)}
             (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p (P,Q)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_strict_ordinary_at] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_SING; NOT_IN_EMPTY; INTEGER_MOD_RING_CLAUSES; INT_REM_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char (k:A ring) divides p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `decomposition_group (subfield_generated k {},k) I
      (m INTER ring_carrier(ring_of_integers k)) =
    decomposition_group (subfield_generated k {},k) (I:A->A) m`
  SUBST1_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_STABLE_LINE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `psi:(A->A)->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "ine") (CONJUNCTS_THEN2 (LABEL_TAC "stab")
         (CONJUNCTS_THEN2 (LABEL_TAC "quo") ASSUME_TAC))))))))) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`;
                 `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int (k:A ring) A6) p /\
                       ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`;
                 `group_carrier(decomposition_group
                    (subfield_generated k {},k) I (m:A->bool))`;
                 `group_carrier(inertia_group
                    (subfield_generated k {},k) I
                    (subring_generated k v) (m:A->bool))`;
                 `psi:(A->A)->int`] ORG_STRICT_DATA) THEN
  REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[DECOMPOSITION_GROUP; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[ORA_INERTIA_FACTS];
      MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                       `A6:int`; `g:A->A`] ORG_QBAR_GALOIS_MAP) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC
           `(g:A->A) IN group_carrier
              (decomposition_group (subfield_generated k {},k) I
                 m)` THEN
          SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
          ASM_SIMP_TAC[]];
        USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `g:A->A`]
        ORA_INERTIA_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ORF_GALOIS_DISPLACEMENT_TORS THEN ASM_REWRITE_TAC[];
        USE_THEN "quo" (MP_TAC o SPECL [`g:A->A`; `R:(A#A)option`]) THEN
        USE_THEN "ine" (MP_TAC o SPEC `g:A->A`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `ec_map (g:A->A) R IN
          ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) p`
        ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                         `A6:int`; `g:A->A`] ORG_QBAR_GALOIS_MAP) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN
            UNDISCH_TAC
             `(g:A->A) IN group_carrier
                (decomposition_group (subfield_generated k {},k) I
                   m)` THEN
            SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
            ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        COND_CASES_TAC THENL
         [MATCH_MP_TAC MRB_TORS_SUB; MATCH_MP_TAC STL_TORS_ADD] THEN
        ASM_REWRITE_TAC[];
        USE_THEN "quo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let ORG_UNRAMIFIED_OUTSIDE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        p IN S /\
        (!q. prime q /\ ~(q IN S)
             ==> ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)))
        ==> !q. prime q /\ ~(q IN S)
                ==> galois_rep_unramified_at
                      (subfield_generated k {},k) I
                      (general_linear_group(integer_mod_ring p))
                      (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) p (P,Q)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_GALOIS_REP_UNRAMIFIED THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME] THEN
  ASM_MESON_TAC[]);;

let ORG_REP_FACTS = prove
 (`!(k:A ring) (kk:C ring) iota A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism(integer_mod_ring p,kk) iota /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> IMAGE iota {ring_0(integer_mod_ring p)} SUBSET {ring_0 kk} /\
            group_homomorphism
             (galois_group(subfield_generated k {},k) I,
              general_linear_group(integer_mod_ring p))
             (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p (P,Q)) /\
            galois_rep_det_cyclotomic (subfield_generated k {},k) I
             (integer_mod_ring p) {ring_0(integer_mod_ring p)}
             (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p (P,Q)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IMAGE_CLAUSES; SING_SUBSET; EMPTY_SUBSET; IN_SING;
                NOT_IN_EMPTY] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                   `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[I_THM];
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                   `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`] EC_GALOIS_REP_DET_CYCLOTOMIC) THEN
    ASM_REWRITE_TAC[I_THM]]);;

let EC_GALOIS_REP_STRICT_ORDINARY_CONDITION = prove
 (`!(k:A ring) (kk:C ring) iota A1 A2 A3 A4 A6 p P Q S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        field kk /\ ring_homomorphism(integer_mod_ring p,kk) iota /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        p IN S /\
        (!q. prime q /\ ~(q IN S)
             ==> ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)))
        ==> galois_rep_strict_ordinary_condition
             (subfield_generated k {},k) I kk {ring_0 kk}
             (\g. ring_matrix_map iota
                   (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p (P,Q) g))
             p S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kk:C ring`; `iota:int->C`; `A1:int`; `A2:int`;
                 `A3:int`; `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] ORG_REP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `{ring_0(integer_mod_ring p)}`; `kk:C ring`;
    `{ring_0(kk:C ring)}`; `iota:int->C`;
    `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) p
                   (P:(A#A)option,Q)`; `p:num`; `S:num->bool`]
   GALOIS_REP_STRICT_ORDINARY_CONDITION_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[galois_rep_strict_ordinary_condition] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ORG_STRICT_ORDINARY_AT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORG_UNRAMIFIED_OUTSIDE THEN ASM_REWRITE_TAC[]]);;

let EC_GALOIS_REP_ORDINARY_CONDITION = prove
 (`!(k:A ring) (kk:C ring) iota A1 A2 A3 A4 A6 p P Q S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        field kk /\ ring_homomorphism(integer_mod_ring p,kk) iota /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) \/
         ~((&p:int) divides
           ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                    A4 rem &p,A6 rem &p))) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        p IN S /\
        (!q. prime q /\ ~(q IN S)
             ==> ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)))
        ==> galois_rep_ordinary_condition
             (subfield_generated k {},k) I kk {ring_0 kk}
             (\g. ring_matrix_map iota
                   (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p (P,Q) g))
             p S`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `kk:C ring`; `iota:int->C`; `A1:int`; `A2:int`;
                 `A3:int`; `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] ORG_REP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `{ring_0(integer_mod_ring p)}`; `kk:C ring`;
    `{ring_0(kk:C ring)}`; `iota:int->C`;
    `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) p
                   (P:(A#A)option,Q)`; `p:num`; `S:num->bool`]
   GALOIS_REP_ORDINARY_CONDITION_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[galois_rep_ordinary_condition] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_GALOIS_REP_ORDINARY_AT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORG_UNRAMIFIED_OUTSIDE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Deligne's ordinary shape.                                                 *)
(* ------------------------------------------------------------------------- *)

let DEL_CONJ_2 = prove
 (`!(a:R ring) (P:R^2^2) (M:R^2^2).
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        ring_matrix a M /\
        ring_matrix_vector_mul a M (lambda i. P$i$1) IN
        ring_vector_line a (lambda i. P$i$1)
        ==> (ring_matrix_mul a (ring_matrix_inv a P)
              (ring_matrix_mul a M P))$2$1 = ring_0 a /\
            ring_mul a
             ((ring_matrix_mul a (ring_matrix_inv a P)
                (ring_matrix_mul a M P))$2$2)
             ((ring_matrix_mul a (ring_matrix_inv a P)
                (ring_matrix_mul a M P))$1$1) =
            ring_matrix_det a M /\
            ((!x:R^2. ring_vector a x
                      ==> ((lambda i. ring_sub a
                                        (ring_matrix_vector_mul a M x$i)
                                        (x$i)):R^2) IN
                          ring_vector_line a (lambda i. P$i$1))
             ==> (ring_matrix_mul a (ring_matrix_inv a P)
                   (ring_matrix_mul a M P))$2$2 = ring_1 a /\
                 (ring_matrix_mul a (ring_matrix_inv a P)
                   (ring_matrix_mul a M P))$1$1 = ring_matrix_det a M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `P:R^2^2`; `M:R^2^2`; `ring_1 a:R`]
    RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR) THEN
  ASM_SIMP_TAC[RING_1; RING_VECTOR_LAMBDA_SUB_MUL_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `ring_matrix_vector_mul a (M:R^2^2) (lambda i. (P:R^2^2)$i$1)
               IN ring_vector_line a (lambda i. P$i$1)` THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_STABLE] THEN
  UNDISCH_TAC `ring_unit a (ring_matrix_det a (P:R^2^2))` THEN
  UNDISCH_TAC `ring_matrix a (P:R^2^2)` THEN
  UNDISCH_TAC `ring_matrix a (M:R^2^2)` THEN
  SPEC_TAC(`M:R^2^2`,`M:R^2^2`) THEN SPEC_TAC(`P:R^2^2`,`P:R^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`p11:R`; `p12:R`; `p21:R`; `p22:R`;
                       `m11:R`; `m12:R`; `m21:R`; `m22:R`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term
    (fun t -> t = `ring_unit:R ring->R->bool`)) o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_INV_MAT2] THEN
  DISCH_TAC THEN
  ABBREV_TAC `e = ring_inv (a:R ring) (ring_sub a (ring_mul a p11 p22)
                                                  (ring_mul a p12 p21))` THEN
  SUBGOAL_THEN `(e:R) IN ring_carrier a /\
                ring_mul (a:R ring) e (ring_sub a (ring_mul a p11 p22)
                                         (ring_mul a p12 p21)) = ring_1 a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN ASM_SIMP_TAC[RING_SUB; RING_MUL];
      MATCH_MP_TAC RING_MUL_LINV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (a:R ring) e p22 IN ring_carrier a /\
    ring_mul a e (ring_neg a p12) IN ring_carrier a /\
    ring_mul a e (ring_neg a p21) IN ring_carrier a /\
    ring_mul a e p11 IN ring_carrier a /\
    ring_add a (ring_mul a m11 p11) (ring_mul a m12 p21) IN ring_carrier a /\
    ring_add a (ring_mul a m11 p12) (ring_mul a m12 p22) IN ring_carrier a /\
    ring_add a (ring_mul a m21 p11) (ring_mul a m22 p21) IN ring_carrier a /\
    ring_add a (ring_mul a m21 p12) (ring_mul a m22 p22) IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_NEG]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> rhs(concl th) = `e:R`)) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let DEL_DELIGNE_SHAPE = prove
 (`!(H:G group) (a:R ring) (r:G->R^2^2) iner frob chi (P:R^2^2).
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        (!s. s IN group_carrier H ==> ring_matrix a (r s)) /\
        (!s. s IN group_carrier H
             ==> ring_matrix_vector_mul a (r s) (lambda i. P$i$1) IN
                 ring_vector_line a (lambda i. P$i$1)) /\
        (!s x. s IN iner /\ ring_vector a x
               ==> ((lambda i. ring_sub a
                                (ring_matrix_vector_mul a (r s) x$i)
                                (x$i)):R^2) IN
                   ring_vector_line a (lambda i. P$i$1)) /\
        iner SUBSET group_carrier H /\ frob IN group_carrier H /\
        (!s. s IN iner ==> ring_matrix_det a (r s) = chi s) /\
        ring_matrix_det a (r frob) = chi frob
        ==> ?ap. deligne_ordinary_shape H a r iner frob chi 2 ap (ring_1 a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mat") (CONJUNCTS_THEN2 (LABEL_TAC "stab")
   (CONJUNCTS_THEN2 (LABEL_TAC "disp") (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "chi")
    (LABEL_TAC "chif"))))))))) THEN
  EXISTS_TAC `(ring_matrix_mul a (ring_matrix_inv a (P:R^2^2))
                (ring_matrix_mul a ((r:G->R^2^2) frob) P))$2$2` THEN
  REWRITE_TAC[deligne_ordinary_shape] THEN
  EXISTS_TAC `ring_matrix_inv a (P:R^2^2)` THEN
  SUBGOAL_THEN `ring_matrix_inv a (ring_matrix_inv a (P:R^2^2)) = P`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group(a:R ring):(R^2^2)group`;
                   `P:R^2^2`] GROUP_INV_INV) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier H
        ==> (ring_matrix_mul a (ring_matrix_inv a (P:R^2^2))
              (ring_matrix_mul a ((r:G->R^2^2) s) P))$2$1 = ring_0 a /\
            ring_mul a
             ((ring_matrix_mul a (ring_matrix_inv a P)
                (ring_matrix_mul a (r s) P))$2$2)
             ((ring_matrix_mul a (ring_matrix_inv a P)
                (ring_matrix_mul a (r s) P))$1$1) =
            ring_matrix_det a (r s) /\
            ((!x:R^2. ring_vector a x
                      ==> ((lambda i. ring_sub a
                                        (ring_matrix_vector_mul a (r s) x$i)
                                        (x$i)):R^2) IN
                          ring_vector_line a (lambda i. P$i$1))
             ==> (ring_matrix_mul a (ring_matrix_inv a P)
                   (ring_matrix_mul a (r s) P))$2$2 = ring_1 a /\
                 (ring_matrix_mul a (ring_matrix_inv a P)
                   (ring_matrix_mul a (r s) P))$1$1 =
                 ring_matrix_det a (r s))`
  (LABEL_TAC "conj") THENL
   [X_GEN_TAC `s:G` THEN DISCH_TAC THEN
    MATCH_MP_TAC DEL_CONJ_2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN iner
        ==> (ring_matrix_mul a (ring_matrix_inv a (P:R^2^2))
              (ring_matrix_mul a ((r:G->R^2^2) s) P))$2$2 = ring_1 a /\
            (ring_matrix_mul a (ring_matrix_inv a P)
              (ring_matrix_mul a (r s) P))$1$1 = ring_pow a (chi s) 1`
  (LABEL_TAC "iner") THENL
   [X_GEN_TAC `s:G` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:G) IN group_carrier H` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `chi (s:G) = ring_matrix_det a ((r:G->R^2^2) s)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "chi" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP RING_POW_1 (ISPECL [`a:R ring`;
      `(r:G->R^2^2) s`] RING_MATRIX_DET)] THEN
    USE_THEN "conj" (MP_TAC o SPEC `s:G`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    X_GEN_TAC `x:R^2` THEN DISCH_TAC THEN
    USE_THEN "disp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MATRIX_INV; RING_UNIT_MATRIX_DET_INV];
    X_GEN_TAC `s:G` THEN DISCH_TAC THEN
    USE_THEN "conj" (MP_TAC o SPEC `s:G`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `s:G` THEN DISCH_TAC THEN
    USE_THEN "iner" (MP_TAC o SPEC `s:G`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `s:G` THEN DISCH_TAC THEN
    USE_THEN "iner" (MP_TAC o SPEC `s:G`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    USE_THEN "chif" (SUBST1_TAC o SYM) THEN
    USE_THEN "conj" (MP_TAC o SPEC `frob:G`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[RING_MATRIX_DET; RING_POW_1; RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_DELIGNE_ORDINARY_SHAPE = prove
 (`!(k:A ring) (kk:C ring) iota A1 A2 A3 A4 A6 p P Q v m frob chi.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        field kk /\ ring_homomorphism(integer_mod_ring p,kk) iota /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) \/
         ~((&p:int) divides
           ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                    A4 rem &p,A6 rem &p))) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p frob /\
        (!g. g IN group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                      (m INTER ring_carrier(ring_of_integers k)))
             ==> ?c. (!y. y IN ring_carrier k /\ ring_pow k y p = ring_1 k
                          ==> g y = ring_pow k y c) /\
                     chi g = ring_of_num kk c)
        ==> ?ap. deligne_ordinary_shape
                  (decomposition_group(subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k)))
                  kk
                  (\g. ring_matrix_map iota
                        (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) p (P,Q) g))
                  (group_carrier
                    (inertia_group(subfield_generated k {},k) I
                       (subring_generated k v) m))
                  frob chi 2 ap (ring_1 kk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  ABBREV_TAC
   `rho = ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                        p (P,Q)` THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the ordinary line over kk *)
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
    EC_GALOIS_REP_ORDINARY_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `integer_mod_ring p`; `kk:C ring`; `iota:int->C`;
                 `rho:(A->A)->int^2^2`; `p:num`]
    GALOIS_REP_ORDINARY_AT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[galois_rep_ordinary_at] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:C^2^2` STRIP_ASSUME_TAC) THEN
  (* the determinant over kk *)
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_DET_CYCLOTOMIC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `integer_mod_ring p`; `{ring_0(integer_mod_ring p)}`;
                 `kk:C ring`; `{ring_0 kk:C}`; `iota:int->C`;
                 `rho:(A->A)->int^2^2`; `p:num`]
    GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[IMAGE_CLAUSES; SING_SUBSET; EMPTY_SUBSET; IN_SING;
                  NOT_IN_EMPTY] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_det_cyclotomic] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT2) THEN REWRITE_TAC[EXP_1] THEN
  SUBGOAL_THEN `ring_of_num kk p = ring_0 (kk:C ring)` SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    SUBGOAL_THEN `ring_of_num (integer_mod_ring p) p =
                  ring_0 (integer_mod_ring p)` SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_EQ_0; INTEGER_MOD_RING_CHAR; DIVIDES_REFL];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  SIMP_TAC[IDEAL_GENERATED_0; IN_SING; NOT_IN_EMPTY; RING_SUB_EQ_0;
           RING_MATRIX_DET;
           RING_OF_NUM] THEN
  DISCH_THEN(LABEL_TAC "detc") THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> g IN group_carrier
                  (galois_group(subfield_generated k {},k)
                     (I:A->A))`
  (LABEL_TAC "gal") THENL
   [SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> ring_matrix_det kk (ring_matrix_map (iota:int->C)
              ((rho:(A->A)->int^2^2) g)) = chi g`
  (LABEL_TAC "det") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A` o check (fun th ->
      can (find_term (fun t -> t = `chi:(A->A)->C`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "detc" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* inertia and Frobenius lie in the decomposition group *)
  SUBGOAL_THEN
   `group_carrier(inertia_group(subfield_generated k {},k) I
                    (subring_generated (k:A ring) v) m) SUBSET
    group_carrier(decomposition_group(subfield_generated k {},k) I
                    (m INTER ring_carrier(ring_of_integers k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[inertia_group] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
      REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(frob:A->A) IN group_carrier
             (decomposition_group(subfield_generated k {},k) I
                (m INTER ring_carrier(ring_of_integers k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `frob:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the general lemma *)
  MATCH_MP_TAC DEL_DELIGNE_SHAPE THEN EXISTS_TAC `U:C^2^2` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `integer_mod_ring p` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN USE_THEN "det" MATCH_MP_TAC THEN
    ASM SET_TAC[];
    USE_THEN "det" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* T_p(E) is ordinary at p.                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* TOR part 1: compatible generators of the lines L /\ G[p^e].               *)
(* ------------------------------------------------------------------------- *)

let TOR_TOWER = prove
 (`!(G:A group) L p.
        abelian_group G /\ prime p /\ L subgroup_of G /\
        (!e. FINITE(L INTER {x | x IN group_carrier G /\
                                 group_pow G x (p EXP e) = group_id G}) /\
             CARD(L INTER {x | x IN group_carrier G /\
                               group_pow G x (p EXP e) = group_id G}) =
             p EXP e)
        ==> ?R. (!e. R e IN L /\ group_element_order G (R e) = p EXP e /\
                     group_pow G (R(SUC e)) p = R e) /\
                (!X. (!e. X e IN L /\
                          group_pow G (X e) (p EXP e) = group_id G /\
                          group_pow G (X(SUC e)) p = X e)
                     ==> ?t. !e. t e < p EXP e /\
                                 X e = group_pow G (R e) (t e) /\
                                 t(SUC e) MOD (p EXP e) = t e)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "card")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ABBREV_TAC
   `S = \e. L INTER {x:A | x IN group_carrier G /\
                           group_pow G x (p EXP e) = group_id G}` THEN
  SUBGOAL_THEN
   `!e. FINITE((S:num->A->bool) e) /\ CARD(S e) = p EXP e`
  (LABEL_TAC "fin") THENL
   [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e x. x IN (S:num->A->bool) e <=>
          x IN L /\ group_pow G x (p EXP e) = group_id G`
  (LABEL_TAC "mem") THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. (S:num->A->bool) e subgroup_of G` (LABEL_TAC "sub") THENL
   [GEN_TAC THEN EXPAND_TAC "S" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[SUBGROUP_OF_LOWER_ORDER_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e x. x IN (S:num->A->bool) e
          ==> ?y. y IN S(SUC e) /\ group_pow G y p = x`
  MP_TAC THENL
   [X_GEN_TAC `e:num` THEN
    SUBGOAL_THEN
     `IMAGE (\y:A. group_pow G y p) (S(SUC e)) = (S:num->A->bool) e`
    MP_TAC THENL
     [ALL_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]] THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN
    USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_SUBGROUP_POW] THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_POW_POW] THEN ASM_REWRITE_TAC[GSYM(CONJUNCT2 EXP)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `G:A group`; `\y:A. group_pow G y p`;
                   `(S:num->A->bool)(SUC e)`;
                   `IMAGE (\y:A. group_pow G y p) (S(SUC e))`;
                   `(S:num->A->bool) 1`] PMF_HOM_CARD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING] THEN
      USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "sub" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `y:A` THEN REWRITE_TAC[EXP_1] THEN
      ASM_CASES_TAC `(y:A) IN L` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC GROUP_POW_EQ_ID_DIVISOR THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[EXP] THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXP; EXP_1; EQ_MULT_LCANCEL] THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `up:num->A->A` (LABEL_TAC "up"))] THEN
  SUBGOAL_THEN `?u:A. u IN S 1 /\ ~(u = group_id G)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `~((s:A->bool) SUBSET {z}) ==> ?u. u IN s /\ ~(u = z)`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`(S:num->A->bool) 1`; `{group_id G:A}`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN
    USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`group_id G:A`;
    `\x:A n:num. if n = 0 then (u:A) else (up:num->A->A) n x`]
   num_RECURSION)) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->A` (CONJUNCTS_THEN2
    (LABEL_TAC "r0") (LABEL_TAC "rs"))) THEN
  SUBGOAL_THEN `!e. (R:num->A) e IN S e` (LABEL_TAC "rin") THENL
   [INDUCT_TAC THENL
     [USE_THEN "r0" SUBST1_TAC THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_POW_ID];
      USE_THEN "rs" (fun th -> REWRITE_TAC[th]) THEN
      COND_CASES_TAC THENL
       [UNDISCH_TAC `(u:A) IN S 1` THEN ASM_REWRITE_TAC[ONE];
        USE_THEN "up" (MP_TAC o SPECL [`e:num`; `(R:num->A) e`]) THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. (R:num->A) e IN group_carrier G` (LABEL_TAC "rc") THENL
   [GEN_TAC THEN USE_THEN "rin" (MP_TAC o SPEC `e:num`) THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. group_pow G ((R:num->A)(SUC e)) p = R e`
  (LABEL_TAC "rp") THENL
   [GEN_TAC THEN USE_THEN "rs" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THENL
     [UNDISCH_TAC `(u:A) IN S 1` THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[EXP_1] THEN SIMP_TAC[];
      USE_THEN "up" (MP_TAC o SPECL [`e:num`; `(R:num->A) e`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(R:num->A) 1 = u` ASSUME_TAC THENL
   [USE_THEN "rs" (fun th -> REWRITE_TAC[ONE; th]);
    REMOVE_THEN "rs" (K ALL_TAC)] THEN
  SUBGOAL_THEN `!n. group_pow G ((R:num->A)(SUC n)) (p EXP n) = u`
  (LABEL_TAC "r1") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[EXP; GSYM ONE] THEN
      USE_THEN "rc" (fun th -> SIMP_TAC[GROUP_POW_1; th]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[EXP] THEN
      USE_THEN "rc" (fun th -> REWRITE_TAC[GSYM(MATCH_MP GROUP_POW_POW
        (SPEC `SUC(SUC n)` th))]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. group_element_order G ((R:num->A) e) = p EXP e`
  (LABEL_TAC "ord") THENL
   [INDUCT_TAC THENL
     [USE_THEN "r0" SUBST1_TAC THEN
      REWRITE_TAC[GROUP_ELEMENT_ORDER_ID; EXP];
      REWRITE_TAC[ADD1] THEN MATCH_MP_TAC FRE_ORDER_PRIMEPOW THEN
      ASM_REWRITE_TAC[GSYM ADD1] THEN
      USE_THEN "rin" (MP_TAC o SPEC `SUC e`) THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e x. x IN (S:num->A->bool) e
          ==> ?t. t < p EXP e /\ x = group_pow G (R e) t`
  (LABEL_TAC "gen") THENL
   [X_GEN_TAC `e:num` THEN
    SUBGOAL_THEN
     `IMAGE (\t. group_pow G ((R:num->A) e) t) {t | t < p EXP e} = S e`
    MP_TAC THENL
     [ALL_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN
    USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `t:num` THEN DISCH_TAC THEN
      USE_THEN "rin" (MP_TAC o SPEC `e:num`) THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_SUBGROUP_POW] THEN
      USE_THEN "rc" (fun th -> SIMP_TAC[GROUP_POW_POW; th]) THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      USE_THEN "rc" (fun th -> SIMP_TAC[GSYM GROUP_POW_POW; th]) THEN
      ASM_REWRITE_TAC[GROUP_POW_ID];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p EXP e` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ord" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "rc" (fun th -> REWRITE_TAC[GSYM(MATCH_MP GROUP_POW_EQ
      (SPEC `e:num` th))]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `R:num->A` THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rin" (MP_TAC o SPEC `e:num`) THEN
    USE_THEN "mem" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `X:num->A` THEN DISCH_THEN(LABEL_TAC "x") THEN
  SUBGOAL_THEN
   `?t. !e. t e < p EXP e /\ (X:num->A) e = group_pow G (R e) (t e)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `e:num` THEN
    USE_THEN "gen" MATCH_MP_TAC THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "x" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num->num` THEN
  DISCH_THEN(LABEL_TAC "t") THEN X_GEN_TAC `e:num` THEN
  USE_THEN "t" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `group_pow G ((R:num->A) e) (t e) = group_pow G (R e) (t(SUC e))`
  MP_TAC THENL
   [USE_THEN "t" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "x" (fun th -> SUBST1_TAC(SYM(CONJUNCT2(CONJUNCT2(SPEC
      `e:num` th))))) THEN
    USE_THEN "t" (fun th -> SUBST1_TAC(CONJUNCT2(SPEC `SUC e` th))) THEN
    USE_THEN "rp" (fun th -> SUBST1_TAC(SYM(SPEC `e:num` th))) THEN
    USE_THEN "rc" (fun th -> SIMP_TAC[GROUP_POW_POW; th]) THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  USE_THEN "rc" (fun th -> REWRITE_TAC[MATCH_MP GROUP_POW_EQ
    (SPEC `e:num` th)]) THEN
  USE_THEN "ord" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[CONG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MOD_LT THEN USE_THEN "t" (fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* TOR part 2: units of Z_p, unit-determinant completions of a column, and   *)
(* displacements in a line.                                                  *)
(* ------------------------------------------------------------------------- *)

let TOR_ZP_UNIT = prove
 (`!p (a:num->num).
        prime p /\ (!m. a(SUC m) MOD (p EXP m) = a m) /\ ~(p divides a 1)
        ==> ring_unit (padic_integer_ring p)
             (\m. ring_coset integer_ring
                   (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                              m)
                   (&(a m)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cmp")
    ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `!m. ~(p EXP m = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (a:num->num)(SUC n) MOD p = a 1 MOD p` ASSUME_TAC THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ONE]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    USE_THEN "cmp" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM(SPEC `SUC n` th)]) THEN
    MP_TAC(SPECL [`(a:num->num)(SUC(SUC n))`; `p:num`; `SUC n`; `1`]
      MOD_MOD_EXP_MIN) THEN
    REWRITE_TAC[EXP_1; ARITH_RULE `MIN (SUC n) 1 = 1`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. coprime((a:num->num) m,p EXP m)` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[COPRIME_REXP; NOT_SUC] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    UNDISCH_TAC `~(p divides (a:num->num) 1)` THEN
    ASM_SIMP_TAC[DIVIDES_MOD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ?u. ((a:num->num) m * u == 1) (mod (p EXP m))` MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONG_SOLVE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num->num` (LABEL_TAC "u"))] THEN
  SUBGOAL_THEN `!m. (a:num->num) m < p EXP m` ASSUME_TAC THENL
   [GEN_TAC THEN
    USE_THEN "cmp" (fun th -> SUBST1_TAC(SYM(SPEC `m:num` th))) THEN
    ASM_REWRITE_TAC[MOD_LT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ((u:num->num)(SUC m) == u m) (mod (p EXP m))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(NUMBER_RULE
     `!a a' u u' n p. coprime(a,n) /\ (a' * u' == 1) (mod (p * n)) /\
                      (a' == a) (mod n) /\ (a * u == 1) (mod n)
                      ==> (u' == u) (mod n)`) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(a:num->num) m`; `(a:num->num)(SUC m)`; `p:num`] THEN
    ASM_REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
    REWRITE_TAC[CONG] THEN USE_THEN "cmp" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit; TRA_ZP_IN_CARRIER] THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM num_congruent; CONG] THEN
    USE_THEN "cmp" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  EXISTS_TAC
   `\m. ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
         (&((u:num->num) m))` THEN
  ASM_REWRITE_TAC[TRA_ZP_IN_CARRIER; GSYM num_congruent] THEN
  REWRITE_TAC[TRA_ZP_ARITH; TRA_ZP_EQ; INT_OF_NUM_MUL; GSYM num_congruent] THEN
  ASM_REWRITE_TAC[]);;

let TOR_UNIT_COLUMN = prove
 (`!r x y:A.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        (ring_unit r x \/ ring_unit r y)
        ==> ?c d. c IN ring_carrier r /\ d IN ring_carrier r /\
                  ring_unit r (ring_sub r (ring_mul r x d) (ring_mul r c y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    DISJ_CASES_TAC)) THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `ring_1 r:A`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RID; RING_MUL_LZERO;
                 RING_SUB_RZERO];
    MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `ring_0 r:A`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LID;
                 RING_SUB_LZERO; RING_UNIT_NEG]]);;

let TOR_LINE_DISPLACEMENT = prove
 (`!r (M:A^2^2) (w:A^2) s s'.
        ring_matrix r M /\ ring_vector r w /\
        s IN ring_carrier r /\ s' IN ring_carrier r /\
        ring_sub r (M$1$1) (ring_1 r) = ring_mul r s (w$1) /\
        M$2$1 = ring_mul r s (w$2) /\
        M$1$2 = ring_mul r s' (w$1) /\
        ring_sub r (M$2$2) (ring_1 r) = ring_mul r s' (w$2)
        ==> !x. ring_vector r x
                ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r M x$i)
                                           (x$i)):A^2) IN
                    ring_vector_line r w`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TRA_RING_MATRIX_2; ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  STRIP_TAC THEN X_GEN_TAC `x:A^2` THEN STRIP_TAC THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  EXISTS_TAC `ring_add r (ring_mul r s ((x:A^2)$1))
                         (ring_mul r s' (x$2))` THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL] THEN
  CONJ_TAC THEN REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* TOR part 3a: coordinates at one level n. A point R of E[n] with           *)
(* fr R = t R, or with fr P - P = s R and fr Q - Q = s' R, gives             *)
(* congruences mod n for the matrix of fr in the basis (P,Q).                *)
(* ------------------------------------------------------------------------- *)

let TOR_COORDS_POW = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q R t.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) R t) =
            ((t * FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)) MOD n,
             (t * SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)) MOD n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R:(A#A)option`; `R:(A#A)option`; `t:num`; `0`]
    GRC_COORDS_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GROUP_POW_0; MULT_CLAUSES; ADD_CLAUSES] THEN
  SUBGOAL_THEN
   `group_mul (ec_group(f,a1,a2,a3,a4,a6))
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) R t)
      (group_id (ec_group(f,a1,a2,a3,a4,a6))) =
    group_pow (ec_group(f,a1,a2,a3,a4,a6)) (R:(A#A)option) t`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC GROUP_MUL_RID THEN MATCH_MP_TAC GROUP_POW THEN
    UNDISCH_TAC `(R:(A#A)option) IN ec_tors (f,a1,a2,a3,a4,a6) n` THEN
    ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM);;

let TOR_LEVEL_STABLE = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q fr R t.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        group_homomorphism (ec_group(f,a1,a2,a3,a4,a6),
                            ec_group(f,a1,a2,a3,a4,a6)) fr /\
        (!X. X IN ec_tors (f,a1,a2,a3,a4,a6) n
             ==> fr X IN ec_tors (f,a1,a2,a3,a4,a6) n) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n /\
        fr R = group_pow (ec_group(f,a1,a2,a3,a4,a6)) R t
        ==> (FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr P)) *
             FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) +
             FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr Q)) *
             SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) ==
             t * FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R))
            (mod n) /\
            (SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr P)) *
             FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) +
             SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr Q)) *
             SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) ==
             t * SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R))
            (mod n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `P:(A#A)option`; `Q:(A#A)option`;
                 `fr:(A#A)option->(A#A)option`; `R:(A#A)option`]
    GRC_COORDS_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check
   (fun th -> is_eq(concl th) && lhs(concl th) =
      `(fr:(A#A)option->(A#A)option) R`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R:(A#A)option`; `t:num`] TOR_COORDS_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
  ASM_REWRITE_TAC[CONG]);;

let TOR_LEVEL_DISPLACE = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q fr R s s'.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        fr P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        fr Q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n /\
        group_mul (ec_group(f,a1,a2,a3,a4,a6)) (fr P)
          (group_inv (ec_group(f,a1,a2,a3,a4,a6)) P) =
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) R s /\
        group_mul (ec_group(f,a1,a2,a3,a4,a6)) (fr Q)
          (group_inv (ec_group(f,a1,a2,a3,a4,a6)) Q) =
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) R s'
        ==> (FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr P)) ==
             s * FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) + 1)
            (mod n) /\
            (SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr P)) ==
             s * SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R))
            (mod n) /\
            (FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr Q)) ==
             s' * FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R))
            (mod n) /\
            (SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr Q)) ==
             s' * SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) + 1)
            (mod n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_COORDS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!W0 u. W0 IN ec_tors (f,a1,a2,a3,a4,a6) n /\
          group_mul (ec_group(f,a1,a2,a3,a4,a6)) (fr W0)
            (group_inv (ec_group(f,a1,a2,a3,a4,a6)) W0) =
          group_pow (ec_group(f,a1,a2,a3,a4,a6)) R u /\
          (fr:(A#A)option->(A#A)option) W0 IN
          group_carrier(ec_group(f,a1,a2,a3,a4,a6))
          ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr W0) =
              ((FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) * u +
                FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) W0) * 1)
               MOD n,
               (SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) * u +
                SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) W0) * 1)
               MOD n)`
  (fun th -> MP_TAC(SPECL [`P:(A#A)option`; `s:num`] th) THEN
             MP_TAC(SPECL [`Q:(A#A)option`; `s':num`] th)) THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                   `R:(A#A)option`; `W0:(A#A)option`; `u:num`; `1`]
      GRC_COORDS_LINEAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) && rand(concl th) =
        `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) R u`)) THEN
    SUBGOAL_THEN
     `(W0:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(W0:(A#A)option) IN ec_tors (f,a1,a2,a3,a4,a6) n` THEN
      ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_1; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[FST; SND; CONG_LMOD; MULT_CLAUSES; ADD_CLAUSES] THEN
  SUBGOAL_THEN `(1 MOD n == 1) (mod n)` MP_TAC THENL
   [REWRITE_TAC[CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
  SPEC_TAC(`1 MOD n`,`u:num`) THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* TOR part 3b: the Z_p side. Entries of ec_tate_rep as coset sequences, a  *)
(* stable line from a compatible eigen-sequence, and displacements in the   *)
(* line from compatible sequences for g P - P and g Q - Q.                   *)
(* ------------------------------------------------------------------------- *)

let TOR_ZP_COMPAT = prove
 (`!p (t:num->num).
        (!m. t(SUC m) MOD (p EXP m) = t m)
        ==> (\m. ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  (&(t m))) IN ring_carrier(padic_integer_ring p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TRA_ZP_IN_CARRIER; GSYM num_congruent] THEN
  X_GEN_TAC `m:num` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `m:num`) THEN
  REWRITE_TAC[CONG_RMOD; CONG_REFL]);;

let TOR_MATVEC_2 = prove
 (`!r (M:A^2^2) (v:A^2).
        ring_matrix r M /\ ring_vector r v
        ==> ring_matrix_vector_mul r M v$1 =
            ring_add r (ring_mul r (M$1$1) (v$1)) (ring_mul r (M$1$2) (v$2)) /\
            ring_matrix_vector_mul r M v$2 =
            ring_add r (ring_mul r (M$2$1) (v$1)) (ring_mul r (M$2$2) (v$2))`,
  (* Library/matrix_groups.ml *)
  MATCH_ACCEPT_TAC RING_MATRIX_VECTOR_MUL_COMPONENTS_2);;

let TOR_TATE_REP_ENTRIES = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 p P Q g.
        ec_tate_rep (f,a1,a2,a3,a4,a6) p (P,Q) g$1$1 =
        (\m. ring_coset integer_ring
              (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
              (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m)
                       (ec_map g (P m)))))) /\
        ec_tate_rep (f,a1,a2,a3,a4,a6) p (P,Q) g$1$2 =
        (\m. ring_coset integer_ring
              (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
              (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m)
                       (ec_map g (Q m)))))) /\
        ec_tate_rep (f,a1,a2,a3,a4,a6) p (P,Q) g$2$1 =
        (\m. ring_coset integer_ring
              (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
              (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m)
                       (ec_map g (P m)))))) /\
        ec_tate_rep (f,a1,a2,a3,a4,a6) p (P,Q) g$2$2 =
        (\m. ring_coset integer_ring
              (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
              (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m)
                       (ec_map g (Q m))))))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ec_tate_rep; ec_galois_rep; LAMBDA_BETA; DIMINDEX_2; ARITH;
           RING_MAT2_COMPONENT]);;

let TOR_TATE_STABLE = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g (R:num->(B#B)option) t
    (v:(num->int->bool)^2).
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!m. R m IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)) /\
        (!m. ec_map g (R m) =
             group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (R m) (t m)) /\
        (!m. t(SUC m) MOD (p EXP m) = t m) /\
        ring_vector (padic_integer_ring p) v /\
        v$1 = (\m. ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    (&(FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6)
                             (p EXP m) (P m,Q m) (R m))))) /\
        v$2 = (\m. ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6)
                             (p EXP m) (P m,Q m) (R m)))))
        ==> ring_matrix_vector_mul (padic_integer_ring p)
              (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g) v IN
            ring_vector_line (padic_integer_ring p) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g:B->B`] TRA_EC_TATE_REP_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  EXISTS_TAC
   `\m. ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
         (&((t:num->num) m))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC TOR_ZP_COMPAT THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `ec_tate_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) p
                    (P,Q) (g:B->B)`;
                 `v:(num->int->bool)^2`] TOR_MATVEC_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)]
  THEN
  ASM_REWRITE_TAC[TOR_TATE_REP_ENTRIES; TRA_ZP_ARITH; TRA_ZP_EQ] THEN
  REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p EXP m`;
                 `(P:num->(B#B)option) m`; `(Q:num->(B#B)option) m`;
                 `ec_map (g:B->B)`; `(R:num->(B#B)option) m`; `(t:num->num) m`]
    TOR_LEVEL_STABLE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[EXP_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL]);;

let TOR_TATE_DISPLACE = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g (R:num->(B#B)option) s s'
    (v:(num->int->bool)^2).
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!m. R m IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)) /\
        (!m. group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (ec_map g (P m))
               (group_inv (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P m)) =
             group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (R m) (s m)) /\
        (!m. group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (ec_map g (Q m))
               (group_inv (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (Q m)) =
             group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (R m) (s' m)) /\
        (!m. s(SUC m) MOD (p EXP m) = s m) /\
        (!m. s'(SUC m) MOD (p EXP m) = s' m) /\
        ring_vector (padic_integer_ring p) v /\
        v$1 = (\m. ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    (&(FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6)
                             (p EXP m) (P m,Q m) (R m))))) /\
        v$2 = (\m. ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6)
                             (p EXP m) (P m,Q m) (R m)))))
        ==> !x. ring_vector (padic_integer_ring p) x
                ==> ((lambda i. ring_sub (padic_integer_ring p)
                        (ring_matrix_vector_mul (padic_integer_ring p)
                          (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)
                          x$i)
                        (x$i)):(num->int->bool)^2) IN
                    ring_vector_line (padic_integer_ring p) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g:B->B`] TRA_EC_TATE_REP_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MATCH_MP_TAC TOR_LINE_DISPLACEMENT THEN
  EXISTS_TAC
   `\m. ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
         (&((s:num->num) m))` THEN
  EXISTS_TAC
   `\m. ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
         (&((s':num->num) m))` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MATCH_MP_TAC TOR_ZP_COMPAT THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC TOR_ZP_COMPAT THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
  REWRITE_TAC[TOR_TATE_REP_ENTRIES; TRA_ZP_ARITH; TRA_ZP_EQ] THEN
  REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p EXP m`;
                 `(P:num->(B#B)option) m`; `(Q:num->(B#B)option) m`;
                 `ec_map (g:B->B)`; `(R:num->(B#B)option) m`;
                 `(s:num->num) m`; `(s':num->num) m`]
    TOR_LEVEL_DISPLACE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `p EXP m`;
                   `(P:num->(B#B)option) m`; `(Q:num->(B#B)option) m`]
                  GRC_BASIS_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!x y n:int. (x == y + &1) (mod n) ==> (x - &1 == y) (mod n)`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* TOR part 4: the vector of Z_p^2 given by compatible generators R_e of the *)
(* lines (one coordinate is a unit since R_1 <> 0), and the generic form:   *)
(* a subgroup L with p^e points of order dividing p^e, stable under D, with *)
(* inertia displacement in L for J, gives the data of ordinarity for T_p.   *)
(* ------------------------------------------------------------------------- *)

let TOR_TATE_VECTOR = prove
 (`!f a1 a2 a3 a4 a6 p (P:num->(A#A)option) Q R.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ prime p /\
        ec_tate_bases (f,a1,a2,a3,a4,a6) p (P,Q) /\
        (!m. R m IN ec_tors (f,a1,a2,a3,a4,a6) (p EXP m)) /\
        (!m. group_pow (ec_group(f,a1,a2,a3,a4,a6)) (R(SUC m)) p = R m) /\
        ~(R 1 = group_id(ec_group(f,a1,a2,a3,a4,a6)))
        ==> (\m. ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m)
                           (P m,Q m) (R m))))) IN
            ring_carrier(padic_integer_ring p) /\
            (\m. ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m)
                           (P m,Q m) (R m))))) IN
            ring_carrier(padic_integer_ring p) /\
            (ring_unit (padic_integer_ring p)
              (\m. ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m)
                             (P m,Q m) (R m))))) \/
             ring_unit (padic_integer_ring p)
              (\m. ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m)
                             (P m,Q m) (R m))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `!m. FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP SUC m)
              (P(SUC m),Q(SUC m)) ((R:num->(A#A)option)(SUC m))) MOD
        (p EXP m) =
        FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m) (R m)) /\
        SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP SUC m)
              (P(SUC m),Q(SUC m)) (R(SUC m))) MOD
        (p EXP m) =
        SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m) (R m))`
  (LABEL_TAC "cmp") THENL
   [X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `P:num->(A#A)option`; `Q:num->(A#A)option`; `p:num`;
                   `m:num`; `\x:(A#A)option. x`;
                   `(R:num->(A#A)option)(SUC m)`] TRA_COORDS_POW) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; BETA_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(p divides FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP 1)
                      (P 1,Q 1) ((R:num->(A#A)option) 1))) \/
    ~(p divides SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP 1)
                      (P 1,Q 1) (R 1)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p EXP 1`; `(P:num->(A#A)option) 1`;
                   `(Q:num->(A#A)option) 1`; `(R:num->(A#A)option) 1`]
      EC_TORSION_COORDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_tate_bases])
      THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXP_1] THEN
    MAP_EVERY SPEC_TAC
     [`SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP 1) (P 1,Q 1)
            ((R:num->(A#A)option) 1))`,`j:num`;
      `FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP 1) (P 1,Q 1)
            ((R:num->(A#A)option) 1))`,`i:num`] THEN
    REWRITE_TAC[EXP_1] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "eq"))) THEN
    REWRITE_TAC[TAUT `~a \/ ~b <=> ~(a /\ b)`] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o MATCH_MP DIVIDES_LE)) THEN
    ASM_REWRITE_TAC[GSYM NOT_LT] THEN
    DISCH_THEN SUBST_ALL_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~((R:num->(A#A)option) 1 = group_id(ec_group(f,a1,a2,a3,a4,a6)))` THEN
    USE_THEN "eq" SUBST1_TAC THEN
    SIMP_TAC[GROUP_POW_0; GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`p:num`;
    `\m. FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m)
               ((R:num->(A#A)option) m))`] TOR_ZP_COMPAT)) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`p:num`;
    `\m. SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m)
               ((R:num->(A#A)option) m))`] TOR_ZP_COMPAT)) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`p:num`;
    `\m. FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m)
               ((R:num->(A#A)option) m))`] TOR_ZP_UNIT)) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`p:num`;
    `\m. SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m)
               ((R:num->(A#A)option) m))`] TOR_ZP_UNIT)) THEN
  USE_THEN "cmp" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[]);;

let TOR_EC_TOWER = prove
 (`!f a1 a2 a3 a4 a6 p (L:(A#A)option->bool).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ prime p /\
        L subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        (!e. FINITE(L INTER ec_tors (f,a1,a2,a3,a4,a6) (p EXP e)) /\
             CARD(L INTER ec_tors (f,a1,a2,a3,a4,a6) (p EXP e)) = p EXP e)
        ==> ?R. (!e. R e IN L /\
                     R e IN ec_tors (f,a1,a2,a3,a4,a6) (p EXP e) /\
                     group_pow (ec_group(f,a1,a2,a3,a4,a6)) (R(SUC e)) p =
                     R e) /\
                ~(R 1 = group_id(ec_group(f,a1,a2,a3,a4,a6))) /\
                (!X. (!e. X e IN L /\
                          X e IN ec_tors (f,a1,a2,a3,a4,a6) (p EXP e) /\
                          group_pow (ec_group(f,a1,a2,a3,a4,a6)) (X(SUC e))
                            p = X e)
                     ==> ?t. !e. t e < p EXP e /\
                                 X e = group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                         (R e) (t e) /\
                                 t(SUC e) MOD (p EXP e) = t e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_TORS_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tors") THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `L:(A#A)option->bool`;
                 `p:num`] TOR_TOWER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_EC_GROUP] THEN
    USE_THEN "tors" (fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->(A#A)option`
   (CONJUNCTS_THEN2 (LABEL_TAC "r") (LABEL_TAC "scal"))) THEN
  EXISTS_TAC `R:num->(A#A)option` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!e. (R:num->(A#A)option) e IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "r" (MP_TAC o CONJUNCT1 o SPEC `e:num`) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN USE_THEN "r" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tors" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    USE_THEN "r" (fun th -> REWRITE_TAC[th; DIVIDES_REFL]);
    DISCH_THEN(MP_TAC o AP_TERM
     `group_element_order (ec_group(f:A ring,a1,a2,a3,a4,a6))`) THEN
    USE_THEN "r" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GROUP_ELEMENT_ORDER_ID; EXP_1] THEN
    DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 1` THEN
    REWRITE_TAC[PRIME_1];
    X_GEN_TAC `X:num->(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "scal" MATCH_MP_TAC THEN
    X_GEN_TAC `e:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN
    USE_THEN "tors" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    SIMP_TAC[]]);;

let TOR_GALOIS_SEQ = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p g (P:num->(B#B)option).
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!e. P e IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e)) /\
        (!e. group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P(SUC e)) p =
             P e)
        ==> (!e. ec_map g (P e) IN
                 ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e) /\
                 group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                   (ec_map g (P(SUC e))) p = ec_map g (P e)) /\
            (!e. group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                   (ec_map g (P e))
                   (group_inv (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P e)) IN
                 ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e) /\
                 group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                   (group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                     (ec_map g (P(SUC e)))
                     (group_inv (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                       (P(SUC e)))) p =
                 group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                   (ec_map g (P e))
                   (group_inv (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) (LABEL_TAC "tm")) THEN
  SUBGOAL_THEN
   `!n. ec_tors (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) n subgroup_of
        ec_group(l,h a1,h a2,h a3,h a4,h a6)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. (P:num->(B#B)option) e IN
        group_carrier(ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(SET_RULE `!s t (x:(B#B)option). s SUBSET t /\ x IN s
                           ==> x IN t`) THEN
    EXISTS_TAC
     `ec_tors (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP e)` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. ec_map (g:B->B) ((P:num->(B#B)option) e) IN
        group_carrier(ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. group_pow (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
          (ec_map (g:B->B) ((P:num->(B#B)option)(SUC e))) p =
        ec_map g (P e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW
      th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. ec_map (g:B->B) ((P:num->(B#B)option) e) IN
        ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "tm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV];
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; ABELIAN_EC_GROUP; GROUP_INV;
                 GSYM GROUP_INV_POW]]);;

(* ------------------------------------------------------------------------- *)
(* TOR part 5: the generic form for ec_tate_rep over (k,l) h.                *)
(* ------------------------------------------------------------------------- *)

let TOR_TATE_LINE = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q L D J.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        L subgroup_of ec_group(l,h a1,h a2,h a3,h a4,h a6) /\
        (!e. FINITE(L INTER ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e)) /\
             CARD(L INTER ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e)) =
             p EXP e) /\
        D SUBSET group_carrier(galois_group(k,l) h) /\
        J SUBSET group_carrier(galois_group(k,l) h) /\
        (!g R. g IN D /\ R IN L ==> ec_map g R IN L) /\
        (!g e R. g IN J /\
                 R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e)
                 ==> ec_add (l,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                       (ec_neg (l,h a1,h a2,h a3,h a4,h a6) R) IN L)
        ==> ?M:(num->int->bool)^2^2.
              ring_matrix (padic_integer_ring p) M /\
              ring_unit (padic_integer_ring p)
                (ring_matrix_det (padic_integer_ring p) M) /\
              (!g. g IN D
                   ==> ring_matrix_vector_mul (padic_integer_ring p)
                         (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)
                         (lambda i. M$i$1) IN
                       ring_vector_line (padic_integer_ring p)
                         (lambda i. M$i$1)) /\
              (!g x. g IN J /\ ring_vector (padic_integer_ring p) x
                     ==> ((lambda i. ring_sub (padic_integer_ring p)
                             (ring_matrix_vector_mul (padic_integer_ring p)
                               (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p
                                  (P,Q) g)
                               x$i)
                             (x$i)):(num->int->bool)^2) IN
                         ring_vector_line (padic_integer_ring p)
                           (lambda i. M$i$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["k"; "l"; "mono"; "c1"; "c2"; "c3"; "c4"; "c6"; "disc"; "prime";
    "bases"; "sub"; "card"; "dsub"; "jsub"; "dst"; "jd"]
   (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`;
                 `L:(B#B)option->bool`] TOR_EC_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->(B#B)option` (CONJUNCTS_THEN2
    (LABEL_TAC "r") (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "scal")))) THEN
  SUBGOAL_THEN
   `(!e. (P:num->(B#B)option) e IN
         ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP e)) /\
    (!e. group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P(SUC e)) p =
         P e) /\
    (!e. (Q:num->(B#B)option) e IN
         ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP e)) /\
    (!e. group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (Q(SUC e)) p =
         Q e)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "bases" (MP_TAC o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
    REWRITE_TAC[ec_torsion_basis] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`;
                 `P:num->(B#B)option`; `Q:num->(B#B)option`;
                 `R:num->(B#B)option`] TOR_TATE_VECTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `w1 = \m. ring_coset integer_ring
              (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
              (&(FST(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6)
                       (p EXP m) ((P:num->(B#B)option) m,
                                  (Q:num->(B#B)option) m)
                       ((R:num->(B#B)option) m))))` THEN
  ABBREV_TAC
   `w2 = \m. ring_coset integer_ring
              (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
              (&(SND(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6)
                       (p EXP m) ((P:num->(B#B)option) m,
                                  (Q:num->(B#B)option) m)
                       ((R:num->(B#B)option) m))))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `w1:num->int->bool`;
                 `w2:num->int->bool`] TOR_UNIT_COLUMN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int->bool` (X_CHOOSE_THEN
    `d:num->int->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `ring_mat2 (w1:num->int->bool) c w2 d` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_MAT2]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_vector (padic_integer_ring p)
      ((lambda i. ring_mat2 (w1:num->int->bool) c w2 d$i$1)
       :(num->int->bool)^2) /\
    ((lambda i. ring_mat2 (w1:num->int->bool) c w2 d$i$1)
     :(num->int->bool)^2)$1 = w1 /\
    ((lambda i. ring_mat2 (w1:num->int->bool) c w2 d$i$1)
     :(num->int->bool)^2)$2 = w2`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
             RING_MAT2_COMPONENT] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:B->B) IN group_carrier(galois_group(k:A ring,l) h)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(g:B->B) IN D` THEN USE_THEN "dsub" MP_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `p:num`; `g:B->B`;
                   `R:num->(B#B)option`] TOR_GALOIS_SEQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    USE_THEN "scal" (MP_TAC o BETA_RULE o
      SPEC `\e. ec_map (g:B->B) ((R:num->(B#B)option) e)`) THEN
    ANTS_TAC THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "dst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `t:num->num`)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                   `Q:num->(B#B)option`; `g:B->B`; `R:num->(B#B)option`;
                   `t:num->num`;
                   `(lambda i. ring_mat2 (w1:num->int->bool) c w2 d$i$1)
                    :(num->int->bool)^2`] TOR_TATE_STABLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:B->B`; `x:(num->int->bool)^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:B->B) IN group_carrier(galois_group(k:A ring,l) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(g:B->B) IN J` THEN USE_THEN "jsub" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `g:B->B`;
                 `P:num->(B#B)option`] TOR_GALOIS_SEQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `g:B->B`;
                 `Q:num->(B#B)option`] TOR_GALOIS_SEQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `!e. group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
          (ec_map (g:B->B) ((P:num->(B#B)option) e))
          (group_inv (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P e)) IN L /\
        group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
          (ec_map (g:B->B) ((Q:num->(B#B)option) e))
          (group_inv (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (Q e)) IN L`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`] EC_GROUP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    GEN_TAC THEN CONJ_TAC THEN USE_THEN "jd" MATCH_MP_TAC THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "scal" (MP_TAC o BETA_RULE o SPEC
   `\e. group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
          (ec_map (g:B->B) ((P:num->(B#B)option) e))
          (group_inv (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P e))`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `s:num->num`)] THEN
  USE_THEN "scal" (MP_TAC o BETA_RULE o SPEC
   `\e. group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
          (ec_map (g:B->B) ((Q:num->(B#B)option) e))
          (group_inv (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (Q e))`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `s':num->num`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g:B->B`; `R:num->(B#B)option`;
                 `s:num->num`; `s':num->num`;
                 `(lambda i. ring_mat2 (w1:num->int->bool) c w2 d$i$1)
                  :(num->int->bool)^2`] TOR_TATE_DISPLACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The target: T_p(E) is ordinary at p.                                      *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_ORDINARY_AT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) \/
         ~((&p:int) divides
           ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                    A4 rem &p,A6 rem &p))) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> galois_rep_ordinary_at (subfield_generated k {},k) I
             (padic_integer_ring p)
             (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p (P,Q)) p`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[galois_rep_ordinary_at] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_ORDINARY_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(A#A)option->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:num->(A#A)option`; `Q:num->(A#A)option`; `L:(A#A)option->bool`;
    `group_carrier(decomposition_group(subfield_generated k {},k) I
       (m INTER ring_carrier(ring_of_integers k:A ring)))`;
    `group_carrier(inertia_group(subfield_generated k {},k) I
       (subring_generated k v) (m:A->bool))`] TOR_TATE_LINE) THEN
  REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
      REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    DISCH_THEN MATCH_ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* T_p(E) after base change: the ordinary condition and the                  *)
(* Frobenius charpolys.                                                      *)
(* ------------------------------------------------------------------------- *)

let TCF_GALOIS_MATRIX = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q g.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> group_homomorphism
             (galois_group(subfield_generated k {},k) I,
              general_linear_group(padic_integer_ring p))
             (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p (P,Q)) /\
            ring_matrix (padic_integer_ring p)
             (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p (P,Q) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`] EC_TATE_REP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `g:A->A`) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]);;

let TCF_PADIC_IMAGE = prove
 (`!p (O:C ring) f n.
        prime p /\ ring_homomorphism(padic_integer_ring p,O) f
        ==> f(padic_integer_map p n) = ring_of_int O n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP
    INTEGER_ADIC_COMPLETION) THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`; `O:C ring`;
                 `padic_integer_map p`; `f:(num->int->bool)->C`]
    RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:int` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  REWRITE_TAC[INTEGER_RING_OF_INT; I_THM; o_THM]);;

let EC_TATE_REP_CHARPOLY_FROBENIUS_BASE_CHANGE = prove
 (`!(k:A ring) (O:C ring) f A1 A2 A3 A4 A6 p P Q l v m fr.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        ring_homomorphism(padic_integer_ring p,O) f /\
        prime l /\ ~(l = p) /\
        ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) l /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) l fr
        ==> ring_matrix_charpoly O
              (ring_matrix_map f
                (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p (P,Q) fr)) =
            poly_add O
             (poly_sub O
               (poly_mul O (poly_var O one) (poly_var O one))
               (poly_mul O
                 (poly_const O
                   (ring_of_int O
                     (ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,
                               A3 rem &l,A4 rem &l,A6 rem &l))))
                 (poly_var O one)))
             (poly_const O (ring_of_num O l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(fr:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [is_frobenius_at]) THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`; `fr:A->A`] TCF_GALOIS_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `l:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`; `v:A->bool`; `m:A->bool`; `fr:A->A`]
    EC_TATE_REP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `M0 = ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6)
                     p (P,Q) fr` THEN
  SUBGOAL_THEN
   `ring_matrix (O:C ring)
      (ring_matrix_map (f:(num->int->bool)->C) (M0:(num->int->bool)^2^2))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    UNDISCH_TAC
     `ring_matrix (padic_integer_ring p) (M0:(num->int->bool)^2^2)` THEN
    SIMP_TAC[ring_matrix; RING_MATRIX_MAP_COMPONENT; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_2] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `O:C ring`;
                 `f:(num->int->bool)->C`; `M0:(num->int->bool)^2^2`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `O:C ring`;
                 `f:(num->int->bool)->C`; `M0:(num->int->bool)^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[TCF_PADIC_IMAGE] THEN
  REWRITE_TAC[ec_trace; RING_OF_INT_OF_NUM] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ o
    check (fun th -> concl th = `prime l`)) THEN
  ASM_SIMP_TAC[CARD_INTEGER_MOD_RING]);;

let EC_TATE_REP_ORDINARY_CONDITION = prove
 (`!(k:A ring) (O:C ring) jO f A1 A2 A3 A4 A6 p P Q S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) \/
         ~((&p:int) divides
           ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                    A4 rem &p,A6 rem &p))) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        ring_homomorphism(padic_integer_ring p,O) f /\
        IMAGE f (ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}) SUBSET jO /\
        p IN S /\
        (!q. prime q /\ ~(q IN S)
             ==> ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)))
        ==> galois_rep_ordinary_condition
             (subfield_generated k {},k) I O jO
             (\g. ring_matrix_map f
                   (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) p (P,Q) g))
             p S`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_CONDITION_BASE_CHANGE THEN
  MAP_EVERY EXISTS_TAC
   [`padic_integer_ring p`;
    `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_REWRITE_TAC[galois_rep_ordinary_condition] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:num->(A#A)option`;
                   `Q:num->(A#A)option`] EC_TATE_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[I_THM];
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:num->(A#A)option`;
                   `Q:num->(A#A)option`] EC_TATE_REP_DET_CYCLOTOMIC) THEN
    ASM_REWRITE_TAC[I_THM];
    MATCH_MP_TAC EC_TATE_REP_ORDINARY_AT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EC_TATE_REP_UNRAMIFIED THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecgalcond_iface;;
type_invention_error := ellport_ecgalcond_tie;;
