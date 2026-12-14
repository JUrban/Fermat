(* ========================================================================= *)
(* Tate's algorithm at every prime p, including p = 2 and p = 3, global      *)
(* minimal models over Q, and the conductor: the case k = Q and P = pZ of    *)
(* nftate.ml and nfminimal.ml.                                               *)
(*                                                                           *)
(* The notions over Q are in the language of rat_pint and rat_pmult: the     *)
(* normal forms tate_nf2 ... tate_sf11 and tate_istar p n of Tate's          *)
(* algorithm (Silverman, Advanced Topics in the Arithmetic of Elliptic       *)
(* Curves, IV.9), the tests made after dividing by powers of p (tate_pdisc,  *)
(* tate_istar_disc, tate_disc8), the stopping normal forms                   *)
(* tate_model_kodaira p a K, the Kodaira type ec_tate_kodaira p a of a       *)
(* curve (the type of some p-minimal model of it), the conductor exponent    *)
(* by Ogg's formula f = v(Delta_min) + 1 - m (ec_conductor_exponent, with m  *)
(* the number of components), the conductor ec_conductor, global minimal     *)
(* models (ec_global_minimal) and the minimal discriminant ec_mindisc.       *)
(*                                                                           *)
(* Each of them is the number-field notion at rational_field and             *)
(* rat_prime p (TATE_FORMS_NF, TATE_DISCS_NF, TATE_PCOV_NF,                  *)
(* TATE_MODEL_KODAIRA_NF, EC_KODAIRA_TYPE_NF, EC_TATE_KODAIRA_NF,            *)
(* EC_CONDUCTOR_EXPONENT_NF, EC_GLOBAL_MINIMAL_NF), and the results of       *)
(* nftate.ml and nfminimal.ml give those over Q: p-integral changes of       *)
(* variables between p-minimal models (EC_COV_PINT_RST, EC_PMINIMAL_COV,     *)
(* EC_PCOV_PMINIMAL); global minimal models exist, since O_Q = Z is a        *)
(* principal ideal domain (EC_GLOBAL_MINIMAL_EXISTS), they differ by u = 1   *)
(* or -1 and integral r, s, t (EC_GLOBAL_MINIMAL_UNIQUE), so the minimal     *)
(* discriminant is well defined (EC_MINDISC); every p-minimal model          *)
(* translates into a stopping normal form (TATE_MODEL_KODAIRA_EXISTS), such  *)
(* a model is p-minimal (TATE_MODEL_MINIMAL), p-integral changes of          *)
(* variables with a unit u preserve the type (TATE_MODEL_KODAIRA_UNIQUE),    *)
(* and ec_tate_kodaira p a is the Kodaira type of the curve, an isomorphism  *)
(* invariant (EC_TATE_KODAIRA, EC_TATE_KODAIRA_INVARIANT).                   *)
(*                                                                           *)
(* Proved over Q: the agreement with the table of kodaira.ml at p >= 5       *)
(* (TATE_TABLE_5, EC_TATE_KODAIRA_5, EC_CONDUCTOR_EXPONENT_5), the           *)
(* properties of the conductor exponent (EC_CONDUCTOR_EXPONENT; at p = 2     *)
(* and p = 3 Ogg's formula is the definition, the theorem of Ogg and Saito   *)
(* identifying it with the Artin conductor is not formalized), the           *)
(* conductor of the Frey curve (FREY_EC_CONDUCTOR) and examples at 2 and 3   *)
(* (conductors 32, 36, 64, 243, 27, 304, 99 and 800).                        *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfminimal.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_tate_iface = !the_interface;;
let ellport_tate_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Global minimal models and the minimal discriminant.                       *)
(* ------------------------------------------------------------------------- *)

let ec_global_minimal = new_definition
 `ec_global_minimal (a1,a2,a3,a4,a6) <=>
        !p. prime p ==> ec_pminimal p (a1,a2,a3,a4,a6)`;;

let ec_mindisc = new_definition
 `ec_mindisc a =
        @D. ?b1 b2 b3 b4 b6.
              ec_rational_model a (b1,b2,b3,b4,b6) /\
              ec_global_minimal (b1,b2,b3,b4,b6) /\
              ec_disc(rational_field,b1,b2,b3,b4,b6) = D`;;

(* ------------------------------------------------------------------------- *)
(* Changes of variables (u,r,s,t) with u a p-adic unit and r, s, t           *)
(* p-integral: these map p-integral (p-minimal) models to p-integral         *)
(* (p-minimal) ones, and relate any two p-minimal models of a curve.         *)
(* ------------------------------------------------------------------------- *)

let tate_pcov = new_definition
 `tate_pcov p (u,r,s,t) <=>
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        rat_pint p u /\ rat_pint p (inv u) /\
        rat_pint p r /\ rat_pint p s /\ rat_pint p t`;;

(* ------------------------------------------------------------------------- *)
(* The normal forms of Tate's algorithm (Silverman, Advanced Topics IV.9).  *)
(* rat_pmult p k x says p^k divides x in Z_(p).                              *)
(* nf2: the singular point of the reduction is (0,0).                        *)
(* nf3: additive reduction (p | b2). nf4, nf5, nf6: the tests of steps 3, 4  *)
(* and 5 failed. sf6: the normal form of step 6.                             *)
(* ------------------------------------------------------------------------- *)

let tate_nf2 = new_definition
 `tate_nf2 p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 a3 /\ rat_pmult p 1 a4 /\ rat_pmult p 1 a6`;;

let tate_nf3 = new_definition
 `tate_nf3 p (a1,a2,a3,a4,a6) <=>
        tate_nf2 p (a1,a2,a3,a4,a6) /\
        rat_pmult p 1 (ec_b2(rational_field,a1,a2,a3,a4,a6))`;;

let tate_nf4 = new_definition
 `tate_nf4 p (a1,a2,a3,a4,a6) <=>
        tate_nf3 p (a1,a2,a3,a4,a6) /\ rat_pmult p 2 a6`;;

let tate_nf5 = new_definition
 `tate_nf5 p (a1,a2,a3,a4,a6) <=>
        tate_nf4 p (a1,a2,a3,a4,a6) /\
        rat_pmult p 3 (ec_b8(rational_field,a1,a2,a3,a4,a6))`;;

let tate_nf6 = new_definition
 `tate_nf6 p (a1,a2,a3,a4,a6) <=>
        tate_nf5 p (a1,a2,a3,a4,a6) /\
        rat_pmult p 3 (ec_b6(rational_field,a1,a2,a3,a4,a6))`;;

let tate_sf6 = new_definition
 `tate_sf6 p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 a1 /\ rat_pmult p 1 a2 /\ rat_pmult p 2 a3 /\
        rat_pmult p 2 a4 /\ rat_pmult p 3 a6`;;

(* The discriminant of the monic cubic T^3 + b T^2 + c T + d, and that of    *)
(* P(T) = T^3 + a2,1 T^2 + a4,2 T + a6,3 (a_i,j = a_i / p^j) at step 6.      *)

let tate_cubic_disc = new_definition
 `tate_cubic_disc b c d =
        b pow 2 * c pow 2 - &4 * c pow 3 - &4 * b pow 3 * d - &27 * d pow 2 +
        &18 * b * c * d`;;

let tate_pdisc = new_definition
 `tate_pdisc p (a1:real,a2:real,a3:real,a4:real,a6:real) =
        tate_cubic_disc (a2 / &p) (a4 / &p pow 2) (a6 / &p pow 3)`;;

(* Level n >= 1 of the I*_n subprocedure (P has a double root, moved to 0). *)
(* For odd n the test is the quadratic Y^2 + a3,e3 Y - a6,n+3 with           *)
(* e3 = (n + 3) / 2, for even n it is a2,1 X^2 + a4,e4 X + a6,n+3 with      *)
(* e4 = (n + 4) / 2; the type is I*_n when it has distinct roots mod p.      *)

let tate_istar = new_definition
 `tate_istar p n (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 a1 /\ rat_pmult p 1 a2 /\ ~rat_pmult p 2 a2 /\
        rat_pmult p ((n + 4) DIV 2) a3 /\ rat_pmult p ((n + 5) DIV 2) a4 /\
        rat_pmult p (n + 3) a6`;;

let tate_istar_disc = new_definition
 `tate_istar_disc p n (a1:real,a2:real,a3:real,a4:real,a6:real) =
        if ODD n
        then (a3 / &p pow ((n + 4) DIV 2)) pow 2 + &4 * (a6 / &p pow (n + 3))
        else (a4 / &p pow ((n + 5) DIV 2)) pow 2 -
             &4 * (a2 / &p) * (a6 / &p pow (n + 3))`;;

(* Steps 8-11: P has a triple root, moved to 0; then Y^2 + a3,2 Y - a6,4.    *)

let tate_sf8 = new_definition
 `tate_sf8 p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 a1 /\ rat_pmult p 2 a2 /\ rat_pmult p 2 a3 /\
        rat_pmult p 3 a4 /\ rat_pmult p 4 a6`;;

let tate_disc8 = new_definition
 `tate_disc8 p (a1:real,a2:real,a3:real,a4:real,a6:real) =
        (a3 / &p pow 2) pow 2 + &4 * (a6 / &p pow 4)`;;

let tate_sf9 = new_definition
 `tate_sf9 p (a1,a2,a3,a4,a6) <=>
        tate_sf8 p (a1,a2,a3,a4,a6) /\ rat_pmult p 3 a3 /\ rat_pmult p 5 a6`;;

let tate_sf10 = new_definition
 `tate_sf10 p (a1,a2,a3,a4,a6) <=>
        tate_sf9 p (a1,a2,a3,a4,a6) /\ rat_pmult p 4 a4`;;

let tate_sf11 = new_definition
 `tate_sf11 p (a1,a2,a3,a4,a6) <=>
        tate_sf10 p (a1,a2,a3,a4,a6) /\ rat_pmult p 6 a6`;;

(* ------------------------------------------------------------------------- *)
(* The model (a1,...,a6) is in the normal form where Tate's algorithm stops  *)
(* with type K. A curve has type K at p if some p-minimal model of it does. *)
(* ------------------------------------------------------------------------- *)

let tate_model_kodaira = new_definition
 `tate_model_kodaira p (a1,a2,a3,a4,a6) K <=>
        (K = Kodaira_I 0 /\ ec_good_reduction p (a1,a2,a3,a4,a6)) \/
        (?n. K = Kodaira_I n /\
             ec_multiplicative_reduction p (a1,a2,a3,a4,a6) /\
             rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = n) \/
        (K = Kodaira_II /\ tate_nf3 p (a1,a2,a3,a4,a6) /\ ~rat_pmult p 2 a6) \/
        (K = Kodaira_III /\ tate_nf4 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 3 (ec_b8(rational_field,a1,a2,a3,a4,a6))) \/
        (K = Kodaira_IV /\ tate_nf5 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 3 (ec_b6(rational_field,a1,a2,a3,a4,a6))) \/
        (K = Kodaira_Istar 0 /\ tate_sf6 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 1 (tate_pdisc p (a1,a2,a3,a4,a6))) \/
        (?n. K = Kodaira_Istar n /\ 1 <= n /\
             tate_istar p n (a1,a2,a3,a4,a6) /\
             ~rat_pmult p 1 (tate_istar_disc p n (a1,a2,a3,a4,a6))) \/
        (K = Kodaira_IVstar /\ tate_sf8 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 1 (tate_disc8 p (a1,a2,a3,a4,a6))) \/
        (K = Kodaira_IIIstar /\ tate_sf9 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 4 a4) \/
        (K = Kodaira_IIstar /\ tate_sf10 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 6 a6)`;;

let ec_kodaira_type = new_definition
 `ec_kodaira_type p a K <=>
        ?b. ec_rational_model a b /\ ec_pminimal p b /\
            tate_model_kodaira p b K`;;

let ec_tate_kodaira = new_definition
 `ec_tate_kodaira p a = @K. ec_kodaira_type p a K`;;

(* ------------------------------------------------------------------------- *)
(* The conductor exponent by Ogg's formula f = v(Delta_min) + 1 - m. At      *)
(* p >= 5 this is a theorem (EC_OGG_FORMULA_5); at p = 2, 3 it is the        *)
(* definition (Ogg-Saito relates it to the Galois conductor, not proved).   *)
(* ------------------------------------------------------------------------- *)

let ec_conductor_exponent = new_definition
 `ec_conductor_exponent p a =
        if ec_good_at p a then 0
        else (ec_mindisc_pord p a + 1) -
             kodaira_components(ec_tate_kodaira p a)`;;

let ec_conductor = new_definition
 `ec_conductor a =
        nproduct {p | prime p /\ ~ec_good_at p a}
                 (\p. p EXP ec_conductor_exponent p a)`;;

(* ------------------------------------------------------------------------- *)
(* The case k = Q and P = pZ (rat_prime p). The normal forms over Q are      *)
(* those of nftate.ml at rational_field and rat_prime p (TATE_FORMS_NF); the *)
(* tests of steps 6 and 8 and of the I*_n subprocedure, made over Q after    *)
(* dividing by powers of p, are the tests of nftate.ml multiplied through    *)
(* (TATE_DISCS_NF); the type I_n given by rat_pord is the type given by the  *)
(* exact level of Delta when Delta <> 0 (TATE_MODEL_KODAIRA_NF).             *)
(* ------------------------------------------------------------------------- *)

let TQN_PRIME = prove
 (`!p. prime p
       ==> number_field rational_field /\
           prime_ideal (ring_of_integers rational_field) (rat_prime p) /\
           ~(rat_prime p = {ring_0 rational_field}) /\
           ~(rat_prime p = {&0})`,
  SIMP_TAC[RAT_PRIME_FACTS; NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
           GSYM(CONJUNCT1(CONJUNCT2 RATIONAL_FIELD_CLAUSES))]);;

let TATE_FORMS_NF = prove
 (`!p a1 a2 a3 a4 a6 n.
        prime p
        ==> (tate_nf2 p (a1,a2,a3,a4,a6) <=>
             nf_tate_nf2 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_nf3 p (a1,a2,a3,a4,a6) <=>
             nf_tate_nf3 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_nf4 p (a1,a2,a3,a4,a6) <=>
             nf_tate_nf4 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_nf5 p (a1,a2,a3,a4,a6) <=>
             nf_tate_nf5 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_nf6 p (a1,a2,a3,a4,a6) <=>
             nf_tate_nf6 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_sf6 p (a1,a2,a3,a4,a6) <=>
             nf_tate_sf6 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_istar p n (a1,a2,a3,a4,a6) <=>
             nf_tate_istar rational_field (rat_prime p) n
               (a1,a2,a3,a4,a6)) /\
            (tate_sf8 p (a1,a2,a3,a4,a6) <=>
             nf_tate_sf8 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_sf9 p (a1,a2,a3,a4,a6) <=>
             nf_tate_sf9 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_sf10 p (a1,a2,a3,a4,a6) <=>
             nf_tate_sf10 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_sf11 p (a1,a2,a3,a4,a6) <=>
             nf_tate_sf11 rational_field (rat_prime p) (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[tate_nf2; nf_tate_nf2; tate_nf3; nf_tate_nf3; tate_nf4;
    nf_tate_nf4; tate_nf5; nf_tate_nf5; tate_nf6; nf_tate_nf6; tate_sf6;
    nf_tate_sf6; tate_istar; nf_tate_istar; tate_sf8; nf_tate_sf8;
    tate_sf9; nf_tate_sf9; tate_sf10; nf_tate_sf10; tate_sf11;
    nf_tate_sf11; RAT_PINT_NF; RAT_PMULT_NF]);;

let TATE_DISCS_NF = prove
 (`!p a1 a2 a3 a4 a6.
        prime p
        ==> (rat_pmult p 1 (tate_pdisc p (a1,a2,a3,a4,a6)) <=>
             nf_pmult rational_field (rat_prime p) 7
               (nf_tate_pdisc rational_field (a1,a2,a3,a4,a6))) /\
            (!n. rat_pmult p 1 (tate_istar_disc p n (a1,a2,a3,a4,a6)) <=>
                 nf_tate_istar_dbl rational_field (rat_prime p) n
                   (a1,a2,a3,a4,a6)) /\
            (rat_pmult p 1 (tate_disc8 p (a1,a2,a3,a4,a6)) <=>
             nf_tate_dbl8 rational_field (rat_prime p) (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(&p = &0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[nf_tate_pdisc; nf_cubic_disc; nf_tate_istar_dbl;
              nf_tate_dbl8; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `tate_pdisc p (a1,a2,a3,a4,a6) =
      (a2 pow 2 * a4 pow 2 - &4 * a4 pow 3 - &4 * a2 pow 3 * a6 -
       &27 * a6 pow 2 + &18 * a2 * a4 * a6) / &p pow 6`
    SUBST1_TAC THENL
     [REWRITE_TAC[tate_pdisc; tate_cubic_disc] THEN
      UNDISCH_TAC `~(&p = &0)` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[KODSHORT_PMULT_DIV_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[RAT_PMULT_NF]];
    GEN_TAC THEN REWRITE_TAC[tate_istar_disc] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
        REWRITE_RULE[ODD_EXISTS]) THEN
      SUBGOAL_THEN `(SUC(2 * m) + 4) DIV 2 = m + 2` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(a3 / &p pow (m + 2)) pow 2 + &4 * a6 / &p pow (SUC(2 * m) + 3) =
        (a3 pow 2 + &4 * a6) / &p pow (SUC(2 * m) + 3)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ARITH_RULE `SUC(2 * m) + 3 = (m + 2) * 2`] THEN
        REWRITE_TAC[GSYM REAL_POW_POW] THEN
        SUBGOAL_THEN `~(&p pow (m + 2) = &0)` MP_TAC THENL
         [ASM_REWRITE_TAC[REAL_POW_EQ_0]; ALL_TAC] THEN
        SPEC_TAC(`&p pow (m + 2)`,`q:real`) THEN CONV_TAC REAL_FIELD;
        REWRITE_TAC[KODSHORT_PMULT_DIV_POW] THEN
        REWRITE_TAC[ARITH_RULE `1 + SUC(2 * m) + 3 = SUC(2 * m) + 4`] THEN
        ASM_SIMP_TAC[RAT_PMULT_NF]];
      FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
        REWRITE_RULE[NOT_ODD; EVEN_EXISTS]) THEN
      SUBGOAL_THEN `(2 * m + 5) DIV 2 = m + 2` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(a4 / &p pow (m + 2)) pow 2 - &4 * a2 / &p * a6 / &p pow (2 * m + 3) =
        (a4 pow 2 - &4 * a2 * a6) / &p pow ((m + 2) * 2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_POW] THEN
        SUBGOAL_THEN `&p pow (2 * m + 3) * &p = (&p pow (m + 2)) pow 2`
        MP_TAC THENL
         [REWRITE_TAC[REAL_POW_POW] THEN
          REWRITE_TAC[ARITH_RULE `(m + 2) * 2 = (2 * m + 3) + 1`;
                      REAL_POW_ADD; REAL_POW_1];
          ALL_TAC] THEN
        SUBGOAL_THEN `~(&p pow (m + 2) = &0) /\ ~(&p pow (2 * m + 3) = &0)`
        MP_TAC THENL
         [ASM_REWRITE_TAC[REAL_POW_EQ_0]; ALL_TAC] THEN
        SPEC_TAC(`&p pow (m + 2)`,`q:real`) THEN
        SPEC_TAC(`&p pow (2 * m + 3)`,`r:real`) THEN
        UNDISCH_TAC `~(&p = &0)` THEN CONV_TAC REAL_FIELD;
        REWRITE_TAC[KODSHORT_PMULT_DIV_POW] THEN
        REWRITE_TAC[ARITH_RULE `1 + (m + 2) * 2 = 2 * m + 5`] THEN
        ASM_SIMP_TAC[RAT_PMULT_NF]]];
    SUBGOAL_THEN
     `tate_disc8 p (a1,a2,a3,a4,a6) = (a3 pow 2 + &4 * a6) / &p pow 4`
    SUBST1_TAC THENL
     [REWRITE_TAC[tate_disc8] THEN
      UNDISCH_TAC `~(&p = &0)` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[KODSHORT_PMULT_DIV_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[RAT_PMULT_NF]]]);;

let TATE_PCOV_NF = prove
 (`!p u r s t.
        prime p
        ==> (tate_pcov p (u,r,s,t) <=>
             nf_pcov rational_field (rat_prime p) (u,r,s,t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tate_pcov; nf_pcov] THEN
  ASM_SIMP_TAC[GSYM RAT_PINT_NF; GSYM RAT_PMULT_NF] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `1`; `0`; `u:real`; `inv u`] RAT_PMULT_MUL) THEN
    ASM_SIMP_TAC[RAT_PMULT_0; REAL_MUL_RINV; ARITH; RAT_PMULT_1_NUM] THEN
    ASM_MESON_TAC[DIVIDES_ONE; PRIME_1];
    MP_TAC(SPECL [`p:num`; `u:real`] RAT_PINT_INV) THEN
    ASM_REWRITE_TAC[GSYM RAT_PMULT_1] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RAT_PINT_RATIONAL]]);;

let TATE_MODEL_KODAIRA_NF = prove
 (`!p a1 a2 a3 a4 a6 K.
        prime p /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (tate_model_kodaira p (a1,a2,a3,a4,a6) K <=>
             nf_tate_model_kodaira rational_field (rat_prime p)
               (a1,a2,a3,a4,a6) K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ec_multiplicative_reduction p (a1,a2,a3,a4,a6)
        ==> (rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = n <=>
             nf_pmult rational_field (rat_prime p) n
               (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
             ~nf_pmult rational_field (rat_prime p) (n + 1)
               (ec_disc(rational_field,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ec_multiplicative_reduction] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_PINT_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RAT_PORD_EQ] THEN ASM_SIMP_TAC[RAT_PMULT_NF];
    ALL_TAC] THEN
  REWRITE_TAC[tate_model_kodaira; nf_tate_model_kodaira] THEN
  SUBGOAL_THEN
   `!n. (K = Kodaira_I n /\ ec_multiplicative_reduction p (a1,a2,a3,a4,a6) /\
         rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = n) <=>
        (K = Kodaira_I n /\
         nf_multiplicative_reduction rational_field (rat_prime p)
           (a1,a2,a3,a4,a6) /\
         nf_pmult rational_field (rat_prime p) n
           (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
         ~nf_pmult rational_field (rat_prime p) (n + 1)
           (ec_disc(rational_field,a1,a2,a3,a4,a6)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    ASM_CASES_TAC `ec_multiplicative_reduction p (a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_MULTIPLICATIVE_REDUCTION_NF) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ASM_SIMP_TAC[TATE_FORMS_NF; TATE_DISCS_NF; RAT_PMULT_NF;
                 EC_GOOD_REDUCTION_NF; EC_MULTIPLICATIVE_REDUCTION_NF]]);;

let EC_KODAIRA_TYPE_NF = prove
 (`!p a1 a2 a3 a4 a6 K.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_kodaira_type p (a1,a2,a3,a4,a6) K <=>
             nf_ec_kodaira_type rational_field (rat_prime p)
               (a1,a2,a3,a4,a6) K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_kodaira_type; nf_ec_kodaira_type;
              GSYM EC_RATIONAL_MODEL_NF; EXISTS_PAIR_THM] THEN
  REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN
  W(fun (asl,w) -> let m = lhand(lhand w) in
    ASM_CASES_TAC m THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL (striplist dest_pair (rand(rator m)) @
                  striplist dest_pair (rand m)) KODMIN_MODEL_DISC)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[EC_PMINIMAL_NF; TATE_MODEL_KODAIRA_NF]);;

let EC_TATE_KODAIRA_NF = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_tate_kodaira p (a1,a2,a3,a4,a6) =
            nf_ec_tate_kodaira rational_field (rat_prime p)
              (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_tate_kodaira; nf_ec_tate_kodaira] THEN
  ASM_SIMP_TAC[EC_KODAIRA_TYPE_NF]);;

let EC_CONDUCTOR_EXPONENT_NF = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_conductor_exponent p (a1,a2,a3,a4,a6) =
            nf_ec_conductor_exponent rational_field (rat_prime p)
              (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_conductor_exponent; nf_ec_conductor_exponent] THEN
  ASM_SIMP_TAC[EC_GOOD_AT_NF; EC_MINDISC_PORD_NF; EC_TATE_KODAIRA_NF]);;

let EC_GLOBAL_MINIMAL_NF = prove
 (`!a1 a2 a3 a4 a6.
        ec_global_minimal (a1,a2,a3,a4,a6) <=>
        nf_ec_global_minimal rational_field (a1,a2,a3,a4,a6)`,
  REWRITE_TAC[ec_global_minimal; nf_ec_global_minimal] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPEC `P:real->bool` (CONJUNCT1 RAT_PRIME_IDEALS)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GSYM EC_PMINIMAL_NF];
    ASM_SIMP_TAC[EC_PMINIMAL_NF; RAT_PRIME_FACTS]]);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables tate_pcov p (u,r,s,t) with u a p-unit and r, s, t    *)
(* p-integral: between p-integral models with u p-integral, r, s, t are      *)
(* p-integral (EC_COV_PINT_RST, Silverman AEC VII.1.3(d)), any two p-minimal *)
(* models differ by such a change (EC_PMINIMAL_COV), and such changes        *)
(* preserve p-minimality (EC_PCOV_PMINIMAL); from a p-integral model to a    *)
(* p-minimal one, u is p-integral (GMIN_PMINIMAL_PINT_U).                    *)
(* ------------------------------------------------------------------------- *)

let EC_COV_PINT_RST = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pint p b1 /\ rat_pint p b2 /\ rat_pint p b3 /\
        rat_pint p b4 /\ rat_pint p b6 /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        rat_pint p u /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> rat_pint p r /\ rat_pint p s /\ rat_pint p t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TQN_PRIME) THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `a1:real`; `a2:real`;
    `a3:real`; `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
    `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    NF_COV_PINT_RST) THEN
  ASM_SIMP_TAC[GSYM RAT_PINT_NF; IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES]);;

let EC_PMINIMAL_COV = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        prime p /\
        ec_pminimal p (a1,a2,a3,a4,a6) /\ ec_pminimal p (b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> tate_pcov p (u,r,s,t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_PMINIMAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] KODMIN_PMINIMAL_PINT) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_COV_PINT_RST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[tate_pcov]);;

let EC_PCOV_PMINIMAL = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        prime p /\ tate_pcov p (u,r,s,t) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6) /\
        ec_pminimal p (a1,a2,a3,a4,a6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_pminimal p (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TQN_PRIME) THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `a1:real`; `a2:real`;
    `a3:real`; `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
    `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    NF_PCOV_PMINIMAL) THEN
  ASM_SIMP_TAC[GSYM TATE_PCOV_NF; GSYM EC_PMINIMAL_NF;
               RATIONAL_FIELD_CLAUSES]);;

let GMIN_PMINIMAL_PINT_U = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ec_pminimal p (b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> rat_pint p u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TQN_PRIME) THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `a1:real`; `a2:real`;
    `a3:real`; `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
    `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    NF_PMINIMAL_SCALE) THEN
  ASM_SIMP_TAC[GSYM RAT_PINT_NF; GSYM EC_PMINIMAL_NF; IN_RATIONAL_FIELD;
               RATIONAL_FIELD_CLAUSES] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Global minimal models exist, since O_Q = Z is a principal ideal domain    *)
(* (EC_GLOBAL_MINIMAL_EXISTS, from NF_EC_GLOBAL_MINIMAL_PID); they are       *)
(* integral, two of them differ by u = 1 or -1 and integral r, s, t          *)
(* (EC_GLOBAL_MINIMAL_UNIQUE), and their discriminant is the minimal         *)
(* discriminant ec_mindisc (EC_MINDISC, EC_MINDISC_INTEGRAL).                *)
(* ------------------------------------------------------------------------- *)

let GMIN_INTEGER_DISC = prove
 (`!a1 a2 a3 a4 a6.
        integer a1 /\ integer a2 /\ integer a3 /\ integer a4 /\ integer a6
        ==> integer(ec_disc(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  INTEGER_CLOSED_TAC);;

let EC_GLOBAL_MINIMAL_EXISTS = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?b1 b2 b3 b4 b6.
                ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
                ec_global_minimal (b1,b2,b3,b4,b6)`,
  REWRITE_TAC[EC_RATIONAL_MODEL_NF; EC_GLOBAL_MINIMAL_NF] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NF_EC_GLOBAL_MINIMAL_PID THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                  PID_RING_OF_INTEGERS_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES]);;

let EC_GLOBAL_MINIMAL_INTEGER = prove
 (`!a1 a2 a3 a4 a6.
        ec_global_minimal (a1,a2,a3,a4,a6)
        ==> integer a1 /\ integer a2 /\ integer a3 /\
            integer a4 /\ integer a6`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_global_minimal] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. prime p ==> rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
                    rat_pint p a4 /\ rat_pint p a6`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC KODMIN_PMINIMAL_PINT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2`) THEN REWRITE_TAC[PRIME_2] THEN
    MESON_TAC[RAT_PINT_RATIONAL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC RAT_PINT_INTEGER THEN
  ASM_SIMP_TAC[]);;

let EC_GLOBAL_MINIMAL_UNIQUE = prove
 (`!a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        ec_global_minimal (a1,a2,a3,a4,a6) /\
        ec_global_minimal (b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> (u = &1 \/ u = -- &1) /\ integer r /\ integer s /\ integer t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. prime p ==> tate_pcov p (u,r,s,t)` MP_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                  `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
      EC_PMINIMAL_COV) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_global_minimal]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tate_pcov] THEN DISCH_TAC THEN
  SUBGOAL_THEN `integer u /\ integer(inv u) /\ integer r /\ integer s /\
                integer t`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RAT_PINT_INTEGER THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `u:real` REAL_ABS_INTEGER_LEMMA) THEN
  MP_TAC(SPEC `inv u:real` REAL_ABS_INTEGER_LEMMA) THEN
  ASM_REWRITE_TAC[REAL_INV_EQ_0; REAL_ABS_INV] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `abs u * &1 <= abs u * inv(abs u)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_ABS_ZERO; REAL_MUL_RID]] THEN
  UNDISCH_TAC `&1 <= abs u` THEN REAL_ARITH_TAC);;

let EC_MINDISC = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> integer(ec_mindisc (a1,a2,a3,a4,a6)) /\
            ~(ec_mindisc (a1,a2,a3,a4,a6) = &0) /\
            (!b1 b2 b3 b4 b6.
                ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
                ec_global_minimal (b1,b2,b3,b4,b6)
                ==> ec_disc(rational_field,b1,b2,b3,b4,b6) =
                    ec_mindisc (a1,a2,a3,a4,a6)) /\
            (!p. prime p
                 ==> rat_pord p (ec_mindisc (a1,a2,a3,a4,a6)) =
                     ec_mindisc_pord p (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_GLOBAL_MINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`]
    KODMIN_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b1 b2 b3 b4 b6.
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_global_minimal (b1,b2,b3,b4,b6)
        ==> ec_disc(rational_field,b1,b2,b3,b4,b6) =
            ec_disc(rational_field,m1,m2,m3,m4,m6)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_rational_model (m1,m2,m3,m4,m6) (b1,b2,b3,b4,b6)`
    MP_TAC THENL
     [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                    `m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`]
        EC_RATIONAL_MODEL_TRANS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    REWRITE_TAC[ec_rational_model; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`;
                  `u:real`; `r:real`; `s:real`; `t:real`;
                  `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
      EC_GLOBAL_MINIMAL_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`;
                  `u:real`; `r:real`; `s:real`; `t:real`;
                  `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
      EC_RATIONAL_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_DIV_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_mindisc (a1,a2,a3,a4,a6) = ec_disc(rational_field,m1,m2,m3,m4,m6)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_mindisc] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `D:real` THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC
       [`c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GMIN_INTEGER_DISC THEN
    MATCH_MP_TAC EC_GLOBAL_MINIMAL_INTEGER THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ec_pminimal p (m1,m2,m3,m4,m6)` ASSUME_TAC THENL
     [UNDISCH_TAC `ec_global_minimal (m1,m2,m3,m4,m6)` THEN
      REWRITE_TAC[ec_global_minimal] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`; `m1:real`; `m2:real`; `m3:real`; `m4:real`;
                  `m6:real`] EC_MINDISC_PORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

let EC_MINDISC_MODEL = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_mindisc (b1,b2,b3,b4,b6) = ec_mindisc (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[ec_mindisc]);;

let EC_MINDISC_INTEGRAL = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        integer b1 /\ integer b2 /\ integer b3 /\ integer b4 /\ integer b6
        ==> ?w. integer w /\ ~(w = &0) /\
                ec_disc(rational_field,b1,b2,b3,b4,b6) =
                w pow 12 * ec_mindisc (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_GLOBAL_MINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_MINDISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`] o
   CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    KODMIN_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_rational_model (b1,b2,b3,b4,b6) (m1,m2,m3,m4,m6)`
  MP_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                  `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
      EC_RATIONAL_MODEL_TRANS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  REWRITE_TAC[ec_rational_model; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
  STRIP_TAC THEN EXISTS_TAC `u:real` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RAT_PINT_INTEGER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_pminimal p (m1,m2,m3,m4,m6)` ASSUME_TAC THENL
     [UNDISCH_TAC `ec_global_minimal (m1,m2,m3,m4,m6)` THEN
      REWRITE_TAC[ec_global_minimal] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                  `b6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                  `m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`]
      GMIN_PMINIMAL_PINT_U) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RAT_PINT_INTEGER_IMP];
    MP_TAC(SPECL [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`;
                  `u:real`; `r:real`; `s:real`; `t:real`;
                  `m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`]
      EC_RATIONAL_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Tools: the discriminant over Q in terms of the coefficients               *)
(* (TFF_DISC_RAT, for the Frey curve) and TNA_PMULT_TAC (used by             *)
(* tamagawa.ml).                                                             *)
(* ------------------------------------------------------------------------- *)

let TFF_DISC_RAT = prove
 (`!a1 a2 a3 a4 a6.
        ec_disc(rational_field,a1,a2,a3,a4,a6) =
        &9 * (a1 pow 2 + &4 * a2) * (&2 * a4 + a1 * a3) *
        (a3 pow 2 + &4 * a6) -
        ((a1 pow 2 + &4 * a2) pow 2 *
         (a1 pow 2 * a6 + &4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 pow 2 -
          a4 pow 2) +
         &8 * (&2 * a4 + a1 * a3) pow 3 + &27 * (a3 pow 2 + &4 * a6) pow 2)`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  REAL_ARITH_TAC);;

(* TNA_PMULT_TAC splits a conjunction of rat_pint and rat_pmult goals and   *)
(* proves each by RAT_PMULT_TAC from the facts rat_pint p x and             *)
(* rat_pmult p k x (k a numeral) among the assumptions, higher levels first.*)

let TNA_PMULT_TAC1 : tactic =
  fun (asl,w as gl) ->
    let pth = snd(find (fun (_,th) -> is_comb(concl th) &&
                         rator(concl th) = `prime`) asl) in
    let ths = map snd asl in
    let ispint th = can (term_match [] `rat_pint p (x:real)`) (concl th) in
    let ispm th =
      can (term_match [] `rat_pmult p k (x:real)`) (concl th) &&
      is_numeral(rand(rator(concl th))) in
    let lvl th = dest_small_numeral(rand(rator(concl th))) in
    let pms = sort (fun a b -> lvl a > lvl b) (filter ispm ths) in
    let facts = pms @ filter ispint ths in
    (TRY(ONCE_REWRITE_TAC[GSYM RAT_PMULT_0]) THEN
     RAT_PMULT_TAC `1` pth facts) gl;;

let TNA_PMULT_TAC = REPEAT CONJ_TAC THEN TNA_PMULT_TAC1;;

(* ------------------------------------------------------------------------- *)
(* The valuation table at p >= 5: in the normal form where the algorithm     *)
(* stops with type II, III, IV, I0*, I*_n (n >= 1), IV*, III*, II*,          *)
(* v(Delta) is 2, 3, 4, 6, n + 6, 8, 9, 10, and j is p-integral exactly in   *)
(* the potentially good cases (TATE_TABLE_5); in each case Delta is an       *)
(* explicit main term of known valuation plus terms of higher valuation.     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Exact valuations: triples rat_pint p x /\ ~(x = &0) /\ rat_pord p x = k.  *)
(* ------------------------------------------------------------------------- *)

let TP5_NDIVS = prove
 (`!p. prime p /\ 5 <= p
       ==> ~(p divides 4) /\ ~(p divides 8) /\ ~(p divides 16) /\
           ~(p divides 27) /\ ~(p divides 64) /\ ~(p divides 432)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP KODSHORT_PRIME_23) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (a,b) -> MP_TAC(SPECL [a; b] th))
     [`2`,`0`; `3`,`0`; `4`,`0`; `0`,`3`; `6`,`0`; `4`,`3`]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let TP5_EX_NUM = prove
 (`!p m. prime p /\ ~(p divides m)
         ==> rat_pint p (&m) /\ ~(&m = &0) /\ rat_pord p (&m) = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1) /\ ~(m:num = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1; DIVIDES_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; REAL_OF_NUM_EQ; RAT_PORD_NUM]);;

let TP5_EX_MUL = prove
 (`!p x y j k.
        prime p /\ (rat_pint p x /\ ~(x = &0) /\ rat_pord p x = j) /\
        (rat_pint p y /\ ~(y = &0) /\ rat_pord p y = k)
        ==> rat_pint p (x * y) /\ ~(x * y = &0) /\
            rat_pord p (x * y) = j + k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RAT_PINT_MUL; REAL_ENTIRE; RAT_PORD_MUL]);;

let TP5_EX_POW = prove
 (`!p x k n.
        prime p /\ (rat_pint p x /\ ~(x = &0) /\ rat_pord p x = k)
        ==> rat_pint p (x pow n) /\ ~(x pow n = &0) /\
            rat_pord p (x pow n) = n * k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RAT_PINT_POW; REAL_POW_EQ_0; RAT_PORD_POW]);;

let TP5_EX_NEG = prove
 (`!p x k.
        rat_pint p x /\ ~(x = &0) /\ rat_pord p x = k
        ==> rat_pint p (--x) /\ ~(--x = &0) /\ rat_pord p (--x) = k`,
  SIMP_TAC[RAT_PINT_NEG; REAL_NEG_EQ_0; RAT_PORD_NEG]);;

let TP5_EX_EXACT = prove
 (`!p k x. prime p /\ rat_pmult p k x /\ ~rat_pmult p (k + 1) x
           ==> rat_pint p x /\ ~(x = &0) /\ rat_pord p x = k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[KODPORD_PMULT_PINT];
    MP_TAC(SPECL [`p:num`; `k + 1`; `x:real`] RAT_PMULT_NONZERO) THEN
    ASM_MESON_TAC[PRIME_1];
    MATCH_MP_TAC RAT_PORD_UNIQUE THEN ASM_REWRITE_TAC[]]);;

let TP5_EX_UNIT = prove
 (`!p u. prime p /\ rat_pint p u /\ ~rat_pmult p 1 u
         ==> rat_pint p u /\ ~(u = &0) /\ rat_pord p u = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TP5_EX_EXACT THEN ASM_REWRITE_TAC[RAT_PMULT_0; ADD_CLAUSES]);;

let TP5_EX_PPOW = prove
 (`!p k. prime p
         ==> rat_pint p (&p pow k) /\ ~(&p pow k = &0) /\
             rat_pord p (&p pow k) = k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p:num = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PORD_PRIME_POW; RAT_PINT_POW; RAT_PINT_NUM;
               REAL_POW_EQ_0; REAL_OF_NUM_EQ]);;

let TP5_EX_PMULT = prove
 (`!p k x. prime p /\ (rat_pint p x /\ ~(x = &0) /\ rat_pord p x = k)
           ==> rat_pmult p k x`,
  MESON_TAC[RAT_PORD]);;

(* If v(y) = k and p^(k+1) divides x - y then v(x) = k.                      *)

let TP5_PORD_EQ = prove
 (`!p k x y. prime p /\ (rat_pint p y /\ ~(y = &0) /\ rat_pord p y = k) /\
             rat_pmult p (k + 1) (x - y)
             ==> rat_pint p x /\ ~(x = &0) /\ rat_pord p x = k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pint p (x - y)` ASSUME_TAC THENL
   [ASM_MESON_TAC[KODPORD_PMULT_PINT]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `y:real`; `x - y:real`] RAT_PORD_ADD_LT) THEN
  ASM_REWRITE_TAC[REAL_ARITH `y + (x - y):real = x`] THEN ANTS_TAC THENL
   [UNDISCH_TAC `rat_pmult p (k + 1) (x - y)` THEN
    ASM_SIMP_TAC[KODVAL_PMULT; ARITH_RULE `(k:num) + 1 <= n <=> k < n`];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = y + (x - y:real)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ASM_SIMP_TAC[RAT_PINT_ADD]]]);;

(* A p-integral x with p^(2k+1) dividing x^2 is divisible by p^(k+1).       *)

let TP5_PMULT_SQUARE = prove
 (`!p k x. prime p /\ rat_pint p x /\ rat_pmult p (2 * k + 1) (x pow 2)
           ==> rat_pmult p (k + 1) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `rat_pmult p (2 * k + 1) (x pow 2)` THEN
  ASM_SIMP_TAC[KODVAL_PMULT; RAT_PINT_POW; REAL_POW_EQ_0; ARITH_EQ] THEN
  ASM_CASES_TAC `x:real = &0` THEN ASM_SIMP_TAC[RAT_PORD_POW] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* TP5_PMULT_RULE pth ths tm: |- rat_pmult p L tm for a polynomial tm, from  *)
(* pth = |- prime p and facts |- rat_pmult p L v or |- rat_pint p v for the  *)
(* atoms (the best fact for each atom is used). Unlike RAT_PMULT_RULE the    *)
(* levels may be any linear terms (normalized); at a sum the smaller one is  *)
(* found by ARITH_RULE. TP5_PMULT_TAC pth ths proves rat_pmult p L tm,       *)
(* splitting sums and negations in tm top-down. TP5_EXACT_RULE pth ndivs exs *)
(* tm gives the triple for tm, a product of atoms with triples in exs and   *)
(* of numerals m with |- ~(p divides m) in ndivs.                            *)
(* ------------------------------------------------------------------------- *)

let TP5_PMULT_RULE =
  let pmult_0 = SYM(SPEC_ALL RAT_PMULT_0) in
  let lev th = rand(rator(concl th)) in
  let le l1 l2 = mk_binop `(<=):num->num->bool` l1 l2 in
  let norm = CONV_RULE(RATOR_CONV(RAND_CONV(TRY_CONV NUM_NORMALIZE_CONV))) in
  fun pth ths ->
    let p = rand(concl pth) in
    let ths' = map (fun th ->
      if can (term_match [] `rat_pint p (x:real)`) (concl th)
      then EQ_MP (INST [p,`p:num`; rand(concl th),`x:real`] pmult_0) th
      else th) ths in
    let best l =
      end_itlist (fun th1 th2 ->
        if can ARITH_RULE (le (lev th1) (lev th2)) then th2 else th1) l in
    let table =
      map (fun a -> a,best(filter (fun th -> rand(concl th) = a) ths'))
          (setify Term.(<=) (map (rand o concl) ths')) in
    let lower th l =
      if lev th = l then th else
      MP (ISPECL [p; l; lev th; rand(concl th)] RAT_PMULT_MONO)
         (end_itlist CONJ [pth; ARITH_RULE(le l (lev th)); th]) in
    let rec rule tm =
      try assoc tm table with Failure _ ->
      match tm with
        Comb(Const("real_of_num",_),n) when is_numeral n ->
          MP (ISPECL [p; n] RAT_PMULT_NUM) pth
      | Comb(Comb(Const("real_add",_),x),y) -> binop RAT_PMULT_ADD x y
      | Comb(Comb(Const("real_sub",_),x),y) -> binop RAT_PMULT_SUB x y
      | Comb(Const("real_neg",_),x) -> MATCH_MP RAT_PMULT_NEG (rule x)
      | Comb(Comb(Const("real_mul",_),x),y) ->
          let thx = rule x and thy = rule y in
          norm(MP (ISPECL [p; lev thx; lev thy; x; y] RAT_PMULT_MUL)
                  (end_itlist CONJ [pth; thx; thy]))
      | Comb(Comb(Const("real_pow",_),x),n) when is_numeral n ->
          let thx = rule x in
          norm(MP (ISPECL [p; lev thx; x; n] RAT_PMULT_POW) (CONJ pth thx))
      | _ -> failwith ("TP5_PMULT_RULE: no fact for "^string_of_term tm)
    and binop pth2 x y =
      let thx = rule x and thy = rule y in
      let lx = lev thx and ly = lev thy in
      let l = if can ARITH_RULE (le lx ly) then lx
              else if can ARITH_RULE (le ly lx) then ly
              else failwith "TP5_PMULT_RULE: incomparable levels" in
      MP (ISPECL [p; l; x; y] pth2)
         (end_itlist CONJ [pth; lower thx l; lower thy l]) in
    rule;;

let TP5_PMULT_TAC pth ths : tactic =
  let rule = TP5_PMULT_RULE pth ths in
  let p = rand(concl pth) in
  let atoms = map (rand o concl) ths in
  let rec tac (asl,w as gl) =
    let k = rand(rator w) and tm = rand w in
    let split = not(mem tm atoms) in
    match tm with
      Comb(Comb(Const("real_add",_),_),_) when split ->
        (MATCH_MP_TAC RAT_PMULT_ADD THEN CONJ_TAC THENL
          [ACCEPT_TAC pth; CONJ_TAC THEN tac]) gl
    | Comb(Comb(Const("real_sub",_),_),_) when split ->
        (MATCH_MP_TAC RAT_PMULT_SUB THEN CONJ_TAC THENL
          [ACCEPT_TAC pth; CONJ_TAC THEN tac]) gl
    | Comb(Const("real_neg",_),_) when split ->
        (MATCH_MP_TAC RAT_PMULT_NEG THEN tac) gl
    | _ ->
        let th = rule tm in
        let k0 = rand(rator(concl th)) in
        if k0 = k then ACCEPT_TAC th gl else
        let lth = ARITH_RULE(mk_binop `(<=):num->num->bool` k k0) in
        ACCEPT_TAC (MP (ISPECL [p; k; k0; tm] RAT_PMULT_MONO)
                       (end_itlist CONJ [pth; lth; th])) gl in
  tac;;

let TP5_EXACT_RULE =
  let norm = CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV
               (TRY_CONV NUM_NORMALIZE_CONV)))) in
  fun pth ndivs exs ->
    let p = rand(concl pth) in
    let rec rule tm =
      try find (fun th -> rand(lhand(concl th)) = tm) exs with Failure _ ->
      match tm with
        Comb(Const("real_of_num",_),n) when is_numeral n ->
          let nd = find (fun th -> rand(rand(concl th)) = n) ndivs in
          MP (ISPECL [p; n] TP5_EX_NUM) (CONJ pth nd)
      | Comb(Const("real_neg",_),x) -> MATCH_MP TP5_EX_NEG (rule x)
      | Comb(Comb(Const("real_mul",_),x),y) ->
          norm(MATCH_MP TP5_EX_MUL (CONJ pth (CONJ (rule x) (rule y))))
      | Comb(Comb(Const("real_pow",_),x),n) when is_numeral n ->
          norm(SPEC n (MATCH_MP TP5_EX_POW (CONJ pth (rule x))))
      | _ -> failwith ("TP5_EXACT_RULE: no fact for "^string_of_term tm) in
    rule;;

(* The tactics take their facts from the assumptions: prime p, rat_pmult p k *)
(* v, rat_pint p v, ~(p divides m), and triples stored as three assumptions. *)

let TP5_ASM_FACTS (asl:(string*thm)list) =
  let ths = map snd asl in
  let pth = find (fun th -> let c = concl th in
                            is_comb c && rator c = `prime`) ths in
  let p = rand(concl pth) in
  let ords = filter (fun th -> can (term_match [] `rat_pord p (x:real) = k`)
                                   (concl th)) ths in
  let triple oth =
    let v = rand(lhs(concl oth)) in
    let ith = find (fun th -> concl th = mk_comb(mk_comb(`rat_pint`,p),v))
                   ths in
    let nth = find (fun th -> concl th = mk_neg(mk_eq(v,`&0:real`))) ths in
    CONJ ith (CONJ nth oth) in
  pth,mapfilter triple ords;;

let TP5_PMULT_ASM_TAC : tactic =
  fun (asl,w as gl) ->
    let pth,exs = TP5_ASM_FACTS asl in
    let ths = map snd asl in
    let facts = filter (fun th ->
      can (term_match [] `rat_pmult p k (x:real)`) (concl th) ||
      can (term_match [] `rat_pint p (x:real)`) (concl th)) ths in
    let facts' = map (fun th -> MATCH_MP TP5_EX_PMULT (CONJ pth th)) exs in
    TP5_PMULT_TAC pth (facts' @ facts) gl;;

let TP5_EXACT_TAC : tactic =
  fun (asl,w as gl) ->
    let pth,exs = TP5_ASM_FACTS asl in
    let ndivs = filter (fun th ->
      can (term_match [] `~((p:num) divides n)`) (concl th)) (map snd asl) in
    let th = TP5_EXACT_RULE pth ndivs exs (rand(lhand w)) in
    let k = rand(rand(rand w)) and k' = rand(rand(rand(concl th))) in
    let eq = ARITH_RULE(mk_eq(k',k)) in
    ACCEPT_TAC(CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV(K eq)))) th) gl;;

(* Goal: the triple for x. TP5_PORD_EQ_TAC m leaves rat_pmult p (k+1) (x-m). *)

let TP5_PORD_EQ_TAC m : tactic =
  MATCH_MP_TAC TP5_PORD_EQ THEN EXISTS_TAC m THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC THENL
   [TP5_EXACT_TAC; ALL_TAC]];;

let TP5_DISC_A_TAC =
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN TP5_PMULT_ASM_TAC;;

let TP5_DISC_B_TAC =
  REWRITE_TAC[ec_disc; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN TP5_PMULT_ASM_TAC;;

(* ------------------------------------------------------------------------- *)
(* j is p-integral iff c4 = 0 or v(Delta) <= 3 v(c4) (EC_JINV_PINT).        *)
(* ------------------------------------------------------------------------- *)

let TP5_JINV_PINT = prove
 (`!p a1 a2 a3 a4 a6 k.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rat_pmult p k (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
        rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) <= 3 * k
        ==> rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_JINV_PINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_PINT_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `rat_pmult p k (ec_c4(rational_field,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[KODVAL_PMULT] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 * k` THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL]);;

let TP5_JINV_NOT_PINT = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ~(ec_c4(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rat_pord p (ec_c4(rational_field,a1,a2,a3,a4,a6)) = 2 /\
        7 <= rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6))
        ==> ~rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_JINV_PINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `7 <= rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6))` THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Types II, III, IV: main terms -27 b6^2 (v(b6) = 1), -8 b4^3 (v(b8) = 2,  *)
(* so v(b4) = 1 by b4^2 = b2 b6 - 4 b8), -27 b6^2 (v(b6) = 2, v(b4) >= 2).  *)
(* ------------------------------------------------------------------------- *)

let TP5_B_RELATION = prove
 (`!a1 a2 a3 a4 a6.
        ec_b4(rational_field,a1,a2,a3,a4,a6) pow 2 =
        ec_b2(rational_field,a1,a2,a3,a4,a6) *
        ec_b6(rational_field,a1,a2,a3,a4,a6) -
        &4 * ec_b8(rational_field,a1,a2,a3,a4,a6)`,
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RING);;

let TP5_II = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ tate_nf3 p (a1,a2,a3,a4,a6) /\ ~rat_pmult p 2 a6
        ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 2 /\
            rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_nf3; tate_nf2] THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` TP5_NDIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pint p a6 /\ ~(a6 = &0) /\ rat_pord p a6 = 1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_EXACT THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pmult p 1 (ec_b4(rational_field,a1,a2,a3,a4,a6)) /\
    rat_pmult p 1 (ec_b8(rational_field,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b4; ec_b8; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
    CONJ_TAC THEN TP5_PMULT_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_b6(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_b6(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_b6(rational_field,a1,a2,a3,a4,a6)) = 1`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC `&4 * a6:real` THEN
    REWRITE_TAC[ec_b6; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN TP5_PMULT_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 2`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC
     `--(&27 * ec_b6(rational_field,a1,a2,a3,a4,a6) pow 2)` THEN
    TP5_DISC_B_TAC;
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC TP5_JINV_PINT THEN EXISTS_TAC `1` THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[ec_c4; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  TP5_PMULT_ASM_TAC);;

let TP5_III = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ tate_nf4 p (a1,a2,a3,a4,a6) /\
        ~rat_pmult p 3 (ec_b8(rational_field,a1,a2,a3,a4,a6))
        ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 3 /\
            rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_nf4; tate_nf3; tate_nf2] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `p:num` TP5_NDIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rat_pmult p 1 (ec_b4(rational_field,a1,a2,a3,a4,a6)) /\
    rat_pmult p 2 (ec_b6(rational_field,a1,a2,a3,a4,a6)) /\
    rat_pmult p 2 (ec_b8(rational_field,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    REPEAT CONJ_TAC THEN TP5_PMULT_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_b8(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_b8(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_b8(rational_field,a1,a2,a3,a4,a6)) = 2`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_EXACT THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_b4(rational_field,a1,a2,a3,a4,a6) pow 2) /\
    ~(ec_b4(rational_field,a1,a2,a3,a4,a6) pow 2 = &0) /\
    rat_pord p (ec_b4(rational_field,a1,a2,a3,a4,a6) pow 2) = 2`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC `--(&4 * ec_b8(rational_field,a1,a2,a3,a4,a6))` THEN
    REWRITE_TAC[TP5_B_RELATION] THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN TP5_PMULT_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_b4(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_b4(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_b4(rational_field,a1,a2,a3,a4,a6)) = 1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC KODPORD_PMULT_PINT THEN EXISTS_TAC `1` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    UNDISCH_TAC `~(ec_b4(rational_field,a1,a2,a3,a4,a6) pow 2 = &0)` THEN
    REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `rat_pord p (ec_b4(rational_field,a1,a2,a3,a4,a6) pow 2) = 2` THEN
    ASM_SIMP_TAC[RAT_PORD_POW] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 3`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC
     `--(&8 * ec_b4(rational_field,a1,a2,a3,a4,a6) pow 3)` THEN
    TP5_DISC_B_TAC;
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC TP5_JINV_PINT THEN EXISTS_TAC `1` THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[ec_c4; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  TP5_PMULT_ASM_TAC);;

let TP5_IV = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ tate_nf5 p (a1,a2,a3,a4,a6) /\
        ~rat_pmult p 3 (ec_b6(rational_field,a1,a2,a3,a4,a6))
        ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 4 /\
            rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_nf5; tate_nf4; tate_nf3; tate_nf2] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `p:num` TP5_NDIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rat_pmult p 1 (ec_b4(rational_field,a1,a2,a3,a4,a6)) /\
    rat_pmult p 2 (ec_b6(rational_field,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b4; ec_b6; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    REPEAT CONJ_TAC THEN TP5_PMULT_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_b6(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_b6(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_b6(rational_field,a1,a2,a3,a4,a6)) = 2`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_EXACT THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `rat_pmult p 2 (ec_b4(rational_field,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `1`; `ec_b4(rational_field,a1,a2,a3,a4,a6)`]
      TP5_PMULT_SQUARE) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC KODPORD_PMULT_PINT THEN EXISTS_TAC `1` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[TP5_B_RELATION] THEN TP5_PMULT_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 4`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC
     `--(&27 * ec_b6(rational_field,a1,a2,a3,a4,a6) pow 2)` THEN
    TP5_DISC_B_TAC;
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC TP5_JINV_PINT THEN EXISTS_TAC `2` THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[ec_c4; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  TP5_PMULT_ASM_TAC);;

(* ------------------------------------------------------------------------- *)
(* Type I0*: Delta = 16 p^6 tate_pdisc mod p^7.                              *)
(* ------------------------------------------------------------------------- *)

let TP5_PDISC_EQ = prove
 (`!p a1 a2 a3 a4 a6.
        ~(p = 0)
        ==> &p pow 6 * tate_pdisc p (a1,a2,a3,a4,a6) =
            a2 pow 2 * a4 pow 2 - &4 * a4 pow 3 - &4 * a2 pow 3 * a6 -
            &27 * a6 pow 2 + &18 * a2 * a4 * a6`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN DISCH_TAC THEN
  REWRITE_TAC[tate_pdisc; tate_cubic_disc] THEN
  UNDISCH_TAC `~(&p:real = &0)` THEN CONV_TAC REAL_FIELD);;

let TP5_ISTAR0 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ tate_sf6 p (a1,a2,a3,a4,a6) /\
        ~rat_pmult p 1 (tate_pdisc p (a1,a2,a3,a4,a6))
        ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 6 /\
            rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_sf6] THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` TP5_NDIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `rat_pint p (tate_pdisc p (a1,a2,a3,a4,a6))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `rat_pint p (a2 / &p) /\ rat_pint p (a4 / &p pow 2) /\
      rat_pint p (a6 / &p pow 3)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM rat_pmult; GSYM RAT_PMULT_1]; ALL_TAC] THEN
    REWRITE_TAC[tate_pdisc; tate_cubic_disc; GSYM RAT_PMULT_0] THEN
    TP5_PMULT_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (tate_pdisc p (a1,a2,a3,a4,a6)) /\
    ~(tate_pdisc p (a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (tate_pdisc p (a1,a2,a3,a4,a6)) = 0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `6`] TP5_EX_PPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 6`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC `&16 * &p pow 6 * tate_pdisc p (a1,a2,a3,a4,a6)` THEN
    UNDISCH_THEN `~(p = 0)`
     (fun th -> REWRITE_TAC[MATCH_MP TP5_PDISC_EQ th]) THEN
    TP5_DISC_A_TAC;
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC TP5_JINV_PINT THEN EXISTS_TAC `2` THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  TP5_PMULT_ASM_TAC);;

(* ------------------------------------------------------------------------- *)
(* Types I*_n, n >= 1: v(c4) = 2, and Delta = -16 a2^3 b6 (n odd) or        *)
(* -16 a2^2 (4 a2 a6 - a4^2) (n even) mod p^(n+7), with b6 or a4^2 - 4 a2 a6 *)
(* equal to p^(n+3) or p^(n+4) times tate_istar_disc.                        *)
(* ------------------------------------------------------------------------- *)

let TP5_C4_ISTAR = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 a1 /\ rat_pmult p 1 a2 /\ ~rat_pmult p 2 a2 /\
        rat_pmult p 2 a3 /\ rat_pmult p 3 a4
        ==> rat_pint p (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
            ~(ec_c4(rational_field,a1,a2,a3,a4,a6) = &0) /\
            rat_pord p (ec_c4(rational_field,a1,a2,a3,a4,a6)) = 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` TP5_NDIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pint p a2 /\ ~(a2 = &0) /\ rat_pord p a2 = 1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_EXACT THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  TP5_PORD_EQ_TAC `&16 * (a2:real) pow 2` THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN TP5_PMULT_ASM_TAC);;

let TP5_ISTAR_ODD = prove
 (`!p k a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ tate_istar p (2 * k + 1) (a1,a2,a3,a4,a6) /\
        ~rat_pmult p 1 (tate_istar_disc p (2 * k + 1) (a1,a2,a3,a4,a6))
        ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) =
            (2 * k + 1) + 6 /\
            ~rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tate_istar; tate_istar_disc; ODD_ADD; ODD_MULT; ARITH;
              ARITH_RULE `((2 * k + 1) + 4) DIV 2 = k + 2 /\
                          ((2 * k + 1) + 5) DIV 2 = k + 3 /\
                          (2 * k + 1) + 3 = 2 * k + 4`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `p:num` TP5_NDIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ABBREV_TAC `d = (a3 / &p pow (k + 2)) pow 2 +
                  &4 * a6 / &p pow (2 * k + 4)` THEN
  SUBGOAL_THEN `rat_pint p d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    SUBGOAL_THEN
     `rat_pint p (a3 / &p pow (k + 2)) /\ rat_pint p (a6 / &p pow (2 * k + 4))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM rat_pmult]; ALL_TAC] THEN
    REWRITE_TAC[GSYM RAT_PMULT_0] THEN TP5_PMULT_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p d /\ ~(d = &0) /\ rat_pord p d = 0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&p pow (2 * k + 4) * d = a3 pow 2 + &4 * a6:real`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    SUBGOAL_THEN `(&p pow (2 * k + 4)):real = (&p pow (k + 2)) pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&p pow (k + 2) = &0:real)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SPEC_TAC(`(&p pow (k + 2)):real`,`q:real`) THEN GEN_TAC THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `2 * k + 4`] TP5_EX_PPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pint p a2 /\ ~(a2 = &0) /\ rat_pord p a2 = 1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_EXACT THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = (2 * k + 1) + 6`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC `--(&16 * a2 pow 3 * &p pow (2 * k + 4) * d:real)` THEN
    UNDISCH_THEN `&p pow (2 * k + 4) * d = a3 pow 2 + &4 * a6:real`
     (fun th -> REWRITE_TAC[th]) THEN
    TP5_DISC_A_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_c4(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_c4(rational_field,a1,a2,a3,a4,a6)) = 2`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_C4_ISTAR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC RAT_PMULT_MONO THENL
     [EXISTS_TAC `k + 2`; EXISTS_TAC `k + 3`] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC TP5_JINV_NOT_PINT THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let TP5_ISTAR_EVEN = prove
 (`!p k a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ tate_istar p (2 * k + 2) (a1,a2,a3,a4,a6) /\
        ~rat_pmult p 1 (tate_istar_disc p (2 * k + 2) (a1,a2,a3,a4,a6))
        ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) =
            (2 * k + 2) + 6 /\
            ~rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tate_istar; tate_istar_disc; ODD_ADD; ODD_MULT; ARITH;
              ARITH_RULE `((2 * k + 2) + 4) DIV 2 = k + 3 /\
                          ((2 * k + 2) + 5) DIV 2 = k + 3 /\
                          (2 * k + 2) + 3 = 2 * k + 5`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `p:num` TP5_NDIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ABBREV_TAC `d = (a4 / &p pow (k + 3)) pow 2 -
                  &4 * a2 / &p * a6 / &p pow (2 * k + 5)` THEN
  SUBGOAL_THEN `rat_pint p d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    SUBGOAL_THEN
     `rat_pint p (a2 / &p) /\ rat_pint p (a4 / &p pow (k + 3)) /\
      rat_pint p (a6 / &p pow (2 * k + 5))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM rat_pmult; GSYM RAT_PMULT_1]; ALL_TAC] THEN
    REWRITE_TAC[GSYM RAT_PMULT_0] THEN TP5_PMULT_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p d /\ ~(d = &0) /\ rat_pord p d = 0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&p pow (2 * k + 6) * d = a4 pow 2 - &4 * a2 * a6:real`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    SUBGOAL_THEN `(&p pow (2 * k + 6)):real = (&p pow (k + 3)) pow 2 /\
                  (&p pow (k + 3)) pow 2 = &p * &p pow (2 * k + 5)`
    MP_TAC THENL
     [REWRITE_TAC[REAL_POW_POW; GSYM(CONJUNCT2 real_pow)] THEN
      CONJ_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)] THEN
    SUBGOAL_THEN `~(&p pow (k + 3) = &0:real) /\
                  ~(&p pow (2 * k + 5) = &0:real) /\ ~(&p = &0:real)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SPEC_TAC(`(&p pow (k + 3)):real`,`q:real`) THEN
    SPEC_TAC(`(&p pow (2 * k + 5)):real`,`r:real`) THEN
    SPEC_TAC(`&p:real`,`u:real`) THEN REPEAT GEN_TAC THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `2 * k + 6`] TP5_EX_PPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pint p a2 /\ ~(a2 = &0) /\ rat_pord p a2 = 1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_EXACT THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = (2 * k + 2) + 6`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC `&16 * a2 pow 2 * &p pow (2 * k + 6) * d:real` THEN
    UNDISCH_THEN `&p pow (2 * k + 6) * d = a4 pow 2 - &4 * a2 * a6:real`
     (fun th -> REWRITE_TAC[th]) THEN
    TP5_DISC_A_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_c4(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_c4(rational_field,a1,a2,a3,a4,a6)) = 2`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_C4_ISTAR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC RAT_PMULT_MONO THEN
    EXISTS_TAC `k + 3` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC TP5_JINV_NOT_PINT THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let TP5_ISTAR = prove
 (`!p n a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ 1 <= n /\ tate_istar p n (a1,a2,a3,a4,a6) /\
        ~rat_pmult p 1 (tate_istar_disc p n (a1,a2,a3,a4,a6))
        ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = n + 6 /\
            ~rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?k. n = 2 * k + 1 \/ n = 2 * k + 2` MP_TAC THENL
   [EXISTS_TAC `(n - 1) DIV 2` THEN UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (DISJ_CASES_THEN SUBST_ALL_TAC)) THENL
   [MATCH_MP_TAC TP5_ISTAR_ODD; MATCH_MP_TAC TP5_ISTAR_EVEN] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Types IV*, III*, II*: main terms -27 b6^2 = -27 (p^4 tate_disc8)^2,       *)
(* -64 a4^3 (v(a4) = 3) and -432 a6^2 (v(a6) = 5).                           *)
(* ------------------------------------------------------------------------- *)

let TP5_IVSTAR = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ tate_sf8 p (a1,a2,a3,a4,a6) /\
        ~rat_pmult p 1 (tate_disc8 p (a1,a2,a3,a4,a6))
        ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 8 /\
            rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_sf8; tate_disc8] THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` TP5_NDIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ABBREV_TAC `d = (a3 / &p pow 2) pow 2 + &4 * a6 / &p pow 4` THEN
  SUBGOAL_THEN `rat_pint p d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    SUBGOAL_THEN `rat_pint p (a3 / &p pow 2) /\ rat_pint p (a6 / &p pow 4)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM rat_pmult]; ALL_TAC] THEN
    REWRITE_TAC[GSYM RAT_PMULT_0] THEN TP5_PMULT_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p d /\ ~(d = &0) /\ rat_pord p d = 0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&p pow 4 * d = a3 pow 2 + &4 * a6:real` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN UNDISCH_TAC `~(p = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `4`] TP5_EX_PPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 8`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC `--(&27 * (&p pow 4 * d:real) pow 2)` THEN
    UNDISCH_THEN `&p pow 4 * d = a3 pow 2 + &4 * a6:real`
     (fun th -> REWRITE_TAC[th]) THEN
    TP5_DISC_A_TAC;
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC TP5_JINV_PINT THEN EXISTS_TAC `3` THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  TP5_PMULT_ASM_TAC);;

let TP5_IIISTAR = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ tate_sf9 p (a1,a2,a3,a4,a6) /\
        ~rat_pmult p 4 a4
        ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 9 /\
            rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_sf9; tate_sf8] THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` TP5_NDIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pint p a4 /\ ~(a4 = &0) /\ rat_pord p a4 = 3`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_EXACT THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 9`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC `--(&64 * (a4:real) pow 3)` THEN TP5_DISC_A_TAC;
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC TP5_JINV_PINT THEN EXISTS_TAC `3` THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  TP5_PMULT_ASM_TAC);;

let TP5_IISTAR = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ tate_sf10 p (a1,a2,a3,a4,a6) /\
        ~rat_pmult p 6 a6
        ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 10 /\
            rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_sf10; tate_sf9; tate_sf8] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `p:num` TP5_NDIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pint p a6 /\ ~(a6 = &0) /\ rat_pord p a6 = 5`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TP5_EX_EXACT THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
    ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
    rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 10`
  STRIP_ASSUME_TAC THENL
   [TP5_PORD_EQ_TAC `--(&432 * (a6:real) pow 2)` THEN TP5_DISC_A_TAC;
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC TP5_JINV_PINT THEN EXISTS_TAC `4` THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  TP5_PMULT_ASM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The table.                                                                *)
(* ------------------------------------------------------------------------- *)

let TATE_TABLE_5 = prove
 (`!p a1 a2 a3 a4 a6 K.
        prime p /\ 5 <= p /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        tate_model_kodaira p (a1,a2,a3,a4,a6) K
        ==> (K = Kodaira_II
             ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 2 /\
                 rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))) /\
            (K = Kodaira_III
             ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 3 /\
                 rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))) /\
            (K = Kodaira_IV
             ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 4 /\
                 rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))) /\
            (K = Kodaira_Istar 0
             ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 6 /\
                 rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))) /\
            (!n. 1 <= n /\ K = Kodaira_Istar n
                 ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) =
                     n + 6 /\
                     ~rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))) /\
            (K = Kodaira_IVstar
             ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 8 /\
                 rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))) /\
            (K = Kodaira_IIIstar
             ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 9 /\
                 rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))) /\
            (K = Kodaira_IIstar
             ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = 10 /\
                 rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC TP5_II;
    DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC TP5_III;
    DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC TP5_IV;
    DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC TP5_ISTAR0;
    X_GEN_TAC `n:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
    MATCH_MP_TAC TP5_ISTAR;
    DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC TP5_IVSTAR;
    DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC TP5_IIISTAR;
    DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC TP5_IISTAR] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check
   (can (term_match [] `tate_model_kodaira p a K`) o concl)) THEN
  REWRITE_TAC[tate_model_kodaira; KODAIRA_DISTINCT; GSYM KODAIRA_DISTINCT;
              KODAIRA_INJ; UNWIND_THM1; ARITH] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the type under p-integral changes of variables, the         *)
(* minimality criterion and the existence of the stopping normal form, from  *)
(* nftate.ml; the Kodaira types of curves, the conductor, and the agreement  *)
(* with the table of kodaira.ml at p >= 5.                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* TAS_PROP_TAC proves F from the assumptions by forward chaining over       *)
(* literals: assumptions are split into conjuncts; implications (also those  *)
(* quantified over num variables, instantiated with the free num variables  *)
(* of the goal) are rules; a rule P ==> ~(X /\ Y) is used as P /\ X ==> ~Y,  *)
(* derived equivalences X <=> Y as X ==> Y and Y ==> X. It stops when some   *)
(* literal and its negation are both derived.                                *)
(* ------------------------------------------------------------------------- *)

let TAS_PROP_TAC : tactic =
  let imp_neg_conj = TAUT `(p ==> ~(x /\ y)) ==> (p /\ x ==> ~y)` in
  let iff_imps = TAUT `(x <=> y) ==> (x ==> y) /\ (y ==> x)` in
  let neg_conj = TAUT `~(x /\ y) ==> (x ==> ~y)` in
  fun (asl,w as g) ->
    if not (w = `F`) then failwith "TAS_PROP_TAC" else
    let rec flatten th =
      let c = concl th in
      if is_conj c then flatten (CONJUNCT1 th) @ flatten (CONJUNCT2 th)
      else [th] in
    let ths0 = List.concat (map (flatten o snd) asl) in
    let numvars = setify Term.(<=) (filter (fun v -> type_of v = `:num`)
                                 (freesl (map concl ths0))) in
    let rec inst th =
      let c = concl th in
      if is_forall c then
        let v = fst(dest_forall c) in
        if type_of v = `:num`
        then List.concat (map (fun t -> inst (SPEC t th)) numvars)
        else []
      else [th] in
    let ths1 = List.concat (map inst ths0) in
    let rec norm th =
      let c = concl th in
      if is_imp c then
        let r = rand c in
        if is_neg r && is_conj (rand r)
        then norm (MATCH_MP imp_neg_conj th)
        else [th]
      else [] in
    let rules0 = List.concat (map norm ths1) in
    let facts0 = filter (fun th -> not (is_imp (concl th)) &&
                                   not (is_forall (concl th))) ths1 in
    let mem tm facts = exists (fun th -> aconv (concl th) tm) facts in
    let find_fact tm facts = find (fun th -> aconv (concl th) tm) facts in
    let contradiction facts =
      tryfind (fun th ->
        let c = concl th in
        if c = `F` then th
        else if is_neg c then MP (NOT_ELIM th) (find_fact (rand c) facts)
        else fail()) facts in
    let rec add_facts facts rules ths =
      match ths with
        [] -> facts,rules
      | th::rest ->
          let c = concl th in
          if is_conj c then add_facts facts rules
                              (CONJUNCT1 th :: CONJUNCT2 th :: rest)
          else if mem c facts then add_facts facts rules rest
          else if is_iff c then
            let th1,th2 = CONJ_PAIR (MATCH_MP iff_imps th) in
            add_facts (th::facts) (norm th1 @ norm th2 @ rules) rest
          else if is_imp c then add_facts facts (norm th @ rules) rest
          else if is_neg c && is_conj (rand c) then
            add_facts facts (norm (MATCH_MP neg_conj th) @ rules) rest
          else add_facts (th::facts) rules rest in
    let rec loop facts rules =
      try contradiction facts with Failure _ ->
      let rec prove_ant tm =
        if is_conj tm then CONJ (prove_ant (lhand tm)) (prove_ant (rand tm))
        else find_fact tm facts in
      let fire r =
        let th = MP r (prove_ant (lhand (concl r))) in
        if mem (concl th) facts then fail() else th in
      let newths = mapfilter fire rules in
      if newths = [] then failwith "TAS_PROP_TAC: no contradiction" else
      let facts',rules' = add_facts facts rules newths in
      if length facts' = length facts && length rules' = length rules
      then failwith "TAS_PROP_TAC: no contradiction"
      else loop facts' rules' in
    let facts,rules = add_facts [] rules0 facts0 in
    ACCEPT_TAC (loop facts rules) g;;

let TAS_MODEL_PINT = prove
 (`!p a1 a2 a3 a4 a6 K.
        tate_model_kodaira p (a1,a2,a3,a4,a6) K
        ==> rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
            rat_pint p a4 /\ rat_pint p a6`,
  REWRITE_TAC[tate_model_kodaira; ec_good_reduction;
              ec_multiplicative_reduction; tate_nf5; tate_nf4; tate_nf3;
              tate_nf2; tate_sf6; tate_istar; tate_sf10; tate_sf9;
              tate_sf8] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TAS_NEST = prove
 (`!p a1 a2 a3 a4 a6.
        prime p
        ==> (tate_nf3 p (a1,a2,a3,a4,a6)
             ==> tate_nf2 p (a1,a2,a3,a4,a6) /\
                 rat_pmult p 1 (ec_b2(rational_field,a1,a2,a3,a4,a6))) /\
            (tate_nf4 p (a1,a2,a3,a4,a6)
             ==> tate_nf3 p (a1,a2,a3,a4,a6) /\ rat_pmult p 2 a6) /\
            (tate_nf5 p (a1,a2,a3,a4,a6)
             ==> tate_nf4 p (a1,a2,a3,a4,a6) /\
                 rat_pmult p 3 (ec_b8(rational_field,a1,a2,a3,a4,a6))) /\
            (tate_nf6 p (a1,a2,a3,a4,a6)
             ==> tate_nf5 p (a1,a2,a3,a4,a6) /\
                 rat_pmult p 3 (ec_b6(rational_field,a1,a2,a3,a4,a6))) /\
            (tate_sf6 p (a1,a2,a3,a4,a6) ==> tate_nf6 p (a1,a2,a3,a4,a6)) /\
            (!n. 1 <= n /\ tate_istar p n (a1,a2,a3,a4,a6)
                 ==> tate_sf6 p (a1,a2,a3,a4,a6) /\
                     rat_pmult p 1 (tate_pdisc p (a1,a2,a3,a4,a6)) /\
                     tate_istar p 1 (a1,a2,a3,a4,a6)) /\
            (!k m. 1 <= k /\ k < m /\ tate_istar p m (a1,a2,a3,a4,a6)
                   ==> tate_istar p k (a1,a2,a3,a4,a6) /\
                       rat_pmult p 1 (tate_istar_disc p k (a1,a2,a3,a4,a6))) /\
            (tate_sf8 p (a1,a2,a3,a4,a6)
             ==> tate_sf6 p (a1,a2,a3,a4,a6) /\
                 rat_pmult p 1 (tate_pdisc p (a1,a2,a3,a4,a6))) /\
            (tate_sf9 p (a1,a2,a3,a4,a6)
             ==> tate_sf8 p (a1,a2,a3,a4,a6) /\
                 rat_pmult p 1 (tate_disc8 p (a1,a2,a3,a4,a6))) /\
            (tate_sf10 p (a1,a2,a3,a4,a6)
             ==> tate_sf9 p (a1,a2,a3,a4,a6) /\ rat_pmult p 4 a4) /\
            (tate_sf11 p (a1,a2,a3,a4,a6)
             ==> tate_sf10 p (a1,a2,a3,a4,a6) /\ rat_pmult p 6 a6) /\
            (tate_nf2 p (a1,a2,a3,a4,a6)
             ==> rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
                 (rat_pmult p 1 (ec_b2(rational_field,a1,a2,a3,a4,a6)) <=>
                  rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6)))) /\
            (ec_good_reduction p (a1,a2,a3,a4,a6)
             ==> ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6))) /\
            (ec_multiplicative_reduction p (a1,a2,a3,a4,a6)
             ==> rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
                 ~rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TQN_PRIME) THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `a1:real`; `a2:real`;
                 `a3:real`; `a4:real`; `a6:real`] NTS_NEST) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  ASM_SIMP_TAC[GSYM TATE_FORMS_NF; GSYM TATE_DISCS_NF;
               GSYM EC_GOOD_REDUCTION_NF;
               GSYM EC_MULTIPLICATIVE_REDUCTION_NF] THEN
  ASM_SIMP_TAC[GSYM RAT_PMULT_NF]);;

let TATE_MODEL_KODAIRA_UNIQUE = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6 K L.
        prime p /\ tate_pcov p (u,r,s,t) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        tate_model_kodaira p (a1,a2,a3,a4,a6) K /\
        tate_model_kodaira p (b1,b2,b3,b4,b6) L
        ==> K = L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational u /\ rational r /\ rational s /\ rational t /\
                ~(u = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tate_pcov]; ALL_TAC] THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`; `K:kodaira`] TAS_MODEL_PINT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[RAT_PINT_RATIONAL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`; `b1:real`;
                `b2:real`; `b3:real`; `b4:real`; `b6:real`]
         EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[real_div; REAL_ENTIRE; REAL_INV_EQ_0; REAL_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `a1:real`; `a2:real`;
    `a3:real`; `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
    `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`; `K:kodaira`;
    `L:kodaira`] NF_TATE_MODEL_KODAIRA_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`p:num`; `u:real`; `r:real`; `s:real`; `t:real`]
         TATE_PCOV_NF) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `K:kodaira`] TATE_MODEL_KODAIRA_NF) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`; `L:kodaira`] TATE_MODEL_KODAIRA_NF) THEN
  MP_TAC(SPEC `p:num` TQN_PRIME) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN SIMP_TAC[]);;

let TATE_MODEL_MINIMAL = prove
 (`!p a1 a2 a3 a4 a6 K.
        prime p /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        tate_model_kodaira p (a1,a2,a3,a4,a6) K
        ==> ec_pminimal p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TQN_PRIME) THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `a1:real`; `a2:real`;
                 `a3:real`; `a4:real`; `a6:real`; `K:kodaira`]
         NF_TATE_MODEL_MINIMAL) THEN
  ASM_SIMP_TAC[GSYM TATE_MODEL_KODAIRA_NF; GSYM EC_PMINIMAL_NF;
               RATIONAL_FIELD_CLAUSES]);;

let TATE_MODEL_KODAIRA_EXISTS = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ ec_pminimal p (a1,a2,a3,a4,a6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?r s t b1 b2 b3 b4 b6 K.
                tate_pcov p (&1,r,s,t) /\
                ec_cov(rational_field,a1,a2,a3,a4,a6) (&1,r,s,t) =
                (rational_field,b1,b2,b3,b4,b6) /\
                tate_model_kodaira p (b1,b2,b3,b4,b6) K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TQN_PRIME) THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] KODMIN_PMINIMAL_PINT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[RAT_PINT_RATIONAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `a1:real`; `a2:real`;
                 `a3:real`; `a4:real`; `a6:real`]
         NF_TATE_MODEL_KODAIRA_EXISTS) THEN
  ASM_SIMP_TAC[GSYM EC_PMINIMAL_NF; RATIONAL_FIELD_CLAUSES] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rational r /\ rational s /\ rational t` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `nf_pcov rational_field (rat_prime p) (&1,r,s,t)` THEN
    SIMP_TAC[nf_pcov; nf_pint; IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `&1`; `r:real`; `s:real`; `t:real`; `b1:real`;
                `b2:real`; `b3:real`; `b4:real`; `b6:real`]
         EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[REAL_POW_ONE; REAL_DIV_1] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TATE_PCOV_NF; TATE_MODEL_KODAIRA_NF]);;

let EC_TATE_KODAIRA = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !K. ec_kodaira_type p (a1,a2,a3,a4,a6) K <=>
                K = ec_tate_kodaira p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_KODAIRA_TYPE_NF; EC_TATE_KODAIRA_NF] THEN
  MATCH_MP_TAC NF_EC_TATE_KODAIRA THEN
  ASM_SIMP_TAC[TQN_PRIME] THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES]);;

let EC_TATE_KODAIRA_MODEL = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 K.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        tate_model_kodaira p (b1,b2,b3,b4,b6) K
        ==> ec_tate_kodaira p (a1,a2,a3,a4,a6) = K`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
         KODMIN_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_TATE_KODAIRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `K:kodaira`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[ec_kodaira_type] THEN
  EXISTS_TAC `(b1:real,b2:real,b3:real,b4:real,b6:real)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TATE_MODEL_MINIMAL THEN
  EXISTS_TAC `K:kodaira` THEN ASM_REWRITE_TAC[]);;

let EC_TATE_KODAIRA_INVARIANT = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_tate_kodaira p (b1,b2,b3,b4,b6) =
            ec_tate_kodaira p (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
         EC_RATIONAL_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ec_tate_kodaira; ec_kodaira_type]);;

let TAS_TYPE_REDUCTION = prove
 (`!p b1 b2 b3 b4 b6 K.
        prime p /\ ~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0) /\
        tate_model_kodaira p (b1,b2,b3,b4,b6) K
        ==> (K = Kodaira_I 0 <=> ec_good_reduction p (b1,b2,b3,b4,b6)) /\
            (ec_multiplicative_reduction p (b1,b2,b3,b4,b6)
             ==> K = Kodaira_I
                      (rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))) /\
                 ~(rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6)) = 0)) /\
            (ec_additive_reduction p (b1,b2,b3,b4,b6) <=>
             !n. ~(K = Kodaira_I n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
    `b6:real`; `K:kodaira`] TAS_MODEL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
    `b6:real`] EC_PINT_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
    `b6:real`] TAS_NEST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ec_good_reduction p (b1,b2,b3,b4,b6) <=>
     ~rat_pmult p 1 (ec_disc(rational_field,b1,b2,b3,b4,b6))) /\
    (ec_multiplicative_reduction p (b1,b2,b3,b4,b6) <=>
     rat_pmult p 1 (ec_disc(rational_field,b1,b2,b3,b4,b6)) /\
     ~rat_pmult p 1 (ec_c4(rational_field,b1,b2,b3,b4,b6))) /\
    (ec_additive_reduction p (b1,b2,b3,b4,b6) <=>
     rat_pmult p 1 (ec_disc(rational_field,b1,b2,b3,b4,b6)) /\
     rat_pmult p 1 (ec_c4(rational_field,b1,b2,b3,b4,b6))) /\
    (rat_pmult p 1 (ec_disc(rational_field,b1,b2,b3,b4,b6)) <=>
     ~(rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6)) = 0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_good_reduction; ec_multiplicative_reduction;
                    ec_additive_reduction] THEN
    MP_TAC(SPECL [`p:num`; `1`;
      `ec_disc(rational_field,b1,b2,b3,b4,b6)`] RAT_PMULT_PORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `tate_model_kodaira p x k`) (concl th))) THEN
  REWRITE_TAC[tate_model_kodaira] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    let c = concl th in
    is_eq c && is_var(rhs c) && type_of(rhs c) = `:num`))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    let c = concl th in
    is_eq c && is_var(lhs c) && type_of(lhs c) = `:kodaira`))) THEN
  REWRITE_TAC[KODAIRA_DISTINCT; GSYM KODAIRA_DISTINCT; KODAIRA_INJ;
              TAS_FORALL_NEQ] THEN
  REPEAT CONJ_TAC THEN
  TRY(EQ_TAC) THEN REPEAT STRIP_TAC THEN
  TRY(FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN NO_TAC) THEN
  TRY(EXISTS_TAC `rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))` THEN
      REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(EXISTS_TAC `0` THEN REWRITE_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[] THEN
  TRY(MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC) THEN
  TAS_PROP_TAC);;

let TAS_CURVE_MODEL = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?b1 b2 b3 b4 b6.
              ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
              ec_pminimal p (b1,b2,b3,b4,b6) /\
              tate_model_kodaira p (b1,b2,b3,b4,b6)
                                 (ec_tate_kodaira p (a1,a2,a3,a4,a6)) /\
              rational b1 /\ rational b2 /\ rational b3 /\
              rational b4 /\ rational b6 /\
              ~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_TATE_KODAIRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ec_tate_kodaira p (a1,a2,a3,a4,a6)`) THEN
  REWRITE_TAC[ec_kodaira_type; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (X_CHOOSE_THEN `b2:real`
   (X_CHOOSE_THEN `b3:real` (X_CHOOSE_THEN `b4:real`
   (X_CHOOSE_THEN `b6:real` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
         KODMIN_MODEL_DISC) THEN
  ASM_REWRITE_TAC[]);;

let EC_TATE_KODAIRA_GOOD = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_tate_kodaira p (a1,a2,a3,a4,a6) = Kodaira_I 0 <=>
             ec_good_at p (a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] TAS_CURVE_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (X_CHOOSE_THEN `b2:real`
   (X_CHOOSE_THEN `b3:real` (X_CHOOSE_THEN `b4:real`
   (X_CHOOSE_THEN `b6:real` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`; `ec_tate_kodaira p (a1,a2,a3,a4,a6)`]
         TAS_TYPE_REDUCTION) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_PMINIMAL_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let TAS_JINV_MODEL = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_jinv(rational_field,b1,b2,b3,b4,b6) =
            ec_jinv(rational_field,a1,a2,a3,a4,a6)`,
  REWRITE_TAC[ec_rational_model] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EC_COV_JINV THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES]);;

let EC_TATE_KODAIRA_5 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_tate_kodaira p (a1,a2,a3,a4,a6) =
            ec_kodaira p (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] TAS_CURVE_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (X_CHOOSE_THEN `b2:real`
   (X_CHOOSE_THEN `b3:real` (X_CHOOSE_THEN `b4:real`
   (X_CHOOSE_THEN `b6:real` STRIP_ASSUME_TAC))))) THEN
  ABBREV_TAC `K = ec_tate_kodaira p (a1,a2,a3,a4,a6)` THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_MINDISC_PORD) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_TAME_EXPONENT_MINIMAL) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
         TAS_JINV_MODEL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`; `K:kodaira`] TAS_TYPE_REDUCTION) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`; `K:kodaira`] TATE_TABLE_5) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCTION_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ec_kodaira] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [(* good *)
    SUBGOAL_THEN `ec_tame_exponent p (a1,a2,a3,a4,a6) = 0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `0 <= 1`] THEN
    SUBGOAL_THEN `K = Kodaira_I 0` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[KODAIRA_INJ] THEN
    UNDISCH_TAC `ec_good_reduction p (b1,b2,b3,b4,b6)` THEN
    REWRITE_TAC[ec_good_reduction] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `1`; `ec_disc(rational_field,b1,b2,b3,b4,b6)`]
           RAT_PMULT_PORD) THEN
    ASM_SIMP_TAC[EC_PINT_INVARIANTS] THEN ARITH_TAC;
    (* multiplicative *)
    SUBGOAL_THEN `ec_tame_exponent p (a1,a2,a3,a4,a6) = 1` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LE_REFL] THEN
    UNDISCH_TAC
     `ec_multiplicative_reduction p (b1,b2,b3,b4,b6)
      ==> K = Kodaira_I
               (rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))) /\
          ~(rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6)) = 0)` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    (* additive *)
    SUBGOAL_THEN `ec_tame_exponent p (a1,a2,a3,a4,a6) = 2` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `~(2 <= 1)`] THEN
    UNDISCH_TAC `tate_model_kodaira p (b1,b2,b3,b4,b6) K` THEN
    REWRITE_TAC[tate_model_kodaira] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      let c = concl th in
      is_eq c && is_var(lhs c) && type_of(lhs c) = `:kodaira`))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[KODAIRA_DISTINCT; GSYM KODAIRA_DISTINCT;
                                KODAIRA_INJ; TAS_FORALL_NEQ]) THEN
    TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN TAS_PROP_TAC THEN NO_TAC) THEN
    TRY(FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[KODAIRA_INJ; ADD_SUB]]);;

let EC_CONDUCTOR_EXPONENT = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_conductor_exponent p (a1,a2,a3,a4,a6) = 0 <=>
             ec_good_at p (a1,a2,a3,a4,a6)) /\
            (ec_conductor_exponent p (a1,a2,a3,a4,a6) = 1 <=>
             ec_semistable_at p (a1,a2,a3,a4,a6) /\
             ~ec_good_at p (a1,a2,a3,a4,a6)) /\
            (~ec_semistable_at p (a1,a2,a3,a4,a6)
             ==> 2 <= ec_conductor_exponent p (a1,a2,a3,a4,a6)) /\
            (~ec_good_at p (a1,a2,a3,a4,a6)
             ==> ec_conductor_exponent p (a1,a2,a3,a4,a6) +
                 kodaira_components(ec_tate_kodaira p (a1,a2,a3,a4,a6)) =
                 ec_mindisc_pord p (a1,a2,a3,a4,a6) + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] TAS_CURVE_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (X_CHOOSE_THEN `b2:real`
   (X_CHOOSE_THEN `b3:real` (X_CHOOSE_THEN `b4:real`
   (X_CHOOSE_THEN `b6:real` STRIP_ASSUME_TAC))))) THEN
  ABBREV_TAC `K = ec_tate_kodaira p (a1,a2,a3,a4,a6)` THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_MINDISC_PORD) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_PMINIMAL_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ec_conductor_exponent] THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCTION_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`; `K:kodaira`] TAS_TYPE_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [ASM_MESON_TAC[ARITH_RULE `~(0 = 1)`];
    UNDISCH_TAC
     `ec_multiplicative_reduction p (b1,b2,b3,b4,b6)
      ==> K = Kodaira_I
               (rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))) /\
          ~(rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6)) = 0)` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~ec_good_reduction p (b1,b2,b3,b4,b6)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[kodaira_components] THEN ARITH_TAC;
    SUBGOAL_THEN `~ec_good_reduction p (b1,b2,b3,b4,b6) /\
                  ~ec_multiplicative_reduction p (b1,b2,b3,b4,b6)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `b1:real`; `b2:real`;
                   `b3:real`; `b4:real`; `b6:real`; `K:kodaira`]
           NTS_ADD_LEVEL) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TQN_PRIME) THEN
      ASM_SIMP_TAC[GSYM TATE_MODEL_KODAIRA_NF] THEN ASM_SMT_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN `rat_pmult p (kodaira_components K + 1)
                    (ec_disc(rational_field,b1,b2,b3,b4,b6))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RAT_PMULT_NF]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `kodaira_components K + 1`;
                  `ec_disc(rational_field,b1,b2,b3,b4,b6)`]
           RAT_PMULT_PORD) THEN
    ASM_SIMP_TAC[EC_PINT_INVARIANTS] THEN ARITH_TAC]);;

let EC_CONDUCTOR_EXPONENT_5 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_conductor_exponent p (a1,a2,a3,a4,a6) =
            ec_tame_exponent p (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_CONDUCTOR_EXPONENT) THEN
  MP_TAC(SPECL [`p:num`; `(a1,a2,a3,a4,a6):real#real#real#real#real`]
         EC_TAME_EXPONENT_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC))) THEN
  ASM_CASES_TAC `ec_good_at p (a1,a2,a3,a4,a6)` THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ec_conductor_exponent p (a1,a2,a3,a4,a6) = 0 /\
                  ec_tame_exponent p (a1,a2,a3,a4,a6) = 0`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_TATE_KODAIRA_5) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_OGG_FORMULA_5) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let EC_CONDUCTOR_INVARIANT = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_conductor (b1,b2,b3,b4,b6) = ec_conductor (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_conductor; ec_conductor_exponent] THEN
  MP_TAC(GEN `p:num` (SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`;
    `a4:real`; `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
    `b6:real`] EC_GOOD_AT_MODEL)) THEN
  MP_TAC(GEN `p:num` (SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`;
    `a4:real`; `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
    `b6:real`] EC_MINDISC_PORD_MODEL)) THEN
  MP_TAC(GEN `p:num` (SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`;
    `a4:real`; `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
    `b6:real`] EC_TATE_KODAIRA_INVARIANT)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let EC_CONDUCTOR_SEMISTABLE = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        (!p. prime p ==> ec_semistable_at p (a1,a2,a3,a4,a6))
        ==> ec_conductor (a1,a2,a3,a4,a6) =
            ec_semistable_conductor (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_conductor; ec_semistable_conductor] THEN
  MATCH_MP_TAC NPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_CONDUCTOR_EXPONENT) THEN
  ASM_SIMP_TAC[EXP_1]);;

let FREY_EC_CONDUCTOR = prove
 (`!p a b c:int.
        prime p /\ 5 <= p /\ a pow p + b pow p = c pow p /\
        ~(a * b * c = &0) /\ coprime(a,b)
        ==> ?A B:int.
              (A * B * (A + B)) pow 2 = (a * b * c) pow (2 * p) /\
              ec_conductor
               (&0,real_of_int(B - A),&0,real_of_int(--(A * B)),&0) =
              nproduct {l | prime l /\ (&l:int) divides a * b * c} (\l. l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`] FREY_CONDUCTOR_RAD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:int` (X_CHOOSE_THEN `B:int`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`A:int`; `B:int`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EC_CONDUCTOR_SEMISTABLE THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_REAL_OF_INT] THEN
  SUBGOAL_THEN `~((A:int) * B * (A + B) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `((A:int) * B * (A + B)) pow 2 = (a * b * c) pow (2 * p)` THEN
    ASM_REWRITE_TAC[INT_POW_ZERO; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_REWRITE_TAC[INT_POW_EQ_0; MULT_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(real_of_int A * real_of_int B * (real_of_int A + real_of_int B) = &0)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_mul_th; GSYM int_add_th; GSYM int_of_num_th;
                    GSYM int_eq];
    ALL_TAC] THEN
  REWRITE_TAC[TFF_DISC_RAT; int_sub_th; int_neg_th; int_mul_th] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Examples at 2 and 3. For each bad prime a change (1,r,s,t) leads to the   *)
(* model where the algorithm stops, and tate_model_kodaira is decided by     *)
(* computation (TEX_EVAL_CONV). The conductors 32, 36, 64, 243, 27, 304,     *)
(* 99 and 800 were cross-checked with an independent implementation of the   *)
(* algorithm; y^2 = x^3 - 432 is not 2-minimal but has good reduction at 2   *)
(* (the change (2,0,0,4) gives y^2 + y = x^3 - 7).                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Deciding valuation statements about integer numerals. TEX_PMULT_CONV      *)
(* evaluates rat_pmult p k x and rat_pint p x, TEX_PORD_CONV evaluates       *)
(* rat_pord p x, for a prime numeral p, a numeral k and an integer numeral   *)
(* x (nonzero for rat_pord), by writing |x| = p^j * m with p not dividing m. *)
(* ------------------------------------------------------------------------- *)

let TEX_PMULT_ZERO = prove
 (`!p k. prime p ==> (rat_pmult p k (&0) <=> T)`,
  MESON_TAC[RAT_PMULT_ZERO; PRIME_1]);;

let TEX_PRIME_THM =
  let cache = ref [] in
  fun p -> try assoc p !cache with Failure _ ->
    let th = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,p))) in
    cache := (p,th) :: !cache; th;;

let TEX_PPOW_SPLIT =
  let zero = Num.num_of_int 0 in
  fun p n ->
    let rec split j n =
      if Num.eq_num (Num.mod_num n p) zero then split (j + 1) (Num.quo_num n p)
      else j,n in
    split 0 n;;

let TEX_PPOW_EQ p x =
  let j,m = TEX_PPOW_SPLIT (dest_numeral p) (dest_numeral(rand x)) in
  let jt = mk_small_numeral j and mt = mk_numeral m in
  let dth = EQT_ELIM((RAND_CONV DIVIDES_CONV THENC REWRITE_CONV[])
                      (mk_neg(mk_comb(mk_comb(`(divides)`,p),mt)))) in
  let rt = vsubst [p,`p:num`; jt,`j:num`; mt,`m:num`] `&p pow j * &m` in
  jt,mt,CONJ (TEX_PRIME_THM p) dth,
  EQT_ELIM(REAL_RAT_REDUCE_CONV(mk_eq(x,rt)));;

let TEX_IS_RNEG tm =
  match tm with Comb(Const("real_neg",_),_) -> true | _ -> false;;

let rec TEX_PMULT_CONV tm =
  match tm with
    Comb(Comb(Const("rat_pint",_),p),x) ->
      (REWR_CONV(GSYM RAT_PMULT_0) THENC TEX_PMULT_CONV) tm
  | Comb(Comb(Comb(Const("rat_pmult",_),p),k),x) ->
      if TEX_IS_RNEG x
      then (REWR_CONV KODPORD_PMULT_NEG_EQ THENC TEX_PMULT_CONV) tm
      else if x = `&0` then MP (SPECL [p;k] TEX_PMULT_ZERO) (TEX_PRIME_THM p)
      else
        let jt,mt,hth,eth = TEX_PPOW_EQ p x in
        CONV_RULE(RAND_CONV NUM_REDUCE_CONV)
         (TRANS (RAND_CONV(K eth) tm)
                (MP (SPECL [p;jt;k;mt] RAT_PMULT_PPOW_NUM) hth))
  | _ -> failwith "TEX_PMULT_CONV";;

let rec TEX_PORD_CONV tm =
  match tm with
    Comb(Comb(Const("rat_pord",_),p),x) ->
      if TEX_IS_RNEG x then (REWR_CONV RAT_PORD_NEG THENC TEX_PORD_CONV) tm
      else
        let jt,mt,hth,eth = TEX_PPOW_EQ p x in
        TRANS (RAND_CONV(K eth) tm)
              (MP (SPECL [p;jt;mt] RAT_PORD_PPOW_NUM) hth)
  | _ -> failwith "TEX_PORD_CONV";;

(* ------------------------------------------------------------------------- *)
(* Changes of variables of numeral models (TEX_COV_CONV) and the normal      *)
(* forms, reduction types and invariants of numeral models (TEX_EVAL_CONV).  *)
(* ------------------------------------------------------------------------- *)

let TEX_COV_CONV =
  REWRITE_CONV[ec_cov; RATIONAL_FIELD_CLAUSES] THENC
  SIMP_CONV[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THENC REAL_RAT_REDUCE_CONV;;

let TEX_EVAL_CONV =
  REWRITE_CONV[tate_model_kodaira; KODAIRA_DISTINCT; KODAIRA_INJ; UNWIND_THM1;
               ARITH_EQ; ec_good_reduction; ec_multiplicative_reduction;
               tate_nf2; tate_nf3; tate_nf4; tate_nf5; tate_nf6; tate_sf6;
               tate_istar; tate_sf8; tate_sf9; tate_sf10; tate_sf11;
               tate_pdisc; tate_cubic_disc; tate_istar_disc; tate_disc8] THENC
  NUM_REDUCE_CONV THENC
  REWRITE_CONV[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8;
               RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THENC
  REAL_RAT_REDUCE_CONV THENC
  ONCE_DEPTH_CONV TEX_PORD_CONV THENC
  ONCE_DEPTH_CONV TEX_PMULT_CONV THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV[];;

(* ------------------------------------------------------------------------- *)
(* A model b = cov_a(1,r,s,t) where the algorithm stops with type K gives    *)
(* the type of a at p, v(Delta_min) = v(Delta_a), bad reduction unless K is  *)
(* I0, and the conductor exponent.                                           *)
(* ------------------------------------------------------------------------- *)

let TEX_TATE_LOCAL = prove
 (`!p a1 a2 a3 a4 a6 r s t b1 b2 b3 b4 b6 K.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rational r /\ rational s /\ rational t /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (&1,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6) /\
        tate_model_kodaira p (b1,b2,b3,b4,b6) K
        ==> ec_tate_kodaira p (a1,a2,a3,a4,a6) = K /\
            ec_mindisc_pord p (a1,a2,a3,a4,a6) =
            rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
            (ec_good_at p (a1,a2,a3,a4,a6) <=> K = Kodaira_I 0) /\
            ec_conductor_exponent p (a1,a2,a3,a4,a6) =
            (if K = Kodaira_I 0 then 0
             else (rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) + 1) -
                  kodaira_components K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_rational_model] THEN
    MAP_EVERY EXISTS_TAC [`&1`; `r:real`; `s:real`; `t:real`] THEN
    ASM_REWRITE_TAC[RATIONAL_NUM; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(rational_field,b1,b2,b3,b4,b6) =
    ec_disc(rational_field,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                  `&1`; `r:real`; `s:real`; `t:real`; `b1:real`; `b2:real`;
                  `b3:real`; `b4:real`; `b6:real`]
      EC_RATIONAL_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[RATIONAL_NUM; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    SIMP_TAC[REAL_POW_ONE; REAL_DIV_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_tate_kodaira p (a1,a2,a3,a4,a6) = K` ASSUME_TAC THENL
   [MATCH_MP_TAC EC_TATE_KODAIRA_MODEL THEN
    MAP_EVERY EXISTS_TAC [`b1:real`; `b2:real`; `b3:real`; `b4:real`;
                          `b6:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_pminimal p (b1,b2,b3,b4,b6)` ASSUME_TAC THENL
   [MATCH_MP_TAC TATE_MODEL_MINIMAL THEN EXISTS_TAC `K:kodaira` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_mindisc_pord p (a1,a2,a3,a4,a6) =
    rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                  `b6:real`] EC_MINDISC_PORD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_good_at p (a1,a2,a3,a4,a6) <=> K = Kodaira_I 0`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_TATE_KODAIRA_GOOD) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_conductor_exponent]);;

(* TEX_LOCAL_RULE p a (r,s,t) K: TEX_TATE_LOCAL for numerals, with the       *)
(* hypotheses discharged and the valuation and exponent evaluated.           *)

let TEX_STRIP5 t =
  let x1,t = dest_pair t in let x2,t = dest_pair t in
  let x3,t = dest_pair t in let x4,x6 = dest_pair t in [x1;x2;x3;x4;x6];;

let TEX_LOCAL_RULE p a rst k =
  let cth = TEX_COV_CONV
   (list_mk_icomb "ec_cov" [mk_pair(`rational_field`,a); mk_pair(`&1`,rst)]) in
  let b = snd(dest_pair(rhs(concl cth))) in
  let r,st = dest_pair rst in let s,t = dest_pair st in
  let th = SPECL ([p] @ TEX_STRIP5 a @ [r;s;t] @ TEX_STRIP5 b @ [k])
                 TEX_TATE_LOCAL in
  let ath = EQT_ELIM((REWRITE_CONV[cth; TEX_PRIME_THM p; RATIONAL_NUM;
                                   RATIONAL_NEG_EQ] THENC TEX_EVAL_CONV)
                     (lhand(concl th))) in
  CONV_RULE(TEX_EVAL_CONV THENC
            REWRITE_CONV[kodaira_components; KODAIRA_DISTINCT;
                         KODAIRA_INJ] THENC
            NUM_REDUCE_CONV)
    (MP th ath);;

(* ------------------------------------------------------------------------- *)
(* The conductor of an integral model with |Delta| = n, given the set s of   *)
(* bad primes and good reduction at the other primes dividing n.             *)
(* ------------------------------------------------------------------------- *)

let TEX_CONDUCTOR_EQ = prove
 (`!a1 a2 a3 a4 a6 n s.
        integer a1 /\ integer a2 /\ integer a3 /\
        integer a4 /\ integer a6 /\
        abs(ec_disc(rational_field,a1,a2,a3,a4,a6)) = &n /\
        (!p. p IN s ==> prime p /\ ~ec_good_at p (a1,a2,a3,a4,a6)) /\
        (!p. prime p /\ p divides n /\ ~(p IN s)
             ==> ec_good_at p (a1,a2,a3,a4,a6))
        ==> ec_conductor (a1,a2,a3,a4,a6) =
            nproduct s (\p. p EXP ec_conductor_exponent p (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_conductor] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
  ASM_CASES_TAC `(p:num) IN s` THEN ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(p:num) divides n` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC EC_GOOD_AT_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_disc(rational_field,a1,a2,a3,a4,a6) = &n \/
    ec_disc(rational_field,a1,a2,a3,a4,a6) = -- &n`
  (DISJ_CASES_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `abs(ec_disc(rational_field,a1,a2,a3,a4,a6)) = &n` THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[RAT_PMULT_1_NUM];
    ASM_SIMP_TAC[KODPORD_PMULT_NEG_EQ; RAT_PMULT_1_NUM]]);;

(* TEX_CONDUCTOR_TAC s n proves ec_conductor a = N, with n = |Delta_a| as a  *)
(* product of prime powers, from the facts ~ec_good_at p a (p in s), the     *)
(* exponents at p in s and ec_good_at q a for the q dividing n not in s, all *)
(* in the assumptions.                                                       *)

let TEX_CONDUCTOR_TAC =
  let rec bases t =
    match t with
      Comb(Comb(Const("*",_),l),r) -> bases l @ bases r
    | Comb(Comb(Const("EXP",_),q),_) -> [q]
    | _ -> [t] in
  fun s n ->
    let pths = map TEX_PRIME_THM (setify Term.(<=) (dest_setenum s @ bases n)) in
    W(fun (asl,w) ->
      MP_TAC(SPECL (TEX_STRIP5(rand(lhs w)) @ [n; s]) TEX_CONDUCTOR_EQ)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INTEGER_CLOSED; INTEGER_NEG] THEN
      CONJ_TAC THENL [CONV_TAC TEX_EVAL_CONV; ALL_TAC] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
      CONJ_TAC THEN X_GEN_TAC `p:num` THENL
       [DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
        ASM_REWRITE_TAC pths;
        STRIP_TAC THEN
        UNDISCH_TAC (mk_comb(mk_comb(`(divides)`,`p:num`),n)) THEN
        ASM_SIMP_TAC([PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME;
                      ARITH_EQ] @ pths) THEN
        REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; ARITH_EQ] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];;

(* ------------------------------------------------------------------------- *)
(* Non-minimal models and good reduction after a change of variables.        *)
(* ------------------------------------------------------------------------- *)

let TEX_NOT_PMINIMAL = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6) /\
        rat_pint p b1 /\ rat_pint p b2 /\ rat_pint p b3 /\
        rat_pint p b4 /\ rat_pint p b6 /\
        rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        ~rat_pmult p 1 (ec_disc(rational_field,b1,b2,b3,b4,b6))
        ==> ~ec_pminimal p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_pminimal] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`u:real`; `r:real`; `s:real`; `t:real`; `b1:real`; `b2:real`;
    `b3:real`; `b4:real`; `b6:real`] o el 5 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
  ASM_REWRITE_TAC[]);;

let TEX_GOOD_AT_COV = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6) /\
        ec_good_reduction p (b1,b2,b3,b4,b6)
        ==> ec_good_at p (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_good_at] THEN
  EXISTS_TAC `(b1,b2,b3,b4,b6):real#real#real#real#real` THEN
  ASM_REWRITE_TAC[ec_rational_model] THEN
  MAP_EVERY EXISTS_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The examples. For each bad prime: the change (1,r,s,t), the model where   *)
(* the algorithm stops, its type and v(Delta). The conductor exponents are   *)
(* v(Delta) + 1 - m with m the number of components.                         *)
(* ------------------------------------------------------------------------- *)

(* y^2 = x^3 - x, Delta = 2^6. At 2: (1,1,0,0), (0,3,0,2,0), III, 6.         *)
let EC_TATE_EXAMPLE_32 = prove
 (`ec_tate_kodaira 2 (&0,&0,&0,-- &1,&0) = Kodaira_III /\
   ec_conductor_exponent 2 (&0,&0,&0,-- &1,&0) = 5 /\
   ec_conductor (&0,&0,&0,-- &1,&0) = 32`,
  MP_TAC(TEX_LOCAL_RULE `2` `(&0,&0,&0,-- &1,&0)` `(&1,&0,&0)`
           `Kodaira_III`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TEX_CONDUCTOR_TAC `{2}` `2 EXP 6`);;

(* y^2 = x^3 + 1, Delta = -2^4 3^3. At 2: (1,0,0,1), (0,0,2,0,0), IV, 4.     *)
(* At 3: (1,2,0,0), (0,6,0,12,9), III, 3.                                    *)
let EC_TATE_EXAMPLE_36 = prove
 (`ec_tate_kodaira 2 (&0,&0,&0,&0,&1) = Kodaira_IV /\
   ec_tate_kodaira 3 (&0,&0,&0,&0,&1) = Kodaira_III /\
   ec_conductor (&0,&0,&0,&0,&1) = 36`,
  MP_TAC(TEX_LOCAL_RULE `2` `(&0,&0,&0,&0,&1)` `(&0,&0,&1)`
           `Kodaira_IV`) THEN
  MP_TAC(TEX_LOCAL_RULE `3` `(&0,&0,&0,&0,&1)` `(&2,&0,&0)`
           `Kodaira_III`) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TEX_CONDUCTOR_TAC `{2,3}` `2 EXP 4 * 3 EXP 3`);;

(* y^2 = x^3 - 4x, Delta = 2^12. At 2: (1,2,0,0), (0,6,0,8,0), I2*, 12.      *)
let EC_TATE_EXAMPLE_64 = prove
 (`ec_tate_kodaira 2 (&0,&0,&0,-- &4,&0) = Kodaira_Istar 2 /\
   ec_mindisc_pord 2 (&0,&0,&0,-- &4,&0) = 12 /\
   ec_conductor (&0,&0,&0,-- &4,&0) = 64`,
  MP_TAC(TEX_LOCAL_RULE `2` `(&0,&0,&0,-- &4,&0)` `(&2,&0,&0)`
           `Kodaira_Istar 2`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TEX_CONDUCTOR_TAC `{2}` `2 EXP 12`);;

(* y^2 + y = x^3 + 2, Delta = -3^7. At 3: (1,0,0,1), (0,0,3,0,0), IV, 7.     *)
let EC_TATE_EXAMPLE_243 = prove
 (`ec_tate_kodaira 3 (&0,&0,&1,&0,&2) = Kodaira_IV /\
   ec_conductor_exponent 3 (&0,&0,&1,&0,&2) = 5 /\
   ec_conductor (&0,&0,&1,&0,&2) = 243`,
  MP_TAC(TEX_LOCAL_RULE `3` `(&0,&0,&1,&0,&2)` `(&0,&0,&1)`
           `Kodaira_IV`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TEX_CONDUCTOR_TAC `{3}` `3 EXP 7`);;

(* y^2 = x^3 - 432, Delta = -2^12 3^9. At 2 the change (2,0,0,4) gives       *)
(* the model (0,0,1,0,-7) with Delta = -3^9, so the curve has good           *)
(* reduction at 2 and the model is not 2-minimal. At 3: (1,3,0,0),           *)
(* (0,9,0,27,-405), IV*, 9.                                                  *)
let EC_TATE_EXAMPLE_27 = prove
 (`~ec_pminimal 2 (&0,&0,&0,&0,-- &432) /\
   ec_good_at 2 (&0,&0,&0,&0,-- &432) /\
   ec_tate_kodaira 3 (&0,&0,&0,&0,-- &432) = Kodaira_IVstar /\
   ec_conductor (&0,&0,&0,&0,-- &432) = 27`,
  SUBGOAL_THEN
   `~ec_pminimal 2 (&0,&0,&0,&0,-- &432) /\
    ec_good_at 2 (&0,&0,&0,&0,-- &432)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC TEX_NOT_PMINIMAL; MATCH_MP_TAC TEX_GOOD_AT_COV] THEN
    MAP_EVERY EXISTS_TAC
     [`&2`; `&0`; `&0`; `&4`; `&0`; `&0`; `&1`; `&0`; `-- &7`] THEN
    REWRITE_TAC[RATIONAL_NUM; TEX_COV_CONV
     `ec_cov(rational_field,&0,&0,&0,&0,-- &432) (&2,&0,&0,&4)`] THEN
    CONV_TAC TEX_EVAL_CONV;
    ALL_TAC] THEN
  MP_TAC(TEX_LOCAL_RULE `3` `(&0,&0,&0,&0,-- &432)` `(&3,&0,&0)`
           `Kodaira_IVstar`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TEX_CONDUCTOR_TAC `{3}` `2 EXP 12 * 3 EXP 9`);;

(* y^2 = x^3 - x^2 + 11x - 3, Delta = -2^12 19. At 2: (1,3,0,4),             *)
(* (0,8,8,32,32), II*, 12. At 19: the model itself, I1, 1.                   *)
let EC_TATE_EXAMPLE_304 = prove
 (`ec_tate_kodaira 2 (&0,-- &1,&0,&11,-- &3) = Kodaira_IIstar /\
   ec_tate_kodaira 19 (&0,-- &1,&0,&11,-- &3) = Kodaira_I 1 /\
   ec_conductor (&0,-- &1,&0,&11,-- &3) = 304`,
  MP_TAC(TEX_LOCAL_RULE `2` `(&0,-- &1,&0,&11,-- &3)` `(&3,&0,&4)`
           `Kodaira_IIstar`) THEN
  MP_TAC(TEX_LOCAL_RULE `19` `(&0,-- &1,&0,&11,-- &3)` `(&0,&0,&0)`
           `Kodaira_I 1`) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TEX_CONDUCTOR_TAC `{2,19}` `2 EXP 12 * 19`);;

(* y^2 + xy = x^3 - x^2 - 15x + 8, Delta = 3^9 11. At 3: (1,4,1,25),         *)
(* (3,9,54,-54,-729), III*, 9. At 11: the model itself, I1, 1.               *)
let EC_TATE_EXAMPLE_99 = prove
 (`ec_tate_kodaira 3 (&1,-- &1,&0,-- &15,&8) = Kodaira_IIIstar /\
   ec_tate_kodaira 11 (&1,-- &1,&0,-- &15,&8) = Kodaira_I 1 /\
   ec_conductor (&1,-- &1,&0,-- &15,&8) = 99`,
  MP_TAC(TEX_LOCAL_RULE `3` `(&1,-- &1,&0,-- &15,&8)` `(&4,&1,&25)`
           `Kodaira_IIIstar`) THEN
  MP_TAC(TEX_LOCAL_RULE `11` `(&1,-- &1,&0,-- &15,&8)` `(&0,&0,&0)`
           `Kodaira_I 1`) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TEX_CONDUCTOR_TAC `{3,11}` `3 EXP 9 * 11`);;

(* y^2 = x^3 - 25x, Delta = 2^6 5^6. At 2: (1,1,0,0), (0,3,0,-22,-24),       *)
(* III, 6. At 5: the model itself, I0*, 6.                                   *)
let EC_TATE_EXAMPLE_800 = prove
 (`ec_tate_kodaira 2 (&0,&0,&0,-- &25,&0) = Kodaira_III /\
   ec_tate_kodaira 5 (&0,&0,&0,-- &25,&0) = Kodaira_Istar 0 /\
   ec_conductor (&0,&0,&0,-- &25,&0) = 800`,
  MP_TAC(TEX_LOCAL_RULE `2` `(&0,&0,&0,-- &25,&0)` `(&1,&0,&0)`
           `Kodaira_III`) THEN
  MP_TAC(TEX_LOCAL_RULE `5` `(&0,&0,&0,-- &25,&0)` `(&0,&0,&0)`
           `Kodaira_Istar 0`) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TEX_CONDUCTOR_TAC `{2,5}` `2 EXP 6 * 5 EXP 6`);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_tate_iface;;
type_invention_error := ellport_tate_tie;;
