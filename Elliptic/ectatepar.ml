(* ========================================================================= *)
(* The formal half of the Tate parameter, in the series forms: R1 =          *)
(* powser_ring integer_ring {0} with                                         *)
(* X = poly_var integer_ring 0, J1 the series without constant term, and     *)
(* the composition f(g) = powser_extend (integer_ring,R1) J1                 *)
(* (ring_of_int R1) (\i. g) f of Algebra/completelocal.ml:                   *)
(*                                                                           *)
(*   a series f in J1 whose X-coefficient is a unit of Z has a               *)
(*   compositional inverse g in J1, with f(g) = X and g(f) = X               *)
(*   (POWSER_COMPOSITIONAL_INVERSE)                                          *)
(*   for y^2 + xy = x^3 + a4 x + a6 over any ring, c4 = 1 - 48 a4 and        *)
(*   Delta = a4^2 - a6 + 72 a4 a6 - 64 a4^3 - 432 a6^2                       *)
(*   (EC_TATE_FORM_C4_DISC)                                                  *)
(*   for the Tate curve over R1 (A4 and A6 in J1, the X-coefficient of A6    *)
(*   equal to -1): c4 is a unit and Delta is X times a unit with constant    *)
(*   term 1 (TATE_DISC_SERIES); xq = Delta / c4^3 lies in J1, has            *)
(*   X-coefficient 1 and has a compositional inverse g, so that q = g(1/j)   *)
(*   (TATE_PARAMETER_SERIES)                                                 *)
(*                                                                           *)
(* Algebra/completelocal.ml is loaded with the constants V, Z, PI and FV of  *)
(* arithlib.ml hidden, if they exist, and type_invention_error off; both are *)
(* restored. Its chain adds the notation :: for CONS (Permutation).          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgroup.ml";;
needs "Elliptic/formalgroup.ml";;
let ectatepar_tie = !type_invention_error;;
let ectatepar_hide =
  filter (fun c -> can get_const_type c && not(is_hidden c))
         ["V"; "Z"; "PI"; "FV"];;
type_invention_error := false;;
do_list hide_constant ectatepar_hide;;
needs "Algebra/completelocal.ml";;
do_list unhide_constant ectatepar_hide;;
type_invention_error := ectatepar_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectatepar_iface = !the_interface;;
let ellport_ectatepar_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The compositional inverse in Z[[X]].                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The series without constant term: an ideal of Z[[X]], complete.           *)
(* ------------------------------------------------------------------------- *)

let TPC_J1_IDEAL = prove
 (`ring_ideal (powser_ring integer_ring {0})
     {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
          p monomial_1 = &0} /\
   adically_complete (powser_ring integer_ring {0})
     {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
          p monomial_1 = &0}`,
  SUBGOAL_THEN
   `{p | p IN ring_carrier(powser_ring integer_ring {0:num}) /\
         p monomial_1 = &0} =
    {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
         p monomial_1 IN {ring_0 integer_ring}}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_SING; INTEGER_RING]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `{0:num}`; `{ring_0 integer_ring}`]
      POWSER_COEFF_IDEAL_POW_1) THEN
    REWRITE_TAC[RING_IDEAL_0] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_IDEAL_POWSER_COEFF_IDEAL_POW THEN
    REWRITE_TAC[RING_IDEAL_0];
    MATCH_MP_TAC ADICALLY_COMPLETE_POWSER_RING THEN
    REWRITE_TAC[RING_IDEAL_0; FINITE_SING] THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_NILPOTENT THEN EXISTS_TAC `1:num` THEN
    SIMP_TAC[RING_IDEAL_0; IDEAL_POW_1]]);;

let TPC_RING_OF_INT = prove
 (`!a. ring_of_int (powser_ring integer_ring {0}) a =
       poly_const integer_ring a`,
  MP_TAC(ISPECL [`integer_ring`; `powser_ring integer_ring {0:num}`;
                 `poly_const integer_ring:int->(num->num)->int`]
    RING_HOMOMORPHISM_RING_OF_INT) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST; INTEGER_RING_OF_INT; I_THM] THEN
  MESON_TAC[]);;

let TPC_RING_OF_INT_COEFF = prove
 (`!a. ring_of_int (powser_ring integer_ring {0}) a monomial_1 = a /\
       ring_of_int (powser_ring integer_ring {0}) a (monomial_var 0) = &0`,
  REWRITE_TAC[TPC_RING_OF_INT; poly_const; MONOMIAL_VAR_1; INTEGER_RING]);;

let TPC_VAR = prove
 (`poly_var integer_ring 0 IN ring_carrier(powser_ring integer_ring {0}) /\
   poly_var integer_ring 0 monomial_1 = &0 /\
   poly_var integer_ring 0 (monomial_var 0) = &1`,
  REWRITE_TAC[POWSER_VAR; IN_SING; POLY_VAR_MONOMIAL_1; INTEGER_RING] THEN
  REWRITE_TAC[poly_var; INTEGER_RING]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation of a one-variable series over Z at x in j, for a ring r        *)
(* complete for j: a ring homomorphism with X |-> x fixing the integers;     *)
(* the value lies in j when the series has no constant term; evaluating a    *)
(* composition f(g) at x is evaluating f at g(x).                            *)
(* ------------------------------------------------------------------------- *)

let TPC_EVAL_HOM = prove
 (`!(r:A ring) j x.
        ring_ideal r j /\ adically_complete r j /\ x IN j
        ==> ring_homomorphism(powser_ring integer_ring {0},r)
              (powser_extend (integer_ring,r) j (ring_of_int r) (\i:num. x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING; IN_SING]);;

let TPC_EVAL_VAR = prove
 (`!(r:A ring) j x.
        ring_ideal r j /\ adically_complete r j /\ x IN j
        ==> powser_extend (integer_ring,r) j (ring_of_int r) (\i:num. x)
              (poly_var integer_ring 0) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `r:A ring`; `j:A->bool`;
                 `ring_of_int (r:A ring)`; `{0:num}`; `\i:num. (x:A)`;
                 `0:num`] POWSER_EXTEND_VAR) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING; IN_SING]);;

let TPC_EVAL_CONST = prove
 (`!(r:A ring) j x c.
        ring_ideal r j /\ adically_complete r j /\ x IN j
        ==> powser_extend (integer_ring,r) j (ring_of_int r) (\i:num. x)
              (ring_of_int (powser_ring integer_ring {0}) c) =
            ring_of_int r c /\
            powser_extend (integer_ring,r) j (ring_of_int r) (\i:num. x)
              (poly_const integer_ring c) =
            ring_of_int r c`,
  REWRITE_TAC[TPC_RING_OF_INT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `r:A ring`; `j:A->bool`;
                 `ring_of_int (r:A ring)`; `{0:num}`; `\i:num. (x:A)`;
                 `c:int`] POWSER_EXTEND_CONST) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING; IN_SING;
               INTEGER_RING; IN_UNIV]);;

let TPC_EVAL_IN_CARRIER = prove
 (`!(r:A ring) j x p.
        ring_ideal r j /\ adically_complete r j /\ x IN j /\
        p IN ring_carrier(powser_ring integer_ring {0})
        ==> powser_extend (integer_ring,r) j (ring_of_int r) (\i:num. x) p
            IN ring_carrier r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`] TPC_EVAL_HOM) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

let TPC_EVAL_SUB_CONSTANT = prove
 (`!(r:A ring) j x p.
        ring_ideal r j /\ adically_complete r j /\ x IN j /\
        p IN ring_carrier(powser_ring integer_ring {0})
        ==> ring_sub r
             (powser_extend (integer_ring,r) j (ring_of_int r) (\i:num. x) p)
             (ring_of_int r (p monomial_1)) IN j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `r:A ring`; `j:A->bool`;
                 `ring_of_int (r:A ring)`; `{0:num}`; `\i:num. (x:A)`;
                 `p:(num->num)->int`] POWSER_EXTEND_SUB_CONSTANT) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING; IN_SING]);;

let TPC_EVAL_IN_IDEAL = prove
 (`!(r:A ring) j x p.
        ring_ideal r j /\ adically_complete r j /\ x IN j /\
        p IN ring_carrier(powser_ring integer_ring {0}) /\ p monomial_1 = &0
        ==> powser_extend (integer_ring,r) j (ring_of_int r) (\i:num. x) p
            IN j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`; `p:(num->num)->int`]
    TPC_EVAL_SUB_CONSTANT) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`; `p:(num->num)->int`]
    TPC_EVAL_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_OF_INT_0; RING_SUB_RZERO]);;

let TPC_EVAL_COMPOSE = prove
 (`!(r:A ring) j x g f.
        ring_ideal r j /\ adically_complete r j /\ x IN j /\
        g IN ring_carrier(powser_ring integer_ring {0}) /\
        g monomial_1 = &0 /\
        f IN ring_carrier(powser_ring integer_ring {0})
        ==> powser_extend (integer_ring,r) j (ring_of_int r) (\i:num. x)
             (powser_extend (integer_ring,powser_ring integer_ring {0})
               {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                    p monomial_1 = &0}
               (ring_of_int (powser_ring integer_ring {0})) (\i:num. g) f) =
            powser_extend (integer_ring,r) j (ring_of_int r)
             (\i:num. powser_extend (integer_ring,r) j (ring_of_int r)
                        (\i:num. x) g) f`,
  REPEAT STRIP_TAC THEN STRIP_ASSUME_TAC TPC_J1_IDEAL THEN
  MP_TAC(ISPECL
   [`powser_ring integer_ring {0:num}`;
    `{p | p IN ring_carrier(powser_ring integer_ring {0:num}) /\
          p monomial_1 = &0}`;
    `g:(num->num)->int`] TPC_EVAL_HOM) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`] TPC_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `r:A ring`; `j:A->bool`; `ring_of_int (r:A ring)`;
    `{0:num}`;
    `\i:num. powser_extend (integer_ring,r) j (ring_of_int r)
                (\i:num. x:A) g`;
    `powser_extend (integer_ring,r) j (ring_of_int r) (\i:num. x:A) o
     powser_extend (integer_ring,powser_ring integer_ring {0})
       {p | p IN ring_carrier(powser_ring integer_ring {0:num}) /\
            p monomial_1 = &0}
       (ring_of_int (powser_ring integer_ring {0})) (\i:num. g)`;
    `f:(num->num)->int`] POWSER_EXTEND_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING; IN_SING;
               TPC_EVAL_IN_IDEAL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring integer_ring {0:num}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`powser_ring integer_ring {0:num}`;
    `{p | p IN ring_carrier(powser_ring integer_ring {0:num}) /\
          p monomial_1 = &0}`;
    `g:(num->num)->int`] TPC_EVAL_CONST) THEN
  MP_TAC(ISPECL
   [`powser_ring integer_ring {0:num}`;
    `{p | p IN ring_carrier(powser_ring integer_ring {0:num}) /\
          p monomial_1 = &0}`;
    `g:(num->num)->int`] TPC_EVAL_VAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`] TPC_EVAL_CONST) THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients in Z[[X]]: sums and differences coefficientwise, constant    *)
(* term of a product, X-coefficient of X q; a series without constant term  *)
(* is X q with q(0) its X-coefficient.                                       *)
(* ------------------------------------------------------------------------- *)

let TPC_COEFF_CLAUSES = prove
 (`(!p q m. ring_add (powser_ring integer_ring {0}) p q m = p m + q m) /\
   (!p q m. ring_sub (powser_ring integer_ring {0}) p q m = p m - q m) /\
   (!p m. ring_neg (powser_ring integer_ring {0}) p m = --(p m)) /\
   (!m. ring_0 (powser_ring integer_ring {0}) m = &0) /\
   (!m. ring_1 (powser_ring integer_ring {0}) m =
        if m = monomial_1 then &1 else &0) /\
   (!p q. p IN ring_carrier(powser_ring integer_ring {0}) /\
          q IN ring_carrier(powser_ring integer_ring {0})
          ==> ring_mul (powser_ring integer_ring {0}) p q monomial_1 =
              p monomial_1 * q monomial_1) /\
   (!q. q IN ring_carrier(powser_ring integer_ring {0})
        ==> ring_mul (powser_ring integer_ring {0})
              (poly_var integer_ring 0) q (monomial_var 0) =
            q monomial_1)`,
  SUBGOAL_THEN `monomial_div (monomial_var 0) (monomial_var (0:num)) =
                monomial_1` ASSUME_TAC THENL
   [REWRITE_TAC[monomial_div; monomial_1; SUB_REFL]; ALL_TAC] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  SIMP_TAC[POWSER_MUL_MONOMIAL_1; POWSER_VAR_MUL; MONOMIAL_DIVIDES_REFL] THEN
  ASM_REWRITE_TAC[poly_add; poly_sub; poly_neg; poly_0; poly_1; poly_const;
                  ring_sub; INTEGER_RING; COND_ID] THEN
  REWRITE_TAC[INT_ARITH `!x y:int. x + --y = x - y`]);;

let TPC_SHIFT = prove
 (`!p. p IN ring_carrier(powser_ring integer_ring {0}) /\ p monomial_1 = &0
       ==> ?q. q IN ring_carrier(powser_ring integer_ring {0}) /\
               q monomial_1 = p (monomial_var 0) /\
               p = ring_mul (powser_ring integer_ring {0})
                     (poly_var integer_ring 0) q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `{0:num}`; `p:(num->num)->int`]
    POWSER_DECOMPOSITION_VARS) THEN
  ASM_REWRITE_TAC[FINITE_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:num->(num->num)->int`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC))) THEN
  ASM_SIMP_TAC[RING_SUM_SING; RING_MUL; TPC_VAR] THEN
  REWRITE_TAC[GSYM TPC_RING_OF_INT; RING_OF_INT_0] THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL; TPC_VAR] THEN DISCH_TAC THEN
  EXISTS_TAC `(Q:num->(num->num)->int) 0` THEN
  ASM_SIMP_TAC[TPC_COEFF_CLAUSES]);;

let TPC_SHIFT_UNIT = prove
 (`!f. f IN ring_carrier(powser_ring integer_ring {0}) /\ f monomial_1 = &0 /\
       ring_unit integer_ring (f (monomial_var 0))
       ==> ?w. ring_unit (powser_ring integer_ring {0}) w /\
               w monomial_1 = f (monomial_var 0) /\
               f = ring_mul (powser_ring integer_ring {0})
                     (poly_var integer_ring 0) w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:(num->num)->int` TPC_SHIFT) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[RING_UNIT_POWSER_RING] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Composition in Z[[X]]: h |-> h(g) for g without constant term.            *)
(* ------------------------------------------------------------------------- *)

let TPC_COMPOSE = prove
 (`!g. g IN ring_carrier(powser_ring integer_ring {0}) /\ g monomial_1 = &0
       ==> ring_homomorphism(powser_ring integer_ring {0},
                             powser_ring integer_ring {0})
             (powser_extend (integer_ring,powser_ring integer_ring {0})
               {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                    p monomial_1 = &0}
               (ring_of_int (powser_ring integer_ring {0})) (\i:num. g)) /\
           powser_extend (integer_ring,powser_ring integer_ring {0})
             {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                  p monomial_1 = &0}
             (ring_of_int (powser_ring integer_ring {0})) (\i:num. g)
             (poly_var integer_ring 0) = g /\
           (!c. powser_extend (integer_ring,powser_ring integer_ring {0})
                  {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                       p monomial_1 = &0}
                  (ring_of_int (powser_ring integer_ring {0})) (\i:num. g)
                  (ring_of_int (powser_ring integer_ring {0}) c) =
                ring_of_int (powser_ring integer_ring {0}) c) /\
           (!h. h IN ring_carrier(powser_ring integer_ring {0})
                ==> powser_extend (integer_ring,powser_ring integer_ring {0})
                      {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                           p monomial_1 = &0}
                      (ring_of_int (powser_ring integer_ring {0}))
                      (\i:num. g) h
                    IN ring_carrier(powser_ring integer_ring {0}) /\
                    powser_extend (integer_ring,powser_ring integer_ring {0})
                      {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                           p monomial_1 = &0}
                      (ring_of_int (powser_ring integer_ring {0}))
                      (\i:num. g) h monomial_1 =
                    h monomial_1)`,
  GEN_TAC THEN STRIP_TAC THEN STRIP_ASSUME_TAC TPC_J1_IDEAL THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL
     [`powser_ring integer_ring {0:num}`;
      `{p | p IN ring_carrier(powser_ring integer_ring {0:num}) /\
            p monomial_1 = &0}`;
      `g:(num->num)->int`] th))
   [TPC_EVAL_HOM; TPC_EVAL_VAR; TPC_EVAL_CONST; TPC_EVAL_IN_CARRIER] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `h:(num->num)->int` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`powser_ring integer_ring {0:num}`;
    `{p | p IN ring_carrier(powser_ring integer_ring {0:num}) /\
          p monomial_1 = &0}`;
    `g:(num->num)->int`; `h:(num->num)->int`] TPC_EVAL_SUB_CONSTANT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[TPC_COEFF_CLAUSES; TPC_RING_OF_INT_COEFF; INT_SUB_0]);;

let TPC_COMPOSE_IN_J1 = prove
 (`!f g. f IN ring_carrier(powser_ring integer_ring {0}) /\
         f monomial_1 = &0 /\
         g IN ring_carrier(powser_ring integer_ring {0}) /\
         g monomial_1 = &0
         ==> powser_extend (integer_ring,powser_ring integer_ring {0})
               {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                    p monomial_1 = &0}
               (ring_of_int (powser_ring integer_ring {0})) (\i:num. g) f
             IN ring_carrier(powser_ring integer_ring {0}) /\
             powser_extend (integer_ring,powser_ring integer_ring {0})
               {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                    p monomial_1 = &0}
               (ring_of_int (powser_ring integer_ring {0})) (\i:num. g) f
               monomial_1 = &0`,
  SMT_TAC[TPC_COMPOSE]);;

let TPC_COMPOSE_X = prove
 (`!h. h IN ring_carrier(powser_ring integer_ring {0})
       ==> powser_extend (integer_ring,powser_ring integer_ring {0})
             {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                  p monomial_1 = &0}
             (ring_of_int (powser_ring integer_ring {0}))
             (\i:num. poly_var integer_ring 0) h = h`,
  REPEAT STRIP_TAC THEN STRIP_ASSUME_TAC TPC_J1_IDEAL THEN
  MP_TAC(ISPECL
   [`integer_ring`; `powser_ring integer_ring {0:num}`;
    `{p | p IN ring_carrier(powser_ring integer_ring {0:num}) /\
          p monomial_1 = &0}`;
    `ring_of_int (powser_ring integer_ring {0:num})`; `{0:num}`;
    `\i:num. poly_var integer_ring (0:num)`;
    `I:((num->num)->int)->((num->num)->int)`; `h:(num->num)->int`]
   POWSER_EXTEND_UNIQUE) THEN
  REWRITE_TAC[I_THM] THEN
  DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN MATCH_MP_TAC th) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING; IN_SING;
               RING_HOMOMORPHISM_I; TPC_RING_OF_INT; IN_ELIM_THM; TPC_VAR]);;

let TPC_COMPOSE_ASSOC = prove
 (`!f g h.
        f IN ring_carrier(powser_ring integer_ring {0}) /\ f monomial_1 = &0 /\
        g IN ring_carrier(powser_ring integer_ring {0}) /\ g monomial_1 = &0 /\
        h IN ring_carrier(powser_ring integer_ring {0})
        ==> powser_extend (integer_ring,powser_ring integer_ring {0})
              {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                   p monomial_1 = &0}
              (ring_of_int (powser_ring integer_ring {0})) (\i:num. f)
              (powser_extend (integer_ring,powser_ring integer_ring {0})
                {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                     p monomial_1 = &0}
                (ring_of_int (powser_ring integer_ring {0})) (\i:num. g) h) =
            powser_extend (integer_ring,powser_ring integer_ring {0})
              {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                   p monomial_1 = &0}
              (ring_of_int (powser_ring integer_ring {0}))
              (\i:num. powser_extend
                 (integer_ring,powser_ring integer_ring {0})
                 {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                      p monomial_1 = &0}
                 (ring_of_int (powser_ring integer_ring {0}))
                 (\i:num. f) g) h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TPC_EVAL_COMPOSE THEN
  ASM_REWRITE_TAC[TPC_J1_IDEAL; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* h |-> h(f) is onto Z[[X]] when f(0) = 0 and the X-coefficient of f is a  *)
(* unit: f = X w with w a unit, so f generates the ideal of series without  *)
(* constant term, and the surjection theorem POWSER_EXTEND_SURJECTIVE_GEN    *)
(* applies.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TPC_SURJECTIVE = prove
 (`!f. f IN ring_carrier(powser_ring integer_ring {0}) /\ f monomial_1 = &0 /\
       ring_unit integer_ring (f (monomial_var 0))
       ==> IMAGE (powser_extend (integer_ring,powser_ring integer_ring {0})
                   {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                        p monomial_1 = &0}
                   (ring_of_int (powser_ring integer_ring {0})) (\i:num. f))
                 (ring_carrier(powser_ring integer_ring {0})) =
           ring_carrier(powser_ring integer_ring {0})`,
  REPEAT STRIP_TAC THEN STRIP_ASSUME_TAC TPC_J1_IDEAL THEN
  MP_TAC(SPEC `f:(num->num)->int` TPC_SHIFT_UNIT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(num->num)->int` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  MATCH_MP_TAC POWSER_EXTEND_SURJECTIVE_GEN THEN
  EXISTS_TAC `{ring_0 integer_ring}` THEN
  ASM_REWRITE_TAC[RING_IDEAL_0; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  FINITE_SING; IN_SING; IMAGE_CLAUSES; SING_SUBSET;
                  FORALL_UNWIND_THM2] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ADICALLY_COMPLETE_NILPOTENT THEN EXISTS_TAC `1:num` THEN
    SIMP_TAC[RING_IDEAL_0; IDEAL_POW_1];
    REWRITE_TAC[IN_ELIM_THM; RING_OF_INT; TPC_RING_OF_INT_COEFF;
                INTEGER_RING];
    X_GEN_TAC `y:(num->num)->int` THEN DISCH_TAC THEN
    EXISTS_TAC `(y:(num->num)->int) monomial_1` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB; RING_OF_INT; INTEGER_RING; IN_UNIV;
                 TPC_COEFF_CLAUSES; TPC_RING_OF_INT_COEFF; INT_SUB_REFL];
    ASM_REWRITE_TAC[IN_ELIM_THM];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:(num->num)->int` THEN
    STRIP_TAC THEN MP_TAC(SPEC `p:(num->num)->int` TPC_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(num->num)->int` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`powser_ring integer_ring {0:num}`;
                   `poly_var integer_ring 0:(num->num)->int`;
                   `w:(num->num)->int`;
                   `ring_inv (powser_ring integer_ring {0:num}) w`;
                   `q:(num->num)->int`]
     (RING_RULE `!r x w v q:A. ring_mul r w v = ring_1 r
        ==> ring_mul r (ring_mul r x w) (ring_mul r v q) =
            ring_mul r x q`)) THEN
    ASM_SIMP_TAC[RING_MUL_RINV; RING_INV; RING_UNIT_IN_CARRIER; TPC_VAR] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET; RING_OF_INT; IN_UNION;
                      IN_SING];
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_UNIT_IN_CARRIER]]]);;

(* ------------------------------------------------------------------------- *)
(* The compositional inverse: g with g(f) = X by surjectivity; g(0) = 0, and *)
(* with g = X q and f = X w the X-coefficients of X = f q(f) give            *)
(* w(0) q(0) = 1, so the X-coefficient q(0) of g is a unit; then k with      *)
(* k(g) = X, and k = k(g(f)) = (k(g))(f) = f, so f(g) = X.                   *)
(* ------------------------------------------------------------------------- *)

let POWSER_COMPOSITIONAL_INVERSE = prove
 (`!f. f IN ring_carrier(powser_ring integer_ring {0}) /\ f monomial_1 = &0 /\
      ring_unit integer_ring (f (monomial_var 0))
      ==> ?g. g IN ring_carrier(powser_ring integer_ring {0}) /\
              g monomial_1 = &0 /\
              powser_extend (integer_ring,powser_ring integer_ring {0})
                {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                     p monomial_1 = &0}
                (ring_of_int (powser_ring integer_ring {0})) (\i:num. g) f =
              poly_var integer_ring 0 /\
              powser_extend (integer_ring,powser_ring integer_ring {0})
                {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                     p monomial_1 = &0}
                (ring_of_int (powser_ring integer_ring {0})) (\i:num. f) g =
              poly_var integer_ring 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:(num->num)->int` TPC_SURJECTIVE) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `poly_var integer_ring 0:(num->num)->int`) THEN
  REWRITE_TAC[TPC_VAR] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(num->num)->int`
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  MP_TAC(SPEC `f:(num->num)->int` TPC_COMPOSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c")))) THEN
  SUBGOAL_THEN `(g:(num->num)->int) monomial_1 = &0` ASSUME_TAC THENL
   [REMOVE_THEN "c" (MP_TAC o SPEC `g:(num->num)->int`) THEN
    ASM_REWRITE_TAC[TPC_VAR] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit integer_ring (g (monomial_var 0))` ASSUME_TAC THENL
   [MP_TAC(SPEC `f:(num->num)->int` TPC_SHIFT_UNIT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(num->num)->int` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
    MP_TAC(SPEC `g:(num->num)->int` TPC_SHIFT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(num->num)->int` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
    REMOVE_THEN "c" (MP_TAC o SPEC `q:(num->num)->int`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`powser_ring integer_ring {0:num}`; `powser_ring integer_ring {0:num}`;
      `powser_extend (integer_ring,powser_ring integer_ring {0})
         {p | p IN ring_carrier(powser_ring integer_ring {0:num}) /\
              p monomial_1 = &0}
         (ring_of_int (powser_ring integer_ring {0})) (\i:num. f)`]
     RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`poly_var integer_ring 0:(num->num)->int`; `q:(num->num)->int`]) THEN
    ASM_REWRITE_TAC[TPC_VAR] THEN
    ABBREV_TAC
     `e = powser_extend (integer_ring,powser_ring integer_ring {0})
            {p | p IN ring_carrier(powser_ring integer_ring {0:num}) /\
                 p monomial_1 = &0}
            (ring_of_int (powser_ring integer_ring {0})) (\i:num. f) q` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> rand(concl th) = `f:(num->num)->int`)) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; TPC_VAR] THEN
    DISCH_THEN(MP_TAC o C AP_THM `monomial_var 0:num->num`) THEN
    ASM_SIMP_TAC[TPC_COEFF_CLAUSES; RING_MUL; RING_UNIT_IN_CARRIER;
                 TPC_VAR] THEN
    REWRITE_TAC[ring_unit; INTEGER_RING; IN_UNIV] THEN
    MESON_TAC[INT_MUL_SYM];
    ALL_TAC] THEN
  MP_TAC(SPEC `g:(num->num)->int` TPC_SURJECTIVE) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `poly_var integer_ring 0:(num->num)->int`) THEN
  REWRITE_TAC[TPC_VAR] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(num->num)->int`
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `k:(num->num)->int = f` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL [`f:(num->num)->int`; `g:(num->num)->int`;
                  `k:(num->num)->int`] TPC_COMPOSE_ASSOC) THEN
    ASM_SIMP_TAC[TPC_COMPOSE_X] THEN MESON_TAC[];
    EXISTS_TAC `g:(num->num)->int` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* c4, Delta and the Tate parameter series.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* c4 and Delta of y^2 + xy = x^3 + a4 x + a6 over any ring.                 *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_FORM_C4_DISC = prove
 (`!(R:A ring) a4 a6.
        a4 IN ring_carrier R /\ a6 IN ring_carrier R
        ==> ec_c4(R,ring_1 R,ring_0 R,ring_0 R,a4,a6) =
            ring_sub R (ring_1 R) (ring_mul R (ring_of_int R (&48)) a4) /\
            ec_disc(R,ring_1 R,ring_0 R,ring_0 R,a4,a6) =
            ring_sub R
             (ring_sub R
               (ring_add R (ring_sub R (ring_pow R a4 2) a6)
                 (ring_mul R (ring_of_int R (&72)) (ring_mul R a4 a6)))
               (ring_mul R (ring_of_int R (&64)) (ring_pow R a4 3)))
             (ring_mul R (ring_of_int R (&432)) (ring_pow R a6 2))`,
  REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* One-variable series: no constant term means X times a series, and the     *)
(* first two coefficients of X q.                                            *)
(* ------------------------------------------------------------------------- *)

let TPD_POWSER_SHIFT = prove
 (`!(r:A ring) (v:V) p.
        p IN ring_carrier(powser_ring r {v}) /\ p monomial_1 = ring_0 r
        ==> ?q. q IN ring_carrier(powser_ring r {v}) /\
                p = ring_mul (powser_ring r {v}) (poly_var r v) q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries r (p:(V->num)->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r {v:V})` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `v:V`] RING_KERNEL_POWSER_EVALUATE_AT_0_SING) THEN
  SIMP_TAC[IDEAL_GENERATED_SING; POWSER_VAR; IN_SING] THEN
  REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `p:(V->num)->A`) THEN
  ASM_SIMP_TAC[POWSER_EVALUATE_AT_0; ring_divides]);;

let TPD_VAR_MUL_COEFFS = prove
 (`!(r:A ring) (v:V) q.
        q IN ring_carrier(powser_ring r {v})
        ==> ring_mul (powser_ring r {v}) (poly_var r v) q monomial_1 =
            ring_0 r /\
            ring_mul (powser_ring r {v}) (poly_var r v) q (monomial_var v) =
            q monomial_1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[POWSER_RING; IN_ELIM_THM] THEN
  SIMP_TAC[POWSER_VAR_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[MONOMIAL_VAR_DIVIDES; MONOMIAL_VARS_1; NOT_IN_EMPTY] THEN
  REWRITE_TAC[MONOMIAL_VARS_VAR; IN_SING] THEN
  AP_TERM_TAC THEN MONOMIAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Delta at a4 = x a, a6 = x b is x (x e - b), in any ring.                  *)
(* ------------------------------------------------------------------------- *)

let TPD_DISC_FACTOR = prove
 (`!(R:A ring) x a b.
        x IN ring_carrier R /\ a IN ring_carrier R /\ b IN ring_carrier R
        ==> ?e. e IN ring_carrier R /\
                ring_sub R
                 (ring_sub R
                   (ring_add R
                     (ring_sub R (ring_pow R (ring_mul R x a) 2)
                                 (ring_mul R x b))
                     (ring_mul R (ring_of_int R (&72))
                       (ring_mul R (ring_mul R x a) (ring_mul R x b))))
                   (ring_mul R (ring_of_int R (&64))
                     (ring_pow R (ring_mul R x a) 3)))
                 (ring_mul R (ring_of_int R (&432))
                   (ring_pow R (ring_mul R x b) 2)) =
                ring_mul R x (ring_sub R (ring_mul R x e) b)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `ring_sub R
     (ring_sub R
       (ring_add R (ring_pow R a 2)
         (ring_mul R (ring_of_int R (&72)) (ring_mul R a b)))
       (ring_mul R (ring_of_int R (&64)) (ring_mul R x (ring_pow R a 3))))
     (ring_mul R (ring_of_int R (&432)) (ring_pow R b 2)):A` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Tate-curve series: c4 has constant term 1, Delta = X w with w(0) = 1. *)
(* ------------------------------------------------------------------------- *)

let TPD_TATE_FACTS = prove
 (`!A4 A6.
        A4 IN ring_carrier(powser_ring integer_ring {0}) /\
        A4 monomial_1 = &0 /\
        A6 IN ring_carrier(powser_ring integer_ring {0}) /\
        A6 monomial_1 = &0 /\ A6 (monomial_var 0) = --(&1)
        ==> ec_c4(powser_ring integer_ring {0},
                  ring_1(powser_ring integer_ring {0}),
                  ring_0(powser_ring integer_ring {0}),
                  ring_0(powser_ring integer_ring {0}),A4,A6) IN
            ring_carrier(powser_ring integer_ring {0}) /\
            ec_c4(powser_ring integer_ring {0},
                  ring_1(powser_ring integer_ring {0}),
                  ring_0(powser_ring integer_ring {0}),
                  ring_0(powser_ring integer_ring {0}),A4,A6) monomial_1 =
            &1 /\
            ?w. w IN ring_carrier(powser_ring integer_ring {0}) /\
                w monomial_1 = &1 /\
                ec_disc(powser_ring integer_ring {0},
                        ring_1(powser_ring integer_ring {0}),
                        ring_0(powser_ring integer_ring {0}),
                        ring_0(powser_ring integer_ring {0}),A4,A6) =
                ring_mul (powser_ring integer_ring {0})
                  (poly_var integer_ring 0) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EC_TATE_FORM_C4_DISC] THEN
  MP_TAC(ISPECL [`integer_ring`; `0`; `A4:(num->num)->int`]
    TPD_POWSER_SHIFT) THEN
  ASM_REWRITE_TAC[INTEGER_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->num)->int`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`integer_ring`; `0`; `A6:(num->num)->int`]
    TPD_POWSER_SHIFT) THEN
  ASM_REWRITE_TAC[INTEGER_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->num)->int`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`integer_ring`; `0`; `b:(num->num)->int`]
    TPD_VAR_MUL_COEFFS) THEN
  ASM_REWRITE_TAC[INTEGER_RING] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `poly_var integer_ring 0 IN ring_carrier(powser_ring integer_ring {0})`
  ASSUME_TAC THENL [REWRITE_TAC[POWSER_VAR; IN_SING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring integer_ring {0}`; `poly_var integer_ring 0`;
                 `a:(num->num)->int`; `b:(num->num)->int`]
    TPD_DISC_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(num->num)->int`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    ASM_SIMP_TAC[SVW_MONOMIAL_1_CLAUSES; RING_1; RING_MUL; RING_OF_INT;
                 POLY_VAR_MONOMIAL_1] THEN
    REWRITE_TAC[ring_sub; INTEGER_RING] THEN INT_ARITH_TAC;
    EXISTS_TAC
     `ring_sub (powser_ring integer_ring {0})
       (ring_mul (powser_ring integer_ring {0}) (poly_var integer_ring 0) e)
       b` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SVW_MONOMIAL_1_CLAUSES; RING_MUL; POLY_VAR_MONOMIAL_1] THEN
    REWRITE_TAC[ring_sub; INTEGER_RING] THEN INT_ARITH_TAC]);;

let TATE_DISC_SERIES = prove
 (`!A4 A6 c4 dd.
        A4 IN ring_carrier(powser_ring integer_ring {0}) /\
        A4 monomial_1 = &0 /\
        A6 IN ring_carrier(powser_ring integer_ring {0}) /\
        A6 monomial_1 = &0 /\ A6 (monomial_var 0) = --(&1) /\
        ec_c4(powser_ring integer_ring {0},
              ring_1(powser_ring integer_ring {0}),
              ring_0(powser_ring integer_ring {0}),
              ring_0(powser_ring integer_ring {0}),A4,A6) = c4 /\
        ec_disc(powser_ring integer_ring {0},
                ring_1(powser_ring integer_ring {0}),
                ring_0(powser_ring integer_ring {0}),
                ring_0(powser_ring integer_ring {0}),A4,A6) = dd
        ==> ring_unit (powser_ring integer_ring {0}) c4 /\
            ?w. ring_unit (powser_ring integer_ring {0}) w /\
                w monomial_1 = &1 /\
                dd = ring_mul (powser_ring integer_ring {0})
                       (poly_var integer_ring 0) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A4:(num->num)->int`; `A6:(num->num)->int`]
    TPD_TATE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `w:(num->num)->int` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[RING_UNIT_POWSER_RING; INTEGER_RING_UNIT] THEN
  EXISTS_TAC `w:(num->num)->int` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The x-series xq = Delta / c4^3 and its compositional inverse.             *)
(* ------------------------------------------------------------------------- *)

let TPD_XQ_GEN = prove
 (`!c4 w.
        c4 IN ring_carrier(powser_ring integer_ring {0}) /\
        c4 monomial_1 = &1 /\
        w IN ring_carrier(powser_ring integer_ring {0}) /\
        w monomial_1 = &1
        ==> ring_mul (powser_ring integer_ring {0})
             (ring_mul (powser_ring integer_ring {0})
               (poly_var integer_ring 0) w)
             (ring_inv (powser_ring integer_ring {0})
               (ring_pow (powser_ring integer_ring {0}) c4 3)) IN
            ring_carrier(powser_ring integer_ring {0}) /\
            ring_mul (powser_ring integer_ring {0})
             (ring_mul (powser_ring integer_ring {0})
               (poly_var integer_ring 0) w)
             (ring_inv (powser_ring integer_ring {0})
               (ring_pow (powser_ring integer_ring {0}) c4 3))
             monomial_1 = &0 /\
            ring_mul (powser_ring integer_ring {0})
             (ring_mul (powser_ring integer_ring {0})
               (poly_var integer_ring 0) w)
             (ring_inv (powser_ring integer_ring {0})
               (ring_pow (powser_ring integer_ring {0}) c4 3))
             (monomial_var 0) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `c = ring_pow (powser_ring integer_ring {0}) c4 3` THEN
  SUBGOAL_THEN `c IN ring_carrier(powser_ring integer_ring {0}) /\
                c monomial_1 = &1 /\
                ring_unit (powser_ring integer_ring {0}) c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[RING_POW; SVW_MONOMIAL_1_CLAUSES; RING_UNIT_POWSER_RING] THEN
    REWRITE_TAC[INTEGER_RING_POW; INT_POW_ONE; INTEGER_RING_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (powser_ring integer_ring {0}) c IN
    ring_carrier(powser_ring integer_ring {0}) /\
    ring_inv (powser_ring integer_ring {0}) c monomial_1 = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_INV
     (ISPECL [`integer_ring`; `{0:num}`] SVW_CONST_HOM)) THEN
    DISCH_THEN(MP_TAC o SPEC `c:(num->num)->int`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REWRITE_RULE[INTEGER_RING] (ISPEC `integer_ring` RING_INV_1)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var integer_ring 0 IN ring_carrier(powser_ring integer_ring {0})`
  ASSUME_TAC THENL [REWRITE_TAC[POWSER_VAR; IN_SING]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL; RING_INV] THEN
  ASM_SIMP_TAC[TPD_VAR_MUL_COEFFS; RING_MUL; RING_INV;
               SVW_MONOMIAL_1_CLAUSES] THEN
  REWRITE_TAC[INTEGER_RING] THEN INT_ARITH_TAC);;

let TATE_PARAMETER_SERIES = prove
 (`!A4 A6 xq.
        A4 IN ring_carrier(powser_ring integer_ring {0}) /\
        A4 monomial_1 = &0 /\
        A6 IN ring_carrier(powser_ring integer_ring {0}) /\
        A6 monomial_1 = &0 /\ A6 (monomial_var 0) = --(&1) /\
        ring_mul (powser_ring integer_ring {0})
          (ec_disc(powser_ring integer_ring {0},
                   ring_1(powser_ring integer_ring {0}),
                   ring_0(powser_ring integer_ring {0}),
                   ring_0(powser_ring integer_ring {0}),A4,A6))
          (ring_inv (powser_ring integer_ring {0})
            (ring_pow (powser_ring integer_ring {0})
              (ec_c4(powser_ring integer_ring {0},
                     ring_1(powser_ring integer_ring {0}),
                     ring_0(powser_ring integer_ring {0}),
                     ring_0(powser_ring integer_ring {0}),A4,A6)) 3)) = xq
        ==> xq IN ring_carrier(powser_ring integer_ring {0}) /\
            xq monomial_1 = &0 /\ xq (monomial_var 0) = &1 /\
            ?g. g IN ring_carrier(powser_ring integer_ring {0}) /\
                g monomial_1 = &0 /\
                powser_extend (integer_ring,powser_ring integer_ring {0})
                  {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                       p monomial_1 = &0}
                  (ring_of_int (powser_ring integer_ring {0})) (\i:num. g) xq =
                poly_var integer_ring 0 /\
                powser_extend (integer_ring,powser_ring integer_ring {0})
                  {p | p IN ring_carrier(powser_ring integer_ring {0}) /\
                       p monomial_1 = &0}
                  (ring_of_int (powser_ring integer_ring {0})) (\i:num. xq) g =
                poly_var integer_ring 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`A4:(num->num)->int`; `A6:(num->num)->int`]
    TPD_TATE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `w:(num->num)->int` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b /\ c) /\ (a /\ b /\ c ==> d) ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TPD_XQ_GEN THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC POWSER_COMPOSITIONAL_INVERSE THEN
    ASM_REWRITE_TAC[INTEGER_RING_UNIT]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectatepar_iface;;
type_invention_error := ellport_ectatepar_tie;;
