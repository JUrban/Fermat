(* ========================================================================= *)
(* Modularity lifting, the automorphic side: the Hecke ring, its points and  *)
(* its representation at a level N, in the letters of the R = T theorems     *)
(* (second file; the first is FLT/ml_aut_t1.ml).                             *)
(*                                                                           *)
(* Notation as in the first file: HA = gamma0_hecke_algebra N sp, Th =       *)
(* hecke_local_algebra O HA k pl theta, hT = hecke_local_structure .., pT =  *)
(* hecke_local_residue .., and the family mlt1_ttl N sp of the T_p.          *)
(*                                                                           *)
(* PART 1. The representation. The datum theorems state                      *)
(* "unramified outside N p" and "unipotent at the primes exactly dividing    *)
(* N"; the R = T theorems ask "unramified outside Smin and the inserted      *)
(* primes" and "unipotent at the primes of Smin other than p".               *)
(*   MLT1B_UNRAMIFIED_FORM, _TOP, MLT1B_UNIPOTENT_FORM   the passages, for   *)
(*        any representation over any ring;                                  *)
(*   ML_T1_RHO_STRICT    the strict datum theorem at HA (derived             *)
(*        rule mlt1b_datum_instance, as ML_T1_RHO in the first file);        *)
(*   MLT1B_RHO_LETTERS_FLAT, _STRICT, _ORD_TOP   one representation rT with  *)
(*        the six clauses of the R = T theorems (adic, unramified, reduces   *)
(*        to rbar, cyclotomic determinant, the clause at the residue         *)
(*        characteristic, unipotent) and the two clauses "the traces of the  *)
(*        Frobenius elements outside sp generate Th" (derived rule mlt1b_    *)
(*        rho_letters from the datum instance and MLT1_RHO_TRACES_GENERATE). *)
(*                                                                           *)
(* PART 2. The points.                                                       *)
(*   MLT1B_KERNEL_INCOMPARABLE, MLT1B_CONGRUENCE_OF_POINTS   two general     *)
(*        lemmas: for a ring integral over a domain O with an O-point piT    *)
(*        and finitely many jointly injective homomorphisms into domains,    *)
(*        piT (Ann (ker piT)) is not 0;                                      *)
(*   MLT1B_POINT_CLAUSES   a point piT : Th -> O over O whose character      *)
(*        reduces to theta has residue pT and the congruence clause (Th is   *)
(*        reduced: the jointly injective points);                            *)
(*   MLT1B_POINT_EIGENFORM, MLT1B_POINT_NEWFORM   the eigenform and the      *)
(*        newform of a point of Th in a domain of characteristic 0;          *)
(*   MLT1B_POINT_OF_EIGENFORM   an eigenform of a level dividing N whose     *)
(*        system reduces to theta gives a point with the four clauses.       *)
(*                                                                           *)
(* No new constant. The statements made by the derived rules are computed    *)
(* from the theorems they instantiate. The file pins the numeral priorities  *)
(* after its needs lines and restores the interface of the parser at its     *)
(* end.                                                                      *)
(*                                                                           *)
(* Loading: the needs lines below, in this order: the first file (ML_T1_RHO, *)
(* ML_T1_POINTS, MLT1_RHO_TRACES_GENERATE, MLT1_HA_GENERATED); the strict    *)
(* datum theorem (HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_LOCAL_         *)
(* CONDITIONS); the points of the Hecke algebra (ML_PT_FORM, MLPT_POINT_     *)
(* NEWFORM, MLPT_POINT_OF_NEWFORM).                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 15 theorems of this file are kept.  *)

(* Loading. These files do not pin their numeral priorities. The
   needs lines below stand in an order, and with calls of prioritize_<type>
   between them, such that a fresh load of this file reads every file of its
   closure under the priorities of a fresh load of the needs line that
   brings it (where that load has not yet met the complex numbers: the same
   order with complex last). Three lines are for theorems or constants cited
   in the text (named at the line); one line, marked "order", names a file
   of the closure of a later line and is there for this order only. *)

let ml_aut_t1b_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_T1_RHO, ML_T1_POINTS, MLT1_RHO_TRACES_GENERATE, MLT1_HA_GENERATED *)
needs "FLT/ml_aut_t1.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_LOCAL_CONDITIONS *)
needs "FLT/datumstrictcond.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_point.ml *)
needs "FLT/coheigenclass.ml";;
(* priorities for the next line: real, num, complex, int *)
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* ML_PT_FORM, MLPT_POINT_NEWFORM, MLPT_POINT_OF_NEWFORM *)
needs "FLT/ml_aut_point.ml";;
type_invention_error := true;;

let ml_aut_t1b_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* PART 1. The representation over the Hecke ring in the letters of the      *)
(* R = T theorems.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The datum theorems state "unramified at the primes not dividing N p" and  *)
(* "unipotent on inertia at the primes exactly dividing N, other than p";    *)
(* the R = T theorems ask "unramified at the primes outside Smin and outside *)
(* the inserted primes qi j (ix <= j < ni)" and "unipotent at the primes of  *)
(* Smin other than p". The passage, for any representation over any ring.    *)
(* ------------------------------------------------------------------------- *)

let MLT1B_UNRAMIFIED_FORM = prove
 (`!(qb:Q ring) (a:T ring) (rT:(Q->Q)->T^2^2) N p (Smin:num->bool) ix ni
    (qi:num->num).
     (!q. prime q /\ ~(q divides N) /\ ~(q = p)
          ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                (general_linear_group a) rT q) /\
     p IN Smin /\
     (!q. prime q /\ q divides N
          ==> q IN Smin \/ ?j. ix <= j /\ j < ni /\ q = qi j)
     ==> !q. prime q /\ ~(q IN Smin) /\
             (!j. ix <= j /\ j < ni ==> ~(q = qi j))
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group a) rT q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]);;

let MLT1B_UNIPOTENT_FORM = prove
 (`!(qb:Q ring) (a:T ring) (rT:(Q->Q)->T^2^2) N p (Smin:num->bool).
     (!q. prime q /\ q divides N /\ ~(q EXP 2 divides N) /\ ~(q = p)
          ==> galois_rep_unipotent_on_inertia_at
                (subfield_generated qb {},qb) I a rT q) /\
     (!q. q IN Smin /\ ~(q = p)
          ==> prime q /\ q divides N /\ ~(q EXP 2 divides N))
     ==> !q. q IN Smin /\ ~(q = p)
             ==> galois_rep_unipotent_on_inertia_at
                   (subfield_generated qb {},qb) I a rT q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The instance of a datum theorem at the Hecke algebra HA =                 *)
(* gamma0_hecke_algebra N sp, M = N, the set of primes sp and the family     *)
(* Ttl = mlt1_ttl N sp, with the antecedents on the Hecke algebra            *)
(* discharged (finite Z-basis, reducedness, the values of the family in the  *)
(* algebra, the density of Frobenius elements): a derived rule, so that the  *)
(* statement is the theorem's text at the instance. ML_T1_RHO_STRICT is the  *)
(* strict form (the level divisible by the residue characteristic exactly    *)
(* once, the residual representation not flat there):                        *)
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_LOCAL_CONDITIONS.             *)
(* ------------------------------------------------------------------------- *)

let mlt1b_datum_instance =
  let has s tm = can (find_term (fun t ->
    is_const t && fst(dest_const t) = s)) tm in
  fun th ->
    let th1 = INST_TYPE [`:(complex->complex)->complex->complex`,`:A`] th in
    let avs,_ = strip_forall(concl th1) in
    let sub = ["HA",`gamma0_hecke_algebra N sp`; "Ttl",`mlt1_ttl N sp`;
               "M",`N:num`; "S",`sp:num->bool`] in
    let tms = map (fun v -> try assoc (fst(dest_var v)) sub
                            with Failure _ -> v) avs in
    let th2 = SPECL tms th1 in
    let ant,con = dest_imp(concl th2) in
    let ttlc =
      `!p. mlt1_ttl N sp p IN ring_carrier(gamma0_hecke_algebra N sp)` in
    let dropped c = has "frobenius_density" c || has "free_basis" c ||
                    has "ring_nilpotent" c || aconv c ttlc in
    let keep = filter (not o dropped) (conjuncts ant) in
    let gone = ["HA"; "Ttl"; "M"; "S"; "mb"; "w"] in
    let vars = [`N:num`; `sp:num->bool`] @
               filter (fun v -> not(mem (fst(dest_var v)) gone)) avs in
    let th3 = GENL (filter (fun v -> mem (fst(dest_var v)) ["mb"; "w"]) avs)
                   th2 in
    prove
     (list_mk_forall(vars,mk_imp(list_mk_conj keep,con)),
      REPEAT GEN_TAC THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      SUBGOAL_THEN `~(N:num = 0)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(lam EXP 2 divides (N:num))` THEN
        ASM_REWRITE_TAC[DIVIDES_0];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?n w. free_basis (integer_ring,gamma0_hecke_algebra N sp)
                (ring_of_int (gamma0_hecke_algebra N sp)) n w`
       (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
         `w:num->(complex->complex)->complex->complex` ASSUME_TAC))
      THENL
       [MP_TAC(SPECL [`N:num`; `sp:num->bool`]
          GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN
         `b:((complex->complex)->complex->complex)->bool`
         STRIP_ASSUME_TAC) THEN
        EXISTS_TAC
         `CARD (b:((complex->complex)->complex->complex)->bool)` THEN
        MATCH_MP_TAC FREE_BASIS_MODULE_BASIS THEN
        REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC th3 THEN
      MAP_EVERY EXISTS_TAC
       [`n:num`; `w:num->(complex->complex)->complex->complex`] THEN
      REPEAT CONJ_TAC THEN
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        GEN_TAC THEN MATCH_MP_TAC MLT1_TTL_CARRIER THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ring_nilpotent] THEN GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)) THEN
        MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_REDUCED THEN
        EXISTS_TAC `e:num` THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        GEN_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ML_T1_RHO_STRICT = mlt1b_datum_instance
  HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_STRICT_LOCAL_CONDITIONS;;
(* ========================================================================= *)
(* PART 2. The points of the Hecke ring: the clauses of the R = T theorems   *)
(* (the point, its residue, the congruence clause) and the eigenforms.       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two general lemmas.                                                       *)
(* Let tr be integral over O through hT and piT an O-point of tr (piT o hT   *)
(* = identity), O a domain. (1) A homomorphism chi of tr into a domain       *)
(* whose kernel lies in the kernel of piT has the same kernel                *)
(* (incomparability). (2) If finitely many homomorphisms into domains are    *)
(* jointly injective, some element outside the kernel of piT kills that      *)
(* kernel: piT (Ann (ker piT)) is not 0.                                     *)
(* ------------------------------------------------------------------------- *)

let MLT1B_KERNEL_INCOMPARABLE = prove
 (`!(O:B ring) (tr:T ring) (hT:B->T) (piT:T->B) (ad:D ring) (chi:T->D).
     integral_extension (O,tr) hT /\ integral_domain O /\
     integral_domain ad /\
     ring_homomorphism (tr,O) piT /\ ring_homomorphism (tr,ad) chi /\
     (!c. c IN ring_carrier O ==> piT (hT c) = c) /\
     (!a. a IN ring_carrier tr /\ chi a = ring_0 ad ==> piT a = ring_0 O)
     ==> !b. b IN ring_carrier tr /\ piT b = ring_0 O ==> chi b = ring_0 ad`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`O:B ring`; `tr:T ring`; `hT:B->T`;
                 `ring_kernel (tr:T ring,ad:D ring) chi`;
                 `ring_kernel (tr:T ring,O:B ring) piT`]
    INTEGRAL_EXTENSION_INCOMPARABILITY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[ring_kernel; SUBSET; EXTENSION; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `c:B` THEN
    ASM_CASES_TAC `(c:B) IN ring_carrier O` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(hT:B->T) c IN ring_carrier tr` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN EQ_TAC THENL
     [DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      DISCH_TAC THEN ASM_MESON_TAC[]];
    REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `b:T` THEN STRIP_TAC THEN ASM_MESON_TAC[]]);;

let MLT1B_CONGRUENCE_OF_POINTS = prove
 (`!(O:B ring) (tr:T ring) (hT:B->T) (piT:T->B) n (ad:num->D ring)
    (chi:num->T->D).
     integral_extension (O,tr) hT /\ integral_domain O /\
     ring_homomorphism (tr,O) piT /\
     (!c. c IN ring_carrier O ==> piT (hT c) = c) /\
     (!i. i < n ==> integral_domain (ad i) /\
                    ring_homomorphism (tr,ad i) (chi i)) /\
     (!x. x IN ring_carrier tr /\ (!i. i < n ==> chi i x = ring_0 (ad i))
          ==> x = ring_0 tr)
     ==> ~(IMAGE piT
            {a | a IN ring_carrier tr /\
                 (!b. b IN ring_kernel (tr,O) piT
                      ==> ring_mul tr a b = ring_0 tr)} =
           {ring_0 O})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pts") (LABEL_TAC "inj")))))) THEN
  SUBGOAL_THEN
   `!m. m <= n
        ==> ?a. a IN ring_carrier tr /\ ~((piT:T->B) a = ring_0 O) /\
                !i. i < m
                    ==> (chi:num->T->D) i a = ring_0 (ad i) \/
                        !b. b IN ring_carrier tr /\ piT b = ring_0 O
                            ==> chi i b = ring_0 (ad i)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `ring_1 tr:T` THEN
      REWRITE_TAC[RING_1; LT] THEN
      MP_TAC(ISPECL [`tr:T ring`; `O:B ring`; `piT:T->B`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_NONTRIVIAL];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(m:num) <= n /\ m < n` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `SUC m <= n` THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:T` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")))) THEN
    USE_THEN "pts" (MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_CASES_TAC
     `?a'. a' IN ring_carrier tr /\
           (chi:num->T->D) m a' = ring_0 (ad m) /\
           ~((piT:T->B) a' = ring_0 O)`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `a':T` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul tr a a':T` THEN ASM_SIMP_TAC[RING_MUL] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                      RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_MUL_RZERO;
                      RING_HOMOMORPHISM_IN_CARRIER];
        USE_THEN "pts" (MP_TAC o SPEC `i:num`) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `m:num` THEN
          ASM_REWRITE_TAC[];
          STRIP_TAC] THEN
        USE_THEN "ih" (MP_TAC o SPEC `i:num`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        STRIP_TAC THENL
         [DISJ1_TAC THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_MUL_LZERO;
                        RING_HOMOMORPHISM_IN_CARRIER];
          DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
      EXISTS_TAC `a:T` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
        MP_TAC(ISPECL
         [`O:B ring`; `tr:T ring`; `hT:B->T`; `piT:T->B`;
          `(ad:num->D ring) m`; `(chi:num->T->D) m`]
         MLT1B_KERNEL_INCOMPARABLE) THEN
        ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `a2:T` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `a2:T` o
          GEN_REWRITE_RULE I [NOT_EXISTS_THM] o
          check (fun th -> is_neg(concl th) && is_exists(rand(concl th)))) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:T` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "all")))) THEN
  MATCH_MP_TAC(SET_RULE `!x:B. x IN s /\ ~(x = z) ==> ~(s = {z})`) THEN
  EXISTS_TAC `(piT:T->B) a` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  REWRITE_TAC[IN_ELIM_THM; ring_kernel] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:T` THEN STRIP_TAC THEN
  USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "pts" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "all" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_MUL_LZERO; RING_MUL_RZERO;
                RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke algebra has a finite Z-basis and is reduced (the two            *)
(* antecedents of the theorems on hecke_local_algebra).                      *)
(* ------------------------------------------------------------------------- *)

let MLT1B_HA_BASIS_REDUCED = prove
 (`!N sp. ~(N = 0) /\ (!q. prime q /\ q divides N ==> q IN sp)
          ==> ?m w. free_basis (integer_ring,gamma0_hecke_algebra N sp)
                      (ring_of_int (gamma0_hecke_algebra N sp)) m w /\
                    (!x. ring_nilpotent (gamma0_hecke_algebra N sp) x
                         ==> x = ring_0 (gamma0_hecke_algebra N sp))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `sp:num->bool`]
    GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `b:((complex->complex)->complex->complex)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CARD (b:((complex->complex)->complex->complex)->bool)` THEN
  MP_TAC(ISPECL
   [`integer_ring`; `gamma0_hecke_algebra N sp`;
    `ring_of_int (gamma0_hecke_algebra N sp)`;
    `b:((complex->complex)->complex->complex)->bool`]
   FREE_BASIS_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ring_nilpotent] THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_REDUCED THEN EXISTS_TAC `e:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The clauses of the R = T theorems for a point piT : Th -> O over O whose  *)
(* character on the Hecke algebra reduces to theta: the residue of piT is    *)
(* the residue map of Th, and piT (Ann (ker piT)) is not 0 (Th is reduced    *)
(* and finite over O: the jointly injective points).                         *)
(* ------------------------------------------------------------------------- *)

let MLT1B_POINT_CLAUSES = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
    (theta:((complex->complex)->complex->complex)->K) piT.
     ~(N = 0) /\ (!q. prime q /\ q divides N ==> q IN sp) /\
     DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
     adically_complete O (ring_kernel (O,k) pl) /\
     FINITE(ring_carrier k) /\
     ring_homomorphism (gamma0_hecke_algebra N sp,k) theta /\
     ring_homomorphism
      (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta,O) piT /\
     (!c. c IN ring_carrier O
          ==> piT(hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
                   theta c) = c) /\
     (!t. t IN ring_carrier(gamma0_hecke_algebra N sp)
          ==> pl(piT(hecke_local_projection O (gamma0_hecke_algebra N sp) k
                      pl theta t)) = theta t)
     ==> (!t. t IN ring_carrier
                    (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
                      theta)
              ==> pl(piT t) =
                  hecke_local_residue O (gamma0_hecke_algebra N sp) k pl
                   theta t) /\
         ~(IMAGE piT
            {a | a IN ring_carrier
                       (hecke_local_algebra O (gamma0_hecke_algebra N sp) k
                         pl theta) /\
                 (!b. b IN ring_kernel
                            (hecke_local_algebra O
                              (gamma0_hecke_algebra N sp) k pl theta,O) piT
                      ==> ring_mul
                           (hecke_local_algebra O
                             (gamma0_hecke_algebra N sp) k pl theta) a b =
                          ring_0
                           (hecke_local_algebra O
                             (gamma0_hecke_algebra N sp) k pl theta))} =
           {ring_0 O})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "hpi" o check (fun th ->
    try fst(dest_var(rand(concl th))) = "piT" with Failure _ -> false)) THEN
  SUBGOAL_THEN `noetherian_ring (O:R ring) /\ integral_domain O`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (O:R ring)` THEN
    SIMP_TAC[DVR; PID_IMP_NOETHERIAN_RING; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (O,k) (pl:R->K)` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (O:R ring,k:K ring) pl` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`] MLT1B_HA_BASIS_REDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
   `w:num->(complex->complex)->complex->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`O:R ring`; `gamma0_hecke_algebra N sp`; `k:K ring`; `pl:R->K`;
    `theta:((complex->complex)->complex->complex)->K`]
   HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY (fun (s,th) -> LABEL_TAC s th) o
    zip ["s1"; "s2"; "s3"; "s4"; "s5"; "s6"; "s7"; "s8"] o CONJUNCTS) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
      `theta:((complex->complex)->complex->complex)->K`]
     (INST_TYPE [`:K`,`:L`] ML_T1_POINTS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "hpi" (fun hp ->
      MP_TAC(ISPECL
       [`k:K ring`;
        mk_icomb(mk_icomb(`(o):(B->C)->(A->B)->A->C`,`pl:R->K`),
                 rand(concl hp));
        `hecke_local_residue (O:R ring) (gamma0_hecke_algebra N sp)
           (k:K ring) pl theta`]
       (CONJUNCT1(CONJUNCT2 th))))) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `O:R ring` THEN ASM_REWRITE_TAC[];
      USE_THEN "s1" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
      X_GEN_TAC `c:R` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `gamma0_hecke_algebra N sp`; `k:K ring`; `pl:R->K`;
    `theta:((complex->complex)->complex->complex)->K`; `m:num`;
    `w:num->(complex->complex)->complex->complex`]
   HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "per") (LABEL_TAC "jinj")))))) THEN
  USE_THEN "jinj" (MATCH_MP_TAC o REWRITE_RULE[ETA_AX] o MATCH_MP
   (ONCE_REWRITE_RULE[TAUT
     `a /\ b /\ c /\ d /\ e /\ f ==> h <=> f ==> a /\ b /\ c /\ d /\ e ==> h`]
    MLT1B_CONGRUENCE_OF_POINTS)) THEN
  EXISTS_TAC
   `hecke_local_structure (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring)
      pl theta` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION THEN
    ASM_REWRITE_TAC[finite_algebra; algebra_module] THEN
    USE_THEN "s6" MP_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MATCH_ACCEPT_TAC MODULE_BASIS_IMP_FINITELY_GENERATED;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "per" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(rator(concl th))) = "DVR" &&
          not(is_var(rand(concl th)))
      with Failure _ -> false)) THEN
    SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]]);;

(* ------------------------------------------------------------------------- *)
(* The eigenform of a point. A homomorphism y of Th into a domain rk of      *)
(* characteristic 0 restricts to a character of the Hecke algebra (ML_T1_    *)
(* POINTS), and a character is the system of a normalized eigenform (ML_PT_  *)
(* FORM), of a newform of a level dividing N (MLPT_POINT_NEWFORM). The two   *)
(* statements are those theorems at the character y o hecke_local_           *)
(* projection, computed from them (derived rule).                            *)
(* ------------------------------------------------------------------------- *)

let mlt1b_point_form pt_th =
  let proj = `hecke_local_projection (O:R ring) (gamma0_hecke_algebra N sp)
                (k:K ring) pl theta` in
  let y = mk_var("y",mk_fun_ty (snd(dest_fun_ty(type_of proj))) `:L`) in
  let comp = mk_icomb(mk_icomb(`(o):(B->C)->(A->B)->A->C`,y),proj) in
  let th0 = ISPECL [`N:num`; `sp:num->bool`; `rk:L ring`; comp] pt_th in
  let ant0,con0 = dest_imp(concl th0) in
  let con1 = rand(concl(PURE_REWRITE_CONV[o_THM] con0)) in
  let ishom c = try rand c = comp with Failure _ -> false in
  let hyps = filter (not o ishom) (conjuncts ant0) @
    [`residue_map (O:R ring,k:K ring) pl`; `noetherian_ring (O:R ring)`;
     `adically_complete (O:R ring) (ring_kernel (O,k:K ring) pl)`;
     `ring_homomorphism (gamma0_hecke_algebra N sp,k:K ring) theta`;
     mk_comb(`ring_homomorphism
               (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp)
                 (k:K ring) pl theta,rk:L ring)`,y)] in
  let vars = [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
              `theta:((complex->complex)->complex->complex)->K`;
              `rk:L ring`; y] in
  prove
   (list_mk_forall(vars,mk_imp(list_mk_conj hyps,con1)),
    REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    MP_TAC th0 THEN PURE_REWRITE_TAC[o_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
        `theta:((complex->complex)->complex->complex)->K`]
       ML_T1_POINTS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC]);;

let MLT1B_POINT_NEWFORM = mlt1b_point_form MLPT_POINT_NEWFORM;;

(* ------------------------------------------------------------------------- *)
(* The point of an eigenform. A normalized eigenform f0 of a level M0        *)
(* dividing N, with a homomorphism e of its coefficient ring into O such     *)
(* that pl (e (a_l)) = theta (T_l) for the primes l outside sp, gives a      *)
(* point piT : Th -> O over O with piT (T_l) = e (a_l); the point has the    *)
(* four clauses of the R = T theorems (homomorphism, identity on O, residue, *)
(* congruence clause). The character is MLPT_POINT_OF_NEWFORM's; it reduces  *)
(* to theta on the whole Hecke algebra because the T_l generate it; then     *)
(* ML_T1_POINTS and MLT1B_POINT_CLAUSES. The statement is computed from      *)
(* MLPT_POINT_OF_NEWFORM and MLT1B_POINT_CLAUSES.                            *)
(* ------------------------------------------------------------------------- *)

let MLT1B_POINT_OF_EIGENFORM =
  let th0 = ISPECL [`N:num`; `M0:num`; `sp:num->bool`; `O:R ring`;
                    `f0:complex->complex`; `e:complex->R`]
                   MLPT_POINT_OF_NEWFORM in
  let ant0,con0 = dest_imp(concl th0) in
  let x,xbody = dest_exists con0 in
  let pvars,pbody = strip_forall(concl MLT1B_POINT_CLAUSES) in
  let piT = last pvars in
  let pants = conjuncts(lhand pbody) in
  let proj = `hecke_local_projection (O:R ring) (gamma0_hecke_algebra N sp)
                (k:K ring) pl theta` in
  let tv = `t:(complex->complex)->complex->complex` in
  let fifth = rand(concl(DEPTH_CONV BETA_CONV
    (vsubst [mk_abs(tv,mk_comb(piT,mk_comb(proj,tv))),x]
            (el 1 (conjuncts xbody))))) in
  let hyps = conjuncts ant0 @
    [`DVR (O:R ring)`; `ring_char (O:R ring) = 0`;
     `residue_map (O:R ring,k:K ring) pl`;
     `adically_complete (O:R ring) (ring_kernel (O,k:K ring) pl)`;
     `FINITE(ring_carrier (k:K ring))`;
     `ring_homomorphism (gamma0_hecke_algebra N sp,k:K ring) theta`;
     `!l. prime l /\ ~(l IN sp)
          ==> (pl:R->K) (e (qcoefficient (&1) f0 l)) =
              theta (heckerest N (hecke l 2))`] in
  let goal = list_mk_forall
   ([`N:num`; `M0:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
     `theta:((complex->complex)->complex->complex)->K`;
     `f0:complex->complex`; `e:complex->R`],
    mk_imp(list_mk_conj hyps,
      mk_exists(piT,list_mk_conj
       [el 8 pants; el 9 pants; rand pbody; fifth]))) in
  prove
   (goal,
    REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    MP_TAC th0 THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN x
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xT"))) THEN
    SUBGOAL_THEN `noetherian_ring (O:R ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `DVR (O:R ring)` THEN
      SIMP_TAC[DVR; PID_IMP_NOETHERIAN_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (O,k) (pl:R->K)` ASSUME_TAC THENL
     [UNDISCH_TAC `residue_map (O:R ring,k:K ring) pl` THEN
      SIMP_TAC[residue_map; ring_epimorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN ring_carrier(gamma0_hecke_algebra N sp)
          ==> (pl:R->K) ((x:((complex->complex)->complex->complex)->R) t) =
              theta t`
    (LABEL_TAC "cong") THENL
     [MP_TAC(ISPECL [`N:num`; `sp:num->bool`] MLT1_HA_GENERATED) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`(pl:R->K) o (x:((complex->complex)->complex->complex)->R)`;
        `theta:((complex->complex)->complex->complex)->K`;
        `gamma0_hecke_algebra N sp`; `k:K ring`;
        `{mlt1_ttl N sp p | p | prime p /\ ~(p IN sp)}`]
       RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `O:R ring` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `t:(complex->complex)->complex->complex` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:num`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
        ASM_SIMP_TAC[MLT1_TTL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
      `theta:((complex->complex)->complex->complex)->K`]
     (INST_TYPE [`:K`,`:L`] ML_T1_POINTS)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC x o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC piT THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pT"))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
      `theta:((complex->complex)->complex->complex)->K`; piT]
     MLT1B_POINT_CLAUSES) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `t:(complex->complex)->complex->complex` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `heckerest N (hecke l 2) IN ring_carrier(gamma0_hecke_algebra N sp)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `!q. prime q /\ q divides N ==> q IN (sp:num->bool)` THEN
      DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_t1b_saved_interface;;
type_invention_error := ml_aut_t1b_saved_tie;;
