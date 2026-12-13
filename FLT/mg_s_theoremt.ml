(* ========================================================================= *)
(* The type of the newform of weight one of a semistable curve with          *)
(* irreducible 3-torsion at the primes other than 3 of its level: the line   *)
(* reduction without twist in residue characteristic 3, and the system of    *)
(* the curve in H^1 with coefficients in a subquotient of the functions on   *)
(* the projective line.                                                      *)
(*                                                                           *)
(* MG_S_THEOREM_T: under mgs_lt_data, for a prime q other than 3 that        *)
(* divides N (q = 2 included) and every discrete valuation ring os inside    *)
(* the complex numbers with residue field of characteristic 3 that holds a   *)
(* primitive cube root of unity and on which iota followed by the residue    *)
(* map is lt_red: mgs_line_reduction q os kf pl (mgs_w1 q N1 f1).            *)
(*                                                                           *)
(* MG_S_THEOREM_T_R: for such q the system of the curve occurs in            *)
(* H^1(Gamma_0(N / q^2), sa/sb) for submodules sb inside sa of the functions *)
(* on the projective line over Z/q with values in Z/3.                       *)
(*                                                                           *)
(* The proof of the first. The type is a simple type (MG_S_PROP_A for the    *)
(* newform f1, whose level is q^2 times a number prime to q). At q = 2 this  *)
(* is all (MG_S_PROP_D_TWO). At an odd q its character has rational values   *)
(* (MG_S_PROP_C for the form mgs_f0 m h of weight two, which is not zero and *)
(* whose type at q lies in the type of f1), so one of the three alternatives *)
(* of MG_S_PROP_D holds. The first, a line reduction for every ring of       *)
(* residue characteristic 2 that holds i, is excluded by MG_S_EXCL_2 at the  *)
(* ring of MG_S_RING2, whose residue field Z/2 is carried to the type of the *)
(* given residue field by ISOMORPHIC_COPY_OF_RING (the alternatives of       *)
(* MG_S_PROP_D speak of residue fields of one type). The third, the line     *)
(* reduction with the quadratic twist, is excluded by MG_S_EXCL_3 at the     *)
(* given ring. The second is the claim. The second theorem is the first at   *)
(* the ring of MG_S_RING3 followed by Lemma AN (MGS3_AN_REDUCTION).          *)
(*                                                                           *)
(* Loading. The first needs line brings the exclusion modulo 3 with the      *)
(* files under it, the others the case q = 2, the rationality of the         *)
(* character and the two rings. type_invention_error is off for the needs    *)
(* lines and on for the text of this file, which is read under               *)
(* prioritize_num with every numeral typed; the interface and the flag are   *)
(* restored at the end.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

let mg_s_theoremt_saved_invention = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_excl3.ml";;
type_invention_error := false;;
needs "FLT/mg_s_propd_two.ml";;
type_invention_error := false;;
needs "FLT/mg_s_rational.ml";;
type_invention_error := false;;
needs "FLT/mg_s_rings.ml";;
type_invention_error := false;;
needs "FLT/mg_s_excl2.ml";;

let mg_s_theoremt_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* A residue map followed by an isomorphism of the residue field, and a      *)
(* field with two elements on a type that carries a field.                   *)
(* ========================================================================= *)

let MGST_RES_RING_TRANSPORT = prove
 (`!os (kf:K ring) pl (kf':L ring) (f:K->L).
        mgs_res_ring os kf pl /\ ring_isomorphism (kf,kf') f
        ==> mgs_res_ring os kf' (f o pl) /\ ring_char kf' = ring_char kf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_res_ring; residue_map] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> can (find_term (fun t -> t = `pl:complex->K`))
                         (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP ISOMORPHIC_RING_FIELDNESS th)]) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_EPIMORPHISM_COMPOSE THEN
    EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "ring_kernel"))
          (concl th))) THEN
    REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `x:complex` THEN
    ASM_CASES_TAC
     `(x:complex) IN ring_carrier(subring_generated complex_ring os)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated complex_ring os` THEN
    ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `f:K->L` THEN ASM_REWRITE_TAC[]]);;

let MGST_TWO_ELEMENT_FIELD = prove
 (`!(kf:K ring).
        field kf
        ==> ?(k2:K ring) (f:int->K).
               ring_isomorphism (integer_mod_ring 2,k2) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring 2`; `{ring_0 kf:K,ring_1 kf}`]
    ISOMORPHIC_COPY_OF_RING) THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [SIMP_TAC[CARD_EQ_CARD; FINITE_INTEGER_MOD_RING; ARITH_EQ; FINITE_INSERT;
             FINITE_EMPTY; CARD_INTEGER_MOD_RING] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[isomorphic_ring] THEN MESON_TAC[]]);;

(* ========================================================================= *)
(* The type of f1 at q is a simple type; the form of weight two is not zero; *)
(* the finite set of primes outside which the congruences hold.              *)
(* ========================================================================= *)

let MGST_SIMPLE_TYPE = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h q.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\
        prime q /\ ~(q = 3) /\ q divides N
        ==> mgs_simple_type q (mgs_w1 q N1 f1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> let d = mgs3_data th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i d))
     ["n1nz",11; "n1d",12; "newf",13; "chf",14; "ram",16; "nnz",17;
      "n1n",18; "nq3",19]) THEN
  MP_TAC(SPECL [`N1:num`; `N:num`; `q:num`] MGSF_LEVEL_AT_Q) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ram" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN `d:num` (fun th ->
    let c = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 c; SYM(el 2 c); el 4 c; el 6 c; el 7 c]))) THEN
  REWRITE_TAC[mgs_w1] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MG_S_PROP_A THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[INT_LE_REFL];
    REWRITE_TAC[mgs_chi3] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CHI_NEG_THREE_MULTIPLE THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`y:int^2^2`; `t:complex`] THEN STRIP_TAC THEN
    USE_THEN "chf" (MP_TAC o SPECL [`y:int^2^2`; `t:complex`] o CONJUNCT2 o
      REWRITE_RULE[cusp_forms_character; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MGSF_CHI3_LEVELS THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(NUMBER_RULE `!n x m:num. n * x = m ==> n divides m`) THEN
    EXISTS_TAC `q EXP 2` THEN ASM_REWRITE_TAC[]]);;

let MGST_F0_NONZERO = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h m.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\
        m = nproduct {q | prime q /\ ~(q = 3) /\ q divides N} (\r. r)
        ==> ~(!z. z IN upper_halfplane ==> mgs_f0 m h z = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o el 1 o CONJUNCTS o MATCH_MP MG_S_F0_FORM) THEN
  REWRITE_TAC[] THEN
  REWRITE_TAC[TAUT `(a ==> ~b) <=> (b ==> ~a)`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&1:real`; `mgs_f0 m h`; `\z:complex. Cx(&0)`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[QCOEFF_ZERO_FUNCTION; REAL_LT_01] THEN
  REWRITE_TAC[CX_INJ] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let MGST_SP_FINITE = prove
 (`!w N. ~(N = 0) /\ ~(ec_disc(integer_ring,w) = &0)
         ==> FINITE {l | prime l /\
                         (l divides 6 * N \/ ~ec_good_prime_for w l)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{d:num | d divides 6 * N} UNION
    {l | ~ec_good_prime_for w l \/ l = 3}` THEN
  REWRITE_TAC[FINITE_UNION] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ];
    MATCH_MP_TAC MLDICT_FINITE_BAD_PRIMES THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ========================================================================= *)
(* THE THEOREMS.                                                             *)
(* ========================================================================= *)

let MG_S_THEOREM_T = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h q os (kf:K ring) pl.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\ prime q /\ ~(q = 3) /\
     q divides N /\
     mgs_res_ring os kf pl /\ ring_char kf = 3 /\
     (?z. z IN os /\ ~(z = Cx(&1)) /\ z pow 3 = Cx(&1)) /\
     (!x. iota x IN os /\ pl(iota x) = ring_of_int kf (lt_red x))
     ==> mgs_line_reduction q os kf pl (mgs_w1 q N1 f1)`,
 (let data = [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
              `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
              `N1:num`; `f1:complex->complex`; `N:num`; `b:num->int#int`;
              `h:complex->complex`]
  and m0 = `nproduct {q | prime q /\ ~(q = 3) /\ q divides N} (\r. r)` in
  let f0 = mk_comb(mk_comb(`mgs_f0`,m0),`h:complex->complex`) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL (data @ [`q:num`]) MGST_SIMPLE_TYPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `q = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC MG_S_PROP_D_TWO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [mgs_res_ring]) THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "iot" (el 10 (mgs3_data th))) THEN
  MP_TAC(ISPECL (data @ [`q:num`]) MGS3_LEVEL) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = N DIV q EXP 2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o SYM))) THEN
  MP_TAC(ISPECL (data @ [m0]) MG_S_F0_FORM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["f0c"; "f01"; "f0i"; "f0h"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL (data @ [m0; `q:num`]) MG_S_F0_TYPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "f0t") THEN
  MP_TAC(ISPECL (data @ [m0]) MGST_F0_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the character of the type has rational values *)
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `mgs_w1 q N1 f1`; f0; `iota:int#int->complex`]
   MG_S_PROP_C) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the three alternatives *)
  MP_TAC(ISPECL [`q:num`; `mgs_w1 q N1 f1`] MG_S_PROP_D) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (LABEL_TAC "alt")) THENL
   [USE_THEN "iot" (MP_TAC o MATCH_MP MG_S_RING2) THEN
    DISCH_THEN(X_CHOOSE_THEN `os2:complex->bool`
     (X_CHOOSE_THEN `pl2:complex->int` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPEC `kf:K ring` MGST_TWO_ELEMENT_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k2:K ring`
     (X_CHOOSE_THEN `f:int->K` ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`os2:complex->bool`; `integer_mod_ring 2`; `pl2:complex->int`;
      `k2:K ring`; `f:int->K`] MGST_RES_RING_TRANSPORT) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (data @ [`q:num`; `os2:complex->bool`; `k2:K ring`;
                           `(f:int->K) o (pl2:complex->int)`])
      MG_S_EXCL_2) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> r`) THEN
    USE_THEN "alt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "alt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL (data @ [`q:num`; `os:complex->bool`; `kf:K ring`;
                           `pl:complex->K`]) MG_S_EXCL_3) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> r`) THEN
    USE_THEN "alt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_s_theoremt_saved_interface;;
type_invention_error := mg_s_theoremt_saved_invention;;
