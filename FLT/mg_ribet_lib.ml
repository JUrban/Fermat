(* ========================================================================= *)
(* Level lowering: a proof tool and the lemmas that the two joins of the     *)
(* area share (FLT/mg_ribet_stepp.ml, the step at p, and FLT/                *)
(* mg_g8_join.ml, Mazur's principle at a prime other than p). Every lemma is *)
(* general; nothing is defined in this file.                                 *)
(*                                                                           *)
(*   mg_asm_mp_then                      a theorem tactical for instances of *)
(*                                       assumptions                         *)
(*   MG_MODULE_TORSION_IN_SUBMODULE      an element killed by a maximal      *)
(*                                       ideal m lies in a submodule s when  *)
(*                                       t x does for some t outside m       *)
(*   MG_MODULE_TORSION_ANNIHILATOR       an element killed by m and not the  *)
(*                                       identity is killed by t only if t   *)
(*                                       lies in m                           *)
(*   MG_COPRIME_NOT_IN_PROPER_IDEAL      a proper ideal does not hold two    *)
(*                                       coprime natural numbers             *)
(*   MG_RING_DIFF_SQUARES, MG_RING_SUB_ADD_CANCEL                            *)
(*                                       two ring identities                 *)
(*   MG_EC_GALOIS_REP_POW_SCALAR         an automorphism that raises a basis *)
(*                                       of the n-torsion to the power c has *)
(*                                       the scalar matrix c                 *)
(*   MG_EC_QBAR_FACTS                    the curve of an integral model over *)
(*                                       k and over its prime field          *)
(*   MG_HECKE_ALG_OF_INT                 the integers of hecke_alg are the   *)
(*                                       constant polynomials                *)
(*   MG_INERTIA_NORMAL_IN_DECOMPOSITION, MG_FROBENIUS_NORMALIZES_INERTIA     *)
(*                                       inertia is normal in the            *)
(*                                       decomposition group of the maximal  *)
(*                                       ideal; Frobenius elements conjugate *)
(*                                       it into itself                      *)
(*                                                                           *)
(* The needs lines, with a name that needs each:                             *)
(*   FLT/mg_ribet_jzero.ml  qbar_setting, hecke_alg and the library          *)
(*                               that the definitions of the area load       *)
(*   Elliptic/ecgalrep.ml        ec_galois_rep, EC_TORSION_COORDS_UNIQUE,    *)
(*                               GRA_CURVE_IMAGE                             *)
(*   Elliptic/ecgalfrob.ml       GXB_QBAR_CURVE                              *)
(*   FLT/galrep.ml          valuation_lies_over, is_frobenius_at             *)
(* Every line but the first has a pin (the files are read under the numeral  *)
(* priorities of a fresh load of the line that needs them). The file pins    *)
(* the priorities for its own text and restores the interface and the type   *)
(* invention flag at its end.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

let mg_ribet_lib_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ribet_jzero.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Elliptic/ecgalrep.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Elliptic/ecgalfrob.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/galrep.ml";;
type_invention_error := mg_ribet_lib_saved_tie;;

let mg_ribet_lib_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A proof tool: use an implication th (an instance of an assumption): its   *)
(* antecedent by rewriting with the assumptions, its conclusion to the       *)
(* theorem tactic. (MP_TAC of an instance of an assumption followed by       *)
(* ASM_REWRITE_TAC would rewrite the instance itself to T.)                  *)
(* ------------------------------------------------------------------------- *)

let mg_asm_mp_then (ttac:thm_tactic) (th:thm) : tactic =
  SUBGOAL_THEN (lhand(concl th)) (fun ath -> ttac (MP th ath)) THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC];;

(* ========================================================================= *)
(* Modules and ideals.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A module over a ring r, a maximal ideal m, a submodule s and an element x *)
(* killed by m: if t x lies in s for some t outside m, then x lies in s (the *)
(* elements u with u x in s form an ideal that holds m and t).               *)
(* ------------------------------------------------------------------------- *)

let MG_MODULE_TORSION_IN_SUBMODULE = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) m s t x.
      module r (G,e) /\ maximal_ideal r m /\ submodule r (G,e) s /\
      t IN ring_carrier r /\ ~(t IN m) /\
      x IN group_carrier G /\ (!u. u IN m ==> e u x = group_id G) /\
      e t x IN s
      ==> x IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_0_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_NEG_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ADD_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_1_SMUL) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
    REWRITE_TAC[proper_ideal; ring_ideal] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r {u | u IN ring_carrier r /\ (e:A->B->B) u x IN s}`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
    ASM_SMT_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_INV; IN_SUBGROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:A->bool) PSUBSET {u | u IN ring_carrier r /\ (e:A->B->B) u x IN s}`
  ASSUME_TAC THENL
   [REWRITE_TAC[PSUBSET; SUBSET; EXTENSION; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[SUBSET];
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[IN_SUBGROUP_ID]];
      DISCH_THEN(MP_TAC o SPEC `t:A`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{u | u IN ring_carrier r /\ (e:A->B->B) u x IN s} = ring_carrier r`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
    REWRITE_TAC[NOT_EXISTS_THM; proper_ideal] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{u | u IN ring_carrier r /\ (e:A->B->B) u x IN s}` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[PSUBSET] THEN SET_TAC[];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN ASM_SIMP_TAC[RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* In a module over r, an element x killed by a maximal ideal m and not the  *)
(* identity is killed by t only if t lies in m (the trivial submodule in     *)
(* MG_MODULE_TORSION_IN_SUBMODULE, the same proof).                          *)
(* ------------------------------------------------------------------------- *)

let MG_MODULE_TORSION_ANNIHILATOR = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) m t x.
      module r (G,e) /\ maximal_ideal r m /\
      t IN ring_carrier r /\
      x IN group_carrier G /\ ~(x = group_id G) /\
      (!u. u IN m ==> e u x = group_id G) /\
      e t x = group_id G
      ==> t IN m`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_0_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_NEG_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ADD_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_1_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_ID) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
    REWRITE_TAC[proper_ideal; ring_ideal] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r
     {u | u IN ring_carrier r /\ (e:A->B->B) u x = group_id (G:B group)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL; GROUP_INV_ID;
                 GROUP_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{u | u IN ring_carrier r /\ (e:A->B->B) u x = group_id (G:B group)} =
    ring_carrier r`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
    REWRITE_TAC[NOT_EXISTS_THM; proper_ideal] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{u | u IN ring_carrier r /\
           (e:A->B->B) u x = group_id (G:B group)}` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[PSUBSET] THEN ASM SET_TAC[];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN ASM_SIMP_TAC[RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* A proper ideal of a ring does not hold two coprime natural numbers (as    *)
(* elements of the ring).                                                    *)
(* ------------------------------------------------------------------------- *)

let MG_COPRIME_NOT_IN_PROPER_IDEAL = prove
 (`!(r:A ring) j p q.
      proper_ideal r j /\ coprime(p,q) /\ ring_of_num r p IN j
      ==> ~(ring_of_num r q IN j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[proper_ideal; num_coprime; int_coprime] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`))
       ASSUME_TAC)) THEN
  REWRITE_TAC[PSUBSET; TAUT `a /\ ~b ==> ~c <=> a /\ c ==> b`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_IDEAL_EQ_CARRIER] THEN
  SUBGOAL_THEN
   `ring_1 r:A =
    ring_add r (ring_mul r (ring_of_num r p) (ring_of_int r x))
               (ring_mul r (ring_of_num r q) (ring_of_int r y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_MUL;
                GSYM RING_OF_INT_ADD] THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1];
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[RING_OF_INT]]);;

(* ------------------------------------------------------------------------- *)
(* Two identities in a commutative ring.                                     *)
(* ------------------------------------------------------------------------- *)

let MG_RING_SUB_ADD_CANCEL = prove
 (`!(r:A ring) t a s.
      t IN ring_carrier r /\ a IN ring_carrier r /\ s IN ring_carrier r
      ==> ring_sub r t a = ring_sub r (ring_add r t s) (ring_add r a s)`,
  REPEAT GEN_TAC THEN RING_TAC);;

(* ========================================================================= *)
(* Curves and their Galois representations.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An automorphism sg that raises the two points of a basis of the n-torsion *)
(* of a curve to the power c has the scalar matrix c in that basis (the form *)
(* with natural exponents of MLPC_EC_GALOIS_REP_SCALAR of                    *)
(* FLT/ml_q_iacurve.ml, with its proof; stated here so that this file        *)
(* does not load the lifting work).                                          *)
(* ------------------------------------------------------------------------- *)

let MG_EC_GALOIS_REP_POW_SCALAR = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 n P Q (sg:A->A) c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        ec_map sg P = group_pow (ec_group(f,a1,a2,a3,a4,a6)) P c /\
        ec_map sg Q = group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q c
        ==> ec_galois_rep (f,a1,a2,a3,a4,a6) n (P,Q) sg =
            ring_matrix_scalar (integer_mod_ring n) (&(c MOD n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_tors; IN_ELIM_THM] o
    GEN_REWRITE_RULE I [ec_torsion_basis]) THEN
  SUBGOAL_THEN
   `(P:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
    (Q:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  ABBREV_TAC `d = c MOD n` THEN
  SUBGOAL_THEN `d < n` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!R:(A#A)option.
        R IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n = NONE
        ==> group_pow (ec_group(f,a1,a2,a3,a4,a6)) R c =
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) R d`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `c = n * c DIV n + d`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL [EXPAND_TAC "d" THEN REWRITE_TAC[DIVISION_SIMP]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_MUL] THEN
    SUBGOAL_THEN
     `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) NONE (c DIV n) = NONE`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_const(rand(concl th)) &&
        fst(dest_const(rand(concl th))) = "NONE" &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_id")) (concl th))) THEN
      REWRITE_TAC[GROUP_POW_ID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_const(rand(concl th)) &&
      fst(dest_const(rand(concl th))) = "NONE" &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_id")) (concl th))) THEN
    MATCH_MP_TAC GROUP_MUL_LID THEN MATCH_MP_TAC GROUP_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_map (sg:A->A) P = group_pow (ec_group(f,a1,a2,a3,a4,a6)) P d /\
    ec_map sg Q = group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q d`
  (CONJUNCTS_THEN2 (LABEL_TAC "mp") (LABEL_TAC "mq")) THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_torsion_coords (f:A ring,a1,a2,a3,a4,a6) n (P,Q)
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P d) = (d,0) /\
    ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q d) = (0,d)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
        `P:(A#A)option`; `Q:(A#A)option`; `d:num`; `0`]
       EC_TORSION_COORDS_UNIQUE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[LE_1]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[group_pow] THEN
      MATCH_MP_TAC GROUP_MUL_RID THEN MATCH_MP_TAC GROUP_POW THEN
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
        `P:(A#A)option`; `Q:(A#A)option`; `0`; `d:num`]
       EC_TORSION_COORDS_UNIQUE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[LE_1]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[group_pow] THEN
      MATCH_MP_TAC GROUP_MUL_LID THEN MATCH_MP_TAC GROUP_POW THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ec_galois_rep] THEN
  USE_THEN "mp" SUBST1_TAC THEN USE_THEN "mq" SUBST1_TAC THEN
  ASM_REWRITE_TAC[FST; SND; RING_MAT2_EQ_SCALAR; INTEGER_MOD_RING]);;

(* ------------------------------------------------------------------------- *)
(* The curve of an integral model with nonzero discriminant, over k and over *)
(* its prime field (GXB_QBAR_CURVE of Elliptic/ecgalfrob.ml with             *)
(* GRA_CURVE_IMAGE of Elliptic/ecgalrep.ml).                                 *)
(* ------------------------------------------------------------------------- *)

let MG_EC_QBAR_FACTS = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        qbar_setting k /\ ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0)
        ==> field k /\ field(subfield_generated k {}) /\
            ring_monomorphism(subfield_generated k {},k) I /\
            ring_of_int k a1 IN ring_carrier(subfield_generated k {}) /\
            ring_of_int k a2 IN ring_carrier(subfield_generated k {}) /\
            ring_of_int k a3 IN ring_carrier(subfield_generated k {}) /\
            ring_of_int k a4 IN ring_carrier(subfield_generated k {}) /\
            ring_of_int k a6 IN ring_carrier(subfield_generated k {}) /\
            ~(ec_disc(subfield_generated k {},ring_of_int k a1,
                      ring_of_int k a2,ring_of_int k a3,ring_of_int k a4,
                      ring_of_int k a6) =
              ring_0(subfield_generated k {})) /\
            ring_of_int k a1 IN ring_carrier k /\
            ring_of_int k a2 IN ring_carrier k /\
            ring_of_int k a3 IN ring_carrier k /\
            ring_of_int k a4 IN ring_carrier k /\
            ring_of_int k a6 IN ring_carrier k /\
            ~(ec_disc(k,ring_of_int k a1,ring_of_int k a2,ring_of_int k a3,
                      ring_of_int k a4,ring_of_int k a6) = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
                 `a6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
      `I:A->A`; `ring_of_int k a1:A`; `ring_of_int k a2:A`;
      `ring_of_int k a3:A`; `ring_of_int k a4:A`; `ring_of_int k a6:A`]
     GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[I_THM]);;

(* ========================================================================= *)
(* The Hecke algebra, inertia and Frobenius.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The integers in hecke_alg are the constant polynomials (as in the proof   *)
(* of EXISTS_TORIC_DICHOTOMY_DATA_OF_JZERO_SEMISTABLE_SPECIALIZATION).       *)
(* ------------------------------------------------------------------------- *)

let MG_HECKE_ALG_OF_INT = prove
 (`!b. ring_of_int hecke_alg b = poly_const integer_ring b`,
  REWRITE_TAC[hecke_alg] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
   (ISPECL [`integer_ring`; `{l:num | prime l}`]
     RING_HOMOMORPHISM_POLY_CONST)) THEN
  REWRITE_TAC[INTEGER_RING_OF_INT; I_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The inertia group of a valuation ring of k with maximal ideal m is normal *)
(* in the decomposition group of m (the form of                              *)
(* INERTIA_GROUP_NORMAL_IN_DECOMPOSITION_GROUP of FLT/artinltwist.ml         *)
(* for the decomposition group of m itself, from the same lemmas of ANT, so  *)
(* that this file does not load the work on Artin L-functions), and a        *)
(* Frobenius element conjugates inertia into itself.                         *)
(* ------------------------------------------------------------------------- *)

let MG_INERTIA_NORMAL_IN_DECOMPOSITION = prove
 (`!(k:A ring) v m.
      ring_char k = 0 /\
      algebraic_extension (subfield_generated k {},k) I /\
      valuation_subring k v /\ maximal_ideal (subring_generated k v) m
      ==> group_carrier
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m) normal_subgroup_of
          decomposition_group (subfield_generated k {},k) I m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC INERTIA_GROUP_NORMAL_SUBGROUP THEN
  REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
  MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
  MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
  EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[]);;

let MG_FROBENIUS_NORMALIZES_INERTIA = prove
 (`!(k:A ring) v m q f t.
      ring_char k = 0 /\
      algebraic_extension (subfield_generated k {},k) I /\
      valuation_lies_over k (v,m) q /\
      is_frobenius_at (subfield_generated k {},k) I (v,m) q f /\
      t IN group_carrier
            (inertia_group (subfield_generated k {},k) I
               (subring_generated k v) m)
      ==> group_mul (galois_group (subfield_generated k {},k) I)
            (group_inv (galois_group (subfield_generated k {},k) I) f)
            (group_mul (galois_group (subfield_generated k {},k) I) t f) IN
          group_carrier
            (inertia_group (subfield_generated k {},k) I
               (subring_generated k v) m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over; is_frobenius_at] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    MG_INERTIA_NORMAL_IN_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_inv (decomposition_group (subfield_generated (k:A ring) {},k) I m)
              (f:A->A)` o CONJUNCT2) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A->A`) THEN
  ASM_SIMP_TAC[group_conjugation; GROUP_INV_INV] THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; GALOIS_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ribet_lib_saved_interface;;
type_invention_error := mg_ribet_lib_saved_tie;;
