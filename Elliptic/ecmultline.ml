(* ========================================================================= *)
(* Consequences of height one at a multiplicative prime p.                   *)
(*                                                                           *)
(*   E_0[p] is a line stable under the decomposition group, neither 0 nor    *)
(*   E[p]; g R - psi(g) R lies in it, and g acts on it by a psi(g) when      *)
(*   g z = z^a on mu_p (EC_STABLE_LINE_CHARACTER); inertia acts on the       *)
(*   displacements h R - R by the cyclotomic character                       *)
(*   (EC_INERTIA_DISPLACEMENT_CYCLOTOMIC)                                    *)
(*   the ordinary line: E_0[p] absorbs inertia                               *)
(*   (EC_GALOIS_ORDINARY_LINE_MULTIPLICATIVE), and with the good case for    *)
(*   models semistable at p (EC_GALOIS_ORDINARY_LINE)                        *)
(*   Frey packages with p | abc: an inertia filtration and a p-torsion       *)
(*   point with integral x (FREY_INERTIA_FILTRATION_DVD_ABC,                 *)
(*   FREY_TORSION_INTEGRAL_DVD_ABC)                                          *)
(*   E_0[p^e] has exactly p^e points for odd p                               *)
(*   (EC_ZERO_COMPONENT_PPOWER_TORSION_CARD), the at-p filtration            *)
(*   (EC_ATP_FILTRATION_MULTIPLICATIVE)                                      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/echeightone.ml";;
needs "Elliptic/ecmultsign.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecmultline_iface = !the_interface;;
let ellport_ecmultline_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The stable line and its character.                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* STL part 1: small group, ring and matrix lemmas.                          *)
(* ------------------------------------------------------------------------- *)

(* Exponents that agree on the n-th roots of unity of an algebraically       *)
(* closed field (n prime to the characteristic) are congruent mod n.         *)

let STL_ROOT_POW_CONG = prove
 (`!(k:A ring) p m n.
        algebraically_closed_field k /\ ~(ring_char k divides p) /\
        (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
             ==> ring_pow k z m = ring_pow k z n)
        ==> (m == n) (mod p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_char (k:A ring) divides 0)` THEN
    REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (w:A) p = ring_1 k` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_order k (w:A) = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `m:num`; `n:num`] RING_POW_EQ_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A power x^j of an element x of order p outside a subgroup s lies in s     *)
(* only if p divides j.                                                      *)

let STL_ZPOW_IN_SUBGROUP = prove
 (`!G s (x:A) p j.
        s subgroup_of G /\ x IN group_carrier G /\ ~(x IN s) /\
        prime p /\ group_pow G x p = group_id G /\
        group_zpow G x j IN s
        ==> &p divides j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `group_element_order G (x:A) = p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_zpow G (x:A) (j rem &p) IN s` MP_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `x:A`; `j:int`]
      GROUP_ZPOW_REM_ELEMENT_ORDER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= j rem &p /\ j rem &p < &p` MP_TAC THENL
   [ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT;
                 LT_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  SPEC_TAC(`j rem &p`,`i:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[INT_OF_NUM_LT; INT_OF_NUM_EQ; GROUP_ZPOW_POW] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VLC_POW_IN_SUBGROUP THEN
  MAP_EVERY EXISTS_TAC [`G:A group`; `s:A->bool`; `x:A`; `p:num`] THEN
  ASM_REWRITE_TAC[]);;

(* The determinant of an upper triangular 2x2 matrix over Z/p.               *)

let STL_DET_MAT2_UPPER = prove
 (`!p a b d. ~(p = 0) /\ a < p /\ b < p /\ d < p
             ==> ring_matrix_det (integer_mod_ring p)
                   (ring_mat2 (&a) (&b) (&0) (&d)) = &((a * d) MOD p)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_DET_MAT2 o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT;
                INT_OF_NUM_EQ] THEN
    ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO; INT_SUB_RZERO; INT_REM_REM] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_REM]);;

(* The elements of a subgroup t satisfying P, when P holds at 1 and is       *)
(* closed under x y^-1.                                                      *)

let STL_SUBGROUP_SUB = prove
 (`!G t (P:A->bool).
        t subgroup_of G /\ P(group_id G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ P x /\ P y
               ==> P(group_mul G x (group_inv G y)))
        ==> {x | x IN t /\ P x} subgroup_of G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "sub"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G /\ P x ==> P(group_inv G x)`
  (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "sub" (MP_TAC o SPECL [`group_id G:A`; `x:A`]) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_INV];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    ASM_MESON_TAC[IN_SUBGROUP_ID];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_INV];
      USE_THEN "inv" MATCH_MP_TAC THEN ASM SET_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G /\ y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "sub" (MP_TAC o SPECL [`x:A`; `group_inv G y:A`]) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV]]);;

(* E[n] is closed under addition.                                            *)

let STL_TORS_ADD = prove
 (`!f a1 a2 a3 a4 a6 (n:num) P Q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_tors(f,a1,a2,a3,a4,a6) n /\ Q IN ec_tors(f,a1,a2,a3,a4,a6) n
        ==> ec_add(f,a1,a2,a3,a4,a6) P Q IN ec_tors(f,a1,a2,a3,a4,a6) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`] EC_TORS_SUBGROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_tors(f:A ring,a1,a2,a3,a4,a6) n`;
                 `P:(A#A)option`; `Q:(A#A)option`]
    IN_SUBGROUP_MUL) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* STL part 2: the action on a stable line in an adapted basis.              *)
(* ------------------------------------------------------------------------- *)

(* In a subgroup s, (x y) z in s with x in s gives y z in s.                 *)

let STL_SUBGROUP_LCANCEL = prove
 (`!G s x y (z:A).
        s subgroup_of G /\ x IN s /\ y IN group_carrier G /\
        z IN group_carrier G /\ group_mul G (group_mul G x y) z IN s
        ==> group_mul G y z IN s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->bool`; `x:A`; `group_mul G y (z:A)`]
    IN_SUBGROUP_MUL_CANCEL) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC]);;

(* If ec_map g preserves E[p] and a proper subgroup s of E[p], acts on       *)
(* E[p]/s by e = 1 or -1, and det rho(g) is the cyclotomic exponent a of g   *)
(* in every basis, then g acts on s as multiplication by a e.                *)

let STL_DET_ACTION_CORE = prove
 (`!(k:A ring) b1 b2 b3 b4 b6 p s (g:A->A) a e R.
        algebraically_closed_field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        ~(ring_char k divides p) /\ prime p /\
        s subgroup_of ec_group(k,b1,b2,b3,b4,b6) /\
        s SUBSET ec_tors (k,b1,b2,b3,b4,b6) p /\
        ~(s = ec_tors (k,b1,b2,b3,b4,b6) p) /\
        (!R. R IN ec_tors (k,b1,b2,b3,b4,b6) p
             ==> ec_map g R IN ec_tors (k,b1,b2,b3,b4,b6) p) /\
        (!R. R IN s ==> ec_map g R IN s) /\
        ((e:int) = &1 \/ e = -- &1) /\
        (!R. R IN ec_tors (k,b1,b2,b3,b4,b6) p
             ==> ec_add (k,b1,b2,b3,b4,b6) (ec_map g R)
                   (if e = &1 then ec_neg (k,b1,b2,b3,b4,b6) R else R)
                 IN s) /\
        (!P Q z. ec_torsion_basis (k,b1,b2,b3,b4,b6) p (P,Q) /\
                 z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                 ==> g z =
                     ring_pow k z
                      (num_of_int
                        (ring_matrix_det (integer_mod_ring p)
                          (ec_galois_rep (k,b1,b2,b3,b4,b6) p (P,Q) g)))) /\
        (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
             ==> g z = ring_pow k z a) /\
        R IN s
        ==> ec_map g R =
            group_zpow (ec_group(k,b1,b2,b3,b4,b6)) R (&a * e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 12 DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "gtors") THEN DISCH_THEN(LABEL_TAC "gs") THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "sgn") THEN
  DISCH_THEN(LABEL_TAC "det") THEN DISCH_THEN(LABEL_TAC "cyc") THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `!Q. Q IN ec_tors (k,b1,b2,b3,b4,b6) p
        ==> group_mul (ec_group(k,b1,b2,b3,b4,b6)) (ec_map (g:A->A) Q)
              (group_zpow (ec_group(k,b1,b2,b3,b4,b6)) Q (--e)) IN s`
  (LABEL_TAC "sgn'") THENL
   [X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
    REMOVE_THEN "sgn" (MP_TAC o SPEC `Q:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `(x:(A#A)option) = y ==> x IN s ==> y IN s`) THEN
    SUBGOAL_THEN
     `(Q:(A#A)option) IN group_carrier(ec_group(k,b1,b2,b3,b4,b6))`
    MP_TAC THENL
     [UNDISCH_TAC `(Q:(A#A)option) IN ec_tors (k,b1,b2,b3,b4,b6) p` THEN
      ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_GROUP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    REWRITE_TAC[INT_NEG_NEG; GROUP_ZPOW_POW;
                INT_ARITH `~(-- &1:int = &1)`] THEN
    ASM_SIMP_TAC[GROUP_POW_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `R:(A#A)option = NONE` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[ec_map] THEN
    SUBGOAL_THEN `NONE = group_id(ec_group(k:A ring,b1,b2,b3,b4,b6))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[EC_GROUP_CURVE]; REWRITE_TAC[GROUP_ZPOW_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Q0. Q0 IN ec_tors (k:A ring,b1,b2,b3,b4,b6) p /\ ~(Q0 IN s)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`s SUBSET ec_tors (k:A ring,b1,b2,b3,b4,b6) p`;
      `~(s = ec_tors (k:A ring,b1,b2,b3,b4,b6) p)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(R:(A#A)option) IN ec_tors (k,b1,b2,b3,b4,b6) p`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(R:(A#A)option) IN s` THEN
    UNDISCH_TAC `s SUBSET ec_tors (k:A ring,b1,b2,b3,b4,b6) p` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_torsion_basis (k:A ring,b1,b2,b3,b4,b6) p (R,Q0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_torsion_basis] THEN
    MATCH_MP_TAC VLC_BASIS_ABSTRACT THEN
    EXISTS_TAC `s:(A#A)option->bool` THEN
    ASM_SIMP_TAC[ABELIAN_EC_GROUP; EC_TORS_GROUP_POW; IN_ELIM_THM;
                 EC_GROUP_CURVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`;
                 `R:(A#A)option`; `Q0:(A#A)option`] GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_map (g:A->A) R IN ec_tors (k,b1,b2,b3,b4,b6) p /\
    ec_map g Q0 IN ec_tors (k,b1,b2,b3,b4,b6) p /\ ec_map g R IN s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(num_of_int (ring_matrix_det (integer_mod_ring p)
       (ec_galois_rep (k:A ring,b1,b2,b3,b4,b6) p (R,Q0) g)) == a) (mod p)`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPEC `k:A ring` STL_ROOT_POW_CONG) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    REMOVE_THEN "det"
     (MP_TAC o SPECL [`R:(A#A)option`; `Q0:(A#A)option`; `z:A`]) THEN
    REMOVE_THEN "cyc" (MP_TAC o SPEC `z:A`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun th' ->
      REWRITE_TAC[GSYM th; GSYM th']));
    ALL_TAC] THEN
  REWRITE_TAC[ec_galois_rep] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`;
                 `R:(A#A)option`; `Q0:(A#A)option`; `ec_map (g:A->A) R`]
    EC_TORSION_COORDS) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`;
                 `R:(A#A)option`; `Q0:(A#A)option`; `ec_map (g:A->A) Q0`]
    EC_TORSION_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ec_torsion_coords (k:A ring,b1,b2,b3,b4,b6) p (R,Q0)
              (ec_map (g:A->A) Q0)`,`v:num#num`) THEN
  SPEC_TAC(`ec_torsion_coords (k:A ring,b1,b2,b3,b4,b6) p (R,Q0)
              (ec_map (g:A->A) R)`,`u:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`a1:num`; `c1:num`; `b:num`; `d:num`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c1 = 0` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPEC `ec_group(k:A ring,b1,b2,b3,b4,b6)`
      VLC_POW_IN_SUBGROUP) THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A#A)option->bool`; `Q0:(A#A)option`; `p:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(k:A ring,b1,b2,b3,b4,b6)`; `s:(A#A)option->bool`;
                   `group_pow (ec_group(k:A ring,b1,b2,b3,b4,b6)) R a1`;
                   `group_pow (ec_group(k:A ring,b1,b2,b3,b4,b6)) Q0 c1`]
      IN_SUBGROUP_MUL_CANCEL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_POW]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `ec_map (g:A->A) R IN s` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) divides (&d - e)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `ec_group(k:A ring,b1,b2,b3,b4,b6)`
      STL_ZPOW_IN_SUBGROUP) THEN
    MAP_EVERY EXISTS_TAC [`s:(A#A)option->bool`; `Q0:(A#A)option`] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "sgn'" (MP_TAC o SPEC `Q0:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_zpow (ec_group(k:A ring,b1,b2,b3,b4,b6)) Q0 (&d - e) =
      group_mul (ec_group(k,b1,b2,b3,b4,b6))
        (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q0 d)
        (group_zpow (ec_group(k,b1,b2,b3,b4,b6)) Q0 (--e))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[INT_SUB; GROUP_ZPOW_ADD; GROUP_ZPOW_POW]; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC STL_SUBGROUP_LCANCEL THEN
    EXISTS_TAC `group_pow (ec_group(k:A ring,b1,b2,b3,b4,b6)) R b` THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ZPOW; IN_SUBGROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&a1 * &d == &a:int) (mod &p)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(num_of_int (ring_matrix_det (integer_mod_ring p)
        (ring_mat2 (&a1) (&b) (&0) (&d))) == a) (mod p)` THEN
    ASM_SIMP_TAC[STL_DET_MAT2_UPPER; NUM_OF_INT_OF_NUM] THEN
    REWRITE_TAC[CONG; MOD_MOD_REFL] THEN REWRITE_TAC[GSYM CONG] THEN
    REWRITE_TAC[num_congruent; INT_OF_NUM_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_POW_0; GROUP_MUL_RID; GROUP_POW] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_EQ] THEN
  SUBGOAL_THEN
   `group_element_order (ec_group(k:A ring,b1,b2,b3,b4,b6)) R = p`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME; EC_GROUP_CURVE];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&a1 * &d == &a:int) (mod &p)`; `(&p:int) divides (&d - e)`;
    `(e:int) = &1 \/ e = -- &1`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* STL part 3: the targets.                                                  *)
(* ------------------------------------------------------------------------- *)

(* E_0[p] is a D-stable line in E[p] with character a psi.                   *)

let EC_STABLE_LINE_CHARACTER = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p
        ==> {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) p /\
                 ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
            subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) /\
            ~({R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) p /\
                   ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} = {NONE}) /\
            ~({R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) p /\
                   ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} =
              ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
            ?psi:(A->A)->int.
              (!g. g IN group_carrier
                         (decomposition_group(subfield_generated k {},
                                              k) I m)
                   ==> psi g = &1 \/ psi g = -- &1) /\
              (!g h. g IN group_carrier
                           (decomposition_group(subfield_generated k
                                                 {},k) I m) /\
                     h IN group_carrier
                           (decomposition_group(subfield_generated k {},k) I m)
                     ==> psi(g o h) = psi g * psi h) /\
              (!g. g IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m)
                   ==> psi g = &1) /\
              (!g R. g IN group_carrier
                           (decomposition_group(subfield_generated k
                                                 {},k) I m) /\
                     R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p /\
                     ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
                     ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                          (ec_map g R)) /\
              (!g R. g IN group_carrier
                           (decomposition_group(subfield_generated k
                                                 {},k) I m) /\
                     R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p
                     ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                          (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6)
                            (ec_map g R)
                            (if psi g = &1
                             then ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                          ring_of_int k A3,ring_of_int k A4,
                                          ring_of_int k A6) R
                             else R))) /\
              (!g a R. g IN group_carrier
                             (decomposition_group(subfield_generated k
                                                   {},k) I m) /\
                       (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                            ==> g z = ring_pow k z a) /\
                       R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6) p /\
                       ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
                       ==> ec_map g R =
                           group_zpow (ec_group (k,ring_of_int k A1,
                                                 ring_of_int k A2,
                                                 ring_of_int k A3,
                                                 ring_of_int k A4,
                                                 ring_of_int k A6))
                             R (&a * psi g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
   `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,
                       ring_of_int k A6) p /\
         ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
    subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STL_SUBGROUP_SUB THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ec_zero_component];
      MAP_EVERY X_GEN_TAC [`R1:(A#A)option`; `R2:(A#A)option`] THEN
      REWRITE_TAC[IN] THEN STRIP_TAC THEN
      MATCH_MP_TAC EC_ZERO_COMPONENT_SUB THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~({R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6) p /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} = {NONE})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
      EC_ZERO_COMPONENT_RESIDUE_TORSION_CARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[CARD_SING; PRIME_1]
     `!s:(A#A)option->bool p. prime p ==> CARD s = p ==> ~(s = {NONE})`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~({R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) p /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} =
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int (k:A ring) A6) p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
      EC_TORSION_RESIDUE_NOT_ZERO_COMPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `R0:(A#A)option` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `R0:(A#A)option`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_DECOMPOSITION_SIGN_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `psi:(A->A)->int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pm1") (CONJUNCTS_THEN2
    (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "ine")
    (LABEL_TAC "sgn")))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m)
        ==> g IN group_carrier
                  (galois_group(subfield_generated k {},k)
                     (I:A->A))`
  (LABEL_TAC "gal") THENL
   [SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g n R. g IN group_carrier
                 (decomposition_group(subfield_generated k {},k)
                    I m) /\
            R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) n
            ==> ec_map (g:A->A) R IN
                ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) n`
  (LABEL_TAC "gtors") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `g:A->A`] EC_GALOIS_GROUP_EC_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "gal" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPECL [`n:num`; `R:(A#A)option`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[I_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g R. g IN group_carrier
                (decomposition_group(subfield_generated k {},k) I m) /\
          R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) p /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
          ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
               (ec_map (g:A->A) R)`
  (LABEL_TAC "dstab") THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EC_ZERO_COMPONENT_DECOMPOSITION THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(R:(A#A)option) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g R. g IN group_carrier
                (decomposition_group(subfield_generated k {},k) I m) /\
          R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) p
          ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
               (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6)
                 (ec_map (g:A->A) R)
                 (if (psi:(A->A)->int) g = &1
                  then ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) R
                  else R))`
  (LABEL_TAC "sgnp") THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    USE_THEN "sgn" MATCH_MP_TAC THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pm1" ACCEPT_TAC; USE_THEN "mul" ACCEPT_TAC;
    USE_THEN "ine" ACCEPT_TAC; USE_THEN "dstab" ACCEPT_TAC;
    USE_THEN "sgnp" ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `a:num`; `R:(A#A)option`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`;
                 `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int (k:A ring) A6) p /\
                       ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`;
                 `g:A->A`; `a:num`; `(psi:(A->A)->int) g`;
                 `R:(A#A)option`] STL_DET_ACTION_CORE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "gtors" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `Q:(A#A)option` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "gtors" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "dstab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "pm1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ec_map (g:A->A) Q IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) p`
      ASSUME_TAC THENL
       [USE_THEN "gtors" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THENL
       [MATCH_MP_TAC MRB_TORS_SUB; MATCH_MP_TAC STL_TORS_ADD] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "sgnp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`P:(A#A)option`; `Q:(A#A)option`; `z:A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`; `g:A->A`; `z:A`]
      EC_GALOIS_REP_DET_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[I_THM];
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* Inertia acts on the displacements h R - R by its cyclotomic exponent.     *)

let EC_INERTIA_DISPLACEMENT_CYCLOTOMIC = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m g h c R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p /\
        g IN group_carrier (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
        h IN group_carrier (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
        (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
             ==> g z = ring_pow k z c) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p
        ==> ec_map g (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                       (ec_map h R)
                       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) R)) =
            group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6))
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (ec_map h R)
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) R))
             c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `g:A->A`]
    ORA_INERTIA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `h:A->A`]
    ORA_INERTIA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_map (h:A->A) R IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `h:A->A`] EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`p:num`; `R:(A#A)option`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_STABLE_LINE_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:(A->A)->int` MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "ine") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "act")))))) THEN
  REMOVE_THEN "act" (MP_TAC o SPECL
   [`g:A->A`; `c:num`;
    `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6)
       (ec_map (h:A->A) R)
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) R)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MRB_TORS_SUB THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_INERTIA_ZERO_COMPONENT_SUB THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(R:(A#A)option) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) p` THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM]];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "ine" (MP_TAC o SPEC `g:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MUL_RID; GROUP_ZPOW_POW]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary line, and Frey packages with p | abc.                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* E_0[n] as a subgroup, and Galois displacements in E[n].                   *)
(* ------------------------------------------------------------------------- *)

(* A predicate containing the identity and closed under x y^-1 cuts a      *)
(* subgroup out of any subgroup.                                             *)

(* E_0[n] at a place over a prime is a subgroup.                             *)

let ORF_ZERO_TORS_SUBGROUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q
        ==> {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) n /\
                 ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
            subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC STL_SUBGROUP_SUB THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ec_zero_component];
    ASM_REWRITE_TAC[IN] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_ZERO_COMPONENT_SUB THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[]]);;

(* The Galois group over the prime field moves R in E[n] by a point of E[n]. *)

let ORF_GALOIS_DISPLACEMENT_TORS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 g n R.
        field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        g IN group_carrier
              (galois_group(subfield_generated k {},k) I) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) n
        ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             (ec_map g R)
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R) IN
            ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `n:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)`;
    `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) n`;
    `ec_map (g:A->A) R`;
    `ec_neg (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) R`] IN_SUBGROUP_MUL) THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)`;
    `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) n`;
    `R:(A#A)option`] IN_SUBGROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ORA_GALOIS_TORS THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary line at a multiplicative prime (every prime p): L = E_0[p]   *)
(* is a subgroup, proper by EC_TORSION_RESIDUE_NOT_ZERO_COMPONENT, and       *)
(* absorbs the inertia displacements g R - R                                 *)
(* (EC_INERTIA_ZERO_COMPONENT_SUB). With the good ordinary case              *)
(* (EC_GALOIS_ORDINARY_LINE_GOOD) for models semistable at p.                *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_ORDINARY_LINE_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p
        ==> ?L. L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) /\
                L SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) p /\
                ~(L = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) p) /\
                !g R. g IN group_carrier
                            (inertia_group (subfield_generated k {},k)
                              I (subring_generated k v) m) /\
                      R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) p
                      ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                           (ec_map g R)
                           (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) R) IN L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  EXISTS_TAC
   `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int (k:A ring) A6) p /\
         ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORF_ZERO_TORS_SUBGROUP THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
      EC_TORSION_RESIDUE_NOT_ZERO_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:(A#A)option` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `R:(A#A)option`) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `g:A->A`]
      ORA_INERTIA_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ORF_GALOIS_DISPLACEMENT_TORS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_INERTIA_ZERO_COMPONENT_SUB THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(R:(A#A)option) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) p` THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM]]]);;

let EC_GALOIS_ORDINARY_LINE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        valuation_lies_over k (v,m) p /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) \/
         ?x y. SOME(x,y) IN
               ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) p /\ x IN v)
        ==> ?L. L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) /\
                L SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) p /\
                ~(L = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) p) /\
                !g R. g IN group_carrier
                            (inertia_group (subfield_generated k {},k)
                              I (subring_generated k v) m) /\
                      R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) p
                      ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                           (ec_map g R)
                           (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) R) IN L`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MATCH_MP_TAC EC_GALOIS_ORDINARY_LINE_MULTIPLICATIVE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_GALOIS_ORDINARY_LINE_GOOD THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve at its exponent p when p divides abc: multiplicative       *)
(* there, so the ordinary line exists, and some p-torsion point outside E_0  *)
(* has integral x.                                                           *)
(* ------------------------------------------------------------------------- *)

let ORF_FREY_MULTIPLICATIVE = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        (&p:int) divides (a * b * c)
        ==> ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
            prime p /\
            (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
            ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [UNDISCH_TAC `frey_package (a,b,c,p)` THEN SIMP_TAC[frey_package];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                  `A3:int`; `A4:int`; `A6:int`; `p:num`]
      FREY_CURVE_INT_DISC_DIVIDES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT_SEMISTABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
  ASM_REWRITE_TAC[]);;

let FREY_INERTIA_FILTRATION_DVD_ABC = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        (&p:int) divides (a * b * c) /\
        valuation_lies_over k (v,m) p
        ==> ?M. M subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) /\
                M SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) p /\
                ~(M = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) p) /\
                !g R. g IN group_carrier
                            (inertia_group (subfield_generated k {},k)
                              I (subring_generated k v) m) /\
                      R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) p
                      ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                           (ec_map g R)
                           (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) R) IN M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] ORF_FREY_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_GALOIS_ORDINARY_LINE_MULTIPLICATIVE THEN
  ASM_REWRITE_TAC[]);;

let FREY_TORSION_INTEGRAL_DVD_ABC = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        (&p:int) divides (a * b * c) /\
        valuation_lies_over k (v,m) p
        ==> ?x y. SOME(x,y) IN
                  ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p /\
                  x IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] ORF_FREY_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_TORSION_RESIDUE_NOT_ZERO_COMPONENT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ZCC_ZERO_COMPONENT_SOME] THEN
  REWRITE_TAC[ec_zero_component] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The at-p filtration E_0[p^e].                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A Bezout identity n a = l b + 1 writes x as (x^n)^a (x^l)^(-b).           *)
(* ------------------------------------------------------------------------- *)

let PMF_GROUP_BEZOUT = prove
 (`!G (x:A) n l a b.
        x IN group_carrier G /\ n * a = l * b + 1
        ==> group_mul G (group_pow G (group_pow G x n) a)
                        (group_inv G (group_pow G (group_pow G x l) b)) = x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
  REWRITE_TAC[ARITH_RULE `(l:num) * b + 1 = 1 + l * b`] THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; GSYM GROUP_MUL_ASSOC; GROUP_POW;
               GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* MRE_ZERO_COMPONENT_COPRIME with l R in E_0 instead of l R = O: if n R and *)
(* l R are in E_0 with n prime to l, so is R.                                *)
(* ------------------------------------------------------------------------- *)

let PMF_ZERO_COMPONENT_COPRIME = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m l n R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R /\
        coprime(n,l) /\ ~(l = 1) /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           R n) /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           R l)
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(R:(A#A)option) IN
    group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P j. ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int (k:A ring) A6) P
          ==> ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int (k:A ring) A6)
               (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int (k:A ring) A6)) P j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) P j IN
      group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6))`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `l:num`] COPRIME_BEZOUT_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_TAC `b:num`)) THEN
  MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)`;
                 `R:(A#A)option`; `n:num`; `l:num`; `a:num`; `b:num`]
    PMF_GROUP_BEZOUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EC_ZERO_COMPONENT_SUB THEN EXISTS_TAC `q:num` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC MRE_ZERO_COMPONENT_POW THEN EXISTS_TAC `q:num` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MRE_TORSION_SHALLOW with l R in E_0 instead of R in E[l]: the multiples  *)
(* t R, 0 < t < l, of a point R outside E_0 are shallow points near the     *)
(* node.                                                                     *)
(* ------------------------------------------------------------------------- *)

let PMF_TORSION_SHALLOW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) l R t.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        prime l /\ ~(l = 2) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           R l) /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R /\
        0 < t /\ t < l
        ==> ?x y. group_pow
                   (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) R t = SOME(x,y) /\
                  ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) (SOME(x,y)) /\
                  ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y)) /\
                  ring_sub k x x0 IN m /\ ~(x = x0) /\
                  &0 < w(ring_sub k x x0) /\
                  &2 * w(ring_sub k x x0) <
                  w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
    STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 1) /\ 3 <= l` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(l = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `P = group_pow
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                   ring_of_int k A3,ring_of_int k A4,
                   ring_of_int (k:A ring) A6)) R t` THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) P`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(P:(A#A)option) IN
      group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6))`
    MP_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[IN];
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (P:(A#A)option)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                   (R:(A#A)option)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC PMF_ZERO_COMPONENT_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `l:num`; `t:num`] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_LT];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (P:(A#A)option)` THEN
  UNDISCH_TAC
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) P` THEN
  UNDISCH_TAC
   `group_pow
     (ec_group(k,ring_of_int k A1,ring_of_int k A2,
               ring_of_int k A3,ring_of_int k A4,
               ring_of_int (k:A ring) A6)) R t = P` THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_zero_component]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_sub k x x0 IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_div k (ring_pow k (ring_sub k x x0) 2)
       (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (v:A->bool))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                   (R:(A#A)option)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC PMF_ZERO_COMPONENT_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `l:num`; `t * 2`] THEN
    ASM_SIMP_TAC[COPRIME_LMUL; PRIME_COPRIME_LT; ARITH_RULE `0 < 2`;
                 ARITH_RULE `3 <= l ==> 2 < l`] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; IN] THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x:A,y:A)`] GROUP_POW_2) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EC_ZERO_COMPONENT_ADD_ANTIPODAL THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `x0:A`; `y0:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = x0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_div k (ring_pow k (ring_sub k x0 x0) 2)
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (v:A->bool))` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_ZERO; ARITH_EQ; ring_div;
                 RING_MUL_LZERO; RING_INV] THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv") (K ALL_TAC)))) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "m" (MP_TAC o SPEC `ring_sub k x x0:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(ring_div k (ring_pow k (ring_sub k x x0) 2)
       (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (v:A->bool))` THEN
  REMOVE_THEN "divv" (MP_TAC o SPECL
   [`ring_pow k (ring_sub k x x0) 2:A`;
    `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x x0:A`; `2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* (l R) - R = (l - 1) R in any group, for l <> 0.                           *)
(* ------------------------------------------------------------------------- *)

let PMF_GROUP_POW_PRED = prove
 (`!G (x:A) l.
        x IN group_carrier G /\ ~(l = 0)
        ==> group_mul G (group_pow G x l) (group_inv G x) =
            group_pow G x (l - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(l:num) = (l - 1) + 1`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
  THENL [UNDISCH_TAC `~(l = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; GSYM GROUP_MUL_ASSOC; GROUP_POW;
               GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* MRE_TORSION_W with l T in E_0 instead of T in E[l]: a point T near the    *)
(* node with l T in E_0 is shallow and l w(X) = j w(F0) with 1 <= j,         *)
(* 2 j < l. At t = l - 1 the multiple (l - 1) T = l T + (-T) has the level   *)
(* and the branch of -T (EC_LEVEL_ADD_ZERO_COMPONENT).                       *)
(* ------------------------------------------------------------------------- *)

let PMF_TORSION_W = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) l x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        prime l /\ ~(l = 2) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           (SOME(x,y)) l) /\
        ring_sub k x x0 IN m
        ==> ~(x = x0) /\ &0 < w(ring_sub k x x0) /\
            &2 * w(ring_sub k x x0) <
            w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
            ?j. 1 <= j /\ 2 * j < l /\
                &l * w(ring_sub k x x0) =
                &j * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 1) /\ 3 <= l` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(l = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. 0 < t /\ t < l
        ==> ?x' y'. group_pow
                     (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)) (SOME(x,y)) t =
                    SOME(x',y') /\
                    ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) (SOME(x',y')) /\
                    ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                      (SOME(x',y')) /\
                    ring_sub k x' x0 IN m /\ ~(x' = x0) /\
                    &0 < w(ring_sub k x' x0) /\
                    &2 * w(ring_sub k x' x0) <
                    (w:A->real)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  (LABEL_TAC "sh") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PMF_TORSION_SHALLOW THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `l:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x,y)) /\
    SOME(x,y) IN
    group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
   (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
  USE_THEN "sh" (MP_TAC o SPEC `1`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `3 <= l` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)`;
                 `SOME(x:A,y:A)`] GROUP_POW_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!t. 1 <= t /\ t < l
        ==> ?x' y' e.
              group_pow
               (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6)) (SOME(x,y)) t = SOME(x',y') /\
              (if ring_sub k
                   (ring_div k (ring_sub k y' y0) (ring_sub k x' x0))
                   (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN m
               then w(ring_sub k x' x0)
               else w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) -
                    w(ring_sub k x' x0)) =
              &t * (w:A->real)(ring_sub k x x0) -
              &e * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  (LABEL_TAC "ind") THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ARITH_RULE `~(1 <= 0)`]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
    ASM_CASES_TAC `t = 0` THENL
     [MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `0`] THEN
      ASM_REWRITE_TAC[group_pow; ec_add] THEN
      SUBGOAL_THEN
       `ring_div k (ring_sub k y y0) (ring_sub k x x0) IN
        ring_carrier (k:A ring)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; ARITH_RULE `SUC 0 = 1`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (term_match [] `1 <= t /\ t < l`) (lhand(concl th)))) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC t < l` THEN UNDISCH_TAC `~(t = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A`
      (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "ih"))))) THEN
    USE_THEN "sh" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC t < l` THEN UNDISCH_TAC `~(t = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1]) THEN
    USE_THEN "sh" (MP_TAC o SPEC `SUC t`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC t < l` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
       (SOME(x,y)) (SOME(x2,y2)) = SOME(x3,y3)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        can (term_match [] `group_pow G P (SUC t) = SOME(x3:A,y3:A)`)
        (concl th))) THEN
      ASM_REWRITE_TAC[group_pow];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `w:A->real`; `x:A`; `y:A`; `x2:A`; `y2:A`;
                   `x3:A`; `y3:A`] MRE_STEP) THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "ih" MP_TAC THEN
    ASM_CASES_TAC
     `ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))
                 (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN
      (m:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `e:num`];
      MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `e:num`];
      MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `SUC e`];
      MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `e:num`]] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "ind" (MP_TAC o SPEC `l - 1`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `3 <= l` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A`
    (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "lev"))))) THEN
  USE_THEN "sh" (MP_TAC o SPEC `l - 1`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `3 <= l` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
   (fun th -> rand(concl th) = `SOME(x2:A,y2:A)`)) THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring)) /\
    ring_sub k x2 x0 IN ring_carrier k /\
    ~(ring_sub k x2 x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv") (LABEL_TAC "divm")))) THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [USE_THEN "divm" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
      `ring_pow k (ring_sub k x x0) 2:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x x0:A`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x:A`; `y:A`] MRE_NEG_BRANCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) (SOME(x,y)) l) /\
    ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6)
     (SOME(x,ring_neg k (ring_add k y (ring_add k
        (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3)))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6)) (SOME(x:A,y:A)) l IN
        group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int (k:A ring) A6))`
      MP_TAC THENL
       [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[IN]];
      MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                     `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                     `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
      ASM_REWRITE_TAC[ec_neg]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) (SOME(x,y)) l)
     (SOME(x,ring_neg k (ring_add k y (ring_add k
        (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3))))) =
    SOME(x2,y2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x:A,y:A)`; `l:num`] PMF_GROUP_POW_PRED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `3 <= l` THEN ARITH_TAC;
      ASM_REWRITE_TAC[ec_neg]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`;
                 `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)) (SOME(x:A,y:A)) l`;
                 `x:A`;
                 `ring_neg k (ring_add k y (ring_add k
                    (ring_mul k (ring_of_int k A1) x)
                    (ring_of_int k A3))):A`]
    EC_LEVEL_ADD_ZERO_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1]) THEN
  SUBGOAL_THEN `(w:A->real)(ring_sub k x2 x0) = w(ring_sub k x x0)`
  ASSUME_TAC THENL
   [MAP_EVERY (fun lab -> REMOVE_THEN lab (MP_TAC o SPECL
      [`ring_sub k x2 x0:A`; `ring_sub k x x0:A`])) ["divv"; "divm"] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))
                 (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN
      (m:A->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ring_div k (ring_sub k (ring_neg k (ring_add k y (ring_add k
         (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3)))) y0)
         (ring_sub k x x0):A`;
      `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`;
      `ring_div k (ring_sub k y y0) (ring_sub k x x0):A`] MRE_M_TRANS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_DIV THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      (K ALL_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "lev" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `3 <= l ==> 1 <= l`] THEN
  DISCH_TAC THEN EXISTS_TAC `e + 1` THEN
  SUBGOAL_THEN
   `&l * (w:A->real)(ring_sub k x x0) =
    &(e + 1) * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[ARITH_RULE `1 <= e + 1`]] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC MRE_LEVEL_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`(w:A->real)(ring_sub k x x0)`;
    `(w:A->real)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`] THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= e + 1`]);;

(* ------------------------------------------------------------------------- *)
(* CTA_NEAR_NODE with l R in E_0 instead of R in E[l]: a point R outside E_0 *)
(* with l R in E_0 (l an odd prime) is near the node, shallow, with an      *)
(* integral slope close to a tangent, and l w(X) = j w(F0) with 1 <= j,      *)
(* 2 j < l.                                                                  *)
(* ------------------------------------------------------------------------- *)

let PMF_NEAR_NODE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) l R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        prime l /\ ~(l = 2) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           R l) /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> ?x y j. R = SOME(x,y) /\
                    ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) (SOME(x,y)) /\
                    ring_sub k x x0 IN m /\ ~(x = x0) /\
                    ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                     (ring_pow k (ring_sub k x x0) 2) IN m /\
                    ring_div k (ring_sub k y y0) (ring_sub k x x0) IN v /\
                    ring_sub k
                     (ring_add k
                       (ring_pow k (ring_div k (ring_sub k y y0)
                                     (ring_sub k x x0)) 2)
                       (ring_mul k (ring_of_int k A1)
                         (ring_div k (ring_sub k y y0) (ring_sub k x x0))))
                     (ring_add k (ring_of_int k A2)
                                 (ring_mul k (ring_of_num k 3) x0)) IN m /\
                    1 <= j /\ 2 * j < l /\
                    &l * w(ring_sub k x x0) =
                    &j * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
    STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THEN
  UNDISCH_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) (R:(A#A)option) l)` THEN
  UNDISCH_TAC
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) (R:(A#A)option)` THEN
  SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_zero_component]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_sub k x x0 IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `l:num`; `x:A`; `y:A`] PMF_TORSION_W) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k x x0 IN ring_carrier k /\
      ~(ring_sub k x x0 = ring_0 (k:A ring))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER) THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
      MRE_VAL_RULES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "divm")))) THEN
    REMOVE_THEN "divm" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
      `ring_pow k (ring_sub k x x0) 2:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x x0:A`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two identities in abelian groups: (s - y) - (s - x) = x - y, and          *)
(* n (s - u) = n s when n u = 0.                                             *)
(* ------------------------------------------------------------------------- *)

let PMF_ABELIAN_SUB_SUB = prove
 (`!G s x y:A.
        abelian_group G /\ s IN group_carrier G /\ x IN group_carrier G /\
        y IN group_carrier G
        ==> group_mul G (group_mul G s (group_inv G y))
                        (group_inv G (group_mul G s (group_inv G x))) =
            group_mul G x (group_inv G y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM group_div] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_DIV_DIV; GROUP_DIV_REFL; GROUP_MUL_LID;
               GROUP_DIV]);;

let PMF_POW_SUB_TORS = prove
 (`!G s u:A n.
        abelian_group G /\ s IN group_carrier G /\ u IN group_carrier G /\
        group_pow G u n = group_id G
        ==> group_pow G (group_mul G s (group_inv G u)) n =
            group_pow G s n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW] THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative odd prime p, a point S with p S in E_0 is congruent   *)
(* modulo E_0 to a p-torsion point. Otherwise every S - U, U in E[p], lies   *)
(* outside E_0 with p (S - U) = p S in E_0, so it has a level and a branch   *)
(* (PMF_NEAR_NODE), hence one of p - 1 classes; two points of E[p] in the    *)
(* same class differ by an element of E_0[p] (CTA_SAME_CLASS), and E[p]      *)
(* would have at most (p - 1) p < p^2 points (CTA_CARD_CLASSES, with p       *)
(* points in E_0[p] by EC_ZERO_COMPONENT_RESIDUE_TORSION_CARD).              *)
(* ------------------------------------------------------------------------- *)

let PMF_LIFT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) S /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           S p)
        ==> ?U. U IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p /\
                ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                 (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   S
                   (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) U))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
    ASSUME_TAC THENL
     [STRIP_ASSUME_TAC th THEN
      ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_TANGENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
      (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_ZERO_COMPONENT_RESIDUE_TORSION_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; GSYM ec_tors] THEN
  ABBREV_TAC
   `t = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6) p` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `z = {R | R IN t /\
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:(A#A)option->bool) SUBSET t` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!U. U IN t
        ==> ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6) U /\
            group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int (k:A ring) A6)) U p = NONE`
  (LABEL_TAC "tc") THENL
   [EXPAND_TAC "t" THEN SIMP_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!P Q. ~(!U:(A#A)option. P U ==> ~Q U) ==> ?U. P U /\ Q U`) THEN
  DISCH_THEN(LABEL_TAC "no") THEN
  MP_TAC(BETA_RULE(ISPECL
   [`t:(A#A)option->bool`; `z:(A#A)option->bool`;
    `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `\(U:(A#A)option) (i:num).
       ?x y j. ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) S
                (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) U) = SOME(x,y) /\
               ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) (SOME(x,y)) /\
               ring_sub k x x0 IN m /\ ~(x = x0) /\
               ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_sub k x x0) 2) IN m /\
               ring_div k (ring_sub k y y0) (ring_sub k x x0) IN v /\
               ring_sub k
                (ring_add k
                  (ring_pow k (ring_div k (ring_sub k y y0)
                                (ring_sub k x x0)) 2)
                  (ring_mul k (ring_of_int k A1)
                    (ring_div k (ring_sub k y y0) (ring_sub k x x0))))
                (ring_add k (ring_of_int k A2)
                            (ring_mul k (ring_of_num k 3) (x0:A))) IN m /\
               1 <= j /\ 2 * j < (p:num) /\
               &p * (w:A->real)(ring_sub k x x0) =
               &j * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
               (if ring_sub k (ring_div k (ring_sub k y y0) (ring_sub k x x0))
                     (a:A) IN m
                then j else p - j) = i + 1`;
    `p - 1`] CTA_CARD_CLASSES)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `U:(A#A)option` THEN DISCH_TAC THEN
      USE_THEN "tc" (MP_TAC o SPEC `U:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                     `y0:A`; `w:A->real`; `p:num`;
                     `ec_add (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int (k:A ring) A6) S
                       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) U)`]
        PMF_NEAR_NODE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL
           [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int (k:A ring) A6)`;
            `S:(A#A)option`; `U:(A#A)option`; `p:num`] PMF_POW_SUB_TORS) THEN
          ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
          ASM_REWRITE_TAC[];
          USE_THEN "no" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
        (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN
      ABBREV_TAC
       `c = if ring_sub k (ring_div k (ring_sub k y y0) (ring_sub k x x0))
                 (a:A) IN m
            then j else (p:num) - j` THEN
      MP_TAC(ISPECL
       [`p:num`; `j:num`;
        `ring_sub k (ring_div k (ring_sub k y y0) (ring_sub k x x0))
           (a:A) IN m`; `c:num`] CTA_CLASS_NZ) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXISTS_TAC `c - 1` THEN CONJ_TAC THENL
       [UNDISCH_TAC `(c:num) < p` THEN UNDISCH_TAC `~(c = 0)` THEN ARITH_TAC;
        MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `j:num`] THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(c = 0)` THEN ARITH_TAC];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`U1:(A#A)option`; `U2:(A#A)option`; `i:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A` (X_CHOOSE_THEN `j1:num`
        STRIP_ASSUME_TAC)))
     (X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A` (X_CHOOSE_THEN `j2:num`
        STRIP_ASSUME_TAC)))) THEN
    USE_THEN "tc" (MP_TAC o SPEC `U1:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "tc" (MP_TAC o SPEC `U2:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `j1:num = j2 /\
      (ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) a
       IN m <=>
       ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) (a:A)
       IN m)`
    MP_TAC THENL
     [MATCH_MP_TAC CTA_CLASS_ARITH THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)] THEN
    EXISTS_TAC
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) U1
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) U2)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CTA_EC_SUB_ADD THEN
      ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "z" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "t" THEN MATCH_MP_TAC MRB_TORS_SUB THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) U1
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) U2) =
      ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x2,y2))
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x1,y1)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,
                  ring_of_int (k:A ring) A6)`;
        `S:(A#A)option`; `U1:(A#A)option`; `U2:(A#A)option`]
       PMF_ABELIAN_SUB_SUB) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MATCH_MP_TAC CTA_SAME_CLASS THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `x0:A`; `y0:A`; `w:A->real`; `a:A`; `b:A`; `p:num`;
      `j2:num`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[NOT_LE; EXP_2; LT_MULT_RCANCEL] THEN
    UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Counting through a homomorphism: CARD s = CARD(kernel) * CARD(image) for  *)
(* a finite subgroup s.                                                      *)
(* ------------------------------------------------------------------------- *)

let PMF_HOM_CARD = prove
 (`!G H (f:A->B) s t c.
        group_homomorphism(G,H) f /\ s subgroup_of G /\ FINITE s /\
        IMAGE f s = t /\ {x | x IN s /\ f x = group_id H} = c
        ==> CARD s = CARD c * CARD t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`; `H:B group`; `f:A->B`]
    CARD_GROUP_KERNEL_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               group_kernel; group_image] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* E_0[n] is a subgroup (E[n] and E_0 are closed under the group laws).      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* At a multiplicative odd prime p, E_0[p^e] has p^e points. Multiplication  *)
(* by p maps E_0[p^(e+1)] onto E_0[p^e] (PMF_LIFT gives preimages in E_0)    *)
(* with kernel E_0[p], which has p points                                    *)
(* (EC_ZERO_COMPONENT_RESIDUE_TORSION_CARD).                                 *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_PPOWER_TORSION_CARD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m e.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p
        ==> FINITE {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) (p EXP e) /\
                        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} /\
            CARD {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) (p EXP e) /\
                      ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} =
            p EXP e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6)) NONE n = NONE`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ec_add]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> FINITE {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int (k:A ring) A6) n /\
                        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int (k:A ring) A6) n` THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `n:num`] EC_TORSION_CARD) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; GSYM ec_tors] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_EQ_0] THEN
  SPEC_TAC(`e:num`,`e:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP] THEN
    SUBGOAL_THEN
     `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6) 1 /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} =
      {NONE}`
    SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_SING]] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY; ec_tors] THEN
    X_GEN_TAC `R:(A#A)option` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int (k:A ring) A6)`;
                     `R:(A#A)option`] GROUP_POW_1) THEN
      ASM_REWRITE_TAC[IN] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[ec_curve; ec_zero_component]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `\R:(A#A)option.
       group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)) R p`;
    `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6) (p EXP SUC e) /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`;
    `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6) (p EXP e) /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`;
    `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6) p /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`]
   PMF_HOM_CARD) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[EXP] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
      EC_ZERO_COMPONENT_RESIDUE_TORSION_CARD) THEN
    ASM_SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_POWERING THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORF_ZERO_TORS_SUBGROUP THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[EXP_EQ_0];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `S:(A#A)option` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `R:(A#A)option`
        (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(R:(A#A)option) IN
        group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int (k:A ring) A6))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN
         `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int (k:A ring) A6)) R p IN
          group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int (k:A ring) A6))`
        MP_TAC THENL
         [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[IN]];
        ASM_SIMP_TAC[GSYM GROUP_POW_MUL; GSYM(CONJUNCT2 EXP)];
        MATCH_MP_TAC MRE_ZERO_COMPONENT_POW THEN EXISTS_TAC `p:num` THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                     `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                     `ring_of_int k A6:A`; `p:num`; `S:(A#A)option`]
        EC_MUL_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `S0:(A#A)option` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`;
                     `S0:(A#A)option`] PMF_LIFT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `U:(A#A)option` MP_TAC) THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6)`;
        `S0:(A#A)option`; `U:(A#A)option`; `p:num`] PMF_POW_SUB_TORS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      EXISTS_TAC
       `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) S0
         (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) U)` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6)
         (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6) S0
          (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) U))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[EXP] THEN
      MP_TAC(ISPECL
       [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6)`;
        `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6) S0
          (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) U)`;
        `p:num`; `p EXP e`] GROUP_POW_MUL) THEN
      ASM_REWRITE_TAC[IN]];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; ec_tors] THEN
    X_GEN_TAC `R:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) R` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `R:(A#A)option`; `p:num`; `p EXP e`] GROUP_POW_MUL) THEN
    ASM_REWRITE_TAC[IN; GSYM(CONJUNCT2 EXP)] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC
     `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) R p = NONE` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* E_0[p^e] is a subgroup with p^e points, stable under the decomposition    *)
(* group, and it absorbs the inertia displacements g R - R of E[p^e]         *)
(* (EC_INERTIA_ZERO_COMPONENT_SUB).                                          *)
(* ------------------------------------------------------------------------- *)

let EC_ATP_FILTRATION_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m e.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p
        ==> {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) (p EXP e) /\
                 ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
            subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) /\
            CARD {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) (p EXP e) /\
                      ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} =
            p EXP e /\
            (!g R. g IN group_carrier
                         (decomposition_group (subfield_generated k {},
                                               k) I m) /\
                   R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) (p EXP e) /\
                   ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
                   ==> ec_map g R IN
                       ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) (p EXP e) /\
                       ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                        (ec_map g R)) /\
            (!g R. g IN group_carrier
                         (inertia_group (subfield_generated k {},k)
                           I (subring_generated k v) m) /\
                   R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) (p EXP e)
                   ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                        (ec_map g R)
                        (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) R) IN
                       ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) (p EXP e) /\
                       ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                        (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)
                          (ec_map g R)
                          (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) R)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p EXP e`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over] o
    check (fun th -> can (term_match []
      `valuation_lies_over (k:A ring) (v,m) p`) (concl th))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORF_ZERO_TORS_SUBGROUP THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `e:num`]
      EC_ZERO_COMPONENT_PPOWER_TORSION_CARD) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
      ZCA_DECOMPOSITION_V) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC ORA_GALOIS_TORS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_ZERO_COMPONENT_DECOMPOSITION THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(R:(A#A)option) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM]];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `g:A->A`]
      ORA_INERTIA_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_curve(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) R`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(R:(A#A)option) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
        `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                 (p EXP e)`;
        `ec_map (g:A->A) R`;
        `group_inv (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) R`] IN_SUBGROUP_MUL) THEN
      ASM_SIMP_TAC[IN_SUBGROUP_INV; ORA_GALOIS_TORS];
      MATCH_MP_TAC EC_INERTIA_ZERO_COMPONENT_SUB THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecmultline_iface;;
type_invention_error := ellport_ecmultline_tie;;
