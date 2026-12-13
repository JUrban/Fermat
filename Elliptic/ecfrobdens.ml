(* ========================================================================= *)
(* Mod-3 representations agreeing with E[3] at Frobenius elements, under     *)
(* Frobenius density (frobenius_density of FLT/galrep.ml, always as a        *)
(* hypothesis).                                                              *)
(*                                                                           *)
(*   under Frobenius density, a representation into GL_2(Z/n) at finite      *)
(*   level with determinant the cyclotomic character and traces a_l at good  *)
(*   Frobenius elements has the characteristic polynomials of E[n]           *)
(*   everywhere (EC_GALOIS_CHARPOLY_EQ_OF_FROBENIUS_TRACE)                   *)
(*   for a semistable curve and such an rho onto GL_2(F_3): rho(I_q) has     *)
(*   order prime to q for q <> 3 (EC_INERTIA_IMAGE_COPRIME_MOD3), and if     *)
(*   inertia at 3 fixes a nonzero point of E[3], rho(I_3) has 2 elements     *)
(*   (EC_INERTIA_IMAGE_THREE_CARD_TWO)                                       *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmultline.ml";;
needs "Elliptic/ecordinary.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecfrobdens_iface = !the_interface;;
let ellport_ecfrobdens_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Characteristic polynomials agreeing at Frobenius elements.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The exceptional primes: n and the primes dividing a nonzero integer.      *)
(* ------------------------------------------------------------------------- *)

let CPF_FINITE_BAD = prove
 (`!n (d:int). ~(d = &0) ==> FINITE {p | p = n \/ (&p:int) divides d}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `0..(n + num_of_int(abs d))` THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LE_ADD];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
    ASM_REWRITE_TAC[INT_ABS_NUM] THEN
    MP_TAC(SPEC `abs d:int` INT_OF_NUM_OF_INT) THEN
    REWRITE_TAC[INT_ABS_POS] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    REWRITE_TAC[INT_OF_NUM_LE] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Equal characteristic polynomials everywhere.                              *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_CHARPOLY_EQ_OF_FROBENIUS_TRACE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n P Q (rho:(A->A)->int^2^2).
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime n /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) n (P,Q) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group (integer_mod_ring n)) rho /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group (integer_mod_ring n)) rho /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring n) (rho g) =
                 cyclotomic_character k n g) /\
        (!l v m f.
            prime l /\ ~(l = n) /\
            ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l f
            ==> ring_matrix_trace (integer_mod_ring n) (rho f) =
                ring_of_int (integer_mod_ring n)
                 (ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,A3 rem &l,
                           A4 rem &l,A6 rem &l)))
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_charpoly (integer_mod_ring n) (rho g) =
                    ring_matrix_charpoly (integer_mod_ring n)
                     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6) n (P,Q) g)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "kc kz gal fd disc pn basis hom fin det tr" THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring n`; `rho:(A->A)->int^2^2`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   n (P,Q)`;
    `{p | p = n \/ (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)}`]
   GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[I_THM] (ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`; `n:num`;
      `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(REWRITE_RULE[I_THM] (ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`; `n:num`;
      `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_FINITE_LEVEL)) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CPF_FINITE_BAD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                      (f:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `n:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    EC_GALOIS_REP_FROBENIUS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "tr" (MP_TAC o SPECL
     [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING_OF_INT; ec_trace; CARD_INTEGER_MOD_RING;
                 PRIME_IMP_NZ];
    REMOVE_THEN "det" (MP_TAC o SPEC `f:A->A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(REWRITE_RULE[I_THM] (ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`; `n:num`;
      `P:(A#A)option`; `Q:(A#A)option`; `f:A->A`] EC_GALOIS_REP_DET)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Inertia images away from 3.                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A homomorphic image of a subgroup whose elements all have p-th power 1    *)
(* (p prime) has order prime to every prime q <> p (Cauchy's theorem).       *)
(* ------------------------------------------------------------------------- *)

let ICP_GROUP_IMAGE_COPRIME = prove
 (`!(G:A group) (H:B group) (f:A->B) s p q.
        group_homomorphism(G,H) f /\ s subgroup_of G /\
        FINITE(group_carrier H) /\ prime p /\ prime q /\ ~(q = p) /\
        (!x. x IN s ==> group_pow H (f x) p = group_id H)
        ==> coprime(CARD(IMAGE f s),q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s subgroup_of H` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (f:A->B) s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; subgroup_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated H (IMAGE (f:A->B) s)`; `q:num`]
    CAUCHY_GROUP_THEOREM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->B) x IN group_carrier H` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; subgroup_of; SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
  ASM_MESON_TAC[DIVIDES_PRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* A 2x2 matrix with trace 2 and determinant 1 has cube 3 m - 2 in any ring, *)
(* so cube 1 over Z/3.                                                       *)
(* ------------------------------------------------------------------------- *)

let ICP_MAT2_CUBE_RING = prove
 (`!(r:A ring) a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_add r a d = ring_of_num r 2 /\
        ring_sub r (ring_mul r a d) (ring_mul r b c) = ring_1 r
        ==> ring_matrix_mul r (ring_mat2 a b c d)
             (ring_matrix_mul r (ring_mat2 a b c d) (ring_mat2 a b c d)) =
            ring_mat2
             (ring_sub r (ring_mul r (ring_of_num r 3) a) (ring_of_num r 2))
             (ring_mul r (ring_of_num r 3) b)
             (ring_mul r (ring_of_num r 3) c)
             (ring_sub r (ring_mul r (ring_of_num r 3) d) (ring_of_num r 2))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_MUL] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC);;

let ICP_MAT2_CUBE = prove
 (`!m:int^2^2.
        m IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_trace (integer_mod_ring 3) m =
        ring_of_num (integer_mod_ring 3) 2 /\
        ring_matrix_det (integer_mod_ring 3) m = ring_1 (integer_mod_ring 3)
        ==> group_pow (general_linear_group(integer_mod_ring 3)) m 3 =
            group_id(general_linear_group(integer_mod_ring 3))`,
  GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `3 = 1 + 2`] THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; GROUP_POW_2] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  UNDISCH_TAC
   `m IN group_carrier(general_linear_group(integer_mod_ring 3):
                       (int^2^2)group)` THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SUBST1_TAC(ISPEC `m:int^2^2` RING_MAT2_EXPAND) THEN
  SPEC_TAC(`(m:int^2^2)$2$2`,`d:int`) THEN
  SPEC_TAC(`(m:int^2^2)$2$1`,`c:int`) THEN
  SPEC_TAC(`(m:int^2^2)$1$2`,`b:int`) THEN
  SPEC_TAC(`(m:int^2^2)$1$1`,`a:int`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_MAT2] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add (integer_mod_ring 3) a d = ring_of_num (integer_mod_ring 3) 2`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_TRACE_MAT2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (integer_mod_ring 3)
     (ring_mul (integer_mod_ring 3) a d) (ring_mul (integer_mod_ring 3) b c) =
    ring_1 (integer_mod_ring 3)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_DET_MAT2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `a:int`; `b:int`; `c:int`; `d:int`]
    ICP_MAT2_CUBE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_EQ; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[INT_MUL_LZERO] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Coordinates in a basis P, Q of the n-torsion: a relation                  *)
(* P^i Q^j = P^i' Q^j' gives congruences mod n, and fr(fr R - R) = fr R - R  *)
(* gives fr(fr R) + R = 2 fr R, one column of (M - 1)^2 = 0 for the matrix M *)
(* of fr; over Z/n (n prime) M then has trace 2 and determinant 1.           *)
(* ------------------------------------------------------------------------- *)

let ICP_ABELIAN_SHIFT = prove
 (`!G x y z:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\
        group_mul G x (group_inv G y) = group_mul G y (group_inv G z)
        ==> group_mul G x z = group_mul G y y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_mul G y (z:A) = group_mul G z y` ASSUME_TAC THENL
   [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_mul G x (group_inv G y)) (group_mul G y (z:A))` THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x:A) IN group_carrier G`; `(y:A) IN group_carrier G`;
      `(z:A) IN group_carrier G`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[IMP_IMP] THEN GROUP_TAC;
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(y:A) IN group_carrier G`; `(z:A) IN group_carrier G`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[IMP_IMP] THEN GROUP_TAC]);;

let ICP_CD_POW_MOD = prove
 (`!G (P:A) Q n (cd:A->num#num) i j.
        P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        ~(n = 0) /\
        (!i j. i < n /\ j < n
               ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
                   (i,j))
        ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
            (i MOD n,j MOD n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `P:A`; `n:num`; `i:num`] FRC_POW_MOD) THEN
  MP_TAC(ISPECL [`G:A group`; `Q:A`; `n:num`; `j:num`] FRC_POW_MOD) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ]);;

let ICP_POW_PAIR_CONG = prove
 (`!G (P:A) Q n (cd:A->num#num) i j i' j'.
        P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        ~(n = 0) /\
        (!i j. i < n /\ j < n
               ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
                   (i,j)) /\
        group_mul G (group_pow G P i) (group_pow G Q j) =
        group_mul G (group_pow G P i') (group_pow G Q j')
        ==> (i == i') (mod n) /\ (j == j') (mod n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i MOD n,j MOD n) = (i' MOD n,j' MOD n)` MP_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `n:num`; `cd:A->num#num`;
                   `i:num`; `j:num`] ICP_CD_POW_MOD) THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `n:num`; `cd:A->num#num`;
                   `i':num`; `j':num`] ICP_CD_POW_MOD) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[PAIR_EQ; CONG]]);;

let ICP_POW_PAIR_MUL = prove
 (`!G (p:A) q a b c d.
        abelian_group G /\ p IN group_carrier G /\ q IN group_carrier G
        ==> group_mul G (group_mul G (group_pow G p a) (group_pow G q b))
                        (group_mul G (group_pow G p c) (group_pow G q d)) =
            group_mul G (group_pow G p (a + c)) (group_pow G q (b + d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `p:A`; `q:A`; `a:num`; `b:num`; `c:num`;
                 `d:num`; `1:num`; `1:num`] GRC_GROUP_POW_LINEAR) THEN
  ASM_SIMP_TAC[GROUP_POW_1; GROUP_MUL; GROUP_POW; MULT_CLAUSES]);;

let ICP_UNIPOTENT_VEC = prove
 (`!G (P:A) Q n (cd:A->num#num) fr R a b c d u w x y.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        ~(n = 0) /\
        (!i j. i < n /\ j < n
               ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
                   (i,j)) /\
        group_homomorphism(G,G) fr /\
        fr P = group_mul G (group_pow G P a) (group_pow G Q c) /\
        fr Q = group_mul G (group_pow G P b) (group_pow G Q d) /\
        fr R = group_mul G (group_pow G P u) (group_pow G Q w) /\
        R = group_mul G (group_pow G P x) (group_pow G Q y) /\
        fr(group_mul G (fr R) (group_inv G R)) =
        group_mul G (fr R) (group_inv G R)
        ==> ((a * u + b * w) + x == 2 * u) (mod n) /\
            ((c * u + d * w) + y == 2 * w) (mod n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["ab";"pc";"qc";"pn";"qn";"nz";"un";"hom";"fp";"fq";"fr";"r";"rel"]
   (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(R:A) IN group_carrier G /\ (fr:A->A) R IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fr" SUBST1_TAC THEN USE_THEN "r" SUBST1_TAC THEN
    SIMP_TAC[GROUP_MUL; GROUP_POW; ASSUME `(P:A) IN group_carrier G`;
             ASSUME `(Q:A) IN group_carrier G`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fr:A->A)(fr R) IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G ((fr:A->A)(fr R)) R = group_mul G (fr R) (fr R)`
  MP_TAC THENL
   [MATCH_MP_TAC ICP_ABELIAN_SHIFT THEN
    REWRITE_TAC[ASSUME `abelian_group(G:A group)`;
                ASSUME `(R:A) IN group_carrier G`;
                ASSUME `(fr:A->A) R IN group_carrier G`;
                ASSUME `(fr:A->A)(fr R) IN group_carrier G`] THEN
    REMOVE_THEN "rel" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    USE_THEN "hom" (fun th ->
      SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
               MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_INV;
               ASSUME `(R:A) IN group_carrier G`;
               ASSUME `(fr:A->A) R IN group_carrier G`]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fr:A->A)(fr R) =
    group_mul G (group_pow G P (a * u + b * w))
                (group_pow G Q (c * u + d * w))`
  SUBST1_TAC THENL
   [USE_THEN "fr" SUBST1_TAC THEN
    USE_THEN "hom" (fun th ->
      SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
               MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_POW;
               ASSUME `(P:A) IN group_carrier G`;
               ASSUME `(Q:A) IN group_carrier G`]) THEN
    USE_THEN "fp" SUBST1_TAC THEN USE_THEN "fq" SUBST1_TAC THEN
    MATCH_MP_TAC GRC_GROUP_POW_LINEAR THEN
    REWRITE_TAC[ASSUME `abelian_group(G:A group)`;
                ASSUME `(P:A) IN group_carrier G`;
                ASSUME `(Q:A) IN group_carrier G`];
    ALL_TAC] THEN
  USE_THEN "fr" SUBST1_TAC THEN USE_THEN "r" SUBST1_TAC THEN
  SIMP_TAC[ICP_POW_PAIR_MUL; ASSUME `abelian_group(G:A group)`;
           ASSUME `(P:A) IN group_carrier G`;
           ASSUME `(Q:A) IN group_carrier G`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `n:num`; `cd:A->num#num`;
                 `(a * u + b * w) + x:num`; `(c * u + d * w) + y:num`;
                 `u + u:num`; `w + w:num`] ICP_POW_PAIR_CONG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[MULT_2]]);;

let ICP_UNIPOTENT_ARITH = prove
 (`!n a b c d.
        prime n /\ a < n /\ b < n /\ c < n /\ d < n /\
        ((a * a + b * c) + 1 == 2 * a) (mod n) /\
        ((c * a + d * c) + 0 == 2 * c) (mod n) /\
        ((a * b + b * d) + 0 == 2 * b) (mod n) /\
        ((c * b + d * d) + 1 == 2 * d) (mod n)
        ==> ring_matrix_trace (integer_mod_ring n)
              (ring_mat2 (&a) (&b) (&c) (&d)) =
            ring_of_num (integer_mod_ring n) 2 /\
            ring_matrix_det (integer_mod_ring n)
              (ring_mat2 (&a) (&b) (&c) (&d)) =
            ring_1 (integer_mod_ring n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x < n ==> (&x:int) IN ring_carrier(integer_mod_ring n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  SUBGOAL_THEN `(&n:int) divides (&a + &d - &2) pow 3` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`((&a * &a + &b * &c) + &1 == &2 * &a:int) (mod &n)`;
      `((&c * &a + &d * &c) + &0 == &2 * &c:int) (mod &n)`;
      `((&c * &b + &d * &d) + &1 == &2 * &d:int) (mod &n)`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC;
    ASM_SIMP_TAC[PRIME_INT_DIVIDES_POW_EQ; ARITH_EQ] THEN
    UNDISCH_TAC `((&a * &a + &b * &c) + &1 == &2 * &a:int) (mod &n)` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC]);;

let ICP_UNIPOTENT_ABS = prove
 (`!G (P:A) Q n (cd:A->num#num) fr a b c d.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        prime n /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> FST(cd R) < n /\ SND(cd R) < n) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> group_mul G (group_pow G P (FST(cd R)))
                             (group_pow G Q (SND(cd R))) = R) /\
        (!i j. i < n /\ j < n
               ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
                   (i,j)) /\
        group_homomorphism(G,G) fr /\
        cd(fr P) = (a,c) /\ cd(fr Q) = (b,d) /\
        fr(group_mul G (fr P) (group_inv G P)) =
        group_mul G (fr P) (group_inv G P) /\
        fr(group_mul G (fr Q) (group_inv G Q)) =
        group_mul G (fr Q) (group_inv G Q)
        ==> ring_matrix_trace (integer_mod_ring n)
              (ring_mat2 (&a) (&b) (&c) (&d)) =
            ring_of_num (integer_mod_ring n) 2 /\
            ring_matrix_det (integer_mod_ring n)
              (ring_mat2 (&a) (&b) (&c) (&d)) =
            ring_1 (integer_mod_ring n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["ab";"pc";"qc";"pn";"qn";"pr";"lt";"eq";"un";"hom";"cp";"cq";
    "relp";"relq"]
   (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `fr:A->A`; `P:A`; `n:num`]
    GRA_HOM_TORSION) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `fr:A->A`; `Q:A`; `n:num`]
    GRA_HOM_TORSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:num) < n /\ (c:num) < n /\ (b:num) < n /\ (d:num) < n`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "lt" (fun th -> MP_TAC(SPEC `(fr:A->A) P` th) THEN
                               MP_TAC(SPEC `(fr:A->A) Q` th)) THEN
    ASM_REWRITE_TAC[FST; SND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fr:A->A) P = group_mul G (group_pow G P a) (group_pow G Q c) /\
    (fr:A->A) Q = group_mul G (group_pow G P b) (group_pow G Q d)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "eq" (fun th -> MP_TAC(SPEC `(fr:A->A) P` th) THEN
                               MP_TAC(SPEC `(fr:A->A) Q` th)) THEN
    ASM_REWRITE_TAC[FST; SND] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `n:num`; `cd:A->num#num`;
                 `fr:A->A`; `P:A`; `a:num`; `b:num`; `c:num`; `d:num`;
                 `a:num`; `c:num`; `1:num`; `0:num`] ICP_UNIPOTENT_VEC) THEN
  MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `n:num`; `cd:A->num#num`;
                 `fr:A->A`; `Q:A`; `a:num`; `b:num`; `c:num`; `d:num`;
                 `b:num`; `d:num`; `0:num`; `1:num`] ICP_UNIPOTENT_VEC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[GROUP_POW_0; GROUP_POW_1; GROUP_MUL_LID];
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[GROUP_POW_0; GROUP_POW_1; GROUP_MUL_RID];
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MATCH_MP_TAC ICP_UNIPOTENT_ARITH THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same for E[n] (n prime) and any g such that ec_map g is a group       *)
(* endomorphism with g(g R - R) = g R - R on E[n]: the matrix of g in a      *)
(* basis has trace 2 and determinant 1.                                      *)
(* ------------------------------------------------------------------------- *)

let ICP_EC_UNIPOTENT_TRACE_DET = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 n P Q (g:A->A).
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime n /\
        ec_torsion_basis (k,a1,a2,a3,a4,a6) n (P,Q) /\
        group_homomorphism (ec_group(k,a1,a2,a3,a4,a6),
                            ec_group(k,a1,a2,a3,a4,a6)) (ec_map g) /\
        (!R. R IN ec_tors (k,a1,a2,a3,a4,a6) n
             ==> ec_map g (ec_add (k,a1,a2,a3,a4,a6) (ec_map g R)
                                  (ec_neg (k,a1,a2,a3,a4,a6) R)) =
                 ec_add (k,a1,a2,a3,a4,a6) (ec_map g R)
                        (ec_neg (k,a1,a2,a3,a4,a6) R))
        ==> ring_matrix_trace (integer_mod_ring n)
              (ec_galois_rep (k,a1,a2,a3,a4,a6) n (P,Q) g) =
            ring_of_num (integer_mod_ring n) 2 /\
            ring_matrix_det (integer_mod_ring n)
              (ec_galois_rep (k,a1,a2,a3,a4,a6) n (P,Q) g) =
            ring_1 (integer_mod_ring n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_torsion_basis]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`] GRA_EC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_galois_rep] THEN
  MATCH_MP_TAC
   (ISPEC `ec_group(k:A ring,a1,a2,a3,a4,a6)` ICP_UNIPOTENT_ABS) THEN
  MAP_EVERY EXISTS_TAC
   [`P:(A#A)option`; `Q:(A#A)option`;
    `ec_torsion_coords (k:A ring,a1,a2,a3,a4,a6) n (P,Q)`;
    `ec_map (g:A->A)`] THEN
  ASM_REWRITE_TAC[PAIR] THEN
  SUBGOAL_THEN
   `group_mul (ec_group(k:A ring,a1,a2,a3,a4,a6)) =
    ec_add (k,a1,a2,a3,a4,a6) /\
    group_inv (ec_group(k:A ring,a1,a2,a3,a4,a6)) =
    ec_neg (k,a1,a2,a3,a4,a6)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over Q-bar, for a semistable integral model and g in the inertia group    *)
(* at a prime q <> n (n prime), rho_{E,n}(g) has trace 2 and determinant 1:  *)
(* it is 1 at good q (EC_GALOIS_REP_UNRAMIFIED) and unipotent at             *)
(* multiplicative q (EC_INERTIA_UNIPOTENT_MULTIPLICATIVE).                   *)
(* ------------------------------------------------------------------------- *)

let ICP_INERTIA_TRACE_DET = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n P Q q v m g.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        prime n /\ prime q /\ ~(q = n) /\ valuation_lies_over k (v,m) q /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) n (P,Q) /\
        g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> ring_matrix_trace (integer_mod_ring n)
              (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) n (P,Q) g) =
            ring_of_num (integer_mod_ring n) 2 /\
            ring_matrix_det (integer_mod_ring n)
              (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) n (P,Q) g) =
            ring_1 (integer_mod_ring n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q divides n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  ASM_CASES_TAC `(&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `n:num`; `P:(A#A)option`;
                   `Q:(A#A)option`] EC_GALOIS_REP_UNRAMIFIED) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `g:A->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_MATRIX_DET_1; RING_MATRIX_1_MAT2] THEN
    SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_1] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN CONV_TAC INT_REDUCE_CONV] THEN
  SUBGOAL_THEN `~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:A->A) IN group_carrier
                  (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `g:A->A`]
    EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM o CONJUNCT1) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC ICP_EC_UNIPOTENT_TRACE_DET THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
  MATCH_MP_TAC EC_INERTIA_UNIPOTENT_MULTIPLICATIVE THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `n:num`; `v:A->bool`; `m:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

let EC_INERTIA_IMAGE_COPRIME_MOD3 = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 (rho:(A->A)->int^2^2).
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group (integer_mod_ring 3)) rho /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group (integer_mod_ring 3)) rho /\
        IMAGE rho (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group (integer_mod_ring 3)) /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                 cyclotomic_character k 3 g) /\
        (!l v m f.
            prime l /\ ~(l = 3) /\
            ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l f
            ==> ring_matrix_trace (integer_mod_ring 3) (rho f) =
                ring_of_int (integer_mod_ring 3)
                 (ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,A3 rem &l,
                           A4 rem &l,A6 rem &l)))
        ==> !q v m.
              prime q /\ ~(q = 3) /\ valuation_lies_over k (v,m) q
              ==> coprime(CARD(IMAGE rho
                                (group_carrier
                                  (inertia_group(subfield_generated k {},k) I
                                    (subring_generated k v) m))),q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
    ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `3`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[RING_OF_INT; DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`; `P:(A#A)option`; `Q:(A#A)option`;
                 `rho:(A->A)->int^2^2`]
    EC_GALOIS_CHARPOLY_EQ_OF_FROBENIUS_TRACE) THEN
  ASM_REWRITE_TAC[PRIME_3] THEN DISCH_THEN(LABEL_TAC "cpf") THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `3`; `P:(A#A)option`; `Q:(A#A)option`]
    EC_GALOIS_REP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[I_THM; ARITH_EQ] THEN DISCH_TAC THEN
  MATCH_MP_TAC ICP_GROUP_IMAGE_COPRIME THEN
  MAP_EVERY EXISTS_TAC
   [`galois_group(subfield_generated k {},k) (I:A->A)`;
    `general_linear_group(integer_mod_ring 3):(int^2^2)group`; `3`] THEN
  ASM_REWRITE_TAC[PRIME_3] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
    MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN
    REWRITE_TAC[FINITE_INTEGER_MOD_RING; ARITH_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:A->A) IN group_carrier
                  (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group (integer_mod_ring 3)) h
        ==> (h:(A->A)->int^2^2) g IN
            group_carrier(general_linear_group (integer_mod_ring 3))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:(A->A)->int^2^2) g IN
    group_carrier(general_linear_group (integer_mod_ring 3)) /\
    ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                   ring_of_int k A3,ring_of_int k A4,
                   ring_of_int k A6) 3 (P,Q) (g:A->A) IN
    group_carrier(general_linear_group (integer_mod_ring 3))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`; `P:(A#A)option`; `Q:(A#A)option`;
                 `q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ICP_INERTIA_TRACE_DET) THEN
  ASM_REWRITE_TAC[PRIME_3] THEN STRIP_TAC THEN
  REMOVE_THEN "cpf" (MP_TAC o SPEC `g:A->A`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `(rho:(A->A)->int^2^2) g`;
                 `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) 3 (P,Q) (g:A->A)`]
    RING_MATRIX_CHARPOLY_EQ_2) THEN
  ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(rho:(A->A)->int^2^2) g IN
       group_carrier(general_linear_group (integer_mod_ring 3))`;
      `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int k A6) 3 (P,Q) (g:A->A) IN
       group_carrier(general_linear_group (integer_mod_ring 3))`] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN STRIP_TAC] THEN
  MATCH_MP_TAC ICP_MAT2_CUBE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inertia image at 3.                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: a 2x2 matrix over a ring is determined by the traces of its       *)
(* products with the invertible matrices (four suffice: 1, two transvections *)
(* and [0,1;1,1]), so a representation onto GL_2(r) whose traces agree with  *)
(* those of a second representation factors through it.                      *)
(* ------------------------------------------------------------------------- *)

let ITW_GL_TESTS = prove
 (`!r:A ring.
        ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r) IN
        group_carrier(general_linear_group r) /\
        ring_mat2 (ring_1 r) (ring_1 r) (ring_0 r) (ring_1 r) IN
        group_carrier(general_linear_group r) /\
        ring_mat2 (ring_1 r) (ring_0 r) (ring_1 r) (ring_1 r) IN
        group_carrier(general_linear_group r) /\
        ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_1 r) IN
        group_carrier(general_linear_group r)`,
  GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2;
              RING_0; RING_1] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1] THEN
  REWRITE_TAC[RING_RULE
   `ring_sub r (ring_mul r (ring_1 r) (ring_1 r))
               (ring_mul r (ring_0 r) (ring_0 r)) = ring_1 (r:A ring) /\
    ring_sub r (ring_mul r (ring_1 r) (ring_1 r))
               (ring_mul r (ring_1 r) (ring_0 r)) = ring_1 r /\
    ring_sub r (ring_mul r (ring_1 r) (ring_1 r))
               (ring_mul r (ring_0 r) (ring_1 r)) = ring_1 r /\
    ring_sub r (ring_mul r (ring_0 r) (ring_1 r))
               (ring_mul r (ring_1 r) (ring_1 r)) =
    ring_neg r (ring_1 r)`] THEN
  SIMP_TAC[RING_UNIT_1; RING_UNIT_NEG]);;

let ITW_MAT2_TRACE_TEST = prove
 (`!(r:A ring) (m1:A^2^2) m2.
        ring_matrix r m1 /\ ring_matrix r m2 /\
        (!b. b IN group_carrier(general_linear_group r)
             ==> ring_matrix_trace r (ring_matrix_mul r m1 b) =
                 ring_matrix_trace r (ring_matrix_mul r m2 b))
        ==> m1 = m2`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t RING_MAT2_EXPAND))
   [`m1:A^2^2`; `m2:A^2^2`] THEN
  SPEC_TAC(`(m1:A^2^2)$1$1`,`a:A`) THEN SPEC_TAC(`(m1:A^2^2)$1$2`,`b:A`) THEN
  SPEC_TAC(`(m1:A^2^2)$2$1`,`c:A`) THEN SPEC_TAC(`(m1:A^2^2)$2$2`,`d:A`) THEN
  SPEC_TAC(`(m2:A^2^2)$1$1`,`a':A`) THEN
  SPEC_TAC(`(m2:A^2^2)$1$2`,`b':A`) THEN
  SPEC_TAC(`(m2:A^2^2)$2$1`,`c':A`) THEN
  SPEC_TAC(`(m2:A^2^2)$2$2`,`d':A`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
    STRIP_ASSUME_TAC (LABEL_TAC "tr"))) THEN
  MP_TAC(ISPEC `r:A ring` ITW_GL_TESTS) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun t ->
    USE_THEN "tr" (MP_TAC o C MATCH_MP t)) (CONJUNCTS th)) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_ADD; RING_MUL; RING_0; RING_1] THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
  RING_TAC);;

let ITW_TRACE_FACTORS = prove
 (`!(G:K group) (r:A ring) (rho:K->A^2^2) (rhoe:K->A^2^2) g1 g2.
        group_homomorphism(G,general_linear_group r) rho /\
        group_homomorphism(G,general_linear_group r) rhoe /\
        IMAGE rho (group_carrier G) = group_carrier(general_linear_group r) /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace r (rho g) = ring_matrix_trace r (rhoe g)) /\
        g1 IN group_carrier G /\ g2 IN group_carrier G /\ rhoe g1 = rhoe g2
        ==> rho g1 = rho g2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hr") (CONJUNCTS_THEN2
    (LABEL_TAC "he") (CONJUNCTS_THEN2 (LABEL_TAC "onto") (CONJUNCTS_THEN2
    (LABEL_TAC "tr") STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix r ((rho:K->A^2^2) g) /\ ring_matrix r (rhoe g:A^2^2)`
  (LABEL_TAC "mat") THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MAP_EVERY (fun s -> USE_THEN s (MP_TAC o SPEC `g:K` o MATCH_MP (SET_RULE
      `IMAGE (f:K->B) s SUBSET t ==> !x. x IN s ==> f x IN t`) o
      CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])) ["hr"; "he"] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC ITW_MAT2_TRACE_TEST THEN EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `b:A^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?h:K. h IN group_carrier G /\ rho h = (b:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(b:A^2^2) IN group_carrier(general_linear_group r)` THEN
    USE_THEN "onto" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix_trace r (ring_matrix_mul r ((rho:K->A^2^2) g)
                                                   (rho h)) =
            ring_matrix_trace r (ring_matrix_mul r ((rhoe:K->A^2^2) g)
                                                   (rhoe h))`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  MAP_EVERY (fun s -> USE_THEN s (MP_TAC o SPECL [`g:K`; `h:K`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL)) ["hr"; "he"] THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  USE_THEN "tr" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: counting an image with two determinants, and the cyclotomic       *)
(* character mod 3 (values 1 and 2, the exponent on cube roots of unity,     *)
(* nontrivial on inertia at 3).                                              *)
(* ------------------------------------------------------------------------- *)

let ITW_CARD_TWO = prove
 (`!(s:K->bool) (rho:K->int^2^2) i g0.
        i IN s /\ g0 IN s /\
        (!g. g IN s
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) = &1 \/
                 ring_matrix_det (integer_mod_ring 3) (rho g) = &2) /\
        ring_matrix_det (integer_mod_ring 3) (rho i) = &1 /\
        ~(ring_matrix_det (integer_mod_ring 3) (rho g0) = &1) /\
        (!g g'. g IN s /\ g' IN s /\
                ring_matrix_det (integer_mod_ring 3) (rho g) =
                ring_matrix_det (integer_mod_ring 3) (rho g')
                ==> rho g = rho g')
        ==> CARD(IMAGE rho s) = 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pm") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")))))) THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring 3) ((rho:K->int^2^2) g0) = &2`
  ASSUME_TAC THENL
   [USE_THEN "pm" (MP_TAC o C MATCH_MP (ASSUME `(g0:K) IN s`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((rho:K->int^2^2) i = rho g0)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM
     `ring_matrix_det (integer_mod_ring 3):int^2^2->int`) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (rho:K->int^2^2) s = {rho i, rho g0}` SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      USE_THEN "pm" (MP_TAC o C MATCH_MP (ASSUME `(g:K) IN s`)) THEN
      STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
      CONJ_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV);;

let ITW_CHI_FACTS = prove
 (`!(k:A ring) g.
        algebraically_closed_field k /\ ring_char k = 0 /\
        g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> (cyclotomic_character k 3 g = &1 \/
             cyclotomic_character k 3 g = &2) /\
            (!z. z IN ring_carrier k /\ ring_pow k z 3 = ring_1 k
                 ==> g z = ring_pow k z
                            (num_of_int(cyclotomic_character k 3 g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `3`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `3`; `z0:A`; `g:A->A`] CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; ARITH_EQ] THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; ARITH_EQ] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  UNDISCH_TAC `coprime(a,3)` THEN UNDISCH_TAC `a < 3` THEN
  SPEC_TAC(`a:num`,`a:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[COPRIME_0] THEN CONV_TAC NUM_REDUCE_CONV);;

let ITW_CHI_INERTIA = prove
 (`!(k:A ring) v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_lies_over k (v,m) 3
        ==> ?g. g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m) /\
                cyclotomic_character k 3 g = &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `3`; `v:A->bool`; `m:A->bool`;
                 `\g:A->A. num_of_int(cyclotomic_character k 3 g)`]
    EC_INERTIA_CYCLOTOMIC_NONTRIVIAL)) THEN
  ASM_REWRITE_TAC[PRIME_3; ARITH_EQ] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->A`] ITW_CHI_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:A->A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `3`; `g:A->A`]
    ORA_INERTIA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->A`] ITW_CHI_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `~(num_of_int (cyclotomic_character (k:A ring) 3 (g:A->A)) MOD 3 = 1)` THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Part 3: an inertia-stable line L in E[3] absorbing the inertia            *)
(* displacements g R - R. Inertia acts on L by the cyclotomic character      *)
(* (STL_DET_ACTION_CORE), so an inertia-fixed nonzero point Q is not on L    *)
(* (the character is 2 somewhere on inertia), and in the basis (U,Q), U in L *)
(* nonzero, rho(g) depends only on the cyclotomic character of g.            *)
(* ------------------------------------------------------------------------- *)

let ITW_SUBGROUP_COSET = prove
 (`!G s (p:A) q.
        s subgroup_of G /\ p IN group_carrier G /\ q IN s /\
        group_mul G p (group_inv G q) IN s
        ==> p IN s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(q:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `p = group_mul G (group_mul G p (group_inv G q)) (q:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]]);;

let ITW_LINE_ACTION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 v m L g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        valuation_lies_over k (v,m) 3 /\
        L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        L SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) 3 /\
        ~(L = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,
                       ring_of_int k A6) 3) /\
        (!g R. g IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                       (subring_generated k v) m) /\
               R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) 3
               ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                    (ec_map g R)
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) R) IN L) /\
        g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                (subring_generated k v) m) /\
        R IN L
        ==> ec_map g R =
            group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6))
              R (num_of_int(cyclotomic_character k 3 g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["acf";"ch0";"gal";"disc";"lies";"lsub";"lss";"lne";"disp";"gin";"rin"]
   (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `3`; `g:A->A`]
    ORA_INERTIA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) divides 3)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) 3
        ==> ec_map (g:A->A) R IN
            ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) 3`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `g:A->A`] EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[I_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) 3
        ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             (ec_map (g:A->A) R)
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R) IN L`
  ASSUME_TAC THENL
   [X_GEN_TAC `R':(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "disp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!R. R IN L ==> ec_map (g:A->A) R IN L` ASSUME_TAC THENL
   [X_GEN_TAC `R':(A#A)option` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(R':(A#A)option) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) 3`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ITW_SUBGROUP_COSET THEN
    MAP_EVERY EXISTS_TAC
     [`ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `R':(A#A)option`] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ec_map (g:A->A) R' IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) 3`
    MP_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[ec_tors; IN_ELIM_THM; IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P Q z. ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 3 (P,Q) /\
            z IN ring_carrier k /\ ring_pow k z 3 = ring_1 k
            ==> (g:A->A) z =
                ring_pow k z
                 (num_of_int
                   (ring_matrix_det (integer_mod_ring 3)
                     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6) 3 (P,Q) g)))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`P:(A#A)option`; `Q:(A#A)option`; `z:A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `3`; `P:(A#A)option`;
                   `Q:(A#A)option`; `g:A->A`; `z:A`]
      EC_GALOIS_REP_DET_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[I_THM; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier k /\ ring_pow k z 3 = ring_1 k
        ==> (g:A->A) z =
            ring_pow k z (num_of_int(cyclotomic_character k 3 g))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:A->A`] ITW_CHI_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `3`; `L:(A#A)option->bool`; `g:A->A`;
                 `num_of_int(cyclotomic_character k 3 (g:A->A))`; `&1:int`;
                 `R:(A#A)option`] STL_DET_ACTION_CORE) THEN
  REWRITE_TAC[INT_MUL_RID; GROUP_ZPOW_POW] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[PRIME_3]);;

(* An inertia-fixed nonzero point Q of E[3] is off the line; in a basis      *)
(* (U,Q) with U in L, rho(g) on inertia depends only on chi(g).              *)

let ITW_LINE_BASIS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 v m L x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        valuation_lies_over k (v,m) 3 /\
        L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        L SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) 3 /\
        FINITE L /\ CARD L = 3 /\
        (!g R. g IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                       (subring_generated k v) m) /\
               R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) 3
               ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                    (ec_map g R)
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) R) IN L) /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 3 /\
        (!g. g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)
             ==> ec_map g (SOME(x,y)) = SOME(x,y))
        ==> ?P. ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) 3 (P,SOME(x,y)) /\
                !g1 g2. g1 IN group_carrier
                               (inertia_group(subfield_generated k {},k) I
                                 (subring_generated k v) m) /\
                        g2 IN group_carrier
                               (inertia_group(subfield_generated k {},k) I
                                 (subring_generated k v) m) /\
                        cyclotomic_character k 3 g1 =
                        cyclotomic_character k 3 g2
                        ==> ec_galois_rep (k,ring_of_int k A1,
                                           ring_of_int k A2,ring_of_int k A3,
                                           ring_of_int k A4,ring_of_int k A6)
                               3 (P,SOME(x,y)) g1 =
                            ec_galois_rep (k,ring_of_int k A1,
                                           ring_of_int k A2,ring_of_int k A3,
                                           ring_of_int k A4,ring_of_int k A6)
                               3 (P,SOME(x,y)) g2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["acf";"ch0";"gal";"disc";"lies";"lsub";"lss";"lfin";"lcard";"disp";
    "qtors";"fix"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `3`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM ec_tors; DIVIDES_ZERO; ARITH_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(L = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int (k:A ring) A6) 3)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `CARD(L:(A#A)option->bool) = 3` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SOME(x:A,y:A) IN
    group_carrier(ec_group (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) /\
    group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6)) (SOME(x,y)) = 3`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) 3` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN] THEN
    MP_TAC(ISPECL
     [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `SOME(x:A,y:A)`; `3`] GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
    ASM_REWRITE_TAC[IN; option_DISTINCT; PRIME_3];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(SOME(x:A,y:A) IN L)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ITW_CHI_INERTIA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:A->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `v:A->bool`; `m:A->bool`; `L:(A#A)option->bool`;
                   `g0:A->A`; `SOME(x:A,y:A)`] ITW_LINE_ACTION) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    USE_THEN "fix" (fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `(g0:A->A) IN group_carrier
               (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)`)]) THEN
    MP_TAC(ISPECL
     [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `SOME(x:A,y:A)`; `1`; `2`] GROUP_POW_EQ) THEN
    ASM_SIMP_TAC[GROUP_POW_1; CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?U:(A#A)option. U IN L /\ ~(U = NONE)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `~(s SUBSET {a:B}) ==> ?u. u IN s /\ ~(u = a)`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`L:(A#A)option->bool`; `{NONE:(A#A)option}`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(U:(A#A)option) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) 3`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `U:(A#A)option` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[ec_torsion_basis] THEN
    MATCH_MP_TAC VLC_BASIS_ABSTRACT THEN
    EXISTS_TAC `L:(A#A)option->bool` THEN
    ASM_SIMP_TAC[ABELIAN_EC_GROUP; EC_TORS_GROUP_POW; IN_ELIM_THM;
                 EC_GROUP_CURVE; PRIME_3];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g1:A->A`; `g2:A->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_map (g1:A->A) U = ec_map g2 U /\
    ec_map (g1:A->A) (SOME(x:A,y:A)) = ec_map g2 (SOME(x,y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `v:A->bool`; `m:A->bool`;
                     `L:(A#A)option->bool`; `g2:A->A`; `U:(A#A)option`]
        ITW_LINE_ACTION) THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `v:A->bool`; `m:A->bool`;
                     `L:(A#A)option->bool`; `g1:A->A`; `U:(A#A)option`]
        ITW_LINE_ACTION) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
      USE_THEN "fix" (fun th -> ASM_SIMP_TAC[th])];
    ASM_REWRITE_TAC[ec_galois_rep]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4a: a nonzero inertia-fixed element t of v lying in a finite Galois  *)
(* subfield e is p^s u with u a unit of v (QBAR_INERTIA_GROUP_FIXED_UNIT),   *)
(* so its valuation at the prime of e below (v,m) is s times the             *)
(* ramification index.                                                       *)
(* ------------------------------------------------------------------------- *)

let ITW_FIXED_LEVEL = prove
 (`!(k:A ring) p v m e t.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        t IN e /\ ~(t = ring_0 k) /\ t IN v /\
        (!g. g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)
             ==> g t = t)
        ==> ?s. dedekind_valuation
                 (ring_of_integers(subfield_generated k e),
                  subfield_generated k e) I
                 (m INTER
                  ring_carrier(ring_of_integers(subfield_generated k e))) t =
                &(s * ramification_index
                       (integer_ring,ring_of_integers(subfield_generated k e))
                       (ring_of_int(subfield_generated k e))
                       (m INTER
                        ring_carrier(ring_of_integers
                                      (subfield_generated k e))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `t:A`]
    QBAR_INERTIA_GROUP_FIXED_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `u:A`
    (CONJUNCTS_THEN2 MP_TAC (ASSUME_TAC o SYM)))) THEN
  ASM_REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `s:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated k e))
      (m INTER ring_carrier(ring_of_integers
                              (subfield_generated k (e:A->bool))))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    ASM_NF_INT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `P = m INTER ring_carrier(ring_of_integers
                              (subfield_generated k (e:A->bool)))` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (w:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow k (ring_of_num k p) s = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num k p IN (e:A->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      concl th = `ring_carrier(subfield_generated k {}) SUBSET
                  (e:A->bool)`)) THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_IN_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k p = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_of_num k p) s IN (e:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN e` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `u = ring_mul k (ring_inv k (ring_pow k (ring_of_num k p) s)) (t:A)`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_mul k (ring_pow k (ring_of_num k p) s) u = (t:A)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_POW; RING_OF_NUM;
                   FIELD_MUL_LINV; RING_MUL_LID];
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_SIMP_TAC[IN_SUBFIELD_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A) IN e` ASSUME_TAC THENL
   [SUBGOAL_THEN `w = ring_inv k (u:A)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u = ring_0 (k:A ring)) /\ ~(w = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_mul k u w = ring_1 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    GFA_PINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `u:A` th) THEN MP_TAC(SPEC `w:A` th)) THEN
  ASM_REWRITE_TAC[nf_pint; CONJUNCT2 SUBFIELD_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`;
                 `u:A`; `w:A`] NUMBER_FIELD_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; REWRITE_RULE[CONJUNCT2
    SUBFIELD_GENERATED] (ISPEC `subfield_generated k (e:A->bool)`
      NUMBER_FIELD_VALUATION_1)] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `ring_mul k (ring_pow k (ring_of_num k p) s) u = (t:A)`)) THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`;
                 `ring_pow k (ring_of_num k p) s:A`; `u:A`]
    NUMBER_FIELD_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`;
                 `ring_of_num k p:A`; `s:num`] NUMBER_FIELD_VALUATION_POW) THEN
  REWRITE_TAC[RING_POW_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`]
    NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[INT_OF_NUM_MUL] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "dedekind_valuation")) (concl th)))) THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 4b: the model y^2 = x^3 + b2 x^2 + 8 b4 x + 16 b6 (X = 4x, Y = 8y +  *)
(* 4 A1 x + 4 A3; copies of SLN_SHIFT_COV, SLN_SHIFT_DISC and                *)
(* SLN_SHIFT_POINT of ecordinary.ml), the level contradiction for an         *)
(* inertia-fixed nonzero p-torsion point of E_1 ((p - 1) mu <= e by          *)
(* EC_FILT_GOOD_TORSION_LEVEL, while mu is a multiple of e by                *)
(* ITW_FIXED_LEVEL), and the integrality of inertia-fixed p-torsion points.  *)
(* ------------------------------------------------------------------------- *)

let ITW_ARITH = prove
 (`!s e nu p:num.
        1 <= nu /\ (p - 1) * nu <= e /\ nu = s * e /\ 3 <= p ==> F`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s = 0` THENL
   [UNDISCH_TAC `1 <= nu` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 * e <= s * e /\ 2 * nu <= (p - 1) * nu` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let ITW_LEVEL_CONTRA = prove
 (`!(k:A ring) a b c p v m e X Y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,&0,a,&0,b,c) = &0) /\
        prime p /\ ~(p = 2) /\
        valuation_lies_over k (v,m) p /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        X IN e /\ Y IN e /\ ~(X IN v) /\
        SOME(X,Y) IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                              ring_of_int k b,ring_of_int k c) p /\
        (!g. g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)
             ==> g X = X /\ g Y = Y)
        ==> F`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 12 DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "fix") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
              ring_of_int k c) (SOME(X:A,Y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(X:A,Y:A) IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                                ring_of_int k b,ring_of_int k c) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X:A) IN ring_carrier k /\ (Y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve (k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
                ring_of_int k c) (SOME(X:A,Y:A))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated k e))
      (m INTER ring_carrier(ring_of_integers
                              (subfield_generated k (e:A->bool))))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    ASM_NF_INT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`;
                 `X:A`] GFA_PINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[th] o
    check (fun th' -> concl th' = `~((X:A) IN v)`))) THEN
  MP_TAC(REWRITE_RULE[RING_OF_INT_0] (ISPECL
   [`k:A ring`; `&0:int`; `a:int`; `&0:int`; `b:int`; `c:int`;
    `e:A->bool`] GXA_SUBFIELD_CURVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `SOME(X:A,Y:A) IN
    ec_tors (subfield_generated k e,ring_0 k,ring_of_int k a,ring_0 k,
             ring_of_int k b,ring_of_int k c) p`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(X:A,Y:A) IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                                ring_of_int k b,ring_of_int k c) p` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_curve(subfield_generated k e,ring_0 k,ring_of_int k a,ring_0 k,
               ring_of_int k b,ring_of_int k c) (SOME(X:A,Y:A))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(subfield_generated k e,ring_0 k,ring_of_int k a,ring_0 k,
              ring_of_int k b,ring_of_int k c) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `&0:int`; `a:int`;
                   `&0:int`; `b:int`; `c:int`] GXA_EC_DISC_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED; RING_OF_INT_0;
                    CONJUNCT2 SUBFIELD_GENERATED;
                    RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = m INTER ring_carrier(ring_of_integers
                              (subfield_generated k (e:A->bool)))` THEN
  SUBGOAL_THEN
   `nf_ec_filt (subfield_generated k e) P 1 (SOME(X:A,Y:A))`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[CONJUNCT2 SUBFIELD_GENERATED] (ISPECL
     [`subfield_generated k (e:A->bool)`; `P:A->bool`;
      `ring_of_int k a:A`; `ring_of_int k b:A`;
      `ring_of_int k c:A`; `X:A`; `Y:A`] NF_EC_FILT_POINT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[CONJUNCT2 SUBFIELD_GENERATED] (ISPECL
   [`subfield_generated k (e:A->bool)`; `P:A->bool`;
    `ring_of_int k a:A`; `ring_of_int k b:A`; `ring_of_int k c:A`;
    `X:A`; `Y:A`] NF_EC_FILT_MAXLEVEL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(p - 1) * nu <=
    ramification_index
     (integer_ring,ring_of_integers(subfield_generated k (e:A->bool)))
     (ring_of_int(subfield_generated k e)) P`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[CONJUNCT2 SUBFIELD_GENERATED; nf_ec_tcoord] (ISPECL
     [`subfield_generated k (e:A->bool)`; `P:A->bool`;
      `ring_of_int k a:A`; `ring_of_int k b:A`;
      `ring_of_int k c:A`; `p:num`; `SOME(X:A,Y:A)`; `nu:num`]
      EC_FILT_GOOD_TORSION_LEVEL)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[option_DISTINCT]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (TAUT `(~w ==> a /\ b) /\ (w ==> c) ==> a \/ c`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Y = ring_0 (k:A ring))` ASSUME_TAC THENL
   [UNDISCH_TAC `nf_ec_filt (subfield_generated k e) P 1 (SOME(X:A,Y:A))` THEN
    SIMP_TAC[nf_ec_filt; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (subfield_generated k e) X Y = ring_div k X (Y:A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_div; CONJUNCT2 SUBFIELD_GENERATED] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div k X Y IN (e:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC IN_SUBFIELD_MUL THEN
    ASM_SIMP_TAC[IN_SUBFIELD_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                (subring_generated k v) m)
        ==> (g:A->A) (ring_div k X Y) = ring_div k X Y`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `fixed_field k (group_carrier
        (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) m)) subfield_of (k:A ring)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
      ASM_REWRITE_TAC[ring_endomorphism] THEN X_GEN_TAC `g:A->A` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                     `g:A->A`] ORA_INERTIA_FACTS) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(X:A) IN fixed_field k (group_carrier
        (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) m)) /\
      (Y:A) IN fixed_field k (group_carrier
        (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) m))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_div (k:A ring) X Y IN
      fixed_field k (group_carrier
        (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) m))`
    MP_TAC THENL
     [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC IN_SUBFIELD_MUL THEN
      ASM_SIMP_TAC[IN_SUBFIELD_INV];
      SIMP_TAC[IN_FIXED_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult (subfield_generated k e) P nu (ring_div k X (Y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `nf_ec_filt (subfield_generated k e) P nu (SOME(X:A,Y:A))` THEN
    ASM_SIMP_TAC[nf_ec_filt];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`;
                 `ring_div k X (Y:A)`] ITW_FIXED_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `~(ring_div (subfield_generated k e) X Y = ring_0 (k:A ring))` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                     `e:A->bool`; `ring_div k X (Y:A)`] GFA_PINT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM NF_PMULT_0] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
      EXISTS_TAC `nu:num` THEN ASM_REWRITE_TAC[LE_0]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN
  MP_TAC(ISPECL [`s:num`;
    `ramification_index
      (integer_ring,ring_of_integers(subfield_generated k (e:A->bool)))
      (ring_of_int(subfield_generated k e)) P`; `nu:num`; `p:num`]
    ITW_ARITH) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC] THEN
  SUBGOAL_THEN
   `ring_div k X (Y:A) IN ring_carrier(subfield_generated k e) /\
    ~(ring_div k X Y = ring_0 (subfield_generated k e))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    UNDISCH_TAC
     `~(ring_div (subfield_generated k e) X Y = ring_0 (k:A ring))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `nf_pmult (subfield_generated k e) P nu (ring_div k X (Y:A))` THEN
  UNDISCH_TAC
   `~nf_pmult (subfield_generated k e) P (nu + 1)
      (ring_div (subfield_generated k e) X (Y:A))` THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION] THEN
  REWRITE_TAC[INT_OF_NUM_LE] THEN ARITH_TAC);;

(* An inertia-fixed nonzero p-torsion point (p odd) has integral x: else     *)
(* its shifted image, with coordinates in a finite Galois subfield and fixed *)
(* by inertia, contradicts ITW_LEVEL_CONTRA.                                 *)

let ITW_GOOD_FIXED_INTEGRAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p /\
        (!g. g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)
             ==> ec_map g (SOME(x,y)) = SOME(x,y))
        ==> x IN v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 8 DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "fix") THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`] GXA_GALOIS_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPECL [`x:A`; `y:A`]))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e0:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                (subring_generated k v) m)
        ==> (g:A->A) x = x /\ g y = y`
  (LABEL_TAC "fxy") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "fix" (MP_TAC o C MATCH_MP (ASSUME
     `(g:A->A) IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)`)) THEN
    REWRITE_TAC[ec_map; option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fixed_field k (group_carrier
      (inertia_group(subfield_generated k {},k) I
        (subring_generated k v) m)) subfield_of (k:A ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
    ASM_REWRITE_TAC[ring_endomorphism] THEN X_GEN_TAC `g:A->A` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `g:A->A`] ORA_INERTIA_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k {}) SUBSET
    fixed_field k (group_carrier
      (inertia_group(subfield_generated k {},k) I
        (subring_generated k v) (m:A->bool)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_FIXED_FIELD] THEN X_GEN_TAC `z:A` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(z:A) IN ring_carrier(subfield_generated k {})` THEN
      MP_TAC(ISPECL [`k:A ring`; `{}:A->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `g:A->A`] ORA_INERTIA_FACTS) THEN
    ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `(e0:A->bool) INTER
                  fixed_field k (group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m))`;
                 `x:A`; `y:A`] SLN_SHIFT_POINT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_INTER; IN_INTER; IN_FIXED_FIELD;
                 SUBSET_INTER];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTER; IN_FIXED_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:A` (X_CHOOSE_THEN `Y:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `ec_b2(integer_ring,A1,A2,A3,A4,A6)`;
                 `&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)`;
                 `&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)`; `p:num`;
                 `v:A->bool`; `m:A->bool`; `e0:A->bool`; `X:A`; `Y:A`]
    ITW_LEVEL_CONTRA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    REWRITE_TAC[HSE_DISC_MODEL; INT_ENTIRE] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: the target. The line L at 3 (E_0[3] at multiplicative 3, the      *)
(* kernel of reduction at good 3, where the fixed point is integral), the    *)
(* adapted basis, the characteristic polynomials of E[3] (CPF), and the      *)
(* trace argument: rho on inertia depends only on det = chi, which takes the *)
(* two values 1 and 2 there.                                                 *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_IMAGE_THREE_CARD_TWO = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 (rho:(A->A)->int^2^2) v m x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ec_galois_irreducible (subfield_generated k {},k) I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6) 3 /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group (integer_mod_ring 3)) rho /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group (integer_mod_ring 3)) rho /\
        IMAGE rho (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group (integer_mod_ring 3)) /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                 cyclotomic_character k 3 g) /\
        (!l v m f.
            prime l /\ ~(l = 3) /\
            ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l f
            ==> ring_matrix_trace (integer_mod_ring 3) (rho f) =
                ring_of_int (integer_mod_ring 3)
                 (ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,A3 rem &l,
                           A4 rem &l,A6 rem &l))) /\
        valuation_lies_over k (v,m) 3 /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 3 /\
        (!g. g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)
             ==> ec_map g (SOME(x,y)) = SOME(x,y))
        ==> CARD(IMAGE rho
                  (group_carrier
                    (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m))) = 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["acf";"ch0";"gal";"h3";"disc";"semi";"irr";"hom";"fin";"onto";"det";
    "tr";"lies";"qtors";"fix"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                (subring_generated k v) m)
        ==> (g:A->A) IN group_carrier
                         (galois_group(subfield_generated k {},k) I)`
  (LABEL_TAC "inG") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `3`; `g:A->A`]
      ORA_INERTIA_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?L. L subgroup_of ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        L SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) 3 /\
        FINITE L /\ CARD L = 3 /\
        (!g R. g IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                       (subring_generated k v) m) /\
               R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) 3
               ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                    (ec_map g R)
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) R) IN L)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `3`] EC_TORSION_CARD) THEN
    ASM_REWRITE_TAC[GSYM ec_tors; DIVIDES_ZERO; ARITH_EQ] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(&3:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)` THENL
     [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `3`; `v:A->bool`; `m:A->bool`; `1`]
        EC_ATP_FILTRATION_MULTIPLICATIVE) THEN
      REWRITE_TAC[EXP_1] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[PRIME_3; ARITH_EQ] THEN
        USE_THEN "semi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[PRIME_3];
        STRIP_TAC] THEN
      EXISTS_TAC
       `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6) 3 /\
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}` THEN
      ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `3`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
      ITW_GOOD_FIXED_INTEGRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PRIME_3; ARITH_EQ]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `3`; `v:A->bool`; `m:A->bool`; `1`]
      EC_ATP_FILTRATION_GOOD) THEN
    REWRITE_TAC[EXP_1] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[PRIME_3] THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `3`; `v:A->bool`; `m:A->bool`]
      EC_REDUCTION_KERNEL_INERTIA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PRIME_3]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN
     `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6) 3 /\
           (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}
      subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6) 3 /\
             (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} =
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) 3 INTER
        {R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
              R /\
             (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; ec_tors] THEN
        GEN_TAC THEN CONV_TAC TAUT;
        MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC
     `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6) 3 /\
           (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `v:A->bool`; `m:A->bool`; `L:(A#A)option->bool`;
                 `x:A`; `y:A`] ITW_LINE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dep"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`; `P:(A#A)option`; `SOME(x:A,y:A)`;
                 `rho:(A->A)->int^2^2`]
    EC_GALOIS_CHARPOLY_EQ_OF_FROBENIUS_TRACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PRIME_3]; DISCH_THEN(LABEL_TAC "cp")] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `3`; `P:(A#A)option`;
                 `SOME(x:A,y:A)`] EC_GALOIS_REP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[I_THM; ARITH_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> ring_matrix_trace (integer_mod_ring 3)
              ((rho:(A->A)->int^2^2) g) =
            ring_matrix_trace (integer_mod_ring 3)
              (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 3 (P,SOME(x,y)) g)`
  (LABEL_TAC "treq") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring 3`; `(rho:(A->A)->int^2^2) g`;
                   `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int (k:A ring) A6) 3
                     (P,SOME(x:A,y:A)) g`] RING_MATRIX_CHARPOLY_EQ_2) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "cp" (fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `(g:A->A) IN group_carrier
               (galois_group(subfield_generated k {},k) I)`)]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ITW_CHI_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A->A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ITW_CARD_TWO THEN
  MAP_EVERY EXISTS_TAC [`I:A->A`; `g0:A->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC
     `inertia_group(subfield_generated k {},k) I
        (subring_generated k v) (m:A->bool)` GROUP_ID) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 INERTIA_GROUP)];
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "inG" (MP_TAC o C MATCH_MP (ASSUME
     `(g:A->A) IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)`)) THEN
    DISCH_TAC THEN
    USE_THEN "det" (fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `(g:A->A) IN group_carrier
               (galois_group(subfield_generated k {},k) I)`)]) THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->A`] ITW_CHI_FACTS) THEN
    ASM_SIMP_TAC[];
    USE_THEN "hom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_MATRIX_DET_1; INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV;
    USE_THEN "inG" (MP_TAC o C MATCH_MP (ASSUME
     `(g0:A->A) IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)`)) THEN
    DISCH_TAC THEN
    USE_THEN "det" (fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `(g0:A->A) IN group_carrier
               (galois_group(subfield_generated k {},k) I)`)]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`g1:A->A`; `g2:A->A`] THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> USE_THEN "inG" (ASSUME_TAC o C MATCH_MP (ASSUME t)))
     [`(g1:A->A) IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)`;
      `(g2:A->A) IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)`] THEN
    MATCH_MP_TAC ITW_TRACE_FACTORS THEN
    MAP_EVERY EXISTS_TAC
     [`galois_group(subfield_generated (k:A ring) {},k) I`;
      `integer_mod_ring 3`;
      `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int (k:A ring) A6) 3 (P,SOME(x:A,y:A))`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "dep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_matrix_det (integer_mod_ring 3) ((rho:(A->A)->int^2^2) g1) =
      ring_matrix_det (integer_mod_ring 3) (rho g2)` THEN
    USE_THEN "det" (fun th -> ASM_SIMP_TAC[th])]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecfrobdens_iface;;
type_invention_error := ellport_ecfrobdens_tie;;
