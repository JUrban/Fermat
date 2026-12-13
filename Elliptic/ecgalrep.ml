(* ========================================================================= *)
(* Galois representations of elliptic curves: the mod-n representation.      *)
(*                                                                           *)
(* For a curve E over a field k, a field l and a field monomorphism          *)
(* h: k -> l, the Galois group galois_group(k,l) h (Library/galois.ml and    *)
(* FLT/infgalois.ml) acts on the points of E                                 *)
(* over l by ec_map. On E[n] with a basis (P,Q) (ec_torsion_basis: every     *)
(* point of E[n] is uniquely P^i Q^j with i, j < n) this gives the matrix    *)
(* ec_galois_rep E n (P,Q) g in general_linear_group(integer_mod_ring n),    *)
(* whose columns are the coordinates (ec_torsion_coords) of g(P) and g(Q).   *)
(*                                                                           *)
(*   a basis exists if char l does not divide n (EC_TORSION_BASIS_EXISTS)    *)
(*   rho is a homomorphism into GL_2(Z/n)  (EC_GALOIS_REP_HOMOMORPHISM)      *)
(*   its kernel fixes E[n] pointwise       (EC_GALOIS_REP_KERNEL)            *)
(*   det rho(g) = cyclotomic_character l n g (EC_GALOIS_REP_DET), by the     *)
(*   Weil pairing (EC_WEIL_MONOMORPHISM, FRC_WEIL_DET)                       *)
(*   rho has finite level and is continuous for the Krull topology           *)
(*   (EC_GALOIS_REP_FINITE_LEVEL, EC_GALOIS_REP_CONTINUOUS), residual for    *)
(*   n prime (EC_GALOIS_REP_RESIDUAL), and a change of basis gives an        *)
(*   equivalent representation (EC_GALOIS_REP_EQUIV)                         *)
(*                                                                           *)
(* The representations are in the form of FLT/galrep.ml. It is loaded        *)
(* with type_invention_error off; the flag is restored afterwards.           *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/frobtate.ml";;
let ecgalrep_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/galrep.ml";;
type_invention_error := ecgalrep_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecgalrep_iface = !the_interface;;
let ellport_ecgalrep_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Torsion bases, coordinates and the representation as a                    *)
(* homomorphism into GL_2(Z/n).                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Definitions: bases of E[n], coordinates, and the representation.          *)
(* ------------------------------------------------------------------------- *)

let ec_torsion_basis = define
 `ec_torsion_basis (f:A ring,a1,a2,a3,a4,a6) n (P,Q) <=>
        P IN ec_tors (f,a1,a2,a3,a4,a6) n /\
        Q IN ec_tors (f,a1,a2,a3,a4,a6) n /\
        !R. R IN ec_tors (f,a1,a2,a3,a4,a6) n
            ==> ?!c. FST c < n /\ SND c < n /\
                     R = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                          (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P (FST c))
                          (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q (SND c))`;;

let ec_torsion_coords = define
 `ec_torsion_coords (f:A ring,a1,a2,a3,a4,a6) n (P,Q) R =
        @c. FST c < n /\ SND c < n /\
            R = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                  (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P (FST c))
                  (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q (SND c))`;;

let ec_galois_rep = define
 `ec_galois_rep (f:A ring,a1,a2,a3,a4,a6) n (P,Q) (g:A->A) =
        (ring_mat2:int->int->int->int->int^2^2)
         (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (ec_map g P))))
         (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (ec_map g Q))))
         (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (ec_map g P))))
         (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (ec_map g Q))))`;;

(* ------------------------------------------------------------------------- *)
(* Bases of E[n] and coordinates.                                            *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_BASIS_EXISTS = prove
 (`!f a1 a2 a3 a4 a6 n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides n)
        ==> ?P Q:(A#A)option. ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_THEN `Q:(A#A)option`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "span")))))))) THEN
  MAP_EVERY EXISTS_TAC [`P:(A#A)option`; `Q:(A#A)option`] THEN
  REWRITE_TAC[ec_torsion_basis; ec_tors; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [REMOVE_THEN "span" (MP_TAC o SPEC `R:(A#A)option`) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
    STRIP_TAC THEN REMOVE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    ASM_REWRITE_TAC[]]);;

let EC_TORSION_COORDS = prove
 (`!f a1 a2 a3 a4 a6 n P Q R:(A#A)option.
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) < n /\
            SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) < n /\
            R = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P
                   (FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q
                   (SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_torsion_basis] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `R:(A#A)option` o CONJUNCT2 o CONJUNCT2) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ec_torsion_coords] THEN
  DISCH_THEN(ACCEPT_TAC o SELECT_RULE o EXISTENCE));;

let EC_TORSION_COORDS_UNIQUE = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q i j.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\ i < n /\ j < n
        ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
              (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P i)
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q j)) = (i,j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_torsion_basis]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC
     `group_mul (ec_group(f:A ring,a1,a2,a3,a4,a6))
        (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (P:(A#A)option) i)
        (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q:(A#A)option) j)`))) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_POW]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(LABEL_TAC "un" o CONJUNCT2) THEN
  REWRITE_TAC[ec_torsion_coords] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`i':num`; `j':num`] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    REMOVE_THEN "un" (MP_TAC o SPECL [`(i':num,j':num)`; `(i:num,j:num)`]) THEN
    ASM_REWRITE_TAC[PAIR_EQ];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois group acts on the points of E over l by automorphisms.         *)
(* ------------------------------------------------------------------------- *)

let GRA_CURVE_IMAGE = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6.
        ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> h a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
            h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
            h a6 IN ring_carrier l /\
            ~(ec_disc(l,h a1,h a2,h a3,h a4,h a6) = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  ASM_SIMP_TAC[]);;

let GRA_HOM_TORSION = prove
 (`!G H (fr:A->B) x n.
        group_homomorphism(G,H) fr /\
        x IN group_carrier G /\ group_pow G x n = group_id G
        ==> fr x IN group_carrier H /\ group_pow H (fr x) n = group_id H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`G:A group`; `H:B group`; `fr:A->B`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:A`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism])]);;

let EC_GALOIS_GROUP_EC_MAP = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> group_automorphism (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                               (ec_map g) /\
            !n R. R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
                  ==> ec_map g R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_automorphism (ec_group(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6))
                       (ec_map (g:B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TMC_EC_MAP_AUTOMORPHISM THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; GALOIS_GROUP_FIXES];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC GRA_HOM_TORSION THEN
  EXISTS_TAC `ec_group(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates for a basis P, Q of the elements killed by n in an abelian    *)
(* group G, given by a function cd, and the 2x2 matrices over Z/n of         *)
(* endomorphisms of G in these coordinates.                                  *)
(* ------------------------------------------------------------------------- *)

let GRA_COMB = prove
 (`!G (P:A) Q n a b c d i j.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G
        ==> group_mul G
            (group_pow G (group_mul G (group_pow G P a) (group_pow G Q c)) i)
            (group_pow G (group_mul G (group_pow G P b) (group_pow G Q d)) j) =
            group_mul G (group_pow G P ((a * i + b * j) MOD n))
                        (group_pow G Q ((c * i + d * j) MOD n))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FRC_POW_MOD] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_POW_POW;
               GROUP_POW_ADD] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[GROUP_POW]);;

let GRA_COORDS_MAP = prove
 (`!G (P:A) Q n (cd:A->num#num) fr R.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        ~(n = 0) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> FST(cd R) < n /\ SND(cd R) < n) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> group_mul G (group_pow G P (FST(cd R)))
                             (group_pow G Q (SND(cd R))) = R) /\
        (!i j. i < n /\ j < n
               ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
                   (i,j)) /\
        group_homomorphism(G,G) fr /\
        R IN group_carrier G /\ group_pow G R n = group_id G
        ==> cd(fr R) =
            ((FST(cd(fr P)) * FST(cd R) + FST(cd(fr Q)) * SND(cd R)) MOD n,
             (SND(cd(fr P)) * FST(cd R) + SND(cd(fr Q)) * SND(cd R)) MOD n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["ab";"pc";"qc";"pn";"qn";"nz";"lt";"eq";"un";"hom";"rc";"rn"]
   (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `fr:A->A`; `P:A`; `n:num`]
    GRA_HOM_TORSION) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `fr:A->A`; `Q:A`; `n:num`]
    GRA_HOM_TORSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(fr:A->A) R = group_mul G (group_pow G (fr P) (FST((cd:A->num#num) R)))
                              (group_pow G (fr Q) (SND(cd R)))`
  SUBST1_TAC THENL
   [REMOVE_THEN "eq" (MP_TAC o SPEC `R:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_POW]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `n:num`;
                 `FST((cd:A->num#num)((fr:A->A) P))`;
                 `FST((cd:A->num#num)((fr:A->A) Q))`;
                 `SND((cd:A->num#num)((fr:A->A) P))`;
                 `SND((cd:A->num#num)((fr:A->A) Q))`;
                 `FST((cd:A->num#num) R)`; `SND((cd:A->num#num) R)`]
    GRA_COMB) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ]);;

let GRA_MAT_ARITH = prove
 (`!n a b c d a' b' c' d'.
        a < n /\ b < n /\ c < n /\ d < n /\
        a' < n /\ b' < n /\ c' < n /\ d' < n
        ==> ring_mat2 (&((a * a' + b * c') MOD n))
                      (&((a * b' + b * d') MOD n))
                      (&((c * a' + d * c') MOD n))
                      (&((c * b' + d * d') MOD n)) =
            ring_matrix_mul (integer_mod_ring n)
              (ring_mat2 (&a) (&b) (&c) (&d))
              (ring_mat2 (&a') (&b') (&c') (&d'))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x < n ==> (&x:int) IN ring_carrier(integer_mod_ring n)`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2] THEN
  REWRITE_TAC[RING_MAT2_EQ; INTEGER_MOD_RING] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let GRA_MAT_MUL = prove
 (`!G (P:A) Q n (cd:A->num#num) fr1 fr2.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        ~(n = 0) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> FST(cd R) < n /\ SND(cd R) < n) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> group_mul G (group_pow G P (FST(cd R)))
                             (group_pow G Q (SND(cd R))) = R) /\
        (!i j. i < n /\ j < n
               ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
                   (i,j)) /\
        group_homomorphism(G,G) fr1 /\ group_homomorphism(G,G) fr2
        ==> ring_mat2 (&(FST(cd(fr1(fr2 P))))) (&(FST(cd(fr1(fr2 Q)))))
                      (&(SND(cd(fr1(fr2 P))))) (&(SND(cd(fr1(fr2 Q))))) =
            ring_matrix_mul (integer_mod_ring n)
             (ring_mat2 (&(FST(cd(fr1 P)))) (&(FST(cd(fr1 Q))))
                        (&(SND(cd(fr1 P)))) (&(SND(cd(fr1 Q)))))
             (ring_mat2 (&(FST(cd(fr2 P)))) (&(FST(cd(fr2 Q))))
                        (&(SND(cd(fr2 P)))) (&(SND(cd(fr2 Q)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["ab";"pc";"qc";"pn";"qn";"nz";"lt";"eq";"un";"h1";"h2"]
   (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `fr1:A->A`; `P:A`; `n:num`]
    GRA_HOM_TORSION) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `fr1:A->A`; `Q:A`; `n:num`]
    GRA_HOM_TORSION) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `fr2:A->A`; `P:A`; `n:num`]
    GRA_HOM_TORSION) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `fr2:A->A`; `Q:A`; `n:num`]
    GRA_HOM_TORSION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `n:num`; `cd:A->num#num`;
                 `fr1:A->A`; `(fr2:A->A) P`] GRA_COORDS_MAP) THEN
  MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `n:num`; `cd:A->num#num`;
                 `fr1:A->A`; `(fr2:A->A) Q`] GRA_COORDS_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC GRA_MAT_ARITH THEN ASM_SIMP_TAC[]);;

let GRA_MAT_ID = prove
 (`!G (P:A) Q n (cd:A->num#num).
        P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        ~(n = 0) /\
        (!i j. i < n /\ j < n
               ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
                   (i,j))
        ==> ring_mat2 (&(FST(cd P))) (&(FST(cd Q)))
                      (&(SND(cd P))) (&(SND(cd Q))) =
            ring_matrix_1 (integer_mod_ring n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:A) = group_mul G (group_pow G P (1 MOD n)) (group_pow G Q 0) /\
    (Q:A) = group_mul G (group_pow G P 0) (group_pow G Q (1 MOD n))`
  (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[FRC_POW_MOD; GROUP_POW_1; GROUP_POW_0; GROUP_MUL_RID;
                 GROUP_MUL_LID];
    ASM_SIMP_TAC[MOD_LT_EQ; ARITH_RULE `~(n = 0) ==> 0 < n`]] THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2; INTEGER_MOD_RING; INT_OF_NUM_REM]);;

let GRA_MAT_EQ_ID = prove
 (`!G (P:A) Q n (cd:A->num#num) fr.
        P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> group_mul G (group_pow G P (FST(cd R)))
                             (group_pow G Q (SND(cd R))) = R) /\
        fr P IN group_carrier G /\ group_pow G (fr P) n = group_id G /\
        fr Q IN group_carrier G /\ group_pow G (fr Q) n = group_id G /\
        ring_mat2 (&(FST(cd(fr P)))) (&(FST(cd(fr Q))))
                  (&(SND(cd(fr P)))) (&(SND(cd(fr Q)))) =
        ring_matrix_1 (integer_mod_ring n)
        ==> fr P = P /\ fr Q = Q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_EQ; INTEGER_MOD_RING;
              INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["pc";"qc";"pn";"qn";"eq";"fpc";"fpn";"fqc";"fqn";"a";"b";"c";"d"]
   (CONJUNCTS th))) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "eq" (MP_TAC o SPEC `(fr:A->A) P`);
    REMOVE_THEN "eq" (MP_TAC o SPEC `(fr:A->A) Q`)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[FRC_POW_MOD; GROUP_POW_1; GROUP_POW_0; GROUP_MUL_RID;
               GROUP_MUL_LID]);;

let GRA_FIX = prove
 (`!G (P:A) Q n (cd:A->num#num) fr.
        P IN group_carrier G /\ Q IN group_carrier G /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> group_mul G (group_pow G P (FST(cd R)))
                             (group_pow G Q (SND(cd R))) = R) /\
        group_homomorphism(G,G) fr /\ fr P = P /\ fr Q = Q
        ==> !R. R IN group_carrier G /\ group_pow G R n = group_id G
                ==> fr R = R`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["pc";"qc";"eq";"hom";"fp";"fq"] (CONJUNCTS th))) THEN
  X_GEN_TAC `R:A` THEN STRIP_TAC THEN
  REMOVE_THEN "eq" (MP_TAC o SPEC `R:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th] THEN
    GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_POW]));;

(* ------------------------------------------------------------------------- *)
(* The abstract hypotheses for the group of E and a basis of E[n].           *)
(* ------------------------------------------------------------------------- *)

let GRA_EC_SETTING = prove
 (`!f a1 a2 a3 a4 a6 n P Q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> abelian_group(ec_group(f,a1,a2,a3,a4,a6)) /\
            P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
            Q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) P n =
            group_id(ec_group(f,a1,a2,a3,a4,a6)) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q n =
            group_id(ec_group(f,a1,a2,a3,a4,a6)) /\
            ~(n = 0) /\
            (!R. R IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                 group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n =
                 group_id(ec_group(f,a1,a2,a3,a4,a6))
                 ==> FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)
                     < n /\
                     SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)
                     < n) /\
            (!R. R IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                 group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n =
                 group_id(ec_group(f,a1,a2,a3,a4,a6))
                 ==> group_mul (ec_group(f,a1,a2,a3,a4,a6))
                      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P
                        (FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
                      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q
                        (SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
                     = R) /\
            (!i j. i < n /\ j < n
                   ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
                        (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                          (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P i)
                          (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q j)) =
                       (i,j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors(f,a1,a2,a3,a4,a6) n <=>
        R IN group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n =
        group_id(ec_group(f,a1,a2,a3,a4,a6))`
  (LABEL_TAC "tors") THENL
   [ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_torsion_basis]) THEN
  USE_THEN "tors" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_EC_GROUP];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                   `R:(A#A)option`] EC_TORSION_COORDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]);
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                   `R:(A#A)option`] EC_TORSION_COORDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2 o CONJUNCT2);
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_TORSION_COORDS_UNIQUE THEN
    ASM_REWRITE_TAC[]]);;

let GRA_EC_MAP_I = prove
 (`!p:(A#A)option. ec_map I p = p`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; I_THM]);;

let GRA_MAT_IN = prove
 (`!G (P:A) Q n (cd:A->num#num) fr.
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> FST(cd R) < n /\ SND(cd R) < n) /\
        fr P IN group_carrier G /\ group_pow G (fr P) n = group_id G /\
        fr Q IN group_carrier G /\ group_pow G (fr Q) n = group_id G
        ==> ring_matrix (integer_mod_ring n)
             (ring_mat2 (&(FST(cd(fr P)))) (&(FST(cd(fr Q))))
                        (&(SND(cd(fr P)))) (&(SND(cd(fr Q)))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAT2; IN_INTEGER_MOD_RING_CARRIER; INT_POS;
              INT_OF_NUM_LT] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The representation is a homomorphism into GL_2(Z/n), with kernel the     *)
(* elements fixing E[n] pointwise.                                           *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(n = 0) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
        ==> group_homomorphism
             (galois_group(k,l) h,general_linear_group(integer_mod_ring n))
             (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                 `Q:(B#B)option`] GRA_EC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:A ring,l:B ring) h)
        ==> group_homomorphism
             (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6),
              ec_group(l,h a1,h a2,h a3,h a4,h a6)) (ec_map g)`
  (LABEL_TAC "gh") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM o
      CONJUNCT1) THEN
    REWRITE_TAC[group_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g'. g IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
           g' IN group_carrier(galois_group(k,l) h)
           ==> ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q)
                 (g o g') =
               ring_matrix_mul (integer_mod_ring n)
                (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g)
                (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g')`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ec_galois_rep; GSYM EC_MAP_COMPOSE] THEN
    MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `P:(B#B)option`; `Q:(B#B)option`; `n:num`;
                   `ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
                                      (P,Q)`;
                   `ec_map (g:B->B)`; `ec_map (g':B->B)`] GRA_MAT_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q) I =
    ring_matrix_1 (integer_mod_ring n)`
  (LABEL_TAC "id") THENL
   [REWRITE_TAC[ec_galois_rep; GRA_EC_MAP_I] THEN
    MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `P:(B#B)option`; `Q:(B#B)option`; `n:num`;
                   `ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
                                      (P,Q)`] GRA_MAT_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:A ring,l:B ring) h)
        ==> ring_matrix (integer_mod_ring n)
             (ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q) g)`
  (LABEL_TAC "mat") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ec_galois_rep] THEN
    MATCH_MP_TAC GRA_MAT_IN THEN
    EXISTS_TAC `ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `ec_map (g:B->B)`; `P:(B#B)option`; `n:num`]
      GRA_HOM_TORSION) THEN
    MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `ec_map (g:B->B)`; `Q:(B#B)option`; `n:num`]
      GRA_HOM_TORSION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; GENERAL_LINEAR_GROUP;
              CONJUNCT2 GALOIS_GROUP] THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `inverse(g:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
    g o inverse g = I`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `g:B->B`]
      GROUP_MUL_RINV) THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `g:B->B`]
      GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (integer_mod_ring n)
     (ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q) g)
     (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) (inverse g)) =
    ring_matrix_1 (integer_mod_ring n)`
  ASSUME_TAC THENL
   [REMOVE_THEN "mul" (MP_TAC o SPECL [`g:B->B`; `inverse(g:B->B)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
  EXISTS_TAC
   `ring_matrix_det (integer_mod_ring n)
     (ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q)
       (inverse g))` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET; GSYM RING_MATRIX_DET_MUL;
               RING_MATRIX_DET_1]);;

let EC_GALOIS_REP_KERNEL = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(n = 0) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g =
             ring_matrix_1 (integer_mod_ring n) <=>
             !R. R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
                 ==> ec_map g R = R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                 `Q:(B#B)option`] GRA_EC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6),
      ec_group(l,h a1,h a2,h a3,h a4,h a6)) (ec_map (g:B->B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM o
      CONJUNCT1) THEN
    REWRITE_TAC[group_endomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                 `ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                 `ec_map (g:B->B)`; `P:(B#B)option`; `n:num`]
    GRA_HOM_TORSION) THEN
  MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                 `ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                 `ec_map (g:B->B)`; `Q:(B#B)option`; `n:num`]
    GRA_HOM_TORSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`] EC_TORS_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; ec_galois_rep] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `P:(B#B)option`; `Q:(B#B)option`; `n:num`;
                   `ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
                                      (P,Q)`;
                   `ec_map (g:B->B)`] GRA_MAT_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `P:(B#B)option`; `Q:(B#B)option`; `n:num`;
                   `ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
                                      (P,Q)`;
                   `ec_map (g:B->B)`] GRA_FIX) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `ec_map (g:B->B) P = P /\ ec_map g Q = Q`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `P:(B#B)option`; `Q:(B#B)option`; `n:num`;
                   `ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
                                      (P,Q)`] GRA_MAT_ID) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The determinant is the cyclotomic character (Weil pairing).               *)
(* ------------------------------------------------------------------------- *)

(* A basis of E[n] gives n-torsion points on the curve whose combinations  *)
(* P^i Q^j with i, j < n are distinct.                                     *)

let GRB_TORSION_BASIS_INJ = prove
 (`!f a1 a2 a3 a4 a6 n P Q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> ec_curve(f,a1,a2,a3,a4,a6) P /\ ec_curve(f,a1,a2,a3,a4,a6) Q /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) P n = NONE /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q n = NONE /\
            (!i j i' j'.
               i < n /\ j < n /\ i' < n /\ j' < n /\
               ec_add(f,a1,a2,a3,a4,a6)
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P i)
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q j) =
               ec_add(f,a1,a2,a3,a4,a6)
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P i')
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q j')
               ==> i = i' /\ j = j')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_torsion_basis; ec_tors; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `i:num`; `P:(A#A)option`] EC_TORSION_POW) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `j:num`; `Q:(A#A)option`] EC_TORSION_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) P i`;
                 `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) Q j`]
    EC_TORSION_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ec_add(f:A ring,a1,a2,a3,a4,a6)
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P i)
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q j)`) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`(i:num,j:num)`; `(i':num,j':num)`] o
    CONJUNCT2) THEN
  ASM_SIMP_TAC[EC_GROUP_CURVE; PAIR_EQ]);;

let EC_TORSION_BASIS_WEIL = prove
 (`!f a1 a2 a3 a4 a6 n P Q:(A#A)option.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> ring_order f (ec_weil (f,a1,a2,a3,a4,a6) n P Q) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_WEIL_ORDER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GRB_TORSION_BASIS_INJ THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

(* The determinant for an automorphism g of l fixing the coefficients, with *)
(* g(P) = P^a Q^c and g(Q) = P^b Q^d: e(gP,gQ) = g(e(P,Q)) = e(P,Q)^chi,   *)
(* so chi + bc == da (mod n) by FRC_WEIL_DET.                              *)

let GRB_DET_MAT2 = prove
 (`!(l:B ring) b1 b2 b3 b4 b6 n P Q g a b c d.
        algebraically_closed_field l /\
        b1 IN ring_carrier l /\ b2 IN ring_carrier l /\ b3 IN ring_carrier l /\
        b4 IN ring_carrier l /\ b6 IN ring_carrier l /\
        ~(ec_disc(l,b1,b2,b3,b4,b6) = ring_0 l) /\ ~(n = 0) /\
        ring_automorphism l g /\
        g b1 = b1 /\ g b2 = b2 /\ g b3 = b3 /\ g b4 = b4 /\ g b6 = b6 /\
        ec_torsion_basis (l,b1,b2,b3,b4,b6) n (P,Q) /\
        a < n /\ b < n /\ c < n /\ d < n /\
        ec_map g P =
        group_mul (ec_group(l,b1,b2,b3,b4,b6))
          (group_pow (ec_group(l,b1,b2,b3,b4,b6)) P a)
          (group_pow (ec_group(l,b1,b2,b3,b4,b6)) Q c) /\
        ec_map g Q =
        group_mul (ec_group(l,b1,b2,b3,b4,b6))
          (group_pow (ec_group(l,b1,b2,b3,b4,b6)) P b)
          (group_pow (ec_group(l,b1,b2,b3,b4,b6)) Q d)
        ==> ring_matrix_det (integer_mod_ring n)
              (ring_mat2 (&a:int) (&b) (&c) (&d)) =
            cyclotomic_character l n g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM o
    GEN_REWRITE_RULE I [ring_automorphism]) THEN
  MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`; `P:(B#B)option`; `Q:(B#B)option`]
    EC_TORSION_BASIS_WEIL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`; `P:(B#B)option`; `Q:(B#B)option`]
    GRB_TORSION_BASIS_INJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "inj"))))) THEN
  MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`; `P:(B#B)option`; `Q:(B#B)option`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`; `P:(B#B)option`; `Q:(B#B)option`] EC_WEIL_ROOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `n:num`;
                 `ec_weil(l:B ring,b1,b2,b3,b4,b6) n P Q`; `g:B->B`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (MP_TAC o SPEC `ec_weil(l:B ring,b1,b2,b3,b4,b6) n P Q`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `n:num` UNIT_GROUP_INTEGER_MOD_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SPEC_TAC(`cyclotomic_character (l:B ring) n g`,`chi:int`) THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NUM_OF_INT_OF_NUM]) THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`; `b1:B`; `b2:B`; `b3:B`;
                 `b4:B`; `b6:B`; `n:num`; `P:(B#B)option`; `Q:(B#B)option`]
    EC_WEIL_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `n:num`;
                 `P:(B#B)option`; `Q:(B#B)option`; `m:num`;
                 `a:num`; `b:num`; `c:num`; `d:num`] FRC_WEIL_DET) THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "inj" (K ALL_TAC) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; IN_INTEGER_MOD_RING_CARRIER; INT_POS;
               INT_OF_NUM_LT] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_SUB_REM] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  DISCH_TAC THEN REWRITE_TAC[INT_REM_UNIQUE] THEN
  ASM_REWRITE_TAC[INT_POS; INT_ABS_NUM; INT_OF_NUM_LT] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

(* The same over a single algebraically closed field l, for g mapping      *)
(* E[n] into itself, with the coordinates of g(P) and g(Q).                *)

let GRB_DET_CORE = prove
 (`!(l:B ring) b1 b2 b3 b4 b6 n P Q g.
        algebraically_closed_field l /\
        b1 IN ring_carrier l /\ b2 IN ring_carrier l /\ b3 IN ring_carrier l /\
        b4 IN ring_carrier l /\ b6 IN ring_carrier l /\
        ~(ec_disc(l,b1,b2,b3,b4,b6) = ring_0 l) /\ ~(n = 0) /\
        ring_automorphism l g /\
        g b1 = b1 /\ g b2 = b2 /\ g b3 = b3 /\ g b4 = b4 /\ g b6 = b6 /\
        ec_torsion_basis (l,b1,b2,b3,b4,b6) n (P,Q) /\
        (!R. R IN ec_tors (l,b1,b2,b3,b4,b6) n
             ==> ec_map g R IN ec_tors (l,b1,b2,b3,b4,b6) n)
        ==> ring_matrix_det (integer_mod_ring n)
              (ec_galois_rep (l,b1,b2,b3,b4,b6) n (P,Q) g) =
            cyclotomic_character l n g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_map (g:B->B) P IN ec_tors (l,b1,b2,b3,b4,b6) n /\
    ec_map g Q IN ec_tors (l,b1,b2,b3,b4,b6) n`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_torsion_basis]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `n:num`;
                 `P:(B#B)option`; `Q:(B#B)option`; `ec_map (g:B->B) P`]
    EC_TORSION_COORDS) THEN
  MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `n:num`;
                 `P:(B#B)option`; `Q:(B#B)option`; `ec_map (g:B->B) Q`]
    EC_TORSION_COORDS) THEN
  ASM_REWRITE_TAC[ec_galois_rep] THEN
  SPEC_TAC(`ec_torsion_coords (l:B ring,b1,b2,b3,b4,b6) n (P,Q)
              (ec_map g Q)`,`v:num#num`) THEN
  SPEC_TAC(`ec_torsion_coords (l:B ring,b1,b2,b3,b4,b6) n (P,Q)
              (ec_map g P)`,`u:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `c:num`; `b:num`; `d:num`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `n:num`;
                 `P:(B#B)option`; `Q:(B#B)option`; `g:B->B`;
                 `a:num`; `b:num`; `c:num`; `d:num`] GRB_DET_MAT2) THEN
  ASM_REWRITE_TAC[]);;

let EC_GALOIS_REP_DET = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q g.
        field k /\ algebraically_closed_field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(n = 0) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> ring_matrix_det (integer_mod_ring n)
              (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g) =
            cyclotomic_character l n g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
    h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\ h a6 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(l,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  MATCH_MP_TAC GRB_DET_CORE THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite level, continuity for the Krull topology, residual                 *)
(* representations and change of basis.                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Generic facts on points, group powers and coordinates.                    *)
(* ------------------------------------------------------------------------- *)

let GRC_EC_MAP_FIX = prove
 (`!f a1 a2 a3 a4 a6 (p:(A#A)option).
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ?s. FINITE s /\ s SUBSET ring_carrier f /\
                !g. (!x. x IN s ==> g x = x) ==> ec_map g p = p`,
  REPEAT GEN_TAC THEN SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_map] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `{}:A->bool` THEN REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    EXISTS_TAC `{x:A,y}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET;
                    FORALL_IN_INSERT; NOT_IN_EMPTY; option_INJ; PAIR_EQ] THEN
    MESON_TAC[]]);;

let GRC_GROUP_POW_LINEAR = prove
 (`!G (p:A) q a b c d x y.
        abelian_group G /\ p IN group_carrier G /\ q IN group_carrier G
        ==> group_mul G
             (group_pow G (group_mul G (group_pow G p a) (group_pow G q b)) x)
             (group_pow G (group_mul G (group_pow G p c) (group_pow G q d)) y)
            = group_mul G (group_pow G p (a * x + c * y))
                          (group_pow G q (b * x + d * y))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_POW_POW;
               GROUP_POW_ADD] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The curve over l, and coordinates in a basis of E[n].                     *)
(* ------------------------------------------------------------------------- *)

let GRC_CURVE_L = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> h a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
            h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
            h a6 IN ring_carrier l /\
            ~(ec_disc(l,h a1,h a2,h a3,h a4,h a6) = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let GRC_BASIS_FACTS = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> P IN ec_tors (f,a1,a2,a3,a4,a6) n /\
            Q IN ec_tors (f,a1,a2,a3,a4,a6) n /\
            P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
            Q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) P n =
            group_id(ec_group(f,a1,a2,a3,a4,a6)) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q n =
            group_id(ec_group(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ec_torsion_basis]) THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[]);;

let GRC_COORDS_POWS = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q i j.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
              (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P i)
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q j)) =
            (i MOD n,j MOD n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `P:(A#A)option`;
                 `n:num`; `i:num`] FRC_POW_MOD) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `Q:(A#A)option`;
                 `n:num`; `j:num`] FRC_POW_MOD) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `i MOD n`; `j MOD n`] EC_TORSION_COORDS_UNIQUE) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates are linear, and 2x2 products over Z/n.                        *)
(* ------------------------------------------------------------------------- *)

let GRC_COORDS_LINEAR = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q R S x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n /\
        S IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
              (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) R x)
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) S y)) =
            ((FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) * x +
              FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S) * y) MOD n,
             (SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) * x +
              SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S) * y) MOD n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R:(A#A)option`] EC_TORSION_COORDS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `S:(A#A)option`] EC_TORSION_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = ec_torsion_coords (f:A ring,a1,a2,a3,a4,a6) n (P,Q) R` THEN
  ABBREV_TAC `d = ec_torsion_coords (f:A ring,a1,a2,a3,a4,a6) n (P,Q) S` THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  ASM_SIMP_TAC[GRC_GROUP_POW_LINEAR; ABELIAN_EC_GROUP; GRC_COORDS_POWS]);;

let GRC_COORDS_MAP = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q P' Q' m R.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P',Q') /\
        group_homomorphism (ec_group(f,a1,a2,a3,a4,a6),
                            ec_group(f,a1,a2,a3,a4,a6)) m /\
        (!X. X IN ec_tors (f,a1,a2,a3,a4,a6) n
             ==> m X IN ec_tors (f,a1,a2,a3,a4,a6) n) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') (m R) =
            ((FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') (m P)) *
              FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) +
              FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') (m Q)) *
              SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)) MOD n,
             (SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') (m P)) *
              FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) +
              SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') (m Q)) *
              SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)) MOD n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R:(A#A)option`] EC_TORSION_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = ec_torsion_coords (f:A ring,a1,a2,a3,a4,a6) n (P,Q) R` THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GROUP_POW; MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
  ASM_SIMP_TAC[GRC_COORDS_LINEAR]);;

let GRC_MAT2_MUL_MOD = prove
 (`!n a b c d a' b' c' d'.
        ~(n = 0) /\ a < n /\ b < n /\ c < n /\ d < n /\
        a' < n /\ b' < n /\ c' < n /\ d' < n
        ==> ring_matrix_mul (integer_mod_ring n)
             (ring_mat2 (&a) (&b) (&c) (&d))
             (ring_mat2 (&a') (&b') (&c') (&d')) =
            ring_mat2 (&((a * a' + b * c') MOD n))
                      (&((a * b' + b * d') MOD n))
                      (&((c * a' + d * c') MOD n))
                      (&((c * b' + d * d') MOD n))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; IN_INTEGER_MOD_RING_CARRIER; INT_POS;
               INT_OF_NUM_LT] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; RING_MAT2_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_REM;
              INT_OF_NUM_EQ; MOD_ADD_MOD]);;

(* ------------------------------------------------------------------------- *)
(* Matrices of coordinates and their products.                               *)
(* ------------------------------------------------------------------------- *)

let GRC_COORDS_LT = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q R.
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) < n /\
            SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) < n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R:(A#A)option`] EC_TORSION_COORDS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let GRC_RING_MATRIX_COORDS = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q R S.
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n /\
        S IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> ring_matrix (integer_mod_ring n)
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S)))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) S))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; IN_INTEGER_MOD_RING_CARRIER; INT_POS;
               INT_OF_NUM_LT; GRC_COORDS_LT]);;

let GRC_COORDS_BASIS = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) P = (1 MOD n,0) /\
            ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) Q = (0,1 MOD n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`; `1`; `0`]
                GRC_COORDS_POWS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`; `0`; `1`]
                GRC_COORDS_POWS) THEN
  ASM_SIMP_TAC[GROUP_POW_1; GROUP_POW_0; GROUP_MUL_LID; GROUP_MUL_RID;
               MOD_0]);;

let GRC_GL_RINV = prove
 (`!r (c:A^N^N) m.
        ring_matrix r c /\ ring_matrix r m /\
        ring_matrix_mul r c m = ring_matrix_1 r
        ==> c IN group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_unit;
              RING_MATRIX_DET] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_matrix_det r (m:A^N^N)` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET; GSYM RING_MATRIX_DET_MUL;
               RING_MATRIX_DET_1]);;

let GRC_MAT2_COORDS_MUL = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q P' Q' R S m1 m2.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P',Q') /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (R,S) /\
        group_homomorphism (ec_group(f,a1,a2,a3,a4,a6),
                            ec_group(f,a1,a2,a3,a4,a6)) m1 /\
        group_homomorphism (ec_group(f,a1,a2,a3,a4,a6),
                            ec_group(f,a1,a2,a3,a4,a6)) m2 /\
        (!X. X IN ec_tors (f,a1,a2,a3,a4,a6) n
             ==> m1 X IN ec_tors (f,a1,a2,a3,a4,a6) n) /\
        (!X. X IN ec_tors (f,a1,a2,a3,a4,a6) n
             ==> m2 X IN ec_tors (f,a1,a2,a3,a4,a6) n)
        ==> ring_matrix_mul (integer_mod_ring n)
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S) (m2 P'))))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S) (m2 Q'))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S) (m2 P'))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S) (m2 Q')))))
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') (m1 P))))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') (m1 Q))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') (m1 P))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') (m1 Q)))))
            = ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S)
                        (m2(m1 P)))))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S)
                        (m2(m1 Q)))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S)
                        (m2(m1 P)))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (R,S)
                        (m2(m1 Q)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P':(A#A)option`; `Q':(A#A)option`]
                GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(m1:(A#A)option->(A#A)option) P IN ec_tors (f,a1,a2,a3,a4,a6) n /\
    m1 Q IN ec_tors (f,a1,a2,a3,a4,a6) n /\
    (m2:(A#A)option->(A#A)option) P' IN ec_tors (f,a1,a2,a3,a4,a6) n /\
    m2 Q' IN ec_tors (f,a1,a2,a3,a4,a6) n`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P':(A#A)option`; `Q':(A#A)option`;
                 `R:(A#A)option`; `S:(A#A)option`;
                 `m2:(A#A)option->(A#A)option`;
                 `(m1:(A#A)option->(A#A)option) P`] GRC_COORDS_MAP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P':(A#A)option`; `Q':(A#A)option`;
                 `R:(A#A)option`; `S:(A#A)option`;
                 `m2:(A#A)option->(A#A)option`;
                 `(m1:(A#A)option->(A#A)option) Q`] GRC_COORDS_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[GRC_MAT2_MUL_MOD; GRC_COORDS_LT]);;

(* ------------------------------------------------------------------------- *)
(* Finite level, continuity, residual representations and the                *)
(* change of basis.                                                          *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_FINITE_LEVEL = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(n = 0) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
        ==> galois_rep_finite_level (k,l) h
             (general_linear_group(integer_mod_ring n))
             (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `n:num`; `P:(B#B)option`; `Q:(B#B)option`]
                EC_GALOIS_REP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hom") THEN
  SUBGOAL_THEN
   `ec_curve(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) P /\
    ec_curve(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) Q`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_torsion_basis]) THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `Q:(B#B)option`]
                GRC_EC_MAP_FIX) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `P:(B#B)option`]
                GRC_EC_MAP_FIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  EXISTS_TAC `s UNION t:B->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; IN_UNION] THEN
  X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_map (g:B->B) P = P /\ ec_map g Q = Q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q) I` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ec_galois_rep; GRA_EC_MAP_I];
    USE_THEN "hom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[GALOIS_GROUP]]);;

let EC_GALOIS_REP_CONTINUOUS = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(n = 0) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
        ==> continuous_map
             (krull_topology(k,l) h,
              discrete_topology
               (group_carrier(general_linear_group(integer_mod_ring n))))
             (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `n:num`; `P:(B#B)option`; `Q:(B#B)option`]
                EC_GALOIS_REP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(k:A ring,l:B ring) h`; `krull_topology(k:A ring,l:B ring) h`;
    `general_linear_group(integer_mod_ring n):(int^2^2)group`;
    `ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q)`]
   (MESON[CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE] `!G (top:K topology) H
     (f:K->L). topological_group G top /\ group_homomorphism (G,H) f ==>
     (continuous_map (top,discrete_topology(group_carrier H)) f <=> open_in top
     (group_kernel (G,H) f))`)) THEN
  ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`;
    `general_linear_group(integer_mod_ring n):(int^2^2)group`;
    `ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q)`]
   GALOIS_REP_FINITE_LEVEL_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `n:num`; `P:(B#B)option`; `Q:(B#B)option`]
                EC_GALOIS_REP_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[]);;

let EC_GALOIS_REP_RESIDUAL = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> residual_galois_rep (k,l) h (integer_mod_ring p)
             (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_REWRITE_TAC[residual_galois_rep; FIELD_INTEGER_MOD_RING] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:(B#B)option`; `Q:(B#B)option`]
                EC_GALOIS_REP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:(B#B)option`; `Q:(B#B)option`]
                EC_GALOIS_REP_FINITE_LEVEL) THEN
  ASM_SIMP_TAC[]);;

let EC_GALOIS_REP_EQUIV = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q P' Q'.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(n = 0) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P',Q')
        ==> galois_rep_equiv (k,l) h (integer_mod_ring n)
             (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q))
             (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P',Q'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                 `Q:(B#B)option`] GRC_BASIS_FACTS) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P':(B#B)option`;
                 `Q':(B#B)option`] GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `integer_mod_ring n`;
    `ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q)`;
    `ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P',Q')`]
   GALOIS_REP_EQUIV_INTERTWINING) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `n:num`; `P:(B#B)option`;
                     `Q:(B#B)option`] EC_GALOIS_REP_HOMOMORPHISM);
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `n:num`; `P':(B#B)option`;
                     `Q':(B#B)option`] EC_GALOIS_REP_HOMOMORPHISM)] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  EXISTS_TAC
   `(ring_mat2
      (&(FST(ec_torsion_coords (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) n
               (P',Q') P)))
      (&(FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P',Q') Q)))
      (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P',Q') P)))
      (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P',Q') Q))))
    :int^2^2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GRC_GL_RINV THEN
    EXISTS_TAC
     `(ring_mat2
        (&(FST(ec_torsion_coords (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) n
                 (P,Q) P')))
        (&(FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) Q')))
        (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) P')))
        (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) Q'))))
      :int^2^2` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`;
                     `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`; `n:num`;
                     `P':(B#B)option`; `Q':(B#B)option`; `P:(B#B)option`;
                     `Q:(B#B)option`] GRC_RING_MATRIX_COORDS) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`;
                     `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`; `n:num`;
                     `P:(B#B)option`; `Q:(B#B)option`; `P':(B#B)option`;
                     `Q':(B#B)option`] GRC_RING_MATRIX_COORDS) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P':(B#B)option`;
                   `Q':(B#B)option`; `P:(B#B)option`; `Q:(B#B)option`;
                   `P':(B#B)option`; `Q':(B#B)option`;
                   `\x:(B#B)option. x`; `\x:(B#B)option. x`]
                  GRC_MAT2_COORDS_MUL) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P':(B#B)option`;
                   `Q':(B#B)option`] GRC_COORDS_BASIS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_MATRIX_1_MAT2; INTEGER_MOD_RING_CLAUSES;
                    INT_OF_NUM_REM; FST; SND];
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
      MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM)
     ASSUME_TAC) THEN
    REWRITE_TAC[ec_galois_rep] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                   `Q:(B#B)option`; `P:(B#B)option`; `Q:(B#B)option`;
                   `P':(B#B)option`; `Q':(B#B)option`;
                   `ec_map (g:B->B)`; `\x:(B#B)option. x`]
                  GRC_MAT2_COORDS_MUL) THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                   `Q:(B#B)option`; `P':(B#B)option`; `Q':(B#B)option`;
                   `P':(B#B)option`; `Q':(B#B)option`;
                   `\x:(B#B)option. x`; `ec_map (g:B->B)`]
                  GRC_MAT2_COORDS_MUL) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecgalrep_iface;;
type_invention_error := ellport_ecgalrep_tie;;
