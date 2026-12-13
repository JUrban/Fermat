(* ========================================================================= *)
(* Mordell-Weil for y^2 = x^3 + D when D or -3D is a nonzero rational        *)
(* square, by descent through the 3-isogeny phi: y^2 = x^3 + k^2 -->         *)
(* y^2 = x^3 - 27 k^2 and its dual. The Kummer maps y - k (in Q*/Q*^3) and   *)
(* y - 3k sqrt(-3) (in Q(sqrt -3)*/cubes) have finite images because, in the *)
(* UFDs ZZ and ZZ[omega], a factor of a cube whose cofactor has bounded      *)
(* common divisors is a bounded divisor times a cube. This gives weak        *)
(* Mordell-Weil with m = 3, and EC_CANHEIGHT_MORDELL_WEIL finishes.          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/posdef.ml";;
needs "ANT/fingen_group.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_descent3_iface = !the_interface;;
let ellport_descent3_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Divisors of a nonzero element of ZZ or ZZ[omega] form a finite set. In a  *)
(* UFD, a factor a of a cube a * b = c^3 is d * e^3 with d dividing m^2 for  *)
(* any m that every common divisor of a and b divides.                       *)
(* ------------------------------------------------------------------------- *)

let INT_DIVISORS_FINITE = prove
 (`!n:int. ~(n = &0) ==> FINITE {d:int | d divides n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{d:int | --(abs n) <= d /\ d <= abs n}` THEN
  REWRITE_TAC[FINITE_INT_SEG; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `d:int` THEN DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  ASM_INT_ARITH_TAC);;

let EISENSTEIN_DIVISORS_FINITE = prove
 (`!z. ~(z = ring_0 eisenstein_ring)
       ==> FINITE {d | ring_divides eisenstein_ring d z}`,
  GEN_TAC THEN REWRITE_TAC[EISENSTEIN_RING_CLAUSES; GSYM EIS_NORM_EQ_0] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{x:int | --(&4 * eis_norm z) <= x /\ x <= &4 * eis_norm z} CROSS
    {x:int | --(&4 * eis_norm z) <= x /\ x <= &4 * eis_norm z}` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_INT_SEG] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP EISENSTEIN_DIVIDES_NORM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `z:int#int` EIS_NORM_POS) THEN
  MP_TAC(SPEC `(a:int,b:int)` EIS_NORM_POS) THEN
  REWRITE_TAC[eis_norm] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`&4 * eis_norm z`; `&4 * eis_norm z - &1`] INT_LE_MUL) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `abs(a:int) <= abs(&4 * eis_norm z) /\
                abs(b:int) <= abs(&4 * eis_norm z)`
  MP_TAC THENL [ALL_TAC; ASM_INT_ARITH_TAC] THEN
  REWRITE_TAC[INT_LE_SQUARE_ABS] THEN
  MP_TAC(ISPEC `&2 * a - b:int` INT_LE_POW_2) THEN
  MP_TAC(ISPEC `&2 * b - a:int` INT_LE_POW_2) THEN
  MP_TAC(ISPEC `a:int` INT_LE_POW_2) THEN
  MP_TAC(ISPEC `b:int` INT_LE_POW_2) THEN
  ASM_INT_ARITH_TAC);;

let UFD_CUBE_SPLIT = prove
 (`!r a b c m:A.
        UFD r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ m IN ring_carrier r /\
        ring_mul r a b = ring_pow r c 3 /\
        (!g. ring_divides r g a /\ ring_divides r g b ==> ring_divides r g m)
        ==> ?d e. d IN ring_carrier r /\ e IN ring_carrier r /\
                  ring_divides r d (ring_pow r m 2) /\
                  a = ring_mul r d (ring_pow r e 3)`,
  GEN_TAC THEN ASM_CASES_TAC `UFD(r:A ring)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UFD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!m:A. m IN ring_carrier r
          ==> !a b c. a IN ring_carrier r /\ b IN ring_carrier r /\
                      c IN ring_carrier r /\
                      ring_mul r a b = ring_pow r c 3 /\
                      (!g. ring_divides r g a /\ ring_divides r g b
                           ==> ring_divides r g m)
                      ==> ?d e. d IN ring_carrier r /\
                                e IN ring_carrier r /\
                                ring_divides r d (ring_pow r m 2) /\
                                a = ring_mul r d (ring_pow r e 3)`
   (fun th -> REPEAT STRIP_TAC THEN MP_TAC(SPEC `m:A` th) THEN
              ASM_REWRITE_TAC[] THEN
              DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`; `c:A`]) THEN
              ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC UFD_PRIME_FACTOR_INDUCT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`a:A`; `ring_1 r:A`] THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; RING_DIVIDES_0; RING_POW_ONE;
                    RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`; `c:A`; `3:num`]
      UFD_COPRIME_MUL_POW) THEN
    ASM_REWRITE_TAC[ring_coprime] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[RING_DIVIDES_UNIT]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_DIVIDES_ANY; RING_POW];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A`; `m:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ih"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_PRIME_IN_CARRIER) THEN
  SUBGOAL_THEN `~(p:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_prime]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r (ring_mul r p m) 2 =
    ring_mul r p (ring_mul r p (ring_pow r m 2)):A`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_divides r (p:A) a /\ ring_divides r p b` THENL
   [ALL_TAC;
    REMOVE_THEN "ih" (MP_TAC o SPECL [`a:A`; `b:A`; `c:A`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `g:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(g:A) IN ring_carrier r /\ ~(ring_divides r p g)`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_DIVIDES_IN_CARRIER; RING_DIVIDES_TRANS];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:A`) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_PRIME_LMUL];
      DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `e:A`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`d:A`; `e:A`] THEN
      ASM_SIMP_TAC[RING_DIVIDES_LMUL; RING_MUL; RING_POW]]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN
   (MP_TAC o GEN_REWRITE_RULE I [ring_divides])) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `ring_divides r (p:A) c` MP_TAC THENL
   [MATCH_MP_TAC RING_PRIME_DIVIDES_POW THEN EXISTS_TAC `3:num` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_DIVIDES_RMUL; RING_DIVIDES_REFL; RING_MUL];
    GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))] THEN
  SUBGOAL_THEN `ring_mul r a1 b1 = ring_mul r p (ring_pow r c1 3):A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_mul r p p:A`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    RING_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_divides r (p:A) a1` THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a2:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `ring_mul r a2 b1 = ring_pow r c1 3:A` ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `p:A`] THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW] THEN RING_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPECL [`a2:A`; `b1:A`; `c1:A`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `g:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(g:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_DIVIDES_IN_CARRIER]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul r p g:A`) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_MUL] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_DIVIDES_LMUL; RING_MUL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `e:A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`ring_mul r p (ring_mul r p d):A`; `e:A`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIVIDES_LMUL2] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r (p:A) b1` MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `p:A`; `a1:A`; `b1:A`]
      RING_PRIME_DIVIDES_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_DIVIDES_RMUL; RING_DIVIDES_REFL; RING_POW];
    GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b2:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))] THEN
  SUBGOAL_THEN `ring_mul r a1 b2 = ring_pow r c1 3:A` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `p:A`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN RING_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`a1:A`; `b2:A`; `c1:A`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `g:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_DIVIDES_IN_CARRIER]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul r p g:A`) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_MUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_DIVIDES_LMUL; RING_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `e:A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`ring_mul r p d:A`; `e:A`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_DIVIDES_LMUL2; RING_DIVIDES_LMUL;
               RING_POW] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A group with a finite-kernel homomorphism into a finitely generated       *)
(* abelian group is finitely generated (FINITELY_GENERATED_GROUP_EXTENSION,  *)
(* ANT/fingen_group.ml).                                                     *)
(* ------------------------------------------------------------------------- *)

let FINITELY_GENERATED_GROUP_FINITE_KERNEL = prove
 (`!G H (f:A->B).
        group_homomorphism(G,H) f /\ abelian_group H /\
        finitely_generated_group H /\ FINITE(group_kernel(G,H) f)
        ==> finitely_generated_group G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITELY_GENERATED_GROUP_EXTENSION THEN
  MAP_EVERY EXISTS_TAC [`H:B group`; `f:A->B`] THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_ABELIAN_SUBGROUP; SUBGROUP_GROUP_IMAGE] THEN
  MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_GROUP THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GROUP_KERNEL]);;

(* ------------------------------------------------------------------------- *)
(* Q(sqrt -3) as a HOL field of pairs, matching eisk_mul and eisk_cube.      *)
(* ------------------------------------------------------------------------- *)

let eisk_field = new_definition
 `eisk_field = quadratic_ring rational_field (&0,--(&3))`;;

let EISK_FIELD = prove
 (`(!a b. (a,b) IN ring_carrier eisk_field <=> rational a /\ rational b) /\
   ring_0 eisk_field = (&0,&0) /\
   ring_1 eisk_field = (&1,&0) /\
   (!z w. ring_mul eisk_field z w = eisk_mul z w) /\
   (!z. ring_pow eisk_field z 3 = eisk_cube z)`,
  MP_TAC(ISPECL [`rational_field`; `&0`; `--(&3)`] QUADRATIC_RING_CLAUSES) THEN
  REWRITE_TAC[IN_RATIONAL_FIELD; GSYM eisk_field] THEN
  SIMP_TAC[RATIONAL_CLOSED; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!z w. ring_mul eisk_field z w = eisk_mul z w` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; eisk_mul; PAIR_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. ring_pow eisk_field z 3 = eisk_cube z` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:real`; `q:real`] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [ARITH_RULE `3 = SUC(SUC(SUC 0))`] THEN
    ASM_REWRITE_TAC[ring_pow; eisk_cube; eisk_mul; PAIR_EQ] THEN
    REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let FIELD_EISK_FIELD = prove
 (`field eisk_field`,
  REWRITE_TAC[eisk_field] THEN
  MATCH_MP_TAC FIELD_QUADRATIC_RING_ROOTFREE THEN
  SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_CLOSED] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* An abstract Kummer argument: a map kappa from a group G into a field,     *)
(* multiplicative up to cubes, with "kappa(x) a cube ==> x IN H", and with   *)
(* only finitely many values modulo cubes, gives G = S H with S finite.      *)
(* ------------------------------------------------------------------------- *)

let FIELD_CUBE_CANCEL = prove
 (`!f s w v b:A.
        field f /\ s IN ring_carrier f /\ w IN ring_carrier f /\
        v IN ring_carrier f /\ b IN ring_carrier f /\
        ~(s = ring_0 f) /\ ~(v = ring_0 f) /\
        ring_mul f s (ring_pow f w 3) =
        ring_mul f (ring_mul f s (ring_pow f v 3)) b
        ==> b = ring_pow f (ring_mul f w (ring_inv f v)) 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow f w 3 = ring_mul f (ring_pow f v 3) (b:A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `s:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_INV] THEN
  SUBGOAL_THEN `ring_mul f (ring_pow f v 3) (ring_pow f (ring_inv f v) 3) =
                ring_1 f:A` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f v IN ring_carrier f:A->bool` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f v:A`,`u:A`) THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul f (b:A) (ring_mul f (ring_pow f v 3) (ring_pow f u 3))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID]; RING_TAC]);;

let GROUP_KUMMER_COKERNEL = prove
 (`!G (K:B ring) (kappa:A->B) H C.
        field K /\ FINITE C /\
        (!x. x IN group_carrier G
             ==> kappa x IN ring_carrier K /\ ~(kappa x = ring_0 K)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> ?c. c IN ring_carrier K /\
                       kappa(group_mul G x y) =
                       ring_mul K (ring_mul K (kappa x) (kappa y))
                                  (ring_pow K c 3)) /\
        (!x w. x IN group_carrier G /\ w IN ring_carrier K /\
               kappa x = ring_pow K w 3 ==> x IN H) /\
        (!x. x IN group_carrier G
             ==> ?s w. s IN C /\ s IN ring_carrier K /\ w IN ring_carrier K /\
                       kappa x = ring_mul K s (ring_pow K w 3))
        ==> ?S. FINITE S /\ S SUBSET group_carrier G /\
                !x. x IN group_carrier G
                    ==> ?t h. t IN S /\ h IN H /\ h IN group_carrier G /\
                              x = group_mul G t h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "fin")))))) THEN
  ABBREV_TAC
   `rep = \s. @x. x IN group_carrier G /\
                  ?w. w IN ring_carrier K /\
                      (kappa:A->B) x = ring_mul K s (ring_pow K w 3)` THEN
  SUBGOAL_THEN
   `!s. (?x w. x IN group_carrier G /\ w IN ring_carrier K /\
               (kappa:A->B) x = ring_mul K s (ring_pow K w 3))
        ==> (rep:B->A) s IN group_carrier G /\
            ?w. w IN ring_carrier K /\
                kappa(rep s) = ring_mul K s (ring_pow K w 3)`
  (LABEL_TAC "rep") THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "rep" THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN CONV_TAC SELECT_CONV THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (rep:B->A)
     {s | s IN C /\
          ?x w. x IN group_carrier G /\ w IN ring_carrier K /\
                (kappa:A->B) x = ring_mul K s (ring_pow K w 3)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `C:B->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  USE_THEN "fin" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(x:A) IN group_carrier G`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
  USE_THEN "rep" (MP_TAC o SPEC `s:B`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`(rep:B->A) s`; `group_mul G (group_inv G ((rep:B->A) s)) (x:A)`] THEN
  SUBGOAL_THEN `group_mul G (group_inv G ((rep:B->A) s)) (x:A) IN
                group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `s:B` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID]] THEN
  SUBGOAL_THEN `group_mul G ((rep:B->A) s)
                 (group_mul G (group_inv G (rep s)) x) = x`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "mul" (MP_TAC o SPECL
   [`(rep:B->A) s`; `group_mul G (group_inv G ((rep:B->A) s)) (x:A)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(kappa:A->B) (group_mul G (group_inv G ((rep:B->A) s)) x) IN
    ring_carrier K`
  ASSUME_TAC THENL
   [USE_THEN "nz" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME
     `group_mul G (group_inv G ((rep:B->A) s)) (x:A) IN group_carrier G`))))
    THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((kappa:A->B) x = ring_0 K) /\ ~(kappa((rep:B->A) s) = ring_0 K)`
  MP_TAC THENL
   [USE_THEN "nz" (fun th ->
     MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME `(x:A) IN group_carrier G`))) THEN
     MP_TAC(CONJUNCT2(MATCH_MP th
      (ASSUME `((rep:B->A) s) IN group_carrier G`)))) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0; RING_MUL; RING_POW; ARITH_EQ;
               DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(c = ring_0 K:B)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(ring_mul K
         (ring_mul K (ring_mul K s (ring_pow K v 3))
           ((kappa:A->B) (group_mul G (group_inv G ((rep:B->A) s)) x)))
         (ring_pow K c 3) = ring_0 K)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  USE_THEN "ker" MATCH_MP_TAC THEN
  EXISTS_TAC `ring_mul K w (ring_inv K (ring_mul K v c)):B` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  MATCH_MP_TAC FIELD_CUBE_CANCEL THEN EXISTS_TAC `s:B` THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_IMP_INTEGRAL_DOMAIN;
               INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul K (ring_mul K (ring_mul K s (ring_pow K v 3)) h)
              (ring_pow K c 3) =
    ring_mul K (ring_mul K s (ring_pow K (ring_mul K v c) 3)) (h:B)`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The 3-isogeny phi_D from y^2 = x^3 + D to y^2 = x^3 - 27 D is additive.   *)
(* A line y = l x + nu meets y^2 = x^3 + D at x1, x2, x3 with symmetric      *)
(* functions l^2, -2 l nu and nu^2 - D. If no xi is zero the images lie on   *)
(* the line Y = L X + M, where (nu^2 - D) L = l (nu^2 + 3 D) and             *)
(* (nu^2 - D) M = nu^3 - 9 D nu - 4 D l^3, and the Xi have symmetric         *)
(* functions L^2 and -2 L M; if one xi is zero the other two images are      *)
(* opposite.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ISOG3ADD_CHORD = prove
 (`!D x1 y1 x2 y2 l nu x3.
        y1 pow 2 = x1 pow 3 + D /\ y2 pow 2 = x2 pow 3 + D /\
        ~(x1 = x2) /\ l * (x2 - x1) = y2 - y1 /\ nu = y1 - l * x1 /\
        x3 = l pow 2 - (x1 + x2)
        ==> x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu) /\
            x1 * x2 * x3 = nu pow 2 - D`,
  CONV_TAC REAL_RING);;

let ISOG3ADD_TANGENT = prove
 (`!D x1 y1 l nu x3.
        y1 pow 2 = x1 pow 3 + D /\ l * (&2 * y1) = &3 * x1 pow 2 /\
        nu = y1 - l * x1 /\ x3 = l pow 2 - (x1 + x1)
        ==> x1 * x1 + x1 * x3 + x1 * x3 = --(&2 * l * nu) /\
            x1 * x1 * x3 = nu pow 2 - D`,
  CONV_TAC REAL_RING);;

let ISOG3ADD_KERNEL = prove
 (`!D l nu x1 y1 x2 y2 X1 Y1 X2 Y2.
        ~(x1 = &0) /\ ~(x2 = &0) /\
        x1 + x2 = l pow 2 /\ x1 * x2 = --(&2 * l * nu) /\ nu pow 2 = D /\
        y1 = l * x1 + nu /\ y2 = l * x2 + nu /\
        X1 * x1 pow 2 = x1 pow 3 + &4 * D /\
        Y1 * x1 pow 3 = y1 * (x1 pow 3 - &8 * D) /\
        X2 * x2 pow 2 = x2 pow 3 + &4 * D /\
        Y2 * x2 pow 3 = y2 * (x2 pow 3 - &8 * D)
        ==> X1 = X2 /\ Y1 + Y2 = &0`,
  CONV_TAC REAL_RING);;

let ISOG3ADD_IMAGE_LINE = prove
 (`!D l nu x y X Y L M.
        ~(x = &0) /\ ~(nu pow 2 - D = &0) /\
        y = l * x + nu /\ y pow 2 = x pow 3 + D /\
        X * x pow 2 = x pow 3 + &4 * D /\
        Y * x pow 3 = y * (x pow 3 - &8 * D) /\
        L * (nu pow 2 - D) = l * (nu pow 2 + &3 * D) /\
        M * (nu pow 2 - D) = nu pow 3 - &9 * D * nu - &4 * D * l pow 3
        ==> Y = L * X + M`,
  CONV_TAC REAL_RING);;

let ISOG3ADD_SYM_X = prove
 (`!D x1 x2 x3 X1 X2 X3.
        X1 * x1 pow 2 = x1 pow 3 + &4 * D /\
        X2 * x2 pow 2 = x2 pow 3 + &4 * D /\
        X3 * x3 pow 2 = x3 pow 3 + &4 * D
        ==> (X1 + X2 + X3) * (x1 * x2 * x3) pow 2 =
            (x1 * x2 * x3) pow 2 * (x1 + x2 + x3) +
            &4 * D * ((x1 * x2 + x1 * x3 + x2 * x3) pow 2 -
                      &2 * (x1 + x2 + x3) * (x1 * x2 * x3)) /\
            (X1 * X2 + X1 * X3 + X2 * X3) * (x1 * x2 * x3) pow 2 =
            (x1 * x2 * x3) pow 2 * (x1 * x2 + x1 * x3 + x2 * x3) +
            &4 * D * ((x1 + x2 + x3) *
                      ((x1 * x2 + x1 * x3 + x2 * x3) pow 2 -
                       &2 * (x1 + x2 + x3) * (x1 * x2 * x3)) -
                      (x1 * x2 + x1 * x3 + x2 * x3) * (x1 * x2 * x3)) +
            &16 * D pow 2 * ((x1 + x2 + x3) pow 2 -
                             &2 * (x1 * x2 + x1 * x3 + x2 * x3))`,
  REPEAT STRIP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(X1 * x1 pow 2) * (x2 * x3) pow 2 + (X2 * x2 pow 2) * (x1 * x3) pow 2 +
      (X3 * x3 pow 2) * (x1 * x2) pow 2`;
    TRANS_TAC EQ_TRANS
     `(X1 * x1 pow 2) * (X2 * x2 pow 2) * x3 pow 2 +
      (X1 * x1 pow 2) * (X3 * x3 pow 2) * x2 pow 2 +
      (X2 * x2 pow 2) * (X3 * x3 pow 2) * x1 pow 2`] THEN
  (CONJ_TAC THENL [CONV_TAC REAL_RING; ASM_REWRITE_TAC[]]) THEN
  CONV_TAC REAL_RING);;

let ISOG3ADD_IMAGE_SUM = prove
 (`!D l nu x1 x2 x3 X1 X2 X3 L M.
        x1 + x2 + x3 = l pow 2 /\
        x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu) /\
        x1 * x2 * x3 = nu pow 2 - D /\ ~(nu pow 2 - D = &0) /\
        X1 * x1 pow 2 = x1 pow 3 + &4 * D /\
        X2 * x2 pow 2 = x2 pow 3 + &4 * D /\
        X3 * x3 pow 2 = x3 pow 3 + &4 * D /\
        L * (nu pow 2 - D) = l * (nu pow 2 + &3 * D) /\
        M * (nu pow 2 - D) = nu pow 3 - &9 * D * nu - &4 * D * l pow 3
        ==> X1 + X2 + X3 = L pow 2 /\
            X1 * X2 + X1 * X3 + X2 * X3 = --(&2 * L * M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:real`; `x1:real`; `x2:real`; `x3:real`;
                `X1:real`; `X2:real`; `X3:real`] ISOG3ADD_SYM_X) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC(REAL_FIELD
   `!a b e. ~(e = &0) /\ a * e pow 2 = b * e pow 2 ==> a = b`) THEN
  EXISTS_TAC `nu pow 2 - D` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ARITH
   `L pow 2 * e pow 2 = (L * e) pow 2 /\
    --(&2 * L * M) * e pow 2 = --(&2 * (L * e) * (M * e))`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING);;

let ISOG3ADD_EC_ADD = prove
 (`!D X1 Y1 X2 Y2 X3 Y3 L M.
        rational X1 /\ rational Y1 /\ rational X2 /\ rational Y2 /\
        ~(D = &0) /\ Y1 pow 2 = X1 pow 3 + D /\
        Y1 = L * X1 + M /\ Y2 = L * X2 + M /\ --Y3 = L * X3 + M /\
        X1 + X2 + X3 = L pow 2 /\
        X1 * X2 + X1 * X3 + X2 * X3 = --(&2 * L * M)
        ==> ec_add(rational_field,&0,&0,&0,&0,D)
              (SOME(X1,Y1)) (SOME(X2,Y2)) = SOME(X3,Y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:real`; `X1:real`; `Y1:real`; `X2:real`; `Y2:real`]
    EC_ADD_J0) THEN
  ANTS_TAC THENL [RATIONAL_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `X1:real = X2` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `L * (&2 * Y1) = &3 * X1 pow 2` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`Y1 = L * X1 + M`; `X1 + X1 + X3 = L pow 2`;
        `X1 * X1 + X1 * X3 + X1 * X3 = --(&2 * L * M)`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Y1 = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(D = &0)` THEN
      MAP_EVERY UNDISCH_TAC
       [`Y1 pow 2 = X1 pow 3 + D`; `L * (&2 * Y1) = &3 * X1 pow 2`;
        `Y1 = &0`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `Y2:real = Y1` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `y + y = &0 <=> y = &0`] THEN
    REWRITE_TAC[ASSUME `~(Y1 = &0)`] THEN
    SUBGOAL_THEN `(&3 * X1 pow 2) / (&2 * Y1) = L` SUBST1_TAC THENL
     [UNDISCH_TAC `L * (&2 * Y1) = &3 * X1 pow 2` THEN
      UNDISCH_TAC `~(Y1 = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC];
    REWRITE_TAC[ASSUME `~(X1:real = X2)`] THEN
    SUBGOAL_THEN `(Y2 - Y1) / (X2 - X1) = L` SUBST1_TAC THENL
     [UNDISCH_TAC `~(X1:real = X2)` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC]] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  MAP_EVERY UNDISCH_TAC [`Y1 = L * X1 + M`; `--Y3 = L * X3 + M`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> rhs(concl th) = `L pow 2`)) THEN
  CONV_TAC REAL_RING);;

let ISOG3ADD_XY = prove
 (`!D x y X Y.
        ~(x = &0) /\
        (x pow 3 + &4 * D) / x pow 2 = X /\
        y * (x pow 3 - &8 * D) / x pow 3 = Y
        ==> X * x pow 2 = x pow 3 + &4 * D /\
            Y * x pow 3 = y * (x pow 3 - &8 * D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD);;

let ISOG3ADD_COLLINEAR = prove
 (`!D x1 y1 x2 y2 x3 y3 l nu.
        rational D /\ ~(D = &0) /\
        rational x1 /\ rational y1 /\ rational x2 /\ rational y2 /\
        y1 pow 2 = x1 pow 3 + D /\ y2 pow 2 = x2 pow 3 + D /\
        y1 = l * x1 + nu /\ y2 = l * x2 + nu /\ --y3 = l * x3 + nu /\
        x1 + x2 + x3 = l pow 2 /\
        x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu) /\
        x1 * x2 * x3 = nu pow 2 - D
        ==> ec_isog3 D (SOME(x3,y3)) =
            ec_add(rational_field,&0,&0,&0,&0,--(&27 * D))
             (ec_isog3 D (SOME(x1,y1))) (ec_isog3 D (SOME(x2,y2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(--y3) pow 2 = x3 pow 3 + D` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`--y3 = l * x3 + nu`; `x1 + x2 + x3 = l pow 2`;
      `x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu)`;
      `x1 * x2 * x3 = nu pow 2 - D`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check ((=) t o concl)))
   [`y1 = l * x1 + nu`; `y2 = l * x2 + nu`; `--y3 = l * x3 + nu`] THEN
  MP_TAC(SPECL [`D:real`; `SOME(x1:real,y1:real)`] EC_ISOG3_CURVE) THEN
  MP_TAC(SPECL [`D:real`; `SOME(x2:real,y2:real)`] EC_ISOG3_CURVE) THEN
  ASM_REWRITE_TAC[EC_CURVE_J0] THEN REWRITE_TAC[ec_isog3] THEN
  ABBREV_TAC `X1 = (x1 pow 3 + &4 * D) / x1 pow 2` THEN
  ABBREV_TAC `Y1 = y1 * (x1 pow 3 - &8 * D) / x1 pow 3` THEN
  ABBREV_TAC `X2 = (x2 pow 3 + &4 * D) / x2 pow 2` THEN
  ABBREV_TAC `Y2 = y2 * (x2 pow 3 - &8 * D) / x2 pow 3` THEN
  ABBREV_TAC `X3 = (x3 pow 3 + &4 * D) / x3 pow 2` THEN
  ABBREV_TAC `Y3 = y3 * (x3 pow 3 - &8 * D) / x3 pow 3` THEN
  ASM_CASES_TAC `x1 = &0` THEN ASM_CASES_TAC `x2 = &0` THEN
  ASM_REWRITE_TAC[EC_CURVE_J0] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `x3 = &0` (fun th -> REWRITE_TAC[th; CONJUNCT1 ec_add]) THEN
    MAP_EVERY UNDISCH_TAC
     [`~(D = &0)`; `x1 = &0`; `x2 = &0`; `x1 + x2 + x3 = l pow 2`;
      `x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu)`;
      `x1 * x2 * x3 = nu pow 2 - D`] THEN
    CONV_TAC REAL_RING;
    SUBGOAL_THEN
     `x2 + x3 = l pow 2 /\ x2 * x3 = --(&2 * l * nu) /\ nu pow 2 = D`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x1 = &0`; `x1 + x2 + x3 = l pow 2`;
        `x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu)`;
        `x1 * x2 * x3 = nu pow 2 - D`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x3 = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(x2 = &0)` THEN REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`~(D = &0)`; `x3 = &0`; `x2 + x3 = l pow 2`;
        `x2 * x3 = --(&2 * l * nu)`; `nu pow 2 = D`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1 ec_add; ASSUME `~(x3 = &0)`] THEN
    MP_TAC(SPECL [`D:real`; `x2:real`; `y2:real`; `X2:real`; `Y2:real`]
      ISOG3ADD_XY) THEN
    MP_TAC(SPECL [`D:real`; `x3:real`; `y3:real`; `X3:real`; `Y3:real`]
      ISOG3ADD_XY) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`D:real`; `l:real`; `nu:real`; `x2:real`; `y2:real`;
                  `x3:real`; `--y3`; `X2:real`; `Y2:real`; `X3:real`;
                  `--Y3`] ISOG3ADD_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `x1 + x3 = l pow 2 /\ x1 * x3 = --(&2 * l * nu) /\ nu pow 2 = D`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x2 = &0`; `x1 + x2 + x3 = l pow 2`;
        `x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu)`;
        `x1 * x2 * x3 = nu pow 2 - D`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x3 = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(x1 = &0)` THEN REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`~(D = &0)`; `x3 = &0`; `x1 + x3 = l pow 2`;
        `x1 * x3 = --(&2 * l * nu)`; `nu pow 2 = D`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 ec_add); ASSUME `~(x3 = &0)`] THEN
    MP_TAC(SPECL [`D:real`; `x1:real`; `y1:real`; `X1:real`; `Y1:real`]
      ISOG3ADD_XY) THEN
    MP_TAC(SPECL [`D:real`; `x3:real`; `y3:real`; `X3:real`; `Y3:real`]
      ISOG3ADD_XY) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`D:real`; `l:real`; `nu:real`; `x1:real`; `y1:real`;
                  `x3:real`; `--y3`; `X1:real`; `Y1:real`; `X3:real`;
                  `--Y3`] ISOG3ADD_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:real`; `x1:real`; `y1:real`; `X1:real`; `Y1:real`]
    ISOG3ADD_XY) THEN
  MP_TAC(SPECL [`D:real`; `x2:real`; `y2:real`; `X2:real`; `Y2:real`]
    ISOG3ADD_XY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x3 = &0` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`D:real`; `l:real`; `nu:real`; `x1:real`; `y1:real`;
                  `x2:real`; `y2:real`; `X1:real`; `Y1:real`; `X2:real`;
                  `Y2:real`] ISOG3ADD_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x3 = &0`; `x1 + x2 + x3 = l pow 2`;
        `x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu)`;
        `x1 * x2 * x3 = nu pow 2 - D`] THEN
      CONV_TAC REAL_RING;
      STRIP_TAC] THEN
    MP_TAC(SPECL [`--(&27 * D)`; `X1:real`; `Y1:real`; `X2:real`;
                  `Y2:real`] EC_ADD_J0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:real`; `x3:real`; `y3:real`; `X3:real`; `Y3:real`]
    ISOG3ADD_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `--Y3 * x3 pow 3 = --y3 * (x3 pow 3 - &8 * D)` ASSUME_TAC
  THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(nu pow 2 - D = &0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `nu pow 2 - D = x1 * x2 * x3` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[REAL_ENTIRE]];
    ALL_TAC] THEN
  ABBREV_TAC `L = l * (nu pow 2 + &3 * D) / (nu pow 2 - D)` THEN
  ABBREV_TAC `M = (nu pow 3 - &9 * D * nu - &4 * D * l pow 3) /
                  (nu pow 2 - D)` THEN
  SUBGOAL_THEN
   `L * (nu pow 2 - D) = l * (nu pow 2 + &3 * D) /\
    M * (nu pow 2 - D) = nu pow 3 - &9 * D * nu - &4 * D * l pow 3`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "M"] THEN
    UNDISCH_TAC `~(nu pow 2 - D = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:real`; `l:real`; `nu:real`; `x1:real`; `y1:real`;
                `X1:real`; `Y1:real`; `L:real`; `M:real`]
    ISOG3ADD_IMAGE_LINE) THEN
  MP_TAC(SPECL [`D:real`; `l:real`; `nu:real`; `x2:real`; `y2:real`;
                `X2:real`; `Y2:real`; `L:real`; `M:real`]
    ISOG3ADD_IMAGE_LINE) THEN
  MP_TAC(SPECL [`D:real`; `l:real`; `nu:real`; `x3:real`; `--y3`;
                `X3:real`; `--Y3`; `L:real`; `M:real`]
    ISOG3ADD_IMAGE_LINE) THEN
  MP_TAC(SPECL [`D:real`; `l:real`; `nu:real`; `x1:real`; `x2:real`;
                `x3:real`; `X1:real`; `X2:real`; `X3:real`; `L:real`;
                `M:real`] ISOG3ADD_IMAGE_SUM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISOG3ADD_EC_ADD THEN
  MAP_EVERY EXISTS_TAC [`L:real`; `M:real`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The 3-isogeny is a homomorphism.                                          *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG3_ADD = prove
 (`!D P Q.
        rational D /\ ~(D = &0) /\
        ec_curve(rational_field,&0,&0,&0,&0,D) P /\
        ec_curve(rational_field,&0,&0,&0,&0,D) Q
        ==> ec_isog3 D (ec_add(rational_field,&0,&0,&0,&0,D) P Q) =
            ec_add(rational_field,&0,&0,&0,&0,--(&27 * D))
             (ec_isog3 D P) (ec_isog3 D Q)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_isog3; CONJUNCT1 ec_add;
              CONJUNCT1(CONJUNCT2 ec_add)] THEN
  MAP_EVERY X_GEN_TAC [`x1:real`; `y1:real`; `x2:real`; `y2:real`] THEN
  REWRITE_TAC[EC_CURVE_J0] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:real`; `x1:real`; `y1:real`; `x2:real`; `y2:real`]
    EC_ADD_J0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
    REWRITE_TAC[REAL_ARITH `y1 + y2 = &0 <=> y2 = --y1`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[ec_isog3] THEN
    COND_CASES_TAC THEN REWRITE_TAC[CONJUNCT1 ec_add] THEN
    MP_TAC(SPECL [`--(&27 * D)`; `(x2 pow 3 + &4 * D) / x2 pow 2`;
                  `y1 * (x2 pow 3 - &8 * D) / x2 pow 3`;
                  `(x2 pow 3 + &4 * D) / x2 pow 2`;
                  `--y1 * (x2 pow 3 - &8 * D) / x2 pow 3`] EC_ADD_J0) THEN
    ANTS_TAC THENL [RATIONAL_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[REAL_ARITH `y * a + --y * a = &0`];
    ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `l = if x1 = x2 then (&3 * x1 pow 2) / (&2 * y1)
                  else (y2 - y1) / (x2 - x1)` THEN
  ABBREV_TAC `x3 = l pow 2 - (x1 + x2)` THEN
  ABBREV_TAC `y3 = --(l * (x3 - x1) + y1)` THEN
  ABBREV_TAC `nu = y1 - l * x1` THEN
  SUBGOAL_THEN
   `y2 = l * x2 + nu /\
    x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu) /\
    x1 * x2 * x3 = nu pow 2 - D`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `x1:real = x2` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
      SUBGOAL_THEN `y2:real = y1` SUBST_ALL_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`~(y1 + y2 = &0)`; `y1 pow 2 = x2 pow 3 + D`;
          `y2 pow 2 = x2 pow 3 + D`] THEN
        CONV_TAC REAL_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN `l * (&2 * y1) = &3 * x2 pow 2` ASSUME_TAC THENL
       [EXPAND_TAC "l" THEN UNDISCH_TAC `~(y1 + y1 = &0)` THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPECL [`D:real`; `x2:real`; `y1:real`; `l:real`; `nu:real`;
                    `x3:real`] ISOG3ADD_TANGENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `l * (x2 - x1) = y2 - y1` ASSUME_TAC THENL
       [EXPAND_TAC "l" THEN REWRITE_TAC[ASSUME `~(x1:real = x2)`] THEN
        UNDISCH_TAC `~(x1:real = x2)` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPECL [`D:real`; `x1:real`; `y1:real`; `x2:real`; `y2:real`;
                    `l:real`; `nu:real`; `x3:real`] ISOG3ADD_CHORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC ISOG3ADD_COLLINEAR THEN
  MAP_EVERY EXISTS_TAC [`l:real`; `nu:real`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Kummer map of the dual 3-isogeny phihat: y^2 = x^3 - 27 k^2 to        *)
(* y^2 = x^3 + k^2, sending (x,y) to y - k in Q* / Q*^3, and 4 k^2 at the    *)
(* 3-torsion point T = (0,k). It is multiplicative modulo cubes, and a cube  *)
(* exactly on the image of phihat.                                           *)
(* ------------------------------------------------------------------------- *)

let ec_kummer3 = define
 `(ec_kummer3 (k:real) NONE = &1) /\
  (ec_kummer3 k (SOME(x:real,y:real)) =
        if y = k then &4 * k pow 2 else y - k)`;;

let KUMMER3_CHORD = prove
 (`!k x1 y1 x2 y2 l x3 y3.
     y1 pow 2 = x1 pow 3 + k pow 2 /\
     y2 pow 2 = x2 pow 3 + k pow 2 /\
     ~(x2 - x1 = &0) /\ l * (x2 - x1) = y2 - y1 /\
     x3 = l pow 2 - (x1 + x2) /\ y3 = --(l * (x3 - x1) + y1)
     ==> (y1 - k) * (y2 - k) * (--y3 - k) = ((y1 - l * x1) - k) pow 3 /\
         (y1 + k) * (y2 + k) * (--y3 + k) = ((y1 - l * x1) + k) pow 3`,
  CONV_TAC REAL_RING);;

let KUMMER3_TANGENT = prove
 (`!k x1 y1 l x3 y3.
     y1 pow 2 = x1 pow 3 + k pow 2 /\
     l * (&2 * y1) = &3 * x1 pow 2 /\
     x3 = l pow 2 - (x1 + x1) /\ y3 = --(l * (x3 - x1) + y1)
     ==> (y1 - k) * (y1 - k) * (--y3 - k) = ((y1 - l * x1) - k) pow 3 /\
         (y1 + k) * (y1 + k) * (--y3 + k) = ((y1 - l * x1) + k) pow 3`,
  CONV_TAC REAL_RING);;

let KUMMER3_MUL = prove
 (`!k x1 y1 x2 y2 x3 y3.
        ec_curve(rational_field,&0,&0,&0,&0,k pow 2) (SOME(x1,y1)) /\
        ec_curve(rational_field,&0,&0,&0,&0,k pow 2) (SOME(x2,y2)) /\
        ec_add(rational_field,&0,&0,&0,&0,k pow 2)
          (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)
        ==> ?nu. rational nu /\
                 (y1 - k) * (y2 - k) * (--y3 - k) = (nu - k) pow 3 /\
                 (y1 + k) * (y2 + k) * (--y3 + k) = (nu + k) pow 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_CURVE_J0] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_add(rational_field,&0,&0,&0,&0,k pow 2)
      (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)` THEN
  ASM_SIMP_TAC[EC_ADD_J0] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; option_INJ; PAIR_EQ] THEN
  ABBREV_TAC `l = if x1 = x2 then (&3 * x2 pow 2) / (&2 * y1)
                  else (y2 - y1) / (x2 - x1)` THEN
  SUBGOAL_THEN `rational l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN COND_CASES_TAC THEN RATIONAL_TAC; ALL_TAC] THEN
  STRIP_TAC THEN EXISTS_TAC `y1 - l * x1` THEN
  CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y3 = --(l * (x3 - x1) + y1)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`l pow 2 - (x1 + x2) = x3`;
      `--(l * (l pow 2 - (x1 + x2) - x1) + y1) = y3`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `x1:real = x2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `y2:real = y1` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`~(x2:real = x2 /\ y1 + y2 = &0)`;
        `y1 pow 2 = x2 pow 3 + k pow 2`;
        `y2 pow 2 = x2 pow 3 + k pow 2`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `l * (&2 * y1) = &3 * x2 pow 2` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(y1 = &0)` ASSUME_TAC THENL
       [UNDISCH_TAC `~(x2:real = x2 /\ y1 + y1 = &0)` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `l = (&3 * x2 pow 2) / (&2 * y1)` SUBST1_TAC THENL
       [EXPAND_TAC "l" THEN REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(y1 = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC KUMMER3_TANGENT THEN EXISTS_TAC `x3:real`;
    SUBGOAL_THEN `l * (x2 - x1) = y2 - y1` ASSUME_TAC THENL
     [SUBGOAL_THEN `l = (y2 - y1) / (x2 - x1)` SUBST1_TAC THENL
       [EXPAND_TAC "l" THEN REWRITE_TAC[ASSUME `~(x1:real = x2)`];
        ALL_TAC] THEN
      UNDISCH_TAC `~(x1:real = x2)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC KUMMER3_CHORD THEN
    MAP_EVERY EXISTS_TAC [`x2:real`; `x3:real`]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

let KUMMER3_REP = prove
 (`!k x y. rational k /\ ~(k = &0) /\
           ec_curve(rational_field,&0,&0,&0,&0,k pow 2) (SOME(x,y)) /\
           ~(y + k = &0)
           ==> ?c. rational c /\ ~(c = &0) /\
                   ec_kummer3 k (SOME(x,y)) = (y + k) pow 2 * c pow 3`,
  REWRITE_TAC[EC_CURVE_J0; ec_kummer3] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THENL
   [EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[RATIONAL_NUM] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `y pow 2 = x pow 3 + k pow 2` THEN
    MAP_EVERY UNDISCH_TAC
     [`x = &0`; `~(y:real = k)`; `~(y + k = &0)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  EXISTS_TAC `x / (y + k)` THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    ASM_REWRITE_TAC[REAL_DIV_EQ_0];
    UNDISCH_TAC `y pow 2 = x pow 3 + k pow 2` THEN
    UNDISCH_TAC `~(y + k = &0)` THEN CONV_TAC REAL_FIELD]);;

let KUMMER3_ADD_SOME = prove
 (`!k x1 y1 x2 y2 x3 y3 nu.
        rational k /\ ~(k = &0) /\
        ec_curve(rational_field,&0,&0,&0,&0,k pow 2) (SOME(x1,y1)) /\
        ec_curve(rational_field,&0,&0,&0,&0,k pow 2) (SOME(x2,y2)) /\
        ec_curve(rational_field,&0,&0,&0,&0,k pow 2) (SOME(x3,y3)) /\
        rational nu /\
        (y1 - k) * (y2 - k) * (--y3 - k) = (nu - k) pow 3 /\
        (y1 + k) * (y2 + k) * (--y3 + k) = (nu + k) pow 3
        ==> ?w. rational w /\ ~(w = &0) /\
                ec_kummer3 k (SOME(x3,y3)) =
                ec_kummer3 k (SOME(x1,y1)) * ec_kummer3 k (SOME(x2,y2)) *
                w pow 3`,
  REWRITE_TAC[EC_CURVE_J0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `nu:real = k` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~(y1 + k = &0) /\ ~(y2 + k = &0) /\ ~(y3:real = k)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `(y1 + k) * (y2 + k) * (--y3 + k) = (k + k) pow 3` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(k = &0)` THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:real`; `x1:real`; `y1:real`] KUMMER3_REP) THEN
    MP_TAC(SPECL [`k:real`; `x2:real`; `y2:real`] KUMMER3_REP) THEN
    ASM_REWRITE_TAC[EC_CURVE_J0] THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_kummer3] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `--(&2 * k) / ((y1 + k) * (y2 + k) * c1 * c2)` THEN
    REPEAT CONJ_TAC THENL
     [RATIONAL_TAC;
      MAP_EVERY UNDISCH_TAC
       [`~(k = &0)`; `~(y1 + k = &0)`; `~(y2 + k = &0)`;
        `~(c1 = &0)`; `~(c2 = &0)`] THEN
      CONV_TAC REAL_FIELD;
      MAP_EVERY UNDISCH_TAC
       [`(y1 + k) * (y2 + k) * (--y3 + k) = (k + k) pow 3`;
        `~(y1 + k = &0)`; `~(y2 + k = &0)`;
        `~(c1 = &0)`; `~(c2 = &0)`] THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y1:real = k) /\ ~(y2:real = k) /\ ~(--y3 - k = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `(y1 - k) * (y2 - k) * (--y3 - k) = (nu - k) pow 3` THEN
    ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
    UNDISCH_TAC `~(nu:real = k)` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_kummer3] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `nu = --k` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `(y1 + k) * (y2 + k) * (--k + k) = (nu + k) pow 3` THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    EXISTS_TAC `&1` THEN REWRITE_TAC[RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    UNDISCH_TAC `(y1 - k) * (y2 - k) * (--k - k) = (--k - k) pow 3` THEN
    UNDISCH_TAC `~(k = &0)` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x3 = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `y3 pow 2 = x3 pow 3 + k pow 2` THEN
    MAP_EVERY UNDISCH_TAC
     [`x3 = &0`; `~(y3:real = k)`; `~(--y3 - k = &0)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  EXISTS_TAC `--x3 / (nu - k)` THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    MAP_EVERY UNDISCH_TAC [`~(x3 = &0)`; `~(nu:real = k)`] THEN
    CONV_TAC REAL_FIELD;
    MAP_EVERY UNDISCH_TAC
     [`(y1 - k) * (y2 - k) * (--y3 - k) = (nu - k) pow 3`;
      `y3 pow 2 = x3 pow 3 + k pow 2`;
      `~(--y3 - k = &0)`; `~(nu:real = k)`] THEN
    CONV_TAC REAL_FIELD]);;

let KUMMER3_NEG = prove
 (`!k x y. rational k /\ ~(k = &0) /\
           ec_curve(rational_field,&0,&0,&0,&0,k pow 2) (SOME(x,y))
           ==> ?w. rational w /\ ~(w = &0) /\
                   &1 = ec_kummer3 k (SOME(x,y)) *
                        ec_kummer3 k (SOME(x,--y)) * w pow 3`,
  REWRITE_TAC[EC_CURVE_J0; ec_kummer3] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `y:real = k` THENL
   [ASM_REWRITE_TAC[REAL_ARITH `--k = k <=> k = &0`] THEN
    EXISTS_TAC `--inv(&2 * k)` THEN
    REPEAT CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(k = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_CASES_TAC `--y = k` THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `--inv(&2 * k)` THEN
    REPEAT CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC; ALL_TAC] THEN
    UNDISCH_TAC `--y = k` THEN UNDISCH_TAC `~(k = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(x = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `y pow 2 = x pow 3 + k pow 2` THEN
    MAP_EVERY UNDISCH_TAC [`x = &0`; `~(y:real = k)`; `~(--y = k)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  EXISTS_TAC `--inv x` THEN
  REPEAT CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `y pow 2 = x pow 3 + k pow 2` THEN
  UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD);;

let EC_KUMMER3_NONZERO = prove
 (`!k P. rational k /\ ~(k = &0) /\
         ec_curve(rational_field,&0,&0,&0,&0,k pow 2) P
         ==> rational(ec_kummer3 k P) /\ ~(ec_kummer3 k P = &0)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_kummer3; EC_CURVE_J0; RATIONAL_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[REAL_SUB_0; REAL_ENTIRE; REAL_POW_EQ_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN RATIONAL_TAC);;

let EC_KUMMER3_ADD = prove
 (`!k P Q. rational k /\ ~(k = &0) /\
           ec_curve(rational_field,&0,&0,&0,&0,k pow 2) P /\
           ec_curve(rational_field,&0,&0,&0,&0,k pow 2) Q
           ==> ?w. rational w /\ ~(w = &0) /\
                   ec_kummer3 k
                    (ec_add(rational_field,&0,&0,&0,&0,k pow 2) P Q) =
                   ec_kummer3 k P * ec_kummer3 k Q * w pow 3`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add);
              CONJUNCT1 ec_kummer3; REAL_MUL_LID; REAL_MUL_RID] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN REPEAT CONJ_TAC THEN
  TRY(REPEAT GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `&1` THEN
      REWRITE_TAC[RATIONAL_NUM; REAL_POW_ONE; REAL_MUL_RID] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC) THEN
  MAP_EVERY X_GEN_TAC [`x1:real`; `y1:real`; `x2:real`; `y2:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `&0`; `&0`; `&0`; `k pow 2`;
                 `SOME(x1:real,y1:real)`; `SOME(x2:real,y2:real)`]
         EC_CURVE_ADD) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
  ANTS_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `ec_add(rational_field,&0,&0,&0,&0,k pow 2)
                 (SOME(x1,y1)) (SOME(x2,y2))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x3:real` (X_CHOOSE_THEN `y3:real` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [UNDISCH_TAC
     `ec_add(rational_field,&0,&0,&0,&0,k pow 2) (SOME(x1,y1)) (SOME(x2,y2)) =
      NONE` THEN
    REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `y2 = --y1` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1 ec_kummer3] THEN
    MATCH_MP_TAC KUMMER3_NEG THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`k:real`; `x1:real`; `y1:real`; `x2:real`; `y2:real`;
                  `x3:real`; `y3:real`] KUMMER3_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `nu:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC KUMMER3_ADD_SOME THEN EXISTS_TAC `nu:real` THEN
    ASM_REWRITE_TAC[]]);;

let EC_KUMMER3_CUBE = prove
 (`!k P w. rational k /\ ~(k = &0) /\ rational w /\
           ec_curve(rational_field,&0,&0,&0,&0,k pow 2) P /\
           ec_kummer3 k P = w pow 3
           ==> ?R. ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) R /\
                   ec_isog3_dual (k pow 2) R = P`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `NONE:(real#real)option` THEN
    REWRITE_TAC[ec_isog3_dual; EC_CURVE_J0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`; `w:real`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `y:real = k` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`ec_curve(rational_field,&0,&0,&0,&0,k pow 2) (SOME(x,k))`;
      `ec_kummer3 k (SOME(x,k)) = w pow 3`] THEN
    REWRITE_TAC[ec_kummer3; EC_CURVE_J0] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x = &0` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `k pow 2 = x pow 3 + k pow 2` THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `&4 * k pow 2 = w pow 3` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(k = &0)` THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    EXISTS_TAC `SOME(&3 * w,&9 * k)` THEN
    REWRITE_TAC[EC_CURVE_J0; ec_isog3_dual] THEN
    SUBGOAL_THEN `~(&3 * w = &0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[REAL_ENTIRE] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    REPEAT CONJ_TAC THENL
     [RATIONAL_TAC; RATIONAL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`&4 * k pow 2 = w pow 3`; `~(w = &0)`; `~(k = &0)`] THEN
    CONV_TAC REAL_FIELD;
    UNDISCH_TAC `ec_kummer3 k (SOME(x,y)) = w pow 3` THEN
    ASM_REWRITE_TAC[ec_kummer3] THEN DISCH_TAC THEN
    MATCH_MP_TAC EC_ISOG3_DUAL_IMAGE THEN EXISTS_TAC `w:real` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `y - k = w pow 3` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(y:real = k)` THEN CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer map on y^2 = x^3 - 27k^2 with values in Q(sqrt -3): the point  *)
(* (x,y) goes to y - 3k sqrt(-3), i.e. the pair (y,-3k).                    *)
(* ------------------------------------------------------------------------- *)

let ec_ekummer3 = define
 `(ec_ekummer3 (k:real) NONE = (&1,&0)) /\
  (ec_ekummer3 k (SOME(x:real,y:real)) = (y,--(&3 * k)))`;;

let EC_EKUMMER3_NONZERO = prove
 (`!k P. rational k /\ ~(k = &0) /\
         ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) P
         ==> ec_ekummer3 k P IN ring_carrier eisk_field /\
             ~(ec_ekummer3 k P = ring_0 eisk_field)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_ekummer3; EISK_FIELD;
              EC_CURVE_J0; PAIR_EQ] THEN
  SIMP_TAC[RATIONAL_CLOSED] THEN REAL_ARITH_TAC);;

let EC_EKUMMER3_ADD = prove
 (`!k P Q. rational k /\ ~(k = &0) /\
           ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) P /\
           ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) Q
           ==> ?c. c IN ring_carrier eisk_field /\
                   ec_ekummer3 k
                    (ec_add(rational_field,&0,&0,&0,&0,--(&27 * k pow 2))
                      P Q) =
                   ring_mul eisk_field
                    (ring_mul eisk_field (ec_ekummer3 k P) (ec_ekummer3 k Q))
                    (ring_pow eisk_field c 3)`,
  GEN_TAC THEN REWRITE_TAC[EISK_FIELD; EXISTS_PAIR_THM] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add);
              CONJUNCT1 ec_ekummer3] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN REPEAT CONJ_TAC THEN
  TRY(REPEAT GEN_TAC THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
      REWRITE_TAC[RATIONAL_NUM; ec_ekummer3; eisk_mul; eisk_cube;
                  PAIR_EQ] THEN
      REAL_ARITH_TAC THEN NO_TAC) THEN
  MAP_EVERY X_GEN_TAC [`x1:real`; `y1:real`; `x2:real`; `y2:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `&0`; `&0`; `&0`;
                 `--(&27 * k pow 2)`;
                 `SOME(x1:real,y1:real)`; `SOME(x2:real,y2:real)`]
         EC_CURVE_ADD) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
  ANTS_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `ec_add(rational_field,&0,&0,&0,&0,--(&27 * k pow 2))
                 (SOME(x1,y1)) (SOME(x2,y2))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x3:real` (X_CHOOSE_THEN `y3:real` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [UNDISCH_TAC
     `ec_add(rational_field,&0,&0,&0,&0,--(&27 * k pow 2))
        (SOME(x1,y1)) (SOME(x2,y2)) = NONE` THEN
    REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `y2 = --y1` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EC_CURVE_J0]) THEN
    SUBGOAL_THEN `~(x2 = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `y1:real` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `k:real` REAL_LT_SQUARE) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_POW_NEG; REAL_POW_ZERO; ARITH; REAL_POW_2] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`--inv(x2:real)`; `&0`] THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; ec_ekummer3; eisk_mul; eisk_cube;
                 PAIR_EQ] THEN
    UNDISCH_TAC `y1 pow 2 = x2 pow 3 + --(&27 * k pow 2)` THEN
    UNDISCH_TAC `~(x2 = &0)` THEN CONV_TAC REAL_FIELD;
    MP_TAC(SPECL [`k:real`; `x1:real`; `y1:real`; `x2:real`; `y2:real`;
                  `x3:real`; `y3:real`] EC_ISOG3_KUMMER_MUL) THEN
    ASM_REWRITE_TAC[ec_ekummer3] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
    SIMP_TAC[]]);;

let EC_EKUMMER3_CUBE = prove
 (`!k P w. rational k /\ ~(k = &0) /\ w IN ring_carrier eisk_field /\
           ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) P /\
           ec_ekummer3 k P = ring_pow eisk_field w 3
           ==> ?R. ec_curve(rational_field,&0,&0,&0,&0,k pow 2) R /\
                   ec_isog3 (k pow 2) R = P`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[EISK_FIELD; ec_ekummer3] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `NONE:(real#real)option` THEN
    REWRITE_TAC[ec_isog3; EC_CURVE_J0];
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`; `s:real`; `t:real`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EC_ISOG3_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`s:real`; `t:real`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integral points in lowest terms: the Kummer values are a cube times a     *)
(* divisor of a fixed number, on both sides of the 3-isogeny.                *)
(* ------------------------------------------------------------------------- *)

let INT_CURVE_SPLIT = prove
 (`!j m n e:int.
        coprime(n,e) /\ n pow 2 = m pow 3 + j pow 2 * e pow 6
        ==> ?d g. d divides &4 * j pow 2 /\ n - j * e pow 3 = d * g pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `(n - j * e pow 3):int`;
                 `(n + j * e pow 3):int`; `m:int`; `(&2 * j):int`]
         UFD_CUBE_SPLIT) THEN
  REWRITE_TAC[UFD_INTEGER_RING; INTEGER_RING; INTEGER_RING_POW;
              INTEGER_RING_DIVIDES; IN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `n pow 2 = m pow 3 + j pow 2 * (e:int) pow 6` THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    X_GEN_TAC `g:int` THEN
    SUBGOAL_THEN `coprime(n:int,e pow 3)` MP_TAC THENL
     [ASM_REWRITE_TAC[INT_COPRIME_RPOW]; ALL_TAC] THEN
    SPEC_TAC(`(e:int) pow 3`,`E:int`) THEN CONV_TAC INTEGER_RULE;
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    REWRITE_TAC[INT_ARITH `(&2 * j:int) pow 2 = &4 * j pow 2`]]);;

let EISENSTEIN_CURVE_SPLIT = prove
 (`!j m n e:int.
        coprime(n,e) /\ n pow 2 + &27 * j pow 2 * e pow 6 = m pow 3
        ==> ?d g. ring_divides eisenstein_ring d (&324 * j pow 2,&0) /\
                  (n - &3 * j * e pow 3,--(&6) * j * e pow 3) =
                  ring_mul eisenstein_ring d (ring_pow eisenstein_ring g 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`eisenstein_ring`;
                 `(n - &3 * j * e pow 3,--(&6) * j * e pow 3):int#int`;
                 `(n + &3 * j * e pow 3,&6 * j * e pow 3):int#int`;
                 `(m,&0):int#int`; `(&18 * j,&0):int#int`] UFD_CUBE_SPLIT) THEN
  REWRITE_TAC[UFD_EISENSTEIN_RING; EISENSTEIN_CARRIER;
              EISENSTEIN_RING_POW_INT] THEN
  REWRITE_TAC[INT_ARITH `(&18 * j:int) pow 2 = &324 * j pow 2`] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
    UNDISCH_TAC `n pow 2 + &27 * j pow 2 * (e:int) pow 6 = m pow 3` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  X_GEN_TAC `g:int#int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?u v:int. u * n + v * e pow 3 = &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `coprime(n:int,e pow 3)` MP_TAC THENL
     [ASM_REWRITE_TAC[INT_COPRIME_RPOW]; ALL_TAC] THEN
    SPEC_TAC(`(e:int) pow 3`,`E:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&18 * j,&0):int#int =
    ring_add eisenstein_ring
     (ring_mul eisenstein_ring (&9 * j * u,&0)
       (ring_add eisenstein_ring
         (n - &3 * j * e pow 3,--(&6) * j * e pow 3)
         (n + &3 * j * e pow 3,&6 * j * e pow 3)))
     (ring_mul eisenstein_ring (--v,--(&2) * v)
       (ring_sub eisenstein_ring
         (n + &3 * j * e pow 3,&6 * j * e pow 3)
         (n - &3 * j * e pow 3,--(&6) * j * e pow 3)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
    UNDISCH_TAC `u * n + v * (e:int) pow 3 = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DIVIDES_ADD; RING_DIVIDES_LMUL; RING_DIVIDES_SUB;
               EISENSTEIN_CARRIER; RING_ADD; RING_SUB]);;

let EC_KUMMER3_FINITE = prove
 (`!j. ~(j = &0)
       ==> ?C. FINITE C /\
               !P. ec_curve(rational_field,&0,&0,&0,&0,real_of_int j pow 2) P
                   ==> ?s w. s IN C /\ rational s /\ rational w /\
                             ec_kummer3 (real_of_int j) P = s * w pow 3`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE real_of_int {d | d divides &4 * j pow 2}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC INT_DIVISORS_FINITE THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_kummer3; IN_IMAGE;
              IN_ELIM_THM; EC_CURVE_J0] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&1`; `&1`] THEN
    REWRITE_TAC[RATIONAL_NUM; REAL_POW_ONE; REAL_MUL_LID] THEN
    EXISTS_TAC `&1:int` THEN REWRITE_TAC[INT_DIVIDES_1; int_of_num_th];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&4 * real_of_int j pow 2`; `&1`] THEN
    REWRITE_TAC[RATIONAL_NUM; REAL_POW_ONE; REAL_MUL_RID] THEN
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_INTEGER; INTEGER_REAL_OF_INT] THEN
    EXISTS_TAC `(&4 * j pow 2):int` THEN
    REWRITE_TAC[INT_DIVIDES_REFL; int_mul_th; int_pow_th; int_of_num_th];
    ALL_TAC] THEN
  MP_TAC(SPECL [`real_of_int j pow 2`; `x:real`; `y:real`]
    RATIONAL_POINT_E2E3) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
   (X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(n:int) pow 2 = m pow 3 + j pow 2 * e pow 6` ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th] THEN
    UNDISCH_TAC `y pow 2 = x pow 3 + real_of_int j pow 2` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(e:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`j:int`; `m:int`; `n:int`; `e:int`] INT_CURVE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `g:int`
   STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`real_of_int d`; `real_of_int g / real_of_int e`] THEN
  SIMP_TAC[RATIONAL_CLOSED; RATIONAL_INTEGER; INTEGER_REAL_OF_INT] THEN
  CONJ_TAC THENL [EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `n - j * e pow 3 = d * (g:int) pow 3` THEN
  ASM_REWRITE_TAC[int_eq; int_sub_th; int_mul_th; int_pow_th] THEN
  UNDISCH_TAC `~(e:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th] THEN
  CONV_TAC REAL_FIELD);;

let EC_EKUMMER3_FINITE = prove
 (`!j. ~(j = &0)
       ==> ?C. FINITE C /\
               !P. ec_curve(rational_field,&0,&0,&0,&0,
                            --(&27 * real_of_int j pow 2)) P
                   ==> ?s w. s IN C /\ s IN ring_carrier eisk_field /\
                             w IN ring_carrier eisk_field /\
                             ec_ekummer3 (real_of_int j) P =
                             ring_mul eisk_field s (ring_pow eisk_field w 3)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE eisk_of
     {d | ring_divides eisenstein_ring d (&324 * j pow 2,&0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC EISENSTEIN_DIVISORS_FINITE THEN
    ASM_REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ; INT_ENTIRE;
                    INT_POW_EQ_0] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_ekummer3; IN_IMAGE;
              IN_ELIM_THM; EC_CURVE_J0] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`(&1,&0):real#real`; `(&1,&0):real#real`] THEN
    REWRITE_TAC[EISK_FIELD; RATIONAL_NUM; eisk_mul; eisk_cube; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN EXISTS_TAC `(&1,&0):int#int` THEN
    REWRITE_TAC[eisk_of; int_of_num_th; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 EISENSTEIN_RING_CLAUSES)))]
    THEN REWRITE_TAC[RING_DIVIDES_1; EISENSTEIN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`--(&27 * real_of_int j pow 2)`; `x:real`; `y:real`]
    RATIONAL_POINT_E2E3) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
   (X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(n:int) pow 2 + &27 * j pow 2 * e pow 6 = m pow 3`
  ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th;
                int_of_num_th] THEN
    UNDISCH_TAC `y pow 2 = x pow 3 + --(&27 * real_of_int j pow 2)` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(e:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`j:int`; `m:int`; `n:int`; `e:int`]
    EISENSTEIN_CURVE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int#int` (X_CHOOSE_THEN `g:int#int`
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!z:int#int. eisk_of z IN ring_carrier eisk_field`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; eisk_of; EISK_FIELD] THEN
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_INTEGER; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(inv(real_of_int e),&0) IN ring_carrier eisk_field`
  ASSUME_TAC THENL
   [REWRITE_TAC[EISK_FIELD] THEN
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_INTEGER; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  EXISTS_TAC `eisk_of d` THEN
  EXISTS_TAC `ring_mul eisk_field (eisk_of g) (inv(real_of_int e),&0)` THEN
  CONJ_TAC THENL [EXISTS_TAC `d:int#int` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `eisk_of` o check
   (fun th -> is_eq(concl th) && is_pair(lhs(concl th)))) THEN
  REWRITE_TAC[EISK_OF_MUL; EISK_OF_CUBE; EISK_FIELD; EISK_CUBE_MUL] THEN
  SPEC_TAC(`eisk_cube(eisk_of g)`,`c:real#real`) THEN
  SPEC_TAC(`eisk_of d`,`dd:real#real`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; eisk_of; eisk_mul; eisk_cube; PAIR_EQ] THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_pow_th; int_neg_th;
              int_of_num_th] THEN
  MAP_EVERY X_GEN_TAC [`D1:real`; `D2:real`; `C1:real`; `C2:real`] THEN
  UNDISCH_TAC `~(e:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th] THEN
  CONV_TAC REAL_FIELD);;

let IN_EC_CURVE = prove
 (`!E (x:(A#A)option). x IN ec_curve E <=> ec_curve E x`,
  REWRITE_TAC[IN]);;

(* ------------------------------------------------------------------------- *)
(* Weak Mordell-Weil for y^2 = x^3 - 27k^2 by descent through the 3-isogeny  *)
(* phi: y^2 = x^3 + k^2 --> y^2 = x^3 - 27k^2 and its dual.                  *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG3_WEAK_MORDELL_WEIL = prove
 (`!j. ~(j = &0)
       ==> ?s. FINITE s /\
               (!t. t IN s
                    ==> ec_curve(rational_field,&0,&0,&0,&0,
                                 --(&27 * real_of_int j pow 2)) t) /\
               !P. ec_curve(rational_field,&0,&0,&0,&0,
                            --(&27 * real_of_int j pow 2)) P
                   ==> ?t Q. t IN s /\
                             ec_curve(rational_field,&0,&0,&0,&0,
                                      --(&27 * real_of_int j pow 2)) Q /\
                             P = ec_add(rational_field,&0,&0,&0,&0,
                                        --(&27 * real_of_int j pow 2)) t
                                  (group_pow
                                    (ec_group(rational_field,&0,&0,&0,&0,
                                       --(&27 * real_of_int j pow 2))) Q 3)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `j:int` EC_EKUMMER3_FINITE) THEN
  MP_TAC(SPEC `j:int` EC_KUMMER3_FINITE) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rational(real_of_int j) /\ ~(real_of_int j = &0)` MP_TAC
  THENL
   [ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT; GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  SPEC_TAC(`real_of_int j`,`k:real`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `CA:real->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `CB:real#real->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rational(k pow 2) /\ ~(k pow 2 = &0) /\
                rational(--(&27 * k pow 2)) /\ ~(--(&27 * k pow 2) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0; REAL_NEG_EQ_0;
                 REAL_ENTIRE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPEC `--(&27 * k pow 2)` EC_GROUP_J0) THEN
  MP_TAC(SPEC `k pow 2` EC_GROUP_J0) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(rational_field,&0,&0,&0,&0,--(&27 * k pow 2))`;
    `eisk_field`; `ec_ekummer3 k`;
    `{P | ?R. ec_curve(rational_field,&0,&0,&0,&0,k pow 2) R /\
              ec_isog3 (k pow 2) R = P}`;
    `CB:real#real->bool`] GROUP_KUMMER_COKERNEL) THEN
  ASM_REWRITE_TAC[FIELD_EISK_FIELD; IN_EC_CURVE; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[EC_EKUMMER3_NONZERO];
      ASM_SIMP_TAC[EC_EKUMMER3_ADD];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_EKUMMER3_CUBE THEN
      EXISTS_TAC `w:real#real` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `SB:(real#real)option->bool`
      STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`ec_group(rational_field,&0,&0,&0,&0,k pow 2)`;
    `rational_field`; `ec_kummer3 k`;
    `{P | ?R. ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) R /\
              ec_isog3_dual (k pow 2) R = P}`;
    `CA:real->bool`] GROUP_KUMMER_COKERNEL) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_EC_CURVE; IN_ELIM_THM;
                  IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                  RATIONAL_FIELD_OPS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[EC_KUMMER3_NONZERO];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`k:real`; `x:(real#real)option`; `y:(real#real)option`]
        EC_KUMMER3_ADD) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[REAL_MUL_ASSOC];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_KUMMER3_CUBE THEN
      EXISTS_TAC `w:real` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `SA:(real#real)option->bool`
      STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC
   `IMAGE (\(t,u). ec_add(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) t
                     (ec_isog3 (k pow 2) u))
          ((SB:(real#real)option->bool) CROSS
           (SA:(real#real)option->bool))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS];
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`t:(real#real)option`; `u:(real#real)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `&0`; `&0`; `&0`; `&0`;
                   `--(&27 * k pow 2)`; `t:(real#real)option`;
                   `ec_isog3 (k pow 2) u`] EC_CURVE_ADD) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[SUBSET; IN_EC_CURVE]; ALL_TAC] THEN
    MATCH_MP_TAC EC_ISOG3_CURVE THEN ASM_SMT_TAC[SUBSET; IN_EC_CURVE];
    ALL_TAC] THEN
  X_GEN_TAC `P:(real#real)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
   `ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) P`) o
    check (free_in `SB:(real#real)option->bool` o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:(real#real)option`; `h:(real#real)option`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `Q:(real#real)option` STRIP_ASSUME_TAC)
   STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
   `ec_curve(rational_field,&0,&0,&0,&0,k pow 2) Q`) o
    check (free_in `SA:(real#real)option->bool` o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(real#real)option`; `h':(real#real)option`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `R:(real#real)option` STRIP_ASSUME_TAC)
   STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`ec_add(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) t
      (ec_isog3 (k pow 2) u)`; `R:(real#real)option`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC [`t:(real#real)option`; `u:(real#real)option`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(rational_field,&0,&0,&0,&0,k pow 2) u /\
                ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) t`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET; IN_EC_CURVE]; ALL_TAC] THEN
  MP_TAC(SPECL [`k pow 2`; `u:(real#real)option`; `h':(real#real)option`]
    EC_ISOG3_ADD) THEN
  MP_TAC(SPECL [`k pow 2`; `R:(real#real)option`] EC_ISOG3_TRIPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `h = ec_add(rational_field,&0,&0,&0,&0,--(&27 * k pow 2))
         (ec_isog3 (k pow 2) u)
         (group_pow (ec_group(rational_field,&0,&0,&0,&0,
                                 --(&27 * k pow 2))) R 3)`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2))
     (group_pow (ec_group(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)))
                R 3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_EC_CURVE] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) o
                check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `ec_curve(rational_field,&0,&0,&0,&0,
                                  --(&27 * k pow 2))` &&
      is_comb(lhand(concl th)))) THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[IN_EC_CURVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(rational_field,&0,&0,&0,&0,--(&27 * k pow 2))`;
    `t:(real#real)option`; `ec_isog3 (k pow 2) u`;
    `group_pow (ec_group(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)))
               R 3`] GROUP_MUL_ASSOC) THEN
  ASM_SIMP_TAC[IN_EC_CURVE; EC_ISOG3_CURVE]);;

(* ------------------------------------------------------------------------- *)
(* Mordell-Weil for y^2 = x^3 - 27 k^2 and y^2 = x^3 + k^2, k a nonzero      *)
(* integer. The second maps to the first by phi with finite kernel.          *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG3_MORDELL_WEIL = prove
 (`!j. ~(j = &0)
       ==> finitely_generated_group
            (ec_group(rational_field,&0,&0,&0,&0,
                      --(&27 * real_of_int j pow 2)))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_ISOG3_WEAK_MORDELL_WEIL) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(real#real)option->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC EC_CANHEIGHT_MORDELL_WEIL THEN
  MAP_EVERY EXISTS_TAC [`3`; `s:(real#real)option->bool`] THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; EC_DISC_J0; ARITH] THEN
  SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
  REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; REAL_NEG_EQ_0; ARITH_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]);;

let EC_ISOG3_DUAL_MORDELL_WEIL = prove
 (`!j. ~(j = &0)
       ==> finitely_generated_group
            (ec_group(rational_field,&0,&0,&0,&0,real_of_int j pow 2))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `rational(real_of_int j pow 2) /\ ~(real_of_int j pow 2 = &0) /\
                rational(--(&27 * real_of_int j pow 2)) /\
                ~(--(&27 * real_of_int j pow 2) = &0)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; REAL_NEG_EQ_0; ARITH_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(rational_field,&0,&0,&0,&0,real_of_int j pow 2)`;
    `ec_group(rational_field,&0,&0,&0,&0,--(&27 * real_of_int j pow 2))`;
    `ec_isog3 (real_of_int j pow 2)`]
   FINITELY_GENERATED_GROUP_FINITE_KERNEL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[EC_ISOG3_MORDELL_WEIL; EC_GROUP_J0; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_EC_CURVE; group_kernel] THEN
  ASM_SIMP_TAC[EC_ISOG3_CURVE; EC_ISOG3_ADD] THEN
  ASM_SIMP_TAC[EC_GROUP_J0; IN_EC_CURVE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{NONE, SOME(&0,real_of_int j), SOME(&0,--(real_of_int j))}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_OPTION_THM; FORALL_PAIR_THM;
              IN_INSERT; NOT_IN_EMPTY; option_INJ; PAIR_EQ; option_DISTINCT;
              EC_CURVE_J0; ec_isog3] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  REWRITE_TAC[REAL_RING
   `b pow 2 = &0 pow 3 + c pow 2 <=> b = c \/ b = --c`] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main result: Mordell-Weil for y^2 = x^3 + D when D or -3D is a        *)
(* nonzero rational square, by scaling to an integral model.                 *)
(* ------------------------------------------------------------------------- *)

let EC_J0_SCALE_ISOMORPHIC = prove
 (`!D u. rational D /\ rational u /\ ~(u = &0)
         ==> ec_group(rational_field,&0,&0,&0,&0,D) isomorphic_group
             ec_group(rational_field,&0,&0,&0,&0,D * u pow 6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `&0`; `&0`; `&0`; `D:real`;
                 `inv(u:real)`] EC_COV_SCALE) THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `&0`; `&0`; `&0`; `D:real`;
                 `inv(u:real)`; `&0`; `&0`; `&0`]
    EC_COV_ISOMORPHIC_GROUP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_NUM; REAL_INV_EQ_0] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
  DISCH_TAC THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED; ASSUME `rational u`] THEN
  REWRITE_TAC[real_div; REAL_POW_INV; REAL_INV_INV; REAL_MUL_LZERO] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let MORDELL_WEIL_MORDELL_CURVE = prove
 (`!D q. rational q /\ ~(q = &0) /\ (D = q pow 2 \/ D = --(&3) * q pow 2)
         ==> finitely_generated_group
              (ec_group(rational_field,&0,&0,&0,&0,D))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RATIONAL_INT_FRAC; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `r:int`] THEN DISCH_TAC THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(real_of_int r = &0) /\ ~(real_of_int p = &0) /\
                ~(p:int = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(real_of_int p / real_of_int r = &0)` THEN
    ASM_REWRITE_TAC[int_of_num_th; real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
   [MP_TAC(SPECL [`(real_of_int p / real_of_int r) pow 2`;
                  `real_of_int r`] EC_J0_SCALE_ISOMORPHIC) THEN
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITE_GENERATION) THEN
    SUBGOAL_THEN
     `(real_of_int p / real_of_int r) pow 2 * real_of_int r pow 6 =
      real_of_int((p * r pow 2):int) pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_mul_th; int_pow_th] THEN
      UNDISCH_TAC `~(real_of_int r = &0)` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC EC_ISOG3_DUAL_MORDELL_WEIL THEN
      ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0] THEN
      ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ARITH_TAC];
    MP_TAC(SPECL [`--(&3) * (real_of_int p / real_of_int r) pow 2`;
                  `&3 * real_of_int r`] EC_J0_SCALE_ISOMORPHIC) THEN
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
    ASM_REWRITE_TAC[REAL_ENTIRE] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITE_GENERATION) THEN
    SUBGOAL_THEN
     `(--(&3) * (real_of_int p / real_of_int r) pow 2) *
      (&3 * real_of_int r) pow 6 =
      --(&27 * real_of_int((&9 * p * r pow 2):int) pow 2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th] THEN
      UNDISCH_TAC `~(real_of_int r = &0)` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC EC_ISOG3_MORDELL_WEIL THEN
      ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0] THEN
      CONV_TAC INT_REDUCE_CONV THEN
      ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ARITH_TAC]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_descent3_iface;;
type_invention_error := ellport_descent3_tie;;
