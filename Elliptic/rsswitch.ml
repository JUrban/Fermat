(* ========================================================================= *)
(* The 3-5 switch: for a semistable integral model W over Z there is a       *)
(* semistable integral model W' with E'[3] irreducible and E'[5]             *)
(* Galois-isomorphic to E[5] (EC_THREE_FIVE_AUXILIARY_CURVE), hence with     *)
(* a_q(W') = a_q(W) mod 5 at the common good primes q <> 5                   *)
(* (EC_THREE_FIVE_SWITCH_CURVE).                                             *)
(*                                                                           *)
(*   the curve W' is a member of the Rubin-Silverberg family of the short    *)
(*   model of W at t0 = 93312 n K m: semistable by                           *)
(*   RS_MEMBER_SEMISTABLE_MODEL, E'[5] = E[5] by                             *)
(*   RS_MEMBER_TORSION_GALOIS_ISO, and E'[3] irreducible                     *)
(*   because psi_3 has no rational root for a suitable m                     *)
(*   (PSI3_SPECIALIZATION_NO_ROOT with RS_FAMILY_PSI3_NOT_ZERO)              *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/rspsi3.ml";;
needs "Elliptic/rsintegral.ml";;
needs "Elliptic/rshilbert.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_rsswitch_iface = !the_interface;;
let ellport_rsswitch_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The auxiliary curve and the switch.                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Composition of Galois-equivariant isomorphisms of E[n].                   *)
(* ------------------------------------------------------------------------- *)

let SWA_TORS_ISO_COMPOSE = prove
 (`!(E1:A ring#A#A#A#A#A) (E2:A ring#A#A#A#A#A) (E3:A ring#A#A#A#A#A)
    n gs (i1:(A#A)option->(A#A)option) (i2:(A#A)option->(A#A)option).
        (IMAGE i1 (ec_tors E1 n) = ec_tors E2 n /\
         (!R1 R2. R1 IN ec_tors E1 n /\ R2 IN ec_tors E1 n
                  ==> i1 (ec_add E1 R1 R2) = ec_add E2 (i1 R1) (i1 R2)) /\
         (!R1 R2. R1 IN ec_tors E1 n /\ R2 IN ec_tors E1 n /\ i1 R1 = i1 R2
                  ==> R1 = R2) /\
         (!g R. g IN gs /\ R IN ec_tors E1 n
                ==> i1 (ec_map g R) = ec_map g (i1 R))) /\
        (IMAGE i2 (ec_tors E2 n) = ec_tors E3 n /\
         (!R1 R2. R1 IN ec_tors E2 n /\ R2 IN ec_tors E2 n
                  ==> i2 (ec_add E2 R1 R2) = ec_add E3 (i2 R1) (i2 R2)) /\
         (!R1 R2. R1 IN ec_tors E2 n /\ R2 IN ec_tors E2 n /\ i2 R1 = i2 R2
                  ==> R1 = R2) /\
         (!g R. g IN gs /\ R IN ec_tors E2 n
                ==> i2 (ec_map g R) = ec_map g (i2 R)))
        ==> IMAGE (i2 o i1) (ec_tors E1 n) = ec_tors E3 n /\
            (!R1 R2. R1 IN ec_tors E1 n /\ R2 IN ec_tors E1 n
                     ==> (i2 o i1) (ec_add E1 R1 R2) =
                         ec_add E3 ((i2 o i1) R1) ((i2 o i1) R2)) /\
            (!R1 R2. R1 IN ec_tors E1 n /\ R2 IN ec_tors E1 n /\
                     (i2 o i1) R1 = (i2 o i1) R2
                     ==> R1 = R2) /\
            (!g R. g IN gs /\ R IN ec_tors E1 n
                   ==> (i2 o i1) (ec_map g R) = ec_map g ((i2 o i1) R))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["im1";"add1";"inj1";"eqv1";"im2";"add2";"inj2";"eqv2"]
    (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (E1:A ring#A#A#A#A#A) n
        ==> (i1:(A#A)option->(A#A)option) R IN ec_tors E2 n`
  (LABEL_TAC "mem") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "im1" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM; IMAGE_o] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "im1" SUBST1_TAC THEN USE_THEN "im2" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`R1:(A#A)option`; `R2:(A#A)option`] THEN
    STRIP_TAC THEN
    USE_THEN "add1" (MP_TAC o SPECL [`R1:(A#A)option`; `R2:(A#A)option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "add2" MATCH_MP_TAC THEN
    CONJ_TAC THEN USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`R1:(A#A)option`; `R2:(A#A)option`] THEN
    STRIP_TAC THEN USE_THEN "inj1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "inj2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    USE_THEN "eqv1" (MP_TAC o SPECL [`g:A->A`; `R:(A#A)option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "eqv2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Irreducibility over (Q,k) h is irreducibility over the prime field.       *)
(* ------------------------------------------------------------------------- *)

let SWA_IRRED_BASE = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 n.
        field k /\ ring_homomorphism(rational_field,k) h
        ==> (ec_galois_irreducible (rational_field,k) h
              (k,a1,a2,a3,a4,a6) n <=>
             ec_galois_irreducible (subfield_generated k {},k) I
              (k,a1,a2,a3,a4,a6) n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_galois_irreducible] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A rational curve with nonzero discriminant stays nonsingular in k.        *)
(* ------------------------------------------------------------------------- *)

let SWA_DISC_MAP_NZ = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6.
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ~(ec_disc(k,h a1,h a2,h a3,h a4,h a6) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`] EC_DISC_MAP) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `rational(ec_disc(rational_field,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    RATIONAL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                 `ec_disc(rational_field,a1,a2,a3,a4,a6)`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* A rational model of a nonsingular rational curve: the change of           *)
(* variables, pushed into k, is a Galois-equivariant isomorphism of E[n].    *)
(* ------------------------------------------------------------------------- *)

let SWA_MODEL_TORS_ISO = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 n.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> rational b1 /\ rational b2 /\ rational b3 /\ rational b4 /\
            rational b6 /\ ~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0) /\
            ?iso. IMAGE iso (ec_tors (k,h a1,h a2,h a3,h a4,h a6) n) =
                  ec_tors (k,h b1,h b2,h b3,h b4,h b6) n /\
                  (!R1 R2.
                     R1 IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) n /\
                     R2 IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) n
                     ==> iso (ec_add (k,h a1,h a2,h a3,h a4,h a6) R1 R2) =
                         ec_add (k,h b1,h b2,h b3,h b4,h b6)
                          (iso R1) (iso R2)) /\
                  (!R1 R2.
                     R1 IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) n /\
                     R2 IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) n /\
                     iso R1 = iso R2
                     ==> R1 = R2) /\
                  (!g R.
                     g IN group_carrier
                           (galois_group(subfield_generated k {},k)
                             I) /\
                     R IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) n
                     ==> iso (ec_map g R) = ec_map g (iso R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_rational_model]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `b1:real`;
                 `b2:real`; `b3:real`; `b4:real`; `b6:real`; `u:real`;
                 `r:real`; `s:real`; `t:real`] QGB_COV_SETTING) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                   `t:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                   `b6:real`] EC_COV_DISC_NZ) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                    RATIONAL_FIELD_CLAUSES];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] SWA_DISC_MAP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `b1:real`; `b2:real`; `b3:real`;
                 `b4:real`; `b6:real`] SWA_DISC_MAP_NZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                 `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`]
    EC_GROUP_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) b1`; `(h:real->A) b2`;
                 `(h:real->A) b3`; `(h:real->A) b4`; `(h:real->A) b6`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `b1:real`;
                 `b2:real`; `b3:real`; `b4:real`; `b6:real`; `u:real`;
                 `r:real`; `s:real`; `t:real`; `n:num`]
    EC_COV_GALOIS_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  ABBREV_TAC `iso = ec_cov_point k ((h:real->A) u,h r,h s,h t)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eqv"))) THEN
  EXISTS_TAC `iso:(A#A)option->(A#A)option` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`R1:(A#A)option`; `R2:(A#A)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(k,(h:real->A) a1,h a2,h a3,h a4,h a6)`;
                   `ec_group(k,(h:real->A) b1,h b2,h b3,h b4,h b6)`;
                   `iso:(A#A)option->(A#A)option`] GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN];
    MAP_EVERY X_GEN_TAC [`R1:(A#A)option`; `R2:(A#A)option`] THEN
    STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    USE_THEN "eqv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* psi_3 = 2 f f'' - f'^2 vanishes at a double root of f = x^3 + A x + B, so *)
(* no rational root of psi_3 makes y^2 = x^3 + A x + B nonsingular.          *)
(* ------------------------------------------------------------------------- *)

let SWA_PSI3_DISC_NZ = prove
 (`!A B. rational A /\ rational B /\
         (!x. rational x
              ==> ~(ec_psi3 (rational_field,&0,&0,&0,A,B) x = &0))
         ==> ~(&4 * A pow 3 + &27 * B pow 2 = &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  STRIP_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `A = &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN REWRITE_TAC[RATIONAL_NUM] THEN
    UNDISCH_TAC `&4 * A pow 3 + &27 * B pow 2 = &0` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    FIRST_X_ASSUM(MP_TAC o SPEC `--(&3 * B) / (&2 * A)`) THEN
    ANTS_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&4 * A pow 3 + &27 * B pow 2 = &0` THEN
    UNDISCH_TAC `~(A = &0)` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Integer invariants: 4 a^3 + 27 b^2 = -136048896 Delta for a = -27 c4 and  *)
(* b = -54 c6, and c6 commutes with the embedding of Z into Q.               *)
(* ------------------------------------------------------------------------- *)

let SWA_INT_SHORT_DISC = prove
 (`!A1 A2 A3 A4 A6.
        &4 * (--(&27) * ec_c4(integer_ring,A1,A2,A3,A4,A6)) pow 3 +
        &27 * (--(&54) * ec_c6(integer_ring,A1,A2,A3,A4,A6)) pow 2 =
        --(&136048896) * ec_disc(integer_ring,A1,A2,A3,A4,A6)`,
  REWRITE_TAC[ec_disc; ec_c4; ec_c6; ec_b2; ec_b4; ec_b6; ec_b8; ring_sub;
              INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Common denominators of finitely many rationals.                           *)
(* ------------------------------------------------------------------------- *)

let SWA_RAT_DENOM = prove
 (`!x. rational x ==> ?q. ~(q = 0) /\ integer(x * &q)`,
  GEN_TAC THEN REWRITE_TAC[RATIONAL_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM INTEGER_ABS] THEN
  ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_OF_NUM_EQ; INTEGER_CLOSED]);;

let SWA_COMMON_DENOM = prove
 (`!x:num->real N.
        (!i. i <= N ==> rational(x i))
        ==> ?K. ~(K = 0) /\ !i. i <= N ==> integer(x i * &K)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SWA_RAT_DENOM) THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[LE];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `?K. ~(K = 0) /\ !i. i <= N ==> integer((x:num->real) i * &K)`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[ARITH_RULE `i <= N ==> i <= SUC N`];
    DISCH_THEN(X_CHOOSE_THEN `K:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPEC `(x:num->real)(SUC N)` SWA_RAT_DENOM) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `K * q:num` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[LE; GSYM REAL_OF_NUM_MUL] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `(x:num->real)(SUC N) * &K * &q = (x(SUC N) * &q) * &K`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC INTEGER_MUL THEN ASM_REWRITE_TAC[INTEGER_CLOSED];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC INTEGER_MUL THEN
    ASM_SIMP_TAC[INTEGER_CLOSED]]);;

(* ------------------------------------------------------------------------- *)
(* The short model over Q and in k.                                          *)
(* ------------------------------------------------------------------------- *)

let SWA_SHORT_DISC_Q = prove
 (`!A B. ec_disc(rational_field,&0,&0,&0,A,B) =
         --(&16 * (&4 * A pow 3 + &27 * B pow 2))`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RING);;

let SWA_SHORT_FORM_MAP = prove
 (`!(k:A ring) h A B.
        ring_monomorphism(rational_field,k) h /\ rational A /\ rational B
        ==> (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k (h A) 3))
              (ring_mul k (ring_of_num k 27) (ring_pow k (h B) 2)) =
             ring_0 k <=>
             &4 * A pow 3 + &27 * B pow 2 = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun hth ->
    let th = HFV_RAT_IMAGE_RULE hth `&4 * A pow 3 + &27 * B pow 2` in
    MP_TAC(itlist DISCH (hyp th) th)) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                 `&4 * A pow 3 + &27 * B pow 2`] RING_MONOMORPHISM_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN RATIONAL_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* h maps a rational polynomial value to the ring sum of the images.         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The coefficients of the family can be taken zero beyond the degrees 20    *)
(* and 30, with a common denominator K of all of them.                      *)
(* ------------------------------------------------------------------------- *)

let SWA_TRUNC_FAMILY = prove
 (`!(k:A ring) (h:real->A) a b u0 l ca cb.
        (!i. rational(ca i)) /\ (!i. rational(cb i)) /\
        (!t. t IN ring_carrier k
             ==> rs_family_a k a u0 l t =
                 ring_sum k (0..20)
                  (\i. ring_mul k (h(ca i)) (ring_pow k t i)) /\
                 rs_family_b k b u0 l t =
                 ring_sum k (0..30)
                  (\i. ring_mul k (h(cb i)) (ring_pow k t i)))
        ==> ?ca' cb' K.
              (!i. rational(ca' i)) /\ (!i. rational(cb' i)) /\
              (!t. t IN ring_carrier k
                   ==> rs_family_a k a u0 l t =
                       ring_sum k (0..20)
                        (\i. ring_mul k (h(ca' i)) (ring_pow k t i)) /\
                       rs_family_b k b u0 l t =
                       ring_sum k (0..30)
                        (\i. ring_mul k (h(cb' i)) (ring_pow k t i))) /\
              ~(K = 0) /\
              (!i. integer(ca' i * &K) /\ integer(cb' i * &K))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ca:num->real`; `20`] SWA_COMMON_DENOM) THEN
  MP_TAC(ISPECL [`cb:num->real`; `30`] SWA_COMMON_DENOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K2:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `K1:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`\i. if i <= 20 then (ca:num->real) i else &0`;
    `\i. if i <= 30 then (cb:num->real) i else &0`; `K1 * K2:num`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RATIONAL_NUM];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RATIONAL_NUM];
    X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_NUMSEG];
    ASM_REWRITE_TAC[MULT_EQ_0];
    GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN CONJ_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_LZERO; INTEGER_CLOSED] THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC INTEGER_MUL THEN
      ASM_SIMP_TAC[INTEGER_CLOSED];
      ONCE_REWRITE_TAC[REAL_RING `x * a * b:real = (x * b) * a`] THEN
      MATCH_MP_TAC INTEGER_MUL THEN ASM_SIMP_TAC[INTEGER_CLOSED]]]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary curve.                                                      *)
(* ------------------------------------------------------------------------- *)

let EC_THREE_FIVE_AUXILIARY_CURVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ec_galois_irreducible (subfield_generated k {},k) I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         5
        ==> ?C1 C2 C3 C4 C6 iso.
              ~(ec_disc(integer_ring,C1,C2,C3,C4,C6) = &0) /\
              (!q. prime q /\
                   (&q:int) divides ec_disc(integer_ring,C1,C2,C3,C4,C6)
                   ==> ~((&q:int) divides
                         ec_c4(integer_ring,C1,C2,C3,C4,C6))) /\
              ec_galois_irreducible (subfield_generated k {},k) I
               (k,ring_of_int k C1,ring_of_int k C2,ring_of_int k C3,
                ring_of_int k C4,ring_of_int k C6)
               3 /\
              IMAGE iso
               (ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) 5) =
              ec_tors (k,ring_of_int k C1,ring_of_int k C2,ring_of_int k C3,
                       ring_of_int k C4,ring_of_int k C6) 5 /\
              (!R1 R2.
                 R1 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 5 /\
                 R2 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 5
                 ==> iso (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) R1 R2) =
                     ec_add (k,ring_of_int k C1,ring_of_int k C2,
                             ring_of_int k C3,ring_of_int k C4,
                             ring_of_int k C6) (iso R1) (iso R2)) /\
              (!R1 R2.
                 R1 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 5 /\
                 R2 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 5 /\
                 iso R1 = iso R2
                 ==> R1 = R2) /\
              (!g R.
                 g IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                 R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) 5
                 ==> iso (ec_map g R) = ec_map g (iso R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!x. rational x ==> (h:real->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    EC_SEMISTABLE_C4_C6_NZ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    SWA_INT_SHORT_DISC) THEN
  ABBREV_TAC `a = --(&27) * ec_c4(integer_ring,A1,A2,A3,A4,A6)` THEN
  ABBREV_TAC `b = --(&54) * ec_c6(integer_ring,A1,A2,A3,A4,A6)` THEN
  ABBREV_TAC `d = &4 * (a:int) pow 3 + &27 * (b:int) pow 2` THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `~(d:int = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[th; INT_ENTIRE; INT_NEG_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  SUBGOAL_THEN `~(a:int = &0) /\ ~(b:int = &0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_NEG_EQ_0; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(&4 * real_of_int a pow 3 + &27 * real_of_int b pow 2 = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_rational_model
     (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
      real_of_int A6)
     (&0,&0,&0,real_of_int a,real_of_int b)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                  `real_of_int A4`; `real_of_int A6`] EC_SHORT_MODEL) THEN
    REWRITE_TAC[RATIONAL_REAL_OF_INT; HTR_C4_INT; TRM_EC_C6_INT] THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[int_mul_th; int_neg_th; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(rational_field,&0,&0,&0,real_of_int a,real_of_int b) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SWA_SHORT_DISC_Q; REAL_NEG_EQ_0; REAL_ENTIRE;
                    REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. rational x ==> ((h:real->A) x = ring_0 k <=> x = &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `x:real`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int a = &0) /\ ~(real_of_int b = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
              real_of_int A4,real_of_int A6) = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QGF_DISC_INT; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A)(real_of_int a)`;
                 `(h:real->A)(real_of_int b)`] RS_KLEIN_DATUM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_REAL_OF_INT] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`;
                   `real_of_int b`] SWA_SHORT_FORM_MAP) THEN
    ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT];
    DISCH_THEN(X_CHOOSE_THEN `u0:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~(rs_klein_v k (u0:A) = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `rs_klein_datum k ((h:real->A)(real_of_int a)) (h(real_of_int b)) u0` THEN
    SIMP_TAC[rs_klein_datum];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_beta k (u0:A)`; `rs_gamma k (u0:A)`;
                 `u0:A`] RS_INT_KLEIN_VHOM_NZ) THEN
  ASM_SIMP_TAC[KLF_BETA_GAMMA_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int` MP_TAC) THEN
  SUBGOAL_THEN `ring_of_int k (l:int) = (h:real->A)(real_of_int l)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
      RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `real_of_int l`; `u0:A`] RS_EXISTS_POLYNOMIAL_FAMILY) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `ca:num->real` (X_CHOOSE_THEN `cb:num->real`
    (MP_TAC o MATCH_MP SWA_TRUNC_FAMILY))) THEN
  DISCH_THEN(X_CHOOSE_THEN `ca':num->real` (X_CHOOSE_THEN `cb':num->real`
    (X_CHOOSE_THEN `K:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `real_of_int l`; `u0:A`; `ca':num->real`; `cb':num->real`]
    RS_FAMILY_PSI3_NOT_ZERO) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(&4 * ca' 20 pow 3 + &27 * cb' 30 pow 2 = &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `(ca':num->real) 20`;
                   `(cb':num->real) 30`] SWA_SHORT_FORM_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`; `(h:real->A)(real_of_int a)`; `(h:real->A)(real_of_int b)`;
      `u0:A`; `(h:real->A)(real_of_int l)`;
      `\i. (h:real->A)((ca':num->real) i)`;
      `\i. (h:real->A)((cb':num->real) i)`] RS_DISC_COEFF_NZ)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RATIONAL_REAL_OF_INT] THEN
    CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `nn = num_of_int(abs(&30 * a * b * d))` THEN
  SUBGOAL_THEN `&nn:int = abs(&30 * a * b * d)` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nn = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&nn:int = abs(&30 * a * b * d)` THEN
    ASM_REWRITE_TAC[INT_ARITH `&0 = abs x <=> x:int = &0`; INT_ENTIRE;
                    INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ca':num->real`; `cb':num->real`; `93312 * nn * K`; `0`]
    PSI3_SPECIALIZATION_NO_ROOT) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (MP_TAC o CONJUNCT2)) THEN
  ABBREV_TAC `t0 = &((93312 * nn * K) * m):real` THEN
  ABBREV_TAC `A0 = sum (0..20) (\i. (ca':num->real) i * (t0:real) pow i)` THEN
  ABBREV_TAC `B0 = sum (0..30) (\i. (cb':num->real) i * (t0:real) pow i)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `rational t0` ASSUME_TAC THENL
   [EXPAND_TAC "t0" THEN REWRITE_TAC[RATIONAL_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `rational A0 /\ rational B0` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A0"; "B0"] THEN CONJ_TAC THEN
    MATCH_MP_TAC RATIONAL_SUM THEN ASM_SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&4 * A0 pow 3 + &27 * B0 pow 2 = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC SWA_PSI3_DISC_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `a:int`; `b:int`; `d:int`; `u0:A`;
                 `real_of_int l`; `ca':num->real`; `cb':num->real`;
                 `&nn:int`; `&K:int`; `&m:int`]
    RS_MEMBER_SEMISTABLE_MODEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; int_of_num_th; INT_DIVIDES_RABS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int (&93312 * &nn * &K * &m) = t0` SUBST1_TAC THENL
   [EXPAND_TAC "t0" THEN REWRITE_TAC[INT_OF_NUM_MUL; int_of_num_th] THEN
    REWRITE_TAC[MULT_ASSOC];
    ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = v then REWRITE_TAC[th]
    else failwith "rhs")) [`A0:real`; `B0:real`] THEN
  DISCH_THEN(X_CHOOSE_THEN `C4:int` (X_CHOOSE_THEN `C6:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,&0,&0,&0,A0,B0) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SWA_SHORT_DISC_Q; REAL_NEG_EQ_0; REAL_ENTIRE;
                    REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `&0`; `&0`; `&0`; `A0:real`;
                 `B0:real`; `A1:int`; `A2:int`; `A3:int`; `C4:int`;
                 `C6:int`] QGC_MODEL) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o
    filter (fun c -> not(is_exists(concl c))) o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `&0`; `&0`; `&0`; `A0:real`;
                 `B0:real`] EC_GALOIS_IRREDUCIBLE_THREE_OF_PSI3) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_galois_irreducible (subfield_generated (k:A ring) {},k) I
     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
      ring_of_int k C4,ring_of_int k C6) 3`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `&0`; `&0`; `&0`; `A0:real`;
                   `B0:real`; `real_of_int A1`; `real_of_int A2`;
                   `real_of_int A3`; `real_of_int C4`; `real_of_int C6`; `3`]
      SWA_MODEL_TORS_ISO) THEN
    ASM_REWRITE_TAC[RATIONAL_NUM] THEN
    DISCH_THEN(X_CHOOSE_THEN `j3:(A#A)option->(A#A)option`
      STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `&0`; `&0`;
                   `&0`; `A0:real`; `B0:real`; `real_of_int A1`;
                   `real_of_int A2`; `real_of_int A3`; `real_of_int C4`;
                   `real_of_int C6`; `3`; `j3:(A#A)option->(A#A)option`]
      EC_GALOIS_IRREDUCIBLE_ISO) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                    RATIONAL_FIELD_CLAUSES; RATIONAL_NUM;
                    RATIONAL_REAL_OF_INT] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[QGF_DISC_INT; GSYM int_of_num_th; GSYM int_eq] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[SWA_IRRED_BASE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_member k ((h:real->A)(real_of_int a)) (h(real_of_int b)) u0
     (h(real_of_int l)) (h t0) =
    (k,ring_0 k,ring_0 k,ring_0 k,h A0,h B0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rs_member; PAIR_EQ] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `ca':num->real`; `t0:real`;
                   `20`] MPS_RAT_POLY_MAP) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `cb':num->real`; `t0:real`;
                   `30`] MPS_RAT_POLY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(rs_member k ((h:real->A)(real_of_int a)) (h(real_of_int b)) u0
              (h(real_of_int l)) (h t0)) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `A0:real`; `B0:real`]
      HFV_SHORT_DISC_RAT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `real_of_int l`; `t0:real`; `u0:A`]
    RS_MEMBER_TORSION_GALOIS_ISO) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `iso2:(A#A)option->(A#A)option`
    (LABEL_TAC "i2")) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int A1`; `real_of_int A2`;
                 `real_of_int A3`; `real_of_int A4`; `real_of_int A6`;
                 `&0`; `&0`; `&0`; `real_of_int a`; `real_of_int b`; `5`]
    SWA_MODEL_TORS_ISO) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT; RATIONAL_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `iso1:(A#A)option->(A#A)option`
    (LABEL_TAC "i1")) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `&0`; `&0`; `&0`; `A0:real`;
                 `B0:real`; `real_of_int A1`; `real_of_int A2`;
                 `real_of_int A3`; `real_of_int C4`; `real_of_int C6`; `5`]
    SWA_MODEL_TORS_ISO) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `iso3:(A#A)option->(A#A)option` (LABEL_TAC "i3")
    o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(h:real->A)(&0) = ring_0 k` MP_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  REPEAT(DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THEN
  USE_THEN "i1" (fun th1 -> USE_THEN "i2" (fun th2 ->
    MP_TAC(MATCH_MP SWA_TORS_ISO_COMPOSE (CONJ th1 th2)))) THEN
  DISCH_THEN(fun th12 -> USE_THEN "i3" (fun th3 ->
    MP_TAC(MATCH_MP SWA_TORS_ISO_COMPOSE (CONJ th12 th3)))) THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`A1:int`; `A2:int`; `A3:int`; `C4:int`; `C6:int`;
    `(iso3:(A#A)option->(A#A)option) o (iso2:(A#A)option->(A#A)option) o
     (iso1:(A#A)option->(A#A)option)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The switch.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_THREE_FIVE_SWITCH_CURVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ec_galois_irreducible (subfield_generated k {},k) I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         5
        ==> ?C1 C2 C3 C4 C6.
              ~(ec_disc(integer_ring,C1,C2,C3,C4,C6) = &0) /\
              (!q. prime q /\
                   (&q:int) divides ec_disc(integer_ring,C1,C2,C3,C4,C6)
                   ==> ~((&q:int) divides
                         ec_c4(integer_ring,C1,C2,C3,C4,C6))) /\
              ec_galois_irreducible (subfield_generated k {},k) I
               (k,ring_of_int k C1,ring_of_int k C2,ring_of_int k C3,
                ring_of_int k C4,ring_of_int k C6)
               3 /\
              (!q. prime q /\ ~(q = 5) /\
                   ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
                   ~((&q:int) divides ec_disc(integer_ring,C1,C2,C3,C4,C6))
                   ==> (&5:int) divides
                       (ec_trace(integer_mod_ring q,C1 rem &q,C2 rem &q,
                                 C3 rem &q,C4 rem &q,C6 rem &q) -
                        ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,
                                 A3 rem &q,A4 rem &q,A6 rem &q)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `prime 5` ASSUME_TAC THENL [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_THREE_FIVE_AUXILIARY_CURVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C1:int`; `C2:int`; `C3:int`; `C4:int`; `C6:int`;
                       `iso:(A#A)option->(A#A)option`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`C1:int`; `C2:int`; `C3:int`; `C4:int`; `C6:int`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                       `A6:int`; `C1:int`; `C2:int`; `C3:int`; `C4:int`;
                       `C6:int`; `5`; `iso:(A#A)option->(A#A)option`;
                       `q:num`] EC_TRACE_CONGRUENT_OF_TORSION_ISO) THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_rsswitch_iface;;
type_invention_error := ellport_rsswitch_tie;;
