(* ========================================================================= *)
(* The form on the rational Tate module induced by a pairing on the Tate     *)
(* module.                                                                   *)
(*                                                                           *)
(* Let gr be an abelian group, p a prime, T = tate_module gr p and V =       *)
(* rational_tate_module gr p (a module over the p-adic numbers, with T       *)
(* inside it). Every x in V has a multiple p^i x = (\n. x n ^ p^i) in T (as  *)
(* soon as p^i kills x 0). A pairing e on T with values in the p-adic        *)
(* integers, additive in each argument, therefore has at most one extension  *)
(* ef to V that is linear over the p-adic numbers; it is given by            *)
(*                                                                           *)
(*     ef x y * p^(i + j) = e (p^i x) (p^j y)                                *)
(*                                                                           *)
(* (TATE_MODULE_FORM_PRESENTATION_EXISTS: the right side divided by          *)
(* p^(i + j) does not depend on i and j, since e (a^p) b = p * e a b). If e  *)
(* is linear over the p-adic integers in each argument, ef is linear over    *)
(* the p-adic numbers in each argument (TATE_MODULE_PAIRING_RATIONAL_FORM).  *)
(* The presentation transfers identities from e to ef: an identity           *)
(* e (f1 a) (f2 b) = c * e (f3 a) (f4 b) for endomorphisms f1, .., f4 of gr  *)
(* acting componentwise (TATE_MODULE_FORM_TRANSFER: adjoint maps and         *)
(* similitudes), antisymmetry (TATE_MODULE_FORM_ANTISYM) and the triviality  *)
(* of the left kernel (TATE_MODULE_FORM_NONDEGENERATE).                      *)
(* ========================================================================= *)

let mg_pair_tate_form_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
type_invention_error := true;;

let mg_pair_tate_form_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The p-adic numbers as the field of fractions of the p-adic integers.      *)
(* ------------------------------------------------------------------------- *)

let PADIC_NUMBER_FIELD_INCLUSION_FACTS = prove
 (`!p. prime p
       ==> field(padic_number_field p) /\
           integral_domain(padic_number_field p) /\
           ring_homomorphism (padic_integer_ring p,padic_number_field p)
                             (padic_integer_inclusion p) /\
           (!a b. a IN ring_carrier(padic_integer_ring p) /\
                  b IN ring_carrier(padic_integer_ring p) /\
                  padic_integer_inclusion p a = padic_integer_inclusion p b
                  ==> a = b) /\
           (!j. ~(ring_of_num (padic_number_field p) (p EXP j) =
                  ring_0 (padic_number_field p)))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM o
    MATCH_MP PADIC_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    MESON_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `ring_1(padic_number_field p)`; `j:num`]
      PADIC_NUMBER_FIELD_MUL_PRIME_POWER_EQ_0) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_OF_NUM] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* A map of two arguments into a ring that is additive in its first          *)
(* argument takes powers to multiples.                                       *)
(* ------------------------------------------------------------------------- *)

let RING_ADD_SELF_EQ_SELF = prove
 (`!(r:A ring) a. a IN ring_carrier r /\ ring_add r a a = a ==> a = ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_ADD_MUL_SUC = prove
 (`!(r:A ring) a b.
     a IN ring_carrier r /\ b IN ring_carrier r
     ==> ring_add r a (ring_mul r b a) =
         ring_mul r (ring_add r b (ring_1 r)) a`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let ADDITIVE_PAIRING_POW_LEFT = prove
 (`!(G:A group) (G':C group) (r:B ring) (e:A->C->B).
     (!x y. x IN group_carrier G /\ y IN group_carrier G'
            ==> e x y IN ring_carrier r) /\
     (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
               y IN group_carrier G'
               ==> e (group_mul G x x') y = ring_add r (e x y) (e x' y))
     ==> !m x y. x IN group_carrier G /\ y IN group_carrier G'
                 ==> e (group_pow G x m) y =
                     ring_mul r (ring_of_num r m) (e x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "val") (LABEL_TAC "al")) THEN
  INDUCT_TAC THENL [ALL_TAC; POP_ASSUM(LABEL_TAC "ih")] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_pow; ring_of_num] THEN
  (SUBGOAL_THEN
    `(e:A->C->B) x y IN ring_carrier r /\
     e (group_id G) y IN ring_carrier r`
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN USE_THEN "val" MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[GROUP_ID];
     ALL_TAC]) THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    MATCH_MP_TAC RING_ADD_SELF_EQ_SELF THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "al" (MP_TAC o SPECL
     [`group_id G:A`; `group_id G:A`; `y:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    USE_THEN "al" (MP_TAC o SPECL
     [`x:A`; `group_pow G (x:A) m`; `y:C`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ih" (MP_TAC o SPECL [`x:A`; `y:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_ADD_MUL_SUC THEN ASM_REWRITE_TAC[RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* A pairing on the Tate module that is additive in each argument, at the    *)
(* multiples p^(i + d) x and p^(j + d') y of two elements x and y of the     *)
(* rational Tate module.                                                     *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_PAIRING_LEVEL = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool) x y i j d d'.
     prime p /\ abelian_group gr /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e a b IN ring_carrier(padic_integer_ring p)) /\
     (!a a' b. a IN group_carrier(tate_module gr p) /\
               a' IN group_carrier(tate_module gr p) /\
               b IN group_carrier(tate_module gr p)
               ==> e (group_mul (tate_module gr p) a a') b =
                   ring_add (padic_integer_ring p) (e a b) (e a' b)) /\
     (!a b b'. a IN group_carrier(tate_module gr p) /\
               b IN group_carrier(tate_module gr p) /\
               b' IN group_carrier(tate_module gr p)
               ==> e a (group_mul (tate_module gr p) b b') =
                   ring_add (padic_integer_ring p) (e a b) (e a b')) /\
     x IN group_carrier(FST(rational_tate_module gr p)) /\
     y IN group_carrier(FST(rational_tate_module gr p)) /\
     group_pow gr (x 0) (p EXP i) = group_id gr /\
     group_pow gr (y 0) (p EXP j) = group_id gr
     ==> e (\n. group_pow gr (x n) (p EXP (i + d)))
           (\n. group_pow gr (y n) (p EXP (j + d'))) =
         ring_mul (padic_integer_ring p)
          (ring_of_num (padic_integer_ring p) (p EXP (d + d')))
          (e (\n. group_pow gr (x n) (p EXP i))
             (\n. group_pow gr (y n) (p EXP j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "al")
   (CONJUNCTS_THEN2 (LABEL_TAC "ar") STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`gr:A group`; `p:num`; `x:num->A`; `i:num`]
    RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE) THEN
  MP_TAC(ISPECL [`gr:A group`; `p:num`; `y:num->A`; `j:num`]
    RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(\n. group_pow gr ((x:num->A) n) (p EXP (i + d))) =
    group_pow (tate_module gr p)
     (\n. group_pow gr (x n) (p EXP i)) (p EXP d) /\
    (\n. group_pow gr ((y:num->A) n) (p EXP (j + d'))) =
    group_pow (tate_module gr p)
     (\n. group_pow gr (y n) (p EXP j)) (p EXP d')`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[TATE_MODULE_POW; EXP_ADD] THEN CONJ_TAC THEN ABS_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_POW_POW THEN
    ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE];
    ALL_TAC] THEN
  ABBREV_TAC `a = \n. group_pow gr ((x:num->A) n) (p EXP i)` THEN
  ABBREV_TAC `b = \n. group_pow gr ((y:num->A) n) (p EXP j)` THEN
  MP_TAC(ISPECL
   [`tate_module (gr:A group) p`; `tate_module (gr:A group) p`;
    `padic_integer_ring p`; `e:(num->A)->(num->A)->num->int->bool`]
   ADDITIVE_PAIRING_POW_LEFT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "val" ACCEPT_TAC; USE_THEN "al" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`p EXP d`; `a:num->A`;
    `group_pow (tate_module gr p) (b:num->A) (p EXP d')`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`tate_module (gr:A group) p`; `tate_module (gr:A group) p`;
    `padic_integer_ring p`;
    `\(u:num->A) (v:num->A). (e:(num->A)->(num->A)->num->int->bool) v u`]
   ADDITIVE_PAIRING_POW_LEFT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "val" MATCH_MP_TAC; USE_THEN "ar" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`p EXP d'`; `b:num->A`; `a:num->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[EXP_ADD; RING_OF_NUM_MUL] THEN
  MATCH_MP_TAC RING_MUL_ASSOC THEN REWRITE_TAC[RING_OF_NUM] THEN
  USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The form: ef x y * p^(i + j) = e (p^i x) (p^j y) whenever p^i kills x 0  *)
(* and p^j kills y 0.                                                        *)
(* ------------------------------------------------------------------------- *)

let FIELD_DIV_MUL_OF_CROSS = prove
 (`!(r:A ring) a b c d.
     field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
     c IN ring_carrier r /\ d IN ring_carrier r /\ ~(c = ring_0 r) /\
     ring_mul r c b = ring_mul r d a
     ==> ring_div r a c IN ring_carrier r /\
         ring_mul r (ring_div r a c) d = b`,
  REPEAT STRIP_TAC THENL [ASM_SIMP_TAC[RING_DIV]; FIELD_TAC]);;

let TATE_MODULE_FORM_PRESENTATION_EXISTS = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool).
     prime p /\ abelian_group gr /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e a b IN ring_carrier(padic_integer_ring p)) /\
     (!a a' b. a IN group_carrier(tate_module gr p) /\
               a' IN group_carrier(tate_module gr p) /\
               b IN group_carrier(tate_module gr p)
               ==> e (group_mul (tate_module gr p) a a') b =
                   ring_add (padic_integer_ring p) (e a b) (e a' b)) /\
     (!a b b'. a IN group_carrier(tate_module gr p) /\
               b IN group_carrier(tate_module gr p) /\
               b' IN group_carrier(tate_module gr p)
               ==> e a (group_mul (tate_module gr p) b b') =
                   ring_add (padic_integer_ring p) (e a b) (e a b'))
     ==> ?ef. !x y i j.
               x IN group_carrier(FST(rational_tate_module gr p)) /\
               y IN group_carrier(FST(rational_tate_module gr p)) /\
               group_pow gr (x 0) (p EXP i) = group_id gr /\
               group_pow gr (y 0) (p EXP j) = group_id gr
               ==> ef x y IN ring_carrier(padic_number_field p) /\
                   ring_mul (padic_number_field p) (ef x y)
                    (ring_of_num (padic_number_field p) (p EXP (i + j))) =
                   padic_integer_inclusion p
                    (e (\n. group_pow gr (x n) (p EXP i))
                       (\n. group_pow gr (y n) (p EXP j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "al")
     (LABEL_TAC "ar"))))) THEN
  EXISTS_TAC
   `\(x:num->A) (y:num->A).
      ring_div (padic_number_field p)
       (padic_integer_inclusion p
         ((e:(num->A)->(num->A)->num->int->bool)
           (\n. group_pow gr (x n)
                 (p EXP (@k. group_pow gr (x 0) (p EXP k) = group_id gr)))
           (\n. group_pow gr (y n)
                 (p EXP (@k. group_pow gr (y 0) (p EXP k) = group_id gr)))))
       (ring_of_num (padic_number_field p)
         (p EXP ((@k. group_pow gr (x 0) (p EXP k) = group_id gr) +
                 (@k. group_pow gr (y 0) (p EXP k) = group_id gr))))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`; `i:num`; `j:num`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `kx = @k. group_pow gr ((x:num->A) 0) (p EXP k) = group_id gr` THEN
  ABBREV_TAC
   `ky = @k. group_pow gr ((y:num->A) 0) (p EXP k) = group_id gr` THEN
  SUBGOAL_THEN
   `group_pow gr ((x:num->A) 0) (p EXP kx) = group_id gr /\
    group_pow gr ((y:num->A) 0) (p EXP ky) = group_id gr`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["kx"; "ky"] THEN CONJ_TAC THEN
    CONV_TAC SELECT_CONV THENL [EXISTS_TAC `i:num`; EXISTS_TAC `j:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `e:(num->A)->(num->A)->num->int->bool`;
    `x:num->A`; `y:num->A`; `kx:num`; `ky:num`; `i:num`; `j:num`]
   TATE_MODULE_PAIRING_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBST1_TAC(ARITH_RULE `kx + i:num = i + kx`) THEN
  SUBST1_TAC(ARITH_RULE `ky + j:num = j + ky`) THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `e:(num->A)->(num->A)->num->int->bool`;
    `x:num->A`; `y:num->A`; `i:num`; `j:num`; `kx:num`; `ky:num`]
   TATE_MODULE_PAIRING_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "lev") THEN
  SUBGOAL_THEN
   `(e:(num->A)->(num->A)->num->int->bool)
     (\n. group_pow gr (x n) (p EXP kx))
     (\n. group_pow gr (y n) (p EXP ky)) IN
    ring_carrier(padic_integer_ring p) /\
    e (\n. group_pow gr (x n) (p EXP i))
      (\n. group_pow gr (y n) (p EXP j)) IN
    ring_carrier(padic_integer_ring p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "val" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_INCLUSION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "lev" (MP_TAC o AP_TERM `padic_integer_inclusion p`) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_OF_NUM]) THEN
  DISCH_TAC THEN MATCH_MP_TAC FIELD_DIV_MUL_OF_CROSS THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The components of an element of the rational Tate module, and the powers  *)
(* of p that kill its component 0.                                           *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_KILL_COMMON = prove
 (`!(gr:A group) p x.
     abelian_group gr /\ x IN group_carrier(FST(rational_tate_module gr p))
     ==> (!n. x n IN group_carrier gr) /\
         ?k. !m. k <= m ==> group_pow gr (x 0) (p EXP m) = group_id gr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`gr:A group`; `p:num`; `x:num->A`]
    IN_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k:num`)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `k:num` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RATIONAL_TATE_MODULE_KILL THEN EXISTS_TAC `k:num` THEN
  ASM_REWRITE_TAC[ADD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* A form with the presentation is additive in its first argument.           *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_FORM_ADD_LEFT = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool) ef.
     prime p /\ abelian_group gr /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e a b IN ring_carrier(padic_integer_ring p)) /\
     (!a a' b. a IN group_carrier(tate_module gr p) /\
               a' IN group_carrier(tate_module gr p) /\
               b IN group_carrier(tate_module gr p)
               ==> e (group_mul (tate_module gr p) a a') b =
                   ring_add (padic_integer_ring p) (e a b) (e a' b)) /\
     (!x y i j.
        x IN group_carrier(FST(rational_tate_module gr p)) /\
        y IN group_carrier(FST(rational_tate_module gr p)) /\
        group_pow gr (x 0) (p EXP i) = group_id gr /\
        group_pow gr (y 0) (p EXP j) = group_id gr
        ==> ef x y IN ring_carrier(padic_number_field p) /\
            ring_mul (padic_number_field p) (ef x y)
             (ring_of_num (padic_number_field p) (p EXP (i + j))) =
            padic_integer_inclusion p
             (e (\n. group_pow gr (x n) (p EXP i))
                (\n. group_pow gr (y n) (p EXP j))))
     ==> !x x' y.
           x IN group_carrier(FST(rational_tate_module gr p)) /\
           x' IN group_carrier(FST(rational_tate_module gr p)) /\
           y IN group_carrier(FST(rational_tate_module gr p))
           ==> ef (group_mul (FST(rational_tate_module gr p)) x x') y =
               ring_add (padic_number_field p) (ef x y) (ef x' y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "al")
     (LABEL_TAC "pres"))))) THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_INCLUSION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (LABEL_TAC "nz"))))) THEN
  MAP_EVERY X_GEN_TAC [`x:num->A`; `x':num->A`; `y:num->A`] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`gr:A group`; `p:num`; t]
    RATIONAL_TATE_MODULE_KILL_COMMON))
   [`y:num->A`; `x':num->A`; `x:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cx")
   (X_CHOOSE_THEN `kx:num` (LABEL_TAC "kx"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cx'")
   (X_CHOOSE_THEN `kx':num` (LABEL_TAC "kx'"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cy")
   (X_CHOOSE_THEN `ky:num` (LABEL_TAC "ky"))) THEN
  ABBREV_TAC `kt = kx + kx' + ky:num` THEN
  SUBGOAL_THEN
   `group_pow gr ((x:num->A) 0) (p EXP kt) = group_id gr /\
    group_pow gr ((x':num->A) 0) (p EXP kt) = group_id gr /\
    group_pow gr ((y:num->A) 0) (p EXP kt) = group_id gr`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "kx" MATCH_MP_TAC; USE_THEN "kx'" MATCH_MP_TAC;
      USE_THEN "ky" MATCH_MP_TAC] THEN
    EXPAND_TAC "kt" THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RATIONAL_TATE_MODULE_MUL_ID] THEN
  SUBGOAL_THEN
   `(\n. group_mul gr ((x:num->A) n) (x' n)) IN
    group_carrier(FST(rational_tate_module gr p)) /\
    group_pow gr (group_mul gr (x 0) (x' 0)) (p EXP kt) = group_id gr`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`FST(rational_tate_module (gr:A group) p)`;
                     `x:num->A`; `x':num->A`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[RATIONAL_TATE_MODULE_MUL_ID];
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. group_pow gr ((x:num->A) n) (p EXP kt)) IN
    group_carrier(tate_module gr p) /\
    (\n. group_pow gr ((x':num->A) n) (p EXP kt)) IN
    group_carrier(tate_module gr p) /\
    (\n. group_pow gr ((y:num->A) n) (p EXP kt)) IN
    group_carrier(tate_module gr p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE]; ALL_TAC] THEN
  USE_THEN "pres" (MP_TAC o SPECL
   [`\n. group_mul gr ((x:num->A) n) (x' n)`; `y:num->A`; `kt:num`;
    `kt:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  USE_THEN "pres" (MP_TAC o SPECL
   [`x:num->A`; `y:num->A`; `kt:num`; `kt:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REMOVE_THEN "pres" (MP_TAC o SPECL
   [`x':num->A`; `y:num->A`; `kt:num`; `kt:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\n. group_pow gr (group_mul gr ((x:num->A) n) (x' n)) (p EXP kt)) =
    group_mul (tate_module gr p)
     (\n. group_pow gr (x n) (p EXP kt))
     (\n. group_pow gr (x' n) (p EXP kt))`
  SUBST1_TAC THENL
   [REWRITE_TAC[TATE_MODULE_MUL_ID] THEN ABS_TAC THEN
    MATCH_MP_TAC ABELIAN_GROUP_MUL_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`padic_number_field p`;
    `ring_of_num (padic_number_field p) (p EXP (kt + kt))`] THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_ADD; RING_ADD_RDISTRIB]);;

(* ------------------------------------------------------------------------- *)
(* A form with the presentation is homogeneous over the p-adic numbers in    *)
(* its first argument, when the pairing is homogeneous over the p-adic       *)
(* integers.                                                                 *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_DOMAIN_CANCEL_SCALED = prove
 (`!(r:A ring) c ee pj pk lhs.
     integral_domain r /\ c IN ring_carrier r /\ ee IN ring_carrier r /\
     pj IN ring_carrier r /\ pk IN ring_carrier r /\
     lhs IN ring_carrier r /\ ~(ring_mul r pj pk = ring_0 r) /\
     ring_mul r lhs (ring_mul r pj pk) =
     ring_mul r (ring_mul r c pj) (ring_mul r ee pk)
     ==> lhs = ring_mul r c ee`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_mul r pj pk:A`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN RING_TAC);;

let TATE_MODULE_FORM_SMUL_LEFT = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool) ef.
     prime p /\ abelian_group gr /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e a b IN ring_carrier(padic_integer_ring p)) /\
     (!a x y. a IN ring_carrier(padic_integer_ring p) /\
              x IN group_carrier(tate_module gr p) /\
              y IN group_carrier(tate_module gr p)
              ==> e (tate_module_smul gr p a x) y =
                  ring_mul (padic_integer_ring p) a (e x y)) /\
     (!x y i j.
        x IN group_carrier(FST(rational_tate_module gr p)) /\
        y IN group_carrier(FST(rational_tate_module gr p)) /\
        group_pow gr (x 0) (p EXP i) = group_id gr /\
        group_pow gr (y 0) (p EXP j) = group_id gr
        ==> ef x y IN ring_carrier(padic_number_field p) /\
            ring_mul (padic_number_field p) (ef x y)
             (ring_of_num (padic_number_field p) (p EXP (i + j))) =
            padic_integer_inclusion p
             (e (\n. group_pow gr (x n) (p EXP i))
                (\n. group_pow gr (y n) (p EXP j))))
     ==> !c x y.
           c IN ring_carrier(padic_number_field p) /\
           x IN group_carrier(FST(rational_tate_module gr p)) /\
           y IN group_carrier(FST(rational_tate_module gr p))
           ==> ef (SND(rational_tate_module gr p) c x) y =
               ring_mul (padic_number_field p) c (ef x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "sl")
     (LABEL_TAC "pres"))))) THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_INCLUSION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (LABEL_TAC "nz"))))) THEN
  MAP_EVERY X_GEN_TAC
   [`c:(num->int->bool)#(num->int->bool)->bool`; `x:num->A`; `y:num->A`] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`gr:A group`; `p:num`; t]
    RATIONAL_TATE_MODULE_KILL_COMMON)) [`y:num->A`; `x:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cx")
   (X_CHOOSE_THEN `kx:num` (LABEL_TAC "kx"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cy")
   (X_CHOOSE_THEN `ky:num` (LABEL_TAC "ky"))) THEN
  ABBREV_TAC `kt = kx + ky:num` THEN
  SUBGOAL_THEN
   `group_pow gr ((x:num->A) 0) (p EXP kt) = group_id gr /\
    group_pow gr ((y:num->A) 0) (p EXP kt) = group_id gr`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "kx" MATCH_MP_TAC; USE_THEN "ky" MATCH_MP_TAC] THEN
    EXPAND_TAC "kt" THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `c:(num->int->bool)#(num->int->bool)->bool`]
    PADIC_NUMBER_FIELD_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num` (X_CHOOSE_THEN `a:num->int->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ca")))) THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `c:(num->int->bool)#(num->int->bool)->bool`;
    `x:num->A`; `J:num`; `a:num->int->bool`; `kt:num`]
   RATIONAL_TATE_MODULE_SMUL_CLOSED) THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `c:(num->int->bool)#(num->int->bool)->bool`;
    `x:num->A`; `J:num`; `a:num->int->bool`; `kt:num`]
   RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `cx = \n. group_pow gr ((x:num->A) (n + J)) (padic_appr p (n + J + kt) a)`
  THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\n. group_pow gr ((x:num->A) n) (p EXP kt)) IN
    group_carrier(tate_module gr p) /\
    (\n. group_pow gr ((y:num->A) n) (p EXP kt)) IN
    group_carrier(tate_module gr p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. group_pow gr ((cx:num->A) n) (p EXP (J + kt))) =
    tate_module_smul gr p a (\n. group_pow gr ((x:num->A) n) (p EXP kt))`
  (LABEL_TAC "claim") THENL
   [EXPAND_TAC "cx" THEN REWRITE_TAC[tate_module_smul] THEN ABS_TAC THEN
    SUBGOAL_THEN
     `group_pow gr ((x:num->A) (n + J)) (p EXP J) = x n /\
      group_pow gr (x n) (p EXP (n + kt)) = group_id gr`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC RATIONAL_TATE_MODULE_CHAIN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow gr ((x:num->A) (n + J)) (p EXP (J + kt)) =
      group_pow gr (x n) (p EXP kt)`
    (LABEL_TAC "weq") THENL
     [REWRITE_TAC[EXP_ADD] THEN ASM_SIMP_TAC[GSYM GROUP_POW_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow gr (group_pow gr ((x:num->A) n) (p EXP kt)) (p EXP n) =
      group_id gr`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_POW; GSYM EXP_ADD] THEN
      SUBST1_TAC(ARITH_RULE `kt + n:num = n + kt`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_pow gr (group_pow gr ((x:num->A) n) (p EXP kt))
                  (padic_appr p (n + J + kt) a)` THEN
    CONJ_TAC THENL
     [USE_THEN "weq" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GROUP_POW_POW] THEN AP_TERM_TAC THEN
      MATCH_ACCEPT_TAC MULT_SYM;
      MATCH_MP_TAC GROUP_POW_PADIC_APPR_CONG THEN
      ASM_SIMP_TAC[GROUP_POW; PRIME_IMP_NZ] THEN
      REWRITE_TAC[EXP_ADD] THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW; GROUP_POW_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:(num->A)->(num->A)->num->int->bool)
     (\n. group_pow gr (x n) (p EXP kt))
     (\n. group_pow gr (y n) (p EXP kt)) IN
    ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "pres" (MP_TAC o SPECL
   [`x:num->A`; `y:num->A`; `kt:num`; `kt:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq2")) THEN
  REMOVE_THEN "pres" (MP_TAC o SPECL
   [`cx:num->A`; `y:num->A`; `J + kt:num`; `kt:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  USE_THEN "claim" SUBST1_TAC THEN
  USE_THEN "sl" (MP_TAC o SPECL
   [`a:num->int->bool`; `\n. group_pow gr ((x:num->A) n) (p EXP kt)`;
    `\n. group_pow gr ((y:num->A) n) (p EXP kt)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_CANCEL_SCALED THEN
  MAP_EVERY EXISTS_TAC
   [`ring_of_num (padic_number_field p) (p EXP J)`;
    `ring_of_num (padic_number_field p) (p EXP (kt + kt))`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM; GSYM RING_OF_NUM_MUL; GSYM EXP_ADD;
                  ADD_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The form of a pairing on the Tate module that is linear over the p-adic   *)
(* integers in each argument: linear over the p-adic numbers in each         *)
(* argument, with the presentation.                                          *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_PAIRING_RATIONAL_FORM = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool).
     prime p /\ abelian_group gr /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e a b IN ring_carrier(padic_integer_ring p)) /\
     (!a a' b. a IN group_carrier(tate_module gr p) /\
               a' IN group_carrier(tate_module gr p) /\
               b IN group_carrier(tate_module gr p)
               ==> e (group_mul (tate_module gr p) a a') b =
                   ring_add (padic_integer_ring p) (e a b) (e a' b)) /\
     (!a b b'. a IN group_carrier(tate_module gr p) /\
               b IN group_carrier(tate_module gr p) /\
               b' IN group_carrier(tate_module gr p)
               ==> e a (group_mul (tate_module gr p) b b') =
                   ring_add (padic_integer_ring p) (e a b) (e a b')) /\
     (!a x y. a IN ring_carrier(padic_integer_ring p) /\
              x IN group_carrier(tate_module gr p) /\
              y IN group_carrier(tate_module gr p)
              ==> e (tate_module_smul gr p a x) y =
                  ring_mul (padic_integer_ring p) a (e x y)) /\
     (!a x y. a IN ring_carrier(padic_integer_ring p) /\
              x IN group_carrier(tate_module gr p) /\
              y IN group_carrier(tate_module gr p)
              ==> e x (tate_module_smul gr p a y) =
                  ring_mul (padic_integer_ring p) a (e x y))
     ==> ?ef. (!y. y IN group_carrier(FST(rational_tate_module gr p))
                  ==> module_homomorphism (padic_number_field p)
                       (rational_tate_module gr p,
                        ring_module (padic_number_field p))
                       (\x. ef x y)) /\
             (!x. x IN group_carrier(FST(rational_tate_module gr p))
                  ==> module_homomorphism (padic_number_field p)
                       (rational_tate_module gr p,
                        ring_module (padic_number_field p))
                       (ef x)) /\
             (!x y i j.
                x IN group_carrier(FST(rational_tate_module gr p)) /\
                y IN group_carrier(FST(rational_tate_module gr p)) /\
                group_pow gr (x 0) (p EXP i) = group_id gr /\
                group_pow gr (y 0) (p EXP j) = group_id gr
                ==> ef x y IN ring_carrier(padic_number_field p) /\
                    ring_mul (padic_number_field p) (ef x y)
                     (ring_of_num (padic_number_field p) (p EXP (i + j))) =
                    padic_integer_inclusion p
                     (e (\n. group_pow gr (x n) (p EXP i))
                        (\n. group_pow gr (y n) (p EXP j))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "al")
   (CONJUNCTS_THEN2 (LABEL_TAC "ar") (CONJUNCTS_THEN2 (LABEL_TAC "sl")
     (LABEL_TAC "sr"))))))) THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `e:(num->A)->(num->A)->num->int->bool`]
   TATE_MODULE_FORM_PRESENTATION_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC
   `ef:(num->A)->(num->A)->(num->int->bool)#(num->int->bool)->bool` THEN
  DISCH_THEN(LABEL_TAC "pres") THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `e:(num->A)->(num->A)->num->int->bool`;
    `ef:(num->A)->(num->A)->(num->int->bool)#(num->int->bool)->bool`]
   TATE_MODULE_FORM_ADD_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "EaL")] THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `e:(num->A)->(num->A)->num->int->bool`;
    `ef:(num->A)->(num->A)->(num->int->bool)#(num->int->bool)->bool`]
   TATE_MODULE_FORM_SMUL_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "EsL")] THEN
  SUBGOAL_THEN
   `!x y i j.
        x IN group_carrier(FST(rational_tate_module gr p)) /\
        y IN group_carrier(FST(rational_tate_module gr p)) /\
        group_pow gr (x 0) (p EXP i) = group_id gr /\
        group_pow gr (y 0) (p EXP j) = group_id gr
        ==> (ef:(num->A)->(num->A)->(num->int->bool)#(num->int->bool)->bool)
             y x IN
            ring_carrier(padic_number_field p) /\
            ring_mul (padic_number_field p) (ef y x)
             (ring_of_num (padic_number_field p) (p EXP (i + j))) =
            padic_integer_inclusion p
             ((e:(num->A)->(num->A)->num->int->bool)
               (\n. group_pow gr (y n) (p EXP j))
               (\n. group_pow gr (x n) (p EXP i)))`
  (LABEL_TAC "presf") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "pres" (MP_TAC o SPECL
     [`y:num->A`; `x:num->A`; `j:num`; `i:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBST1_TAC(ARITH_RULE `j + i:num = i + j`) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`;
    `\(u:num->A) (v:num->A). (e:(num->A)->(num->A)->num->int->bool) v u`;
    `\(u:num->A) (v:num->A).
        (ef:(num->A)->(num->A)->(num->int->bool)#(num->int->bool)->bool)
        v u`]
   TATE_MODULE_FORM_ADD_LEFT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "val" MATCH_MP_TAC; USE_THEN "ar" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "EaR")] THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`;
    `\(u:num->A) (v:num->A). (e:(num->A)->(num->A)->num->int->bool) v u`;
    `\(u:num->A) (v:num->A).
        (ef:(num->A)->(num->A)->(num->int->bool)#(num->int->bool)->bool)
        v u`]
   TATE_MODULE_FORM_SMUL_LEFT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "val" MATCH_MP_TAC; USE_THEN "sr" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "EsR")] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(rational_tate_module gr p)) /\
          y IN group_carrier(FST(rational_tate_module gr p))
          ==> (ef:(num->A)->(num->A)->(num->int->bool)#(num->int->bool)->bool)
               x y IN
              ring_carrier(padic_number_field p)`
  (LABEL_TAC "Ev") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`gr:A group`; `p:num`; `x:num->A`]
      RATIONAL_TATE_MODULE_KILL_COMMON) THEN
    MP_TAC(ISPECL [`gr:A group`; `p:num`; `y:num->A`]
      RATIONAL_TATE_MODULE_KILL_COMMON) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ky:num`
     (ASSUME_TAC o REWRITE_RULE[LE_REFL] o SPEC `ky:num`) o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `kx:num`
     (ASSUME_TAC o REWRITE_RULE[LE_REFL] o SPEC `kx:num`) o CONJUNCT2) THEN
    USE_THEN "pres" (MP_TAC o SPECL
     [`x:num->A`; `y:num->A`; `kx:num`; `ky:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
    SUBST1_TAC(SYM(ISPEC `rational_tate_module (gr:A group) p` PAIR)) THEN
    PURE_REWRITE_TAC[ring_module; module_homomorphism] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [USE_THEN "Ev" MATCH_MP_TAC; USE_THEN "EaL" MATCH_MP_TAC;
      USE_THEN "EsL" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    SUBST1_TAC(SYM(ISPEC `rational_tate_module (gr:A group) p` PAIR)) THEN
    PURE_REWRITE_TAC[ring_module; module_homomorphism] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [USE_THEN "Ev" MATCH_MP_TAC; USE_THEN "EaR" MATCH_MP_TAC;
      USE_THEN "EsR" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "pres" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism of gr acts componentwise on the rational Tate module and  *)
(* commutes with the multiples p^kt x.                                       *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_MAP_KILL = prove
 (`!(gr:A group) p (f:A->A) x kt.
     prime p /\ abelian_group gr /\ group_homomorphism (gr,gr) f /\
     x IN group_carrier(FST(rational_tate_module gr p)) /\
     group_pow gr (x 0) (p EXP kt) = group_id gr
     ==> (\n. f (x n)) IN group_carrier(FST(rational_tate_module gr p)) /\
         group_pow gr (f (x 0)) (p EXP kt) = group_id gr /\
         (\n. group_pow gr (f (x n)) (p EXP kt)) =
         (\n. f (group_pow gr (x n) (p EXP kt))) /\
         (\n. f (group_pow gr (x n) (p EXP kt))) IN
         group_carrier(tate_module gr p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`gr:A group`; `p:num`; `x:num->A`]
    RATIONAL_TATE_MODULE_KILL_COMMON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(\n. (f:A->A) ((x:num->A) n)) IN
    group_carrier(FST(rational_tate_module gr p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RATIONAL_TATE_MODULE_MAP THEN EXISTS_TAC `gr:A group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow gr ((f:A->A) ((x:num->A) 0)) (p EXP kt) = group_id gr`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MP_TAC(SPECL [`(x:num->A) 0`; `p EXP kt`]
      (MATCH_MP GROUP_HOMOMORPHISM_POW th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[group_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. group_pow gr ((f:A->A) ((x:num->A) n)) (p EXP kt)) =
    (\n. f (group_pow gr (x n) (p EXP kt)))`
  ASSUME_TAC THENL
   [ABS_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`gr:A group`; `p:num`; `\n. (f:A->A) ((x:num->A) n)`;
                 `kt:num`] RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Transfer: an identity e (f1 a) (f2 b) = c * e (f3 a) (f4 b) on the Tate   *)
(* module, for endomorphisms f1, .., f4 of gr acting componentwise, holds   *)
(* for a form with the presentation on the rational Tate module.             *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_FORM_TRANSFER = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool) ef
    (f1:A->A) (f2:A->A) (f3:A->A) (f4:A->A) c.
     prime p /\ abelian_group gr /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e a b IN ring_carrier(padic_integer_ring p)) /\
     (!x y i j.
        x IN group_carrier(FST(rational_tate_module gr p)) /\
        y IN group_carrier(FST(rational_tate_module gr p)) /\
        group_pow gr (x 0) (p EXP i) = group_id gr /\
        group_pow gr (y 0) (p EXP j) = group_id gr
        ==> ef x y IN ring_carrier(padic_number_field p) /\
            ring_mul (padic_number_field p) (ef x y)
             (ring_of_num (padic_number_field p) (p EXP (i + j))) =
            padic_integer_inclusion p
             (e (\n. group_pow gr (x n) (p EXP i))
                (\n. group_pow gr (y n) (p EXP j)))) /\
     group_homomorphism (gr,gr) f1 /\ group_homomorphism (gr,gr) f2 /\
     group_homomorphism (gr,gr) f3 /\ group_homomorphism (gr,gr) f4 /\
     c IN ring_carrier(padic_integer_ring p) /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e (\n. f1 (a n)) (\n. f2 (b n)) =
                ring_mul (padic_integer_ring p) c
                 (e (\n. f3 (a n)) (\n. f4 (b n))))
     ==> !x y. x IN group_carrier(FST(rational_tate_module gr p)) /\
               y IN group_carrier(FST(rational_tate_module gr p))
               ==> ef (\n. f1 (x n)) (\n. f2 (y n)) =
                   ring_mul (padic_number_field p)
                    (padic_integer_inclusion p c)
                    (ef (\n. f3 (x n)) (\n. f4 (y n)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "pres")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")))))))))) THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_INCLUSION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (LABEL_TAC "nz"))))) THEN
  SUBGOAL_THEN
   `padic_integer_inclusion p c IN ring_carrier(padic_number_field p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`gr:A group`; `p:num`; t]
    RATIONAL_TATE_MODULE_KILL_COMMON)) [`y:num->A`; `x:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cx")
   (X_CHOOSE_THEN `kx:num` (LABEL_TAC "kx"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cy")
   (X_CHOOSE_THEN `ky:num` (LABEL_TAC "ky"))) THEN
  ABBREV_TAC `kt = kx + ky:num` THEN
  SUBGOAL_THEN
   `group_pow gr ((x:num->A) 0) (p EXP kt) = group_id gr /\
    group_pow gr ((y:num->A) 0) (p EXP kt) = group_id gr`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "kx" MATCH_MP_TAC; USE_THEN "ky" MATCH_MP_TAC] THEN
    EXPAND_TAC "kt" THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. group_pow gr ((x:num->A) n) (p EXP kt)) IN
    group_carrier(tate_module gr p) /\
    (\n. group_pow gr ((y:num->A) n) (p EXP kt)) IN
    group_carrier(tate_module gr p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE]; ALL_TAC] THEN
  MAP_EVERY (fun (f,t) -> MP_TAC(ISPECL [`gr:A group`; `p:num`; f; t; `kt:num`]
    RATIONAL_TATE_MODULE_MAP_KILL))
   [`f1:A->A`,`x:num->A`; `f2:A->A`,`y:num->A`;
    `f3:A->A`,`x:num->A`; `f4:A->A`,`y:num->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  USE_THEN "pres" (MP_TAC o SPECL
   [`\n. (f3:A->A) ((x:num->A) n)`; `\n. (f4:A->A) ((y:num->A) n)`;
    `kt:num`; `kt:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REMOVE_THEN "pres" (MP_TAC o SPECL
   [`\n. (f1:A->A) ((x:num->A) n)`; `\n. (f2:A->A) ((y:num->A) n)`;
    `kt:num`; `kt:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "rel" (MP_TAC o SPECL
   [`\n. group_pow gr ((x:num->A) n) (p EXP kt)`;
    `\n. group_pow gr ((y:num->A) n) (p EXP kt)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(e:(num->A)->(num->A)->num->int->bool)
     (\n. (f3:A->A) (group_pow gr ((x:num->A) n) (p EXP kt)))
     (\n. (f4:A->A) (group_pow gr ((y:num->A) n) (p EXP kt))) IN
    ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  DISCH_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`padic_number_field p`;
    `ring_of_num (padic_number_field p) (p EXP (kt + kt))`] THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_MUL; GSYM RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Antisymmetry passes from the pairing to a form with the presentation.     *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_FORM_ANTISYM = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool) ef.
     prime p /\ abelian_group gr /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e a b IN ring_carrier(padic_integer_ring p)) /\
     (!x y i j.
        x IN group_carrier(FST(rational_tate_module gr p)) /\
        y IN group_carrier(FST(rational_tate_module gr p)) /\
        group_pow gr (x 0) (p EXP i) = group_id gr /\
        group_pow gr (y 0) (p EXP j) = group_id gr
        ==> ef x y IN ring_carrier(padic_number_field p) /\
            ring_mul (padic_number_field p) (ef x y)
             (ring_of_num (padic_number_field p) (p EXP (i + j))) =
            padic_integer_inclusion p
             (e (\n. group_pow gr (x n) (p EXP i))
                (\n. group_pow gr (y n) (p EXP j)))) /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e b a = ring_neg (padic_integer_ring p) (e a b))
     ==> !x y. x IN group_carrier(FST(rational_tate_module gr p)) /\
               y IN group_carrier(FST(rational_tate_module gr p))
               ==> ef y x = ring_neg (padic_number_field p) (ef x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "pres")
     (LABEL_TAC "anti"))))) THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_INCLUSION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (LABEL_TAC "nz"))))) THEN
  MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`gr:A group`; `p:num`; t]
    RATIONAL_TATE_MODULE_KILL_COMMON)) [`y:num->A`; `x:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cx")
   (X_CHOOSE_THEN `kx:num` (LABEL_TAC "kx"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cy")
   (X_CHOOSE_THEN `ky:num` (LABEL_TAC "ky"))) THEN
  ABBREV_TAC `kt = kx + ky:num` THEN
  SUBGOAL_THEN
   `group_pow gr ((x:num->A) 0) (p EXP kt) = group_id gr /\
    group_pow gr ((y:num->A) 0) (p EXP kt) = group_id gr`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "kx" MATCH_MP_TAC; USE_THEN "ky" MATCH_MP_TAC] THEN
    EXPAND_TAC "kt" THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. group_pow gr ((x:num->A) n) (p EXP kt)) IN
    group_carrier(tate_module gr p) /\
    (\n. group_pow gr ((y:num->A) n) (p EXP kt)) IN
    group_carrier(tate_module gr p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:(num->A)->(num->A)->num->int->bool)
     (\n. group_pow gr (x n) (p EXP kt))
     (\n. group_pow gr (y n) (p EXP kt)) IN
    ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "pres" (MP_TAC o SPECL
   [`x:num->A`; `y:num->A`; `kt:num`; `kt:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REMOVE_THEN "pres" (MP_TAC o SPECL
   [`y:num->A`; `x:num->A`; `kt:num`; `kt:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REMOVE_THEN "anti" (MP_TAC o SPECL
   [`\n. group_pow gr ((x:num->A) n) (p EXP kt)`;
    `\n. group_pow gr ((y:num->A) n) (p EXP kt)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
  DISCH_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`padic_number_field p`;
    `ring_of_num (padic_number_field p) (p EXP (kt + kt))`] THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_NEG; RING_MUL_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* The left kernel of a form with the presentation is trivial when the left  *)
(* kernel of the pairing is.                                                 *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_FORM_NONDEGENERATE = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool) ef.
     prime p /\ abelian_group gr /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e a b IN ring_carrier(padic_integer_ring p)) /\
     (!x y i j.
        x IN group_carrier(FST(rational_tate_module gr p)) /\
        y IN group_carrier(FST(rational_tate_module gr p)) /\
        group_pow gr (x 0) (p EXP i) = group_id gr /\
        group_pow gr (y 0) (p EXP j) = group_id gr
        ==> ef x y IN ring_carrier(padic_number_field p) /\
            ring_mul (padic_number_field p) (ef x y)
             (ring_of_num (padic_number_field p) (p EXP (i + j))) =
            padic_integer_inclusion p
             (e (\n. group_pow gr (x n) (p EXP i))
                (\n. group_pow gr (y n) (p EXP j)))) /\
     (!a. a IN group_carrier(tate_module gr p) /\
          (!b. b IN group_carrier(tate_module gr p)
               ==> e a b = ring_0 (padic_integer_ring p))
          ==> a = group_id(tate_module gr p))
     ==> !x. x IN group_carrier(FST(rational_tate_module gr p)) /\
             (!y. y IN group_carrier(FST(rational_tate_module gr p))
                  ==> ef x y = ring_0 (padic_number_field p))
             ==> x = group_id(FST(rational_tate_module gr p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "pres")
     (LABEL_TAC "nd"))))) THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_INCLUSION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (LABEL_TAC "nz"))))) THEN
  X_GEN_TAC `x:num->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zero")) THEN
  MP_TAC(ISPECL [`gr:A group`; `p:num`; `x:num->A`]
    RATIONAL_TATE_MODULE_KILL_COMMON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cx") (X_CHOOSE_THEN `kt:num`
   (ASSUME_TAC o REWRITE_RULE[LE_REFL] o SPEC `kt:num`))) THEN
  SUBGOAL_THEN
   `(\n. group_pow gr ((x:num->A) n) (p EXP kt)) IN
    group_carrier(tate_module gr p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. group_pow gr ((x:num->A) n) (p EXP kt)) =
    group_id(tate_module gr p)`
  MP_TAC THENL
   [USE_THEN "nd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:num->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`gr:A group`; `p:num`; `b:num->A`]
      TATE_MODULE_IN_RATIONAL_TATE_MODULE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`gr:A group`; `p:num`; `b:num->A`]
      RATIONAL_TATE_MODULE_KILL_COMMON) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REMOVE_THEN "pres" (MP_TAC o SPECL
     [`x:num->A`; `b:num->A`; `kt:num`; `0`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_POW_ID]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_OF_NUM; EXP; GROUP_POW_1; ETA_AX] THEN
    DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    USE_THEN "hom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th; RING_0]) THEN
    CONJ_TAC THENL
     [USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  REWRITE_TAC[TATE_MODULE_MUL_ID; RATIONAL_TATE_MODULE_MUL_ID;
              FUN_EQ_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`gr:A group`; `p:num`; `x:num->A`; `kt:num`; `n:num`;
                 `kt:num`] RATIONAL_TATE_MODULE_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1));;

the_interface := mg_pair_tate_form_saved_interface;;
type_invention_error := mg_pair_tate_form_saved_tie;;
