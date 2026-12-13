(* ========================================================================= *)
(* Kummer theory of the rational field in cocycle form: cocycles with values *)
(* in a group of prime order with the cyclotomic action.                     *)
(*                                                                           *)
(* k is an algebraic closure of the rational field (algebraically closed of  *)
(* characteristic 0, Galois over its prime field), G its Galois group, U a   *)
(* group of prime order q on which G acts through the cyclotomic character   *)
(* mod q (for q = 2: trivially), y a generator of U and z a primitive q-th   *)
(* root of unity of k. A cocycle c of G in U that is trivial on the          *)
(* pointwise stabilizer of a finite set is the Kummer cocycle of some b in   *)
(* k^x with b^q rational: c a = y^j and a b = z^j b                          *)
(* (KUMMER_RATIONAL_COCYCLE, from Hilbert's Theorem 90 in the form           *)
(* GALOIS_KUMMER_FINITE_LEVEL); it agrees with the coboundary of y^i exactly *)
(* at the a that fix b / z^i (KUMMER_RATIONAL_COCYCLE_COBOUNDARY_FIXES), it  *)
(* is trivial exactly at the a that fix b                                    *)
(* (KUMMER_RATIONAL_COCYCLE_TRIVIAL_FIXES), and it is a coboundary when b^q  *)
(* is the q-th power of a rational (KUMMER_RATIONAL_COCYCLE_COBOUNDARY): the *)
(* cocycles modulo coboundaries are classes of the nonzero rationals modulo  *)
(* q-th powers. If the inertia group of a place over a prime r fixes b, then *)
(* b^q is a unit of Z_(r) times the q-th power of a rational, in the wording *)
(* of valuation_lies_over (KUMMER_RATIONAL_INERTIA_FIXED_CLASS).             *)
(*                                                                           *)
(* A cocycle whose extension module U x Z/n is a flat Galois module over     *)
(* Z_(q) is trivial on the pointwise stabilizer of a finite set              *)
(* (KUMMER_RATIONAL_FLAT_COCYCLE_FINITE_LEVEL, by finflat.ml's               *)
(* FLAT_GALOIS_MODULE_FINITE_LEVEL), and for U of order q flatness at the    *)
(* modulus q^m gives flatness at the modulus q                               *)
(* (KUMMER_RATIONAL_FLAT_COCYCLES_MODULUS, the quotient by 0 x q Z/q^m).     *)
(* ========================================================================= *)

needs "FLT/mg_selmer_pair_flat.ml";;
needs "FLT/mg_kummer_rational_base.ml";;
needs "FLT/galrep.ml";;
needs "ANT/cyclotomic_character.ml";;

let mg_kummer_rational_cocycle_saved_interface = !the_interface;;
let mg_kummer_rational_cocycle_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A group of prime order q and a primitive q-th root of unity have the      *)
(* same arithmetic of exponents.                                             *)
(* ------------------------------------------------------------------------- *)

let PRIME_ORDER_GROUP_ELEMENT_POWERS = prove
 (`!(U:B group) q y x.
        prime q /\ FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        y IN group_carrier U /\ ~(y = group_id U) /\ x IN group_carrier U
        ==> ?j. j < q /\ x = group_pow U y j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_element_order U (y:B) = q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`U:B group`; `y:B`]
     (INST [`q:num`,`p:num`] GROUP_ELEMENT_ORDER_PRIME)) THEN
    ASM_REWRITE_TAC[HAS_SIZE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`U:B group`; `y:B`] CYCLIC_PRIME_ORDER_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`U:B group`; `y:B`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let KUMMER_EXPONENT_TRANSPORT = prove
 (`!(k:D ring) q (U:B group) y z i j.
        integral_domain k /\ prime q /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        y IN group_carrier U /\ ~(y = group_id U) /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k)
        ==> (group_pow U y i = group_pow U y j <=>
             ring_pow k z i = ring_pow k z j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order U (y:B) = q /\ ring_order k (z:D) = q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`U:B group`; `y:B`]
       (INST [`q:num`,`p:num`] GROUP_ELEMENT_ORDER_PRIME)) THEN
      ASM_REWRITE_TAC[HAS_SIZE];
      ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_EQ; RING_POW_EQ_GEN]);;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic character mod q as a number: the exponent by which an      *)
(* automorphism acts on the q-th roots of unity.                             *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_CHARACTER_NUM = prove
 (`!(k:D ring) q z a.
        integral_domain k /\ prime q /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k) /\
        ring_automorphism k a
        ==> ?N. cyclotomic_character k q a = &N /\
                !x. x IN ring_carrier k /\ ring_pow k x q = ring_1 k
                    ==> a x = ring_pow k x N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `a:D->D`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `num_of_int(cyclotomic_character (k:D ring) q a)` THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT]);;

let KUMMER_ROOT_POWERS = prove
 (`!(k:D ring) q z e.
        field k /\ prime q /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k)
        ==> ring_pow k z e IN ring_carrier k /\
            ring_pow k (ring_pow k z e) q = ring_1 k /\
            ~(ring_pow k z e = ring_0 k) /\
            ring_unit k (ring_pow k z e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:D ring) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_order k (z:D) = q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z:D = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k (ring_0 k:D) q = ring_1 k` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_pow k (z:D) e) q = ring_1 k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Kummer theory in cocycle form: a cocycle of finite level with values in   *)
(* U is the Kummer cocycle of some b with b^q rational.                      *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_COCYCLE = prove
 (`!(k:D ring) q (U:B group) act c s y z.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime q /\
        abelian_group_action
          (galois_group(subfield_generated k {},k) I) U act /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        (!a x. a IN group_carrier(galois_group(subfield_generated k {},k) I) /\
               x IN group_carrier U
               ==> act a x = group_zpow U x (cyclotomic_character k q a)) /\
        c IN group_action_cocycles
               (galois_group(subfield_generated k {},k) I) U act /\
        FINITE s /\
        (!a. a IN group_carrier(galois_group(subfield_generated k {},k) I) /\
             (!x. x IN s ==> a x = x)
             ==> c a = group_id U) /\
        y IN group_carrier U /\ ~(y = group_id U) /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k)
        ==> ?b. b IN ring_carrier k /\ ~(b = ring_0 k) /\
                ring_pow k b q IN ring_carrier(subfield_generated k {}) /\
                !a. a IN group_carrier
                          (galois_group(subfield_generated k {},k) I)
                    ==> ?j. j < q /\ c a = group_pow U y j /\
                            a b = ring_mul k (ring_pow k z j) b`,
  INTRO_TAC ("!k q U act c s y z; acf ch gal pr act fin card cyc coc " ^
             "fs lev yU yne zk zq zne") THEN
  SUBGOAL_THEN `field(k:D ring) /\ integral_domain k /\ ~(q = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN; PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_order k (z:D) = q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. group_pow U (y:B) i = group_pow U y j <=>
          ring_pow k (z:D) i = ring_pow k z j`
  (LABEL_TAC "T") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC KUMMER_EXPONENT_TRANSPORT THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "coc" (MP_TAC o REWRITE_RULE
   [group_action_cocycles; IN_ELIM_THM; PRODUCT_GROUP; IN_CARTESIAN_PRODUCT;
    CONJUNCT2 GALOIS_GROUP]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cU")) (LABEL_TAC "cmul")) THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)
        ==> ?j. j < q /\ (c:(D->D)->B) a = group_pow U y j`
  (LABEL_TAC "ex") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PRIME_ORDER_GROUP_ELEMENT_POWERS THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c' = \a:D->D. ring_pow k (z:D)
                   (@j. j < q /\ (c:(D->D)->B) a = group_pow U y j)` THEN
  SUBGOAL_THEN
   `!a e. a IN group_carrier
                 (galois_group(subfield_generated (k:D ring) {},k) I) /\
          (c:(D->D)->B) a = group_pow U y e
          ==> (c':(D->D)->D) a = ring_pow k z e`
  (LABEL_TAC "P") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "c'" THEN REWRITE_TAC[] THEN
    USE_THEN "ex" (MP_TAC o SPEC `a:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)
        ==> ?j. j < q /\ (c:(D->D)->B) a = group_pow U y j /\
                (c':(D->D)->D) a = ring_pow k z j`
  (LABEL_TAC "P0") THENL
   [X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
    USE_THEN "ex" (MP_TAC o SPEC `a:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "P" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:D->D`; `subfield_generated (k:D ring) {}`; `k:D ring`;
                 `q:num`; `c':(D->D)->D`; `s:D->bool`]
    GALOIS_KUMMER_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[IMAGE_I; I_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
      USE_THEN "P0" (MP_TAC o SPEC `a:D->D`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RING_POW; KUMMER_ROOT_POWERS];
      MAP_EVERY X_GEN_TAC [`a:D->D`; `a':D->D`] THEN STRIP_TAC THEN
      USE_THEN "P0" (MP_TAC o SPEC `a:D->D`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      USE_THEN "P0" (MP_TAC o SPEC `a':D->D`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `a:D->D`]
        CYCLOTOMIC_CHARACTER_NUM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_GALOIS_GROUP]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `N:num`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "chi"))) THEN
      SUBGOAL_THEN
       `(c:(D->D)->B) ((a:D->D) o (a':D->D)) =
        group_pow U y (j + j' * N)`
      ASSUME_TAC THENL
       [USE_THEN "cmul" (fun th -> ASM_SIMP_TAC[th]) THEN
        USE_THEN "cyc" (fun th ->
          ASM_SIMP_TAC[th; GROUP_POW; GROUP_NPOW; GROUP_POW_POW;
                       GROUP_POW_ADD]);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(c':(D->D)->D) ((a:D->D) o (a':D->D)) = ring_pow k z (j + j' * N)`
      SUBST1_TAC THENL
       [USE_THEN "P" MATCH_MP_TAC THEN ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(a:D->D) (ring_pow k z j') = ring_pow k (ring_pow k z j') N`
      SUBST1_TAC THENL
       [USE_THEN "chi" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_POW; KUMMER_ROOT_POWERS];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_POW; RING_POW_ADD];
      X_GEN_TAC `a:D->D` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(c':(D->D)->D) a = ring_pow k z 0`
       (fun th -> REWRITE_TAC[th; ring_pow]) THEN
      USE_THEN "P" MATCH_MP_TAC THEN ASM_REWRITE_TAC[group_pow] THEN
      USE_THEN "lev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:D` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
  USE_THEN "P0" (MP_TAC o SPEC `a:D->D`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer cocycle of b agrees with the coboundary of y^i at a exactly    *)
(* when a fixes b / z^i.                                                     *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_COCYCLE_COBOUNDARY_FIXES = prove
 (`!(k:D ring) q (U:B group) act c y z b i.
        field k /\ prime q /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        (!a x. a IN group_carrier(galois_group(subfield_generated k {},k) I) /\
               x IN group_carrier U
               ==> act a x = group_zpow U x (cyclotomic_character k q a)) /\
        y IN group_carrier U /\ ~(y = group_id U) /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        (!a. a IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> ?j. j < q /\ c a = group_pow U y j /\
                     a b = ring_mul k (ring_pow k z j) b)
        ==> !a. a IN group_carrier(galois_group(subfield_generated k {},k) I)
                ==> (c a = group_div U (act a (group_pow U y i))
                                       (group_pow U y i) <=>
                     a (ring_div k b (ring_pow k z i)) =
                     ring_div k b (ring_pow k z i))`,
  INTRO_TAC ("!k q U act c y z b i; fld pr fin card cyc yU yne zk zq zne " ^
             "bk bne kum; !a; aG") THEN
  SUBGOAL_THEN `integral_domain(k:D ring) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. group_pow U (y:B) i = group_pow U y j <=>
          ring_pow k (z:D) i = ring_pow k z j`
  (LABEL_TAC "T") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC KUMMER_EXPONENT_TRANSPORT THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism k (a:D->D) /\ ring_homomorphism(k,k) a`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "aG" MP_TAC THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `a:D->D`]
    CYCLOTOMIC_CHARACTER_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "chi"))) THEN
  MP_TAC(GEN `e:num` (ISPECL [`k:D ring`; `q:num`; `z:D`; `e:num`]
    KUMMER_ROOT_POWERS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "zu") THEN
  USE_THEN "kum" (MP_TAC o SPEC `a:D->D`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `act (a:D->D) (group_pow U (y:B) i) = group_pow U y (i * N)`
  SUBST1_TAC THENL
   [USE_THEN "cyc" (fun th ->
      ASM_SIMP_TAC[th; GROUP_POW; GROUP_NPOW; GROUP_POW_POW]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_pow U (y:B) j =
     group_div U (group_pow U y (i * N)) (group_pow U y i) <=>
     ring_mul k (ring_pow k (z:D) j) (ring_pow k z i) = ring_pow k z (i * N))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
    REMOVE_THEN "T" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[GROUP_POW_ADD] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G x u v:B.
        x IN group_carrier G /\ u IN group_carrier G /\ v IN group_carrier G
        ==> (x = group_div G u v <=> group_mul G x v = u)`) THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:D->D) (ring_div k b (ring_pow k z i)) =
    ring_mul k (ring_mul k (ring_pow k z j) b)
               (ring_inv k (ring_pow k z (i * N)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_INV th; RING_INV]) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "chi" (fun th -> ASM_SIMP_TAC[th; RING_POW_POW]);
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  USE_THEN "zu" (fun th ->
    MAP_EVERY (fun t -> STRIP_ASSUME_TAC(SPEC t th))
              [`i:num`; `j:num`; `i * N:num`]) THEN
  ABBREV_TAC `zi:D = ring_pow k z i` THEN
  ABBREV_TAC `zj:D = ring_pow k z j` THEN
  ABBREV_TAC `zn:D = ring_pow k z (i * N)` THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!k zj zi zn zni zii b:D.
          zj IN ring_carrier k /\ zi IN ring_carrier k /\
          zn IN ring_carrier k /\ zni IN ring_carrier k /\
          zii IN ring_carrier k /\ b IN ring_carrier k /\
          ring_mul k zn zni = ring_1 k /\ ring_mul k zi zii = ring_1 k /\
          ring_mul k zj zi = zn
          ==> ring_mul k (ring_mul k zj b) zni = ring_mul k b zii`) THEN
    MAP_EVERY EXISTS_TAC [`zi:D`; `zn:D`] THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RINV];
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:D ring`; `b:D`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `!k zj zi zn zni zii b:D.
          zj IN ring_carrier k /\ zi IN ring_carrier k /\
          zn IN ring_carrier k /\ zni IN ring_carrier k /\
          zii IN ring_carrier k /\ b IN ring_carrier k /\
          ring_mul k zn zni = ring_1 k /\ ring_mul k zi zii = ring_1 k /\
          ring_mul k (ring_mul k zj b) zni = ring_mul k b zii
          ==> ring_mul k b (ring_mul k zj zi) = ring_mul k b zn`) THEN
    MAP_EVERY EXISTS_TAC [`ring_inv k zn:D`; `ring_inv k zi:D`] THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer cocycle of b is a coboundary when b^q is the q-th power of a   *)
(* rational.                                                                 *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_COCYCLE_COBOUNDARY = prove
 (`!(k:D ring) q (U:B group) act c y z b t.
        field k /\ prime q /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        (!a x. a IN group_carrier(galois_group(subfield_generated k {},k) I) /\
               x IN group_carrier U
               ==> act a x = group_zpow U x (cyclotomic_character k q a)) /\
        c IN group_action_cocycles
               (galois_group(subfield_generated k {},k) I) U act /\
        y IN group_carrier U /\ ~(y = group_id U) /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        (!a. a IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> ?j. j < q /\ c a = group_pow U y j /\
                     a b = ring_mul k (ring_pow k z j) b) /\
        t IN ring_carrier(subfield_generated k {}) /\
        ring_pow k b q = ring_pow k t q
        ==> ?x. x IN group_carrier U /\
                c = group_action_coboundary
                      (galois_group(subfield_generated k {},k) I) U act x`,
  INTRO_TAC ("!k q U act c y z b t; fld pr fin card cyc coc yU yne zk zq " ^
             "zne bk bne kum tQ tq") THEN
  SUBGOAL_THEN `integral_domain(k:D ring) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:D) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_IMP_SUBRING_OF;
                  subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:D = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "tq" MP_TAC THEN
    ASM_SIMP_TAC[RING_POW_ZERO; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `z:D`; `q:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_div k b t:D` o
    GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  SUBGOAL_THEN
   `ring_div k b t:D IN ring_carrier k /\
    ring_pow k (ring_div k b t:D) q = ring_1 k`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SIMP_TAC[RING_DIV] THEN REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `i:num`] KUMMER_ROOT_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `group_pow U (y:B) i` THEN ASM_SIMP_TAC[GROUP_POW] THEN
  REWRITE_TAC[group_action_coboundary; RESTRICTION_UNIQUE_ALT] THEN
  CONJ_TAC THENL
   [USE_THEN "coc" MP_TAC THEN
    REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; PRODUCT_GROUP;
                IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `U:B group`; `act:(D->D)->B->B`;
                 `c:(D->D)->B`; `y:B`; `z:D`; `b:D`; `i:num`]
    KUMMER_RATIONAL_COCYCLE_COBOUNDARY_FIXES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:D->D`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ring_div k b (ring_pow k z i):D = t` SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC(RING_RULE
     `!k b t ti zi zii:D.
          b IN ring_carrier k /\ t IN ring_carrier k /\
          ti IN ring_carrier k /\ zi IN ring_carrier k /\
          zii IN ring_carrier k /\
          ring_mul k t ti = ring_1 k /\ ring_mul k zi zii = ring_1 k /\
          ring_mul k b ti = zi
          ==> ring_mul k b zii = t`) THEN
    MAP_EVERY EXISTS_TAC [`ring_inv k t:D`; `ring_pow k z i:D`] THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_MUL_RINV];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(a:D->D) IN
    group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)` THEN
  REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `t:D` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Cocycles with a flat extension module: finite level, and the passage from *)
(* the modulus q^m to the modulus q for U of order q.                        *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_FLAT_COCYCLE_FINITE_LEVEL = prove
 (`!(k:D ring) q (U:B group) act n c.
        field k /\ ring_char k = 0 /\ prime q /\ 2 <= n /\
        abelian_group_action
          (galois_group(subfield_generated k {},k) I) U act /\
        c IN group_action_cocycles
               (galois_group(subfield_generated k {},k) I) U act /\
        c IN selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\y. y)
               U act n
        ==> ?s. FINITE s /\ s SUBSET ring_carrier k /\
                !a. a IN group_carrier
                          (galois_group(subfield_generated k {},k) I) /\
                    (!x. x IN s ==> a x = x)
                    ==> c a = group_id U`,
  REWRITE_TAC[selmer_flat_cocycles; IN_ELIM_THM] THEN
  INTRO_TAC "!k q U act n c; fld ch pr n2 act coc flat" THEN
  MP_TAC(ISPECL
   [`subring_generated k (rat_localized_at k q):D ring`; `k:D ring`;
    `\y:D. y`; `prod_group (U:B group) (integer_mod_group n)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`]
   FLAT_GALOIS_MODULE_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
  ASM_SIMP_TAC[RAT_LOCALIZED_AT_GALOIS_GROUP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:D->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:D->D` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:(D->D)->B) a IN group_carrier U /\
    (act:(D->D)->B->B) a (group_id U) = group_id U`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "coc" MP_TAC THEN
      REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; PRODUCT_GROUP;
                  IN_CARTESIAN_PRODUCT] THEN
      ASM_SIMP_TAC[];
      USE_THEN "act" MP_TAC THEN
      REWRITE_TAC[abelian_group_action; group_homomorphism] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "fix" (MP_TAC o SPECL [`a:D->D`; `(group_id U:B,&1:int)`]) THEN
  ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS; GROUP_ID; cocycle_extension_action;
                  PAIR_EQ] THEN
  ASM_SIMP_TAC[INTEGER_MOD_GROUP; ARITH_RULE `2 <= n ==> 0 < n`; IN_ELIM_THM;
               INT_OF_NUM_LT; INT_POS; ARITH_RULE `2 <= n ==> 1 < n`;
               GROUP_ZPOW_1; GROUP_MUL_LID]);;

let KUMMER_RATIONAL_FLAT_COCYCLES_MODULUS = prove
 (`!(k:D ring) q (U:B group) act m c.
        field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime q /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\ ~(m = 0) /\
        c IN group_action_cocycles
               (galois_group(subfield_generated k {},k) I) U act /\
        c IN selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\y. y)
               U act (q EXP m)
        ==> c IN selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k q),k) (\y. y)
                   U act q`,
  REWRITE_TAC[selmer_flat_cocycles; IN_ELIM_THM] THEN
  INTRO_TAC "!k q U act m c; fld ch gal pr fin card m0 coc flat" THEN
  MP_TAC(SPEC `m:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m':num` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXP]) THEN
  ABBREV_TAC `N = q EXP m'` THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(N = 0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < q /\ 0 < q * N /\ q <= q * N` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LT_NZ; MULT_EQ_0] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `q = q * 1`] THEN
    ASM_SIMP_TAC[LE_MULT_LCANCEL; ARITH_RULE `~(N = 0) ==> 1 <= N`];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated k (rat_localized_at k q):D ring`; `k:D ring`;
    `\y:D. y`; `prod_group (U:B group) (integer_mod_group (q * N))`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`;
    `prod_group (U:B group) (integer_mod_group q)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`;
    `\(x:B,j:int). x,j rem &q`]
   FLAT_GALOIS_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:D ring`; `q:num`] RAT_LOCALIZED_AT_DVR) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:D ring`; `q:num`] RAT_LOCALIZED_AT_DESCENT) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM] THEN
    MATCH_MP_TAC(TAUT `(r ==> p) /\ q /\ r ==> (p /\ q) /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUBSET_REFL];
      REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; PAIR_EQ] THEN
      REWRITE_TAC[INTEGER_MOD_GROUP; GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL;
                  INT_ADD_REM];
      REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; EXISTS_PAIR_THM;
                  PROD_GROUP; IN_CROSS; PAIR_EQ] THEN
      ASM_SIMP_TAC[INTEGER_MOD_GROUP; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `j:int`] THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT];
        STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`x:B`; `j:int`] THEN
        ASM_SIMP_TAC[INT_REM_LT] THEN
        MATCH_MP_TAC INT_LTE_TRANS THEN EXISTS_TAC `&q:int` THEN
        ASM_REWRITE_TAC[INT_OF_NUM_LE]]];
    REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS;
                cocycle_extension_action; PAIR_EQ] THEN
    ASM_SIMP_TAC[RAT_LOCALIZED_AT_GALOIS_GROUP] THEN
    MAP_EVERY X_GEN_TAC [`a:D->D`; `x:B`; `j:int`] THEN STRIP_TAC THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`U:B group`; `(c:(D->D)->B) a`; `j:int`]
      GROUP_ZPOW_REM_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "coc" MP_TAC THEN
    REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; PRODUCT_GROUP;
                IN_CARTESIAN_PRODUCT] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer cocycle of b is trivial at a exactly when a fixes b; and the   *)
(* valuation criterion in the wording of valuation_lies_over.                *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_COCYCLE_TRIVIAL_FIXES = prove
 (`!(k:D ring) q (U:B group) c y z b.
        field k /\ prime q /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        y IN group_carrier U /\ ~(y = group_id U) /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        (!a. a IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> ?j. j < q /\ c a = group_pow U y j /\
                     a b = ring_mul k (ring_pow k z j) b)
        ==> !a. a IN group_carrier(galois_group(subfield_generated k {},k) I)
                ==> (c a = group_id U <=> a b = b)`,
  INTRO_TAC ("!k q U c y z b; fld pr fin card yU yne zk zq zne bk bne kum; " ^
             "!a; aG") THEN
  SUBGOAL_THEN `integral_domain(k:D ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  USE_THEN "kum" (MP_TAC o SPEC `a:D->D`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `U:B group`; `y:B`; `z:D`; `j:num`; `0`]
    KUMMER_EXPONENT_TRANSPORT) THEN
  ASM_REWRITE_TAC[group_pow; ring_pow] THEN DISCH_THEN SUBST1_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_LID];
    DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:D ring`; `b:D`] THEN
    ASM_SIMP_TAC[RING_POW; RING_1; RING_MUL_LID]]);;

let INERTIA_GROUP_IN_GALOIS_GROUP = prove
 (`!(h:A->B) k l b Q a.
        a IN group_carrier(inertia_group(k,l) h b Q)
        ==> a IN group_carrier(galois_group(k,l) h)`,
  REWRITE_TAC[inertia_group] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let KUMMER_RATIONAL_INERTIA_FIXED_CLASS = prove
 (`!(k:D ring) q r v mm b u.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime r /\ valuation_lies_over k (v,mm) r /\ ~(q = 0) /\
        b IN ring_carrier k /\
        u IN ring_carrier(subfield_generated k {}) /\ ~(u = ring_0 k) /\
        ring_pow k b q = u /\
        (!a. a IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> a b = b)
        ==> ?w c. ring_unit
                    (subring_generated k (rat_localized_at k r)) w /\
                  c IN ring_carrier(subfield_generated k {}) /\
                  u = ring_mul k w (ring_pow k c q)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `prime r` THEN ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (subring_generated k v) (ring_1 k:D)`
  ASSUME_TAC THENL
   [MESON_TAC[RING_UNIT_1; SUBRING_GENERATED]; ALL_TAC] THEN
  MATCH_MP_TAC QBAR_INERTIA_FIXED_ROOT_UNIT_CLASS THEN
  MAP_EVERY EXISTS_TAC [`v:D->bool`; `mm:D->bool`; `b:D`; `ring_1 k:D`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN
  ASM_MESON_TAC[SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_IMP_SUBRING_OF;
                subring_of; SUBSET]);;

the_interface := mg_kummer_rational_cocycle_saved_interface;;
type_invention_error := mg_kummer_rational_cocycle_saved_tie;;
