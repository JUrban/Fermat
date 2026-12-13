(* ========================================================================= *)
(* The l-adic cyclotomic character. For a prime l, Z_l is the ring of l-adic *)
(* integers padic_integer_ring l =                                           *)
(* adic_completion_ring integer_ring (ideal_generated integer_ring {&l})     *)
(* (FLT/localfield.ml), whose elements are the compatible families x n of    *)
(* cosets of (l^n) in Z (FLT/completion.ml), and padic_integer_map l is the  *)
(* embedding of Z. For a field k with elements of every order l^n, the       *)
(* l-adic cyclotomic character chi = ladic_cyclotomic_character k l is the   *)
(* family of the mod-l^n characters of FLT/cyclochar.ml:                     *)
(*                                                                           *)
(*   ladic_cyclotomic_character k l =                                        *)
(*     \f n. ring_coset integer_ring                                         *)
(*             (ideal_pow integer_ring                                       *)
(*               (ideal_generated integer_ring {&l}) n)                      *)
(*             (cyclotomic_character k (l EXP n) f)                          *)
(*                                                                           *)
(*   chi is a group homomorphism from every Galois group of k into the units *)
(*   of Z_l, continuous from the Krull topology to the l-adic topology, the  *)
(*   pointwise topology of the components (LADIC_CYCLOTOMIC_CHARACTER)       *)
(*   chi maps the Galois group of k over its prime subfield k0 onto the      *)
(*   units of Z_l when k is Galois over k0 of characteristic 0               *)
(*   (LADIC_CYCLOTOMIC_CHARACTER_EPIMORPHISM)                                *)
(*   at a valuation over a prime p <> l, chi(f) = padic_integer_map l (&p)   *)
(*   for every f with f(x) == x^p (mod m) on O_k, the Frobenius coset of     *)
(*   QBAR_FROBENIUS_COSET (LADIC_CYCLOTOMIC_CHARACTER_FROBENIUS)             *)
(*   for Q-bar (k algebraically closed, algebraic over k0, characteristic 0) *)
(*   chi is a continuous epimorphism and every valuation over p <> l has an  *)
(*   f IN D_V with chi(f) = padic_integer_map l (&p)                         *)
(*   (QBAR_LADIC_CYCLOTOMIC_CHARACTER)                                       *)
(*                                                                           *)
(* Routes: chi(f) lies in Z_l because chi_{l^(n+1)}(f) == chi_{l^n}(f)       *)
(* (mod l^n) (CYCLOTOMIC_CHARACTER_CONG: both give the action on z^l for z   *)
(* of order l^(n+1)). Products and the identity of Z_l are componentwise     *)
(* (INTEGER_ADIC_COMPLETION_RING_EXPLICIT), so chi(f o g) = chi(f) chi(g)    *)
(* follows from CYCLOTOMIC_CHARACTER_HOMOMORPHISM at each level, and         *)
(* chi(f) chi(inverse f) = chi(I) = 1 makes chi(f) a unit. Cosets of (l^n)   *)
(* are compared by INTEGER_RING_COSET_EQ. Continuity: a fibre of one         *)
(* component of chi is the preimage of a set of units under the continuous   *)
(* chi_{l^n} (CYCLOTOMIC_CHARACTER_CONTINUOUS_KRULL). The Frobenius value is *)
(* QBAR_CYCLOTOMIC_FROBENIUS at each level. Surjectivity: the image of the   *)
(* compact Galois group (PROFINITE_GALOIS_GROUP) is compact, so closed in    *)
(* the Hausdorff pointwise topology, and it is dense                         *)
(* (CLOSURE_OF_POINTWISE_TOPOLOGY): for a unit u of Z_l and N, the component *)
(* u N is the coset of a unit c mod l^N, some f has chi_{l^N}(f) = c         *)
(* (CYCLOTOMIC_CHARACTER_EPIMORPHISM), and elements of Z_l that agree at     *)
(* component N agree below it (INTEGER_ADIC_COMPLETION_COMPONENTS).          *)
(*                                                                           *)
(* Reference: Neukirch, Schmidt and Wingberg, Cohomology of Number Fields,   *)
(* Chap. VII, section 3, Definition (7.3.6), p. 397.                         *)
(*                                                                           *)
(* Uses: FLT/localfield.ml (padic_integer_ring and padic_integer_map;        *)
(* Z_l through FLT/completion.ml), then FLT/cyclochar.ml: localfield.ml's    *)
(* chain loads no Multivariate, while cyclochar.ml's does (through           *)
(* FLT/qbar.ml and FLT/infgalois.ml).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 9 theorems of this file are kept.    *)

needs "FLT/localfield.ml";;
needs "FLT/cyclochar.ml";;

(* ------------------------------------------------------------------------- *)
(* Integer adic completions and the compatibility of the mod-n characters.   *)
(* ------------------------------------------------------------------------- *)

let INTEGER_RING_IDEAL_POW = prove
 (`!(a:int) n.
        ideal_pow integer_ring (ideal_generated integer_ring {a}) n =
        ideal_generated integer_ring {a pow n}`,
  SIMP_TAC[IDEAL_POW_PRINCIPAL; INTEGER_RING; IN_UNIV; INTEGER_RING_POW]);;

let INTEGER_RING_COSET_EQ = prove
 (`!m a b:int.
        ring_coset integer_ring (ideal_generated integer_ring {m}) a =
        ring_coset integer_ring (ideal_generated integer_ring {m}) b <=>
        (a == b) (mod m)`,
  REPEAT GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ o lhand o snd) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTEGER_RING_IDEAL_GENERATED_SING; IN_ELIM_THM; ring_sub;
              INTEGER_RING] THEN
  CONV_TAC INTEGER_RULE);;

let INTEGER_ADIC_COMPLETION_RING_EXPLICIT = prove
 (`!a:int.
        ring_carrier(adic_completion_ring integer_ring
                      (ideal_generated integer_ring {a})) =
        {x | !n. x n IN
                 ring_carrier(quotient_ring integer_ring
                               (ideal_generated integer_ring {a pow n})) /\
                 x (SUC n) SUBSET x n} /\
        ring_1(adic_completion_ring integer_ring
                (ideal_generated integer_ring {a})) =
        (\n. ring_coset integer_ring (ideal_generated integer_ring {a pow n})
               (&1)) /\
        ring_mul(adic_completion_ring integer_ring
                  (ideal_generated integer_ring {a})) =
        (\x y n. ring_mul (quotient_ring integer_ring
                            (ideal_generated integer_ring {a pow n}))
                          (x n) (y n))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {a:int}`]
    ADIC_COMPLETION_RING) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; INTEGER_RING_IDEAL_POW] THEN
  SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED; INTEGER_RING]);;

let CYCLOTOMIC_CHARACTER_CONG = prove
 (`!(k:A ring) n d z f.
        integral_domain k /\ z IN ring_carrier k /\ ring_order k z = n /\
        ~(n = 0) /\ d divides n /\ ring_automorphism k f
        ==> (cyclotomic_character k n f == cyclotomic_character k d f)
            (mod &d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ABBREV_TAC `w = ring_pow k (z:A) q` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k /\ ring_order k w = d`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_POW; RING_ORDER_POW;
      NUMBER_RULE `(q:num) divides d * q`] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`] RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_pow k (w:A) (d * q) = ring_1 k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`; `w:A`; `f:A->A`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `w:A`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d * q:num`; `z:A`; `f:A->A`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `w:A`)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_POW_EQ_GEN] THEN
  MAP_EVERY UNDISCH_TAC
   [`cyclotomic_character (k:A ring) d f IN
     group_carrier(unit_group(integer_mod_ring d))`;
    `cyclotomic_character (k:A ring) (d * q) f IN
     group_carrier(unit_group(integer_mod_ring (d * q)))`] THEN
  ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; MULT_EQ_0; IN_IMAGE;
               IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; num_congruent] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The l-adic cyclotomic character.                                          *)
(* ------------------------------------------------------------------------- *)

let ladic_cyclotomic_character = new_definition
 `ladic_cyclotomic_character (k:A ring) l =
        \f n. ring_coset integer_ring
                (ideal_pow integer_ring (ideal_generated integer_ring {&l}) n)
                (cyclotomic_character k (l EXP n) f)`;;

let LADIC_CYCLOTOMIC_CHARACTER = prove
 (`!(h:B->A) k' (k:A ring) l.
        integral_domain k /\ prime l /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = l EXP n)
        ==> group_homomorphism
             (galois_group(k',k) h,unit_group(padic_integer_ring l))
             (ladic_cyclotomic_character k l) /\
            continuous_map
             (krull_topology(k',k) h,
              pointwise_topology
               (group_carrier(unit_group(padic_integer_ring l))))
             (ladic_cyclotomic_character k l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[padic_integer_ring; ladic_cyclotomic_character] THEN
  REWRITE_TAC[INTEGER_RING_IDEAL_POW] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `z:num->A` o REWRITE_RULE[SKOLEM_THM]) THEN
  SUBGOAL_THEN `!n. ~(l EXP n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  ABBREV_TAC `zp = adic_completion_ring integer_ring
                     (ideal_generated integer_ring {&l})` THEN
  ABBREV_TAC
   `chi = \f n. ring_coset integer_ring
                  (ideal_generated integer_ring {&l pow n})
                  (cyclotomic_character k (l EXP n) (f:A->A))` THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k',k) (h:B->A))
        ==> !n. cyclotomic_character k (l EXP n) f IN
                group_carrier(unit_group(integer_mod_ring (l EXP n)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l EXP n`; `(z:num->A) n`; `f:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f n. f IN group_carrier(galois_group(k',k) (h:B->A))
          ==> (cyclotomic_character k (l EXP SUC n) f ==
               cyclotomic_character k (l EXP n) f) (mod (&l pow n))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[INT_OF_NUM_POW] THEN
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_CONG THEN
    EXISTS_TAC `(z:num->A) (SUC n)` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REWRITE_TAC[EXP] THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g n. f IN group_carrier(galois_group(k',k) (h:B->A)) /\
            g IN group_carrier(galois_group(k',k) h)
            ==> cyclotomic_character k (l EXP n) (f o g) =
                (cyclotomic_character k (l EXP n) f *
                 cyclotomic_character k (l EXP n) g) rem &(l EXP n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:B->A`; `k':B ring`; `k:A ring`; `l EXP n`;
                   `(z:num->A) n`] CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:A->A`; `g:A->A`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP));
                    CONJUNCT2(CONJUNCT2(CONJUNCT2 UNIT_GROUP));
                    INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. cyclotomic_character k (l EXP n) (I:A->A) = &1 rem &(l EXP n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`h:B->A`; `k':B ring`; `k:A ring`; `l EXP n`;
                   `(z:num->A) n`] CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
                CONJUNCT1(CONJUNCT2 UNIT_GROUP); INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k',k) (h:B->A))
        ==> (chi:(A->A)->num->int->bool) f IN ring_carrier
          (zp:(num->int->bool)ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["zp"; "chi"] THEN
    REWRITE_TAC[INTEGER_ADIC_COMPLETION_RING_EXPLICIT; IN_ELIM_THM] THEN
    X_GEN_TAC `n:num` THEN CONJ_TAC THENL
     [SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
      REWRITE_TAC[IN_ELIM_THM; INTEGER_RING; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_coset; INTEGER_RING_IDEAL_GENERATED_SING; SUBSET;
                FORALL_IN_GSPEC; IN_ELIM_THM; INTEGER_RING] THEN
    X_GEN_TAC `x:int` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `cyclotomic_character k (l EXP SUC n) (f:A->A) -
      cyclotomic_character k (l EXP n) f + y` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:A->A`; `n:num`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(==):int->int->(int->int->bool)->bool`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&l pow SUC n divides (y:int)` THEN
    REWRITE_TAC[INT_POW] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. f IN group_carrier(galois_group(k',k) (h:B->A)) /\
          g IN group_carrier(galois_group(k',k) h)
          ==> (chi:(A->A)->num->int->bool)(f o g) = ring_mul
            (zp:(num->int->bool)ring) (chi f) (chi g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["zp"; "chi"] THEN
    REWRITE_TAC[INTEGER_ADIC_COMPLETION_RING_EXPLICIT] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    SIMP_TAC[QUOTIENT_RING_MUL; RING_IDEAL_IDEAL_GENERATED; INTEGER_RING;
             IN_UNIV] THEN
    ASM_SIMP_TAC[INTEGER_RING_COSET_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_POW; INT_REM_DIV] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(chi:(A->A)->num->int->bool) I = ring_1 (zp:(num->int->bool)ring)`
      ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["zp"; "chi"] THEN
    REWRITE_TAC[INTEGER_ADIC_COMPLETION_RING_EXPLICIT] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    ASM_REWRITE_TAC[INTEGER_RING_COSET_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_POW; INT_REM_DIV] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k',k) (h:B->A))
        ==> (chi:(A->A)->num->int->bool) f IN
          group_carrier(unit_group (zp:(num->int->bool)ring))`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit] THEN
    SUBGOAL_THEN
     `inverse(f:A->A) IN group_carrier(galois_group(k',k) (h:B->A))`
    ASSUME_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_INVERSE]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC
      `(chi:(A->A)->num->int->bool)(inverse(f:A->A))` THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:A->A`; `inverse(f:A->A)`] o check
      (fun th -> is_forall(concl th) &&
         can (find_term ((=) `(o):(A->A)->(A->A)->(A->A)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(f:A->A) o inverse f = I` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES_o];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP));
                 CONJUNCT2(CONJUNCT2(CONJUNCT2 UNIT_GROUP))];
    ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_MAP_POINTWISE_TOPOLOGY; krull_topology;
              TOPSPACE_POINTWISE_TOPOLOGY] THEN
  ASM_SIMP_TAC[] THEN MAP_EVERY X_GEN_TAC [`n:num`; `Y:int->bool`] THEN
  MP_TAC(ISPECL [`cyclotomic_character (k:A ring) (l EXP n)`;
                 `krull_topology(k',k) (h:B->A)`;
                 `discrete_topology(group_carrier(unit_group
                    (integer_mod_ring (l EXP n))))`;
                 `{c | c IN group_carrier(unit_group
                         (integer_mod_ring (l EXP n))) /\
                       ring_coset integer_ring
                        (ideal_generated integer_ring {&l pow n}) c = Y}`]
    OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[OPEN_IN_DISCRETE_TOPOLOGY; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[] THEN MATCH_MP_TAC CYCLOTOMIC_CHARACTER_CONTINUOUS_KRULL THEN
    EXISTS_TAC `(z:num->A) n` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY; IN_ELIM_THM] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:A->A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXPAND_TAC "chi" THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(f:A->A) IN group_carrier(galois_group(k',k) (h:B->A))` THEN
  ASM_SIMP_TAC[]);;

let LADIC_CYCLOTOMIC_CHARACTER_FROBENIUS = prove
 (`!(k:A ring) v m p l f.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ (!a. ring_of_int k a IN m <=> &p divides a) /\
        prime l /\ ~(p = l) /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = l EXP n) /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (f x) (ring_pow k x p) IN m)
        ==> ladic_cyclotomic_character k l f = padic_integer_map l (&p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `z:num->A` o REWRITE_RULE[SKOLEM_THM] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_order:(A)ring->A->num`)) (concl th))) THEN
  REWRITE_TAC[ladic_cyclotomic_character; padic_integer_map;
              adic_completion_ring_map] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[INTEGER_RING_IDEAL_POW; INTEGER_RING_COSET_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `l EXP n`;
                 `(z:num->A) n`; `f:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `(p:num) divides l` MP_TAC THENL
     [MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_REM_DIV] THEN CONV_TAC INTEGER_RULE);;
