(* ========================================================================= *)
(* Hecke characters and ray classes. For Langlands-Tunnell: the characters   *)
(* of the idele class group and their ray-class bookkeeping, in the          *)
(* conventions of the adele files, whose constants are cited and never       *)
(* restated.                                                                 *)
(*                                                                           *)
(* A Hecke character of a number field k is a function chi on the ideles    *)
(* unit_group(adele_ring k) into complex: a group homomorphism into C^x =   *)
(* unit_group complex_ring, 1 on principal_ideles k, continuous for         *)
(* idele_topology k (hecke_character).                                      *)
(* Unitary mu and nu give a unitary mu * inv nu whose local and arch         *)
(* values are the quotients, unramified where both are, with the             *)
(* differences of their tau and m types (UNITARY_HECKE_CHARACTER_MUL_INV).   *)
(* HECKE_CHARACTER_IDELE_CLASS is the quotient form: such chi are the       *)
(* continuous characters of the idele class group (the quotient group and   *)
(* quotient topology of TOPOLOGICAL_GROUP_IDELE_CLASS_GROUP). The other     *)
(* constants: unitary_hecke_character, finite_order_hecke_character,        *)
(* hecke_admits_modulus (through idele_adjuster), higher_units_at (from     *)
(* principal_units), hecke_local_character, hecke_unramified_at,            *)
(* local_character_conductor, uniformizer_idele (the uniformizer choice of  *)
(* hecke_generator), hecke_arch_character, narrow_ray_divisors (in          *)
(* divisor_group) and narrow_ray_class_group. Ray symbols are               *)
(* divisor_symbol.                                                          *)
(*                                                                           *)
(* Theorems: C^x has no small subgroups: a subgroup of C^x inside the open   *)
(* disc of radius 1 about 1 is trivial (COMPLEX_NO_SMALL_SUBGROUPS); the     *)
(* unfolded definition (HECKE_CHARACTER), the trivial character, products    *)
(* and inverses, the quotient form; finite order implies unitary; U_P^(n) is *)
(* a decreasing family of subgroups of K_P^x, with the valuation form of     *)
(* idele_adjuster for the P-component of a finite idele                      *)
(* (HIGHER_UNITS_AT_FINITE_ADELE_VALUATION); a point inserted into one       *)
(* factor of a restricted product depends continuously on it                 *)
(* (CONTINUOUS_MAP_RESTRICTED_PRODUCT_SINGLE), so K_P^x maps continuously    *)
(* into the ideles (LOCAL_IDELES_CONTINUOUS); every open neighbourhood of 1  *)
(* in the ideles contains a box: an open neighbourhood of 1 at the infinite  *)
(* places times the groups U_P^(n P), with n P = 0 for almost all P          *)
(* (IDELE_TOPOLOGY_NEIGHBOURHOOD); the local character is a character of     *)
(* K_P^x (HECKE_LOCAL_CHARACTER_HOMOMORPHISM), continuous when chi is        *)
(* (HECKE_LOCAL_CHARACTER_CONTINUOUS), and its value at the uniformizer; the *)
(* idele norm of uniformizer_idele k P is 1 / N(P)                           *)
(* (IDELE_NORM_UNIFORMIZER_IDELE); a modulus admitted by chi passes to       *)
(* nonzero multiples (HECKE_ADMITS_MODULUS_MONO); every continuous           *)
(* homomorphism chi from the ideles to C^x, of finite order or not and       *)
(* trivial on the principal ideles or not, admits a nonzero modulus          *)
(* (HECKE_CHARACTER_EXISTS_ADMITS_MODULUS), also one of the form (N) for a   *)
(* positive integer N (HECKE_CHARACTER_EXISTS_ADMITS_MODULUS_INTEGER), so    *)
(* every finite-order Hecke character admits one                             *)
(* (FINITE_ORDER_HECKE_CHARACTER_EXISTS_ADMITS_MODULUS); for a modulus m     *)
(* admitted by chi, the local character at P is 1 on the units that m fixes  *)
(* (HECKE_ADMITS_MODULUS_LOCAL), chi is unramified at every P that does not  *)
(* contain m (HECKE_ADMITS_MODULUS_UNRAMIFIED), so chi is ramified at        *)
(* finitely many P only (HECKE_CHARACTER_FINITELY_RAMIFIED); a unit idele is *)
(* its cut along a set F of primes (components 1 on F) times its F-part (1   *)
(* at infinity and off F), both unit ideles (UNIT_IDELES_OUTSIDE_SPLIT); chi *)
(* is 1 on a unit idele that is 1 at infinity and off a finite set of primes *)
(* where chi is unramified (HECKE_UNRAMIFIED_FINITE_SUPPORT); so a           *)
(* continuous chi that is unramified at every P outside a set S is 1 on      *)
(* every unit idele that is 1 at infinity and at every P in S (S need not be *)
(* finite; HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL); if a Hecke character *)
(* chi is unramified at every P but v and 1 on the units of the infinite     *)
(* adeles, its local character at v is 1 at -1                               *)
(* (HECKE_LOCAL_CHARACTER_NEG_ONE), and the conductor exponent c at P is at  *)
(* most the exponent of m at P and the local character is 1 on U_P^(c)       *)
(* (HECKE_ADMITS_MODULUS_CONDUCTOR); narrow ray divisors are prime to the    *)
(* modulus and form a normal subgroup of the divisors prime to it.           *)
(*                                                                           *)
(* A Hecke character chi whose local characters are 1 on all units of K_P    *)
(* at every nonzero prime P outside a finite set S is 1 on every unit        *)
(* idele (HECKE_CHARACTER_LOCAL_TRIVIAL_OUTSIDE_EQ_1):                       *)
(* chi is 1 on the unit ideles that are 1 at infinity and on S               *)
(* (HECKE_CHARACTER_TRIVIAL_OFF_PLACES) and, by density and continuity, on   *)
(* those that are 1 off S (HECKE_CHARACTER_PLACES_PART_TRIVIAL).             *)
(*                                                                           *)
(* Prescribed components and uniformizer powers: a unit idele can be         *)
(* prescribed at finitely many places (UNIT_IDELE_PRESCRIBED_AT_PLACES), and *)
(* on a unit idele of valuation 0 outside S UNION T a Hecke character        *)
(* unramified outside S is its value on the S-part times a product of        *)
(* powers of its values at uniformizer ideles over T                         *)
(* (HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS).                              *)
(*                                                                           *)
(* Unramified characters and -1: a continuous character chi of the ideles    *)
(* that is unramified at every nonzero prime is 1 on every unit idele z      *)
(* that is 1 at infinity and whose components z P and (z^-1) P lie in the    *)
(* completed O_P (HECKE_CHARACTER_EQ_ONE_OF_UNRAMIFIED_UNIT_IDELE);          *)
(* if a Hecke character chi is unramified outside a finite set S of nonzero  *)
(* primes and chi is (-1)^a at the idele (-1 at infinity, 1 at the finite    *)
(* primes), the product over S of its local characters at -1 is (-1)^a       *)
(* (HECKE_LOCAL_CHARACTER_PROD_NEG_ONE, for any number field).               *)
(*                                                                           *)
(* HIGHER_UNITS_AT_FINITE_ADELE_VALUATION, IDELE_TOPOLOGY_NEIGHBOURHOOD and  *)
(* COMPLEX_NO_SMALL_SUBGROUPS stay here (the closures of FLT/adeles.ml and   *)
(* FLT/ideles.ml lack the principal units, that of                           *)
(* Multivariate/complex_ring.ml lacks unit groups). The local-idele step     *)
(* inside the proof of HECKE_LOCAL_CHARACTER_HOMOMORPHISM repeats            *)
(* LOCAL_IDELES_UNIT and LOCAL_IDELES_HOMOMORPHISM                           *)
(* (FLT/idelic_compositum.ml, outside this closure). The proofs of           *)
(* UNIT_IDELES_OUTSIDE_SPLIT and HECKE_UNRAMIFIED_FINITE_SUPPORT inline      *)
(* ADELE_RING_MUL_COMPONENTS (FLT/idelic_compositum.ml) and                  *)
(* ADELE_RING_UNIT_SND (FLT/adelic_height.ml) by rewriting with adele_ring,  *)
(* PROD_RING and RING_UNIT_PROD_RING, and the F-part in                      *)
(* UNIT_IDELES_OUTSIDE_SPLIT extends LOCAL_IDELES_UNIT from one prime to a   *)
(* set of primes (all three outside this closure); lemma1, local to          *)
(* UNIT_IDELES_OUTSIDE_SPLIT, is an inline MESON step of                     *)
(* IDELE_ADJUSTER_EXISTS_CONTENT (FLT/idele_adjusters.ml); its lemma3 and    *)
(* the lemma_unit of HECKE_UNRAMIFIED_FINITE_SUPPORT and                     *)
(* HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL restate no theorem (they       *)
(* unfold finite_unit_ideles_outside and unit_ideles_outside). The b-unit    *)
(* step inside the proof of HECKE_LOCAL_CHARACTER_NEG_ONE repeats            *)
(* LOCAL_IDELES_UNIT (FLT/idelic_compositum.ml, outside this closure; see    *)
(* the comment before that theorem).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 49 theorems of this file are kept.  *)

needs "FLT/unit_ideles.ml";;
needs "FLT/idele_content.ml";;
needs "FLT/localfield_units.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 1. The definitions.                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* hecke_character k chi: a continuous character of the idele class group,  *)
(* as a function on the ideles that is 1 on the principal ideles.           *)
(* ------------------------------------------------------------------------- *)

let hecke_character = new_definition
 `hecke_character (k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) <=>
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        (!x. x IN principal_ideles k ==> chi x = Cx(&1)) /\
        continuous_map (idele_topology k,euclidean) chi`;;

let unitary_hecke_character = new_definition
 `unitary_hecke_character (k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) <=>
        hecke_character k chi /\
        !x. x IN group_carrier(unit_group(adele_ring k)) ==> norm(chi x) = &1`;;

let finite_order_hecke_character = new_definition
 `finite_order_hecke_character (k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) <=>
        hecke_character k chi /\
        ?n:num. ~(n = 0) /\
                !x. x IN group_carrier(unit_group(adele_ring k))
                    ==> chi x pow n = Cx(&1)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_admits_modulus k chi m: chi is 1 on the ideles with infinite part  *)
(* 1, unit components at every prime, and = 1 mod m at the primes           *)
(* containing m (idele_adjuster k m u 1; m = {0} gives exponent 0).         *)
(* ------------------------------------------------------------------------- *)

let hecke_admits_modulus = new_definition
 `hecke_admits_modulus (k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (m:A->bool) <=>
        !u. u IN unit_ideles_outside k {} /\
            FST u = ring_1(infinite_adele_ring k) /\
            idele_adjuster k m u (ring_1 k)
            ==> chi u = Cx(&1)`;;

(* ------------------------------------------------------------------------- *)
(* higher_units_at r P n: U_P^(n) in K_P, the image of principal_units      *)
(* of the completion O_P with its maximal ideal P O_P (the ideal of         *)
(* finite_adele_valuation); n = 0 gives the units of O_P.                   *)
(* ------------------------------------------------------------------------- *)

let higher_units_at = new_definition
 `higher_units_at (r:A ring) (P:A->bool) (n:num) =
        IMAGE (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a})
              (principal_units (adic_completion_ring r P)
                 (ideal_generated (adic_completion_ring r P)
                    (IMAGE (adic_completion_ring_map r P) P))
                 n)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_local_character k chi P: chi on K_P^x through the local idele      *)
(* with t at P and 1 elsewhere (the term of LOCAL_IDELES_UNIT,              *)
(* FLT/idelic_compositum.ml).                                               *)
(* ------------------------------------------------------------------------- *)

let hecke_local_character = new_definition
 `hecke_local_character (k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (P:A->bool) (t:(num->A->bool)#(num->A->bool)->bool) =
        chi(ring_1(infinite_adele_ring k),
            RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                             ~(Q = {ring_0 k})}
              (\Q. if Q = P then t
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q))))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_unramified_at k chi P: chi_P is 1 on O_P^x.                         *)
(* ------------------------------------------------------------------------- *)

let hecke_unramified_at = new_definition
 `hecke_unramified_at (k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (P:A->bool) <=>
        !t. t IN higher_units_at (ring_of_integers k) P 0
            ==> hecke_local_character k chi P t = Cx(&1)`;;

(* ------------------------------------------------------------------------- *)
(* local_character_conductor r P chi for a character of K_P^x: the least c   *)
(* with chi = 1 on U_P^(c).                                                  *)
(* ------------------------------------------------------------------------- *)

let local_character_conductor = new_definition
 `local_character_conductor (r:A ring) (P:A->bool)
    (chi:((num->A->bool)#(num->A->bool)->bool)->complex) =
        minimal c. !t. t IN higher_units_at r P c ==> chi t = Cx(&1)`;;

(* ------------------------------------------------------------------------- *)
(* uniformizer_idele k P: the local idele of the image in K_P of a chosen w  *)
(* in O_k of P-valuation 1 (the choice of hecke_generator).                  *)
(* ------------------------------------------------------------------------- *)

let uniformizer_idele = new_definition
 `uniformizer_idele (k:A ring) (P:A->bool) =
        (ring_1(infinite_adele_ring k),
         RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                          ~(Q = {ring_0 k})}
           (\Q. if Q = P
                then finite_adele_map (ring_of_integers k,k) I
                      (@w. w IN ring_carrier(ring_of_integers k) /\
                           ~(w = ring_0 k) /\
                           dedekind_valuation (ring_of_integers k,k) I P w =
                           &1) P
                else ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) Q))))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_arch_character k chi e z, at the place of a complex embedding       *)
(* e: chi of the idele with z at e, cnj z at the conjugate embedding and     *)
(* 1 elsewhere (for e real and z real, z at e alone). The sign of chi at     *)
(* a real e is hecke_arch_character k chi e (--Cx(&1)).                      *)
(* ------------------------------------------------------------------------- *)

let hecke_arch_character = new_definition
 `hecke_arch_character (k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (e:A->complex) (z:complex) =
        chi(RESTRICTION (complex_embeddings k)
              (\e'. if e' = e then z
                    else if e' = RESTRICTION (ring_carrier k) (cnj o e)
                    then cnj z else Cx(&1)),
            ring_1(finite_adele_ring(ring_of_integers k)))`;;

(* ------------------------------------------------------------------------- *)
(* Section 2. The multiplicative group C^x, products of continuous           *)
(* complex-valued maps, no small subgroups of C^x.                           *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_NO_SMALL_SUBGROUPS = prove
 (`!(h:complex->bool).
        h subgroup_of unit_group complex_ring /\
        (!z. z IN h ==> norm(z - Cx(&1)) < &1)
        ==> h = {Cx(&1)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP_COMPLEX_RING; SUBSET;
                              IN_ELIM_THM]) THEN
  SUBGOAL_THEN `!(z:complex) n. z IN h ==> z pow n IN h` ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN h ==> ~(&1 < norm z)` ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`norm(z:complex)`; `&2:real`] REAL_ARCH_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    SUBGOAL_THEN `norm((z:complex) pow n - Cx(&1)) < &1` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(z:complex) pow n`; `Cx(&1)`] NORM_TRIANGLE_SUB) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_NORM_POW; REAL_ABS_NUM] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN h ==> norm z = &1` ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&1 < norm(z:complex)) /\ ~(&1 < norm(inv z))` MP_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_INV] THEN
    SUBGOAL_THEN `&0 < norm(z:complex)` MP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
    SPEC_TAC(`norm(z:complex)`,`a:real`) THEN
    MESON_TAC[REAL_INV_1_LT; REAL_LT_TOTAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:complex. norm w = &1
                ==> norm(w pow 2 - Cx(&1)) pow 2 =
                    norm(w - Cx(&1)) pow 2 * (&4 - norm(w - Cx(&1)) pow 2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `\x:real. x pow 2`) THEN
    REWRITE_TAC[COMPLEX_SQNORM; COMPLEX_POW_2; RE_SUB; IM_SUB; RE_CX; IM_CX;
                complex_mul; RE; IM] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `z:complex` THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = Cx(&1)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j. &3 pow j * norm((z:complex) - Cx(&1)) pow 2 <=
        norm(z pow (2 EXP j) - Cx(&1)) pow 2`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[real_pow; EXP; COMPLEX_POW_1; REAL_MUL_LID; REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `2 EXP SUC j = 2 EXP j * 2` SUBST1_TAC THENL
     [REWRITE_TAC[EXP] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    SUBGOAL_THEN `((z:complex) pow (2 EXP j)) IN h` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(((z:complex) pow (2 EXP j)) pow 2 - Cx(&1)) pow 2 =
      norm(z pow (2 EXP j) - Cx(&1)) pow 2 *
      (&4 - norm(z pow (2 EXP j) - Cx(&1)) pow 2)`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `norm((z:complex) pow (2 EXP j) - Cx(&1)) < &1` ASSUME_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[real_pow; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!a e:real. a <= e /\ &0 <= e * (&1 - e) ==> &3 * a <= e * (&4 - e)`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_SUB_LE] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm((z:complex) - Cx(&1)) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_SUB_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&3:real`; `inv(norm((z:complex) - Cx(&1)) pow 2)`]
    REAL_ARCH_POW) THEN
  REWRITE_TAC[REAL_ARITH `&1 < (&3:real)`] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  SUBGOAL_THEN `norm((z:complex) pow (2 EXP j) - Cx(&1)) < &1` ASSUME_TAC
  THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `norm((z:complex) pow (2 EXP j) - Cx(&1))`]
    REAL_POW_1_LE) THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE] THEN
  MP_TAC(SPECL [`inv(norm((z:complex) - Cx(&1)) pow 2)`; `(&3:real) pow j`;
                `norm((z:complex) - Cx(&1)) pow 2`] REAL_LT_RMUL) THEN
  ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Section 3. Hecke characters: the unfolded definition, the group of        *)
(* Hecke characters, the idele class group form, finite order.               *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        hecke_character k chi <=>
        (!x. x IN group_carrier(unit_group(adele_ring k))
             ==> ~(chi x = Cx(&0))) /\
        (!x y. x IN group_carrier(unit_group(adele_ring k)) /\
               y IN group_carrier(unit_group(adele_ring k))
               ==> chi(ring_mul (adele_ring k) x y) = chi x * chi y) /\
        (!x. x IN principal_ideles k ==> chi x = Cx(&1)) /\
        continuous_map (idele_topology k,euclidean) chi`,
  REWRITE_TAC[hecke_character; GROUP_HOMOMORPHISM; UNIT_GROUP_COMPLEX_RING] THEN
  REWRITE_TAC[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; CONJ_ASSOC]);;

let HECKE_CHARACTER_TRIVIAL = prove
 (`!(k:A ring). hecke_character k (\x. Cx(&1))`,
  REWRITE_TAC[HECKE_CHARACTER; COMPLEX_MUL_LID; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV]);;

let HECKE_CHARACTER_MUL = prove
 (`!(k:A ring)
    (chi1:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) chi2.
        hecke_character k chi1 /\ hecke_character k chi2
        ==> hecke_character k (\x. chi1 x * chi2 x)`,
  REWRITE_TAC[HECKE_CHARACTER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_MUL_LID; CONTINUOUS_MAP_COMPLEX_MUL;
               COMPLEX_MUL_AC]);;

let HECKE_CHARACTER_INV = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        number_field k /\ hecke_character k chi
        ==> hecke_character k (\x. inv(chi x))`,
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_INV_EQ_0; COMPLEX_INV_MUL; COMPLEX_INV_1] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_INV THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM]);;

let FINITE_ORDER_HECKE_CHARACTER_UNITARY = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        finite_order_hecke_character k chi ==> unitary_hecke_character k chi`,
  REWRITE_TAC[finite_order_hecke_character; unitary_hecke_character] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:complex. z pow n = Cx(&1) ==> norm z = &1`
  MATCH_MP_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_1; REAL_ABS_NORM] THEN MESON_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 4. Local data: the groups U_P^(n) and their valuation form, K_P^x *)
(* in the ideles and the box neighbourhoods of 1, the local character and    *)
(* its continuity, the uniformizer value; moduli: existence, the local form, *)
(* unramified places, finite ramification, the conductor.                    *)
(* ------------------------------------------------------------------------- *)

let HIGHER_UNITS_AT_ANTIMONO = prove
 (`!(r:A ring) (P:A->bool) (m:num) (n:num).
        m <= n ==> higher_units_at r P n SUBSET higher_units_at r P m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[higher_units_at] THEN
  MATCH_MP_TAC IMAGE_SUBSET THEN MATCH_MP_TAC PRINCIPAL_UNITS_ANTIMONO THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED]);;

let HIGHER_UNITS_AT_SUBGROUP = prove
 (`!(r:A ring) (P:A->bool) (n:num).
        higher_units_at r P n subgroup_of
        unit_group(fraction_ring(adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[higher_units_at] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `unit_group(adic_completion_ring (r:A ring) (P:A->bool))` THEN
  REWRITE_TAC[PRINCIPAL_UNITS_SUBGROUP] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
  SIMP_TAC[RING_MONOMORPHISM_FRACTIONATE;
           RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let HIGHER_UNITS_AT_FINITE_ADELE_VALUATION = prove
 (`!(r:A ring) P n
    (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_unit (finite_adele_ring r) x
        ==> (x P IN higher_units_at r P 0 <=>
             finite_adele_valuation r P x = &0) /\
            (x P IN higher_units_at r P n <=>
             finite_adele_valuation r P x = &0 /\
             (x P = ring_1(fraction_ring(adic_completion_ring r P)) \/
              &n <= finite_adele_valuation r P
                     (ring_sub (finite_adele_ring r) x
                               (ring_1(finite_adele_ring r)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring r P))
              ((x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (finite_adele_ring r)
                (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; cartesian_product;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    ring_carrier(fraction_ring(adic_completion_ring r P)) /\
    ~(x P = ring_0(fraction_ring(adic_completion_ring r P)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_valuation r P x = &0 <=>
    (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    IMAGE (ring_fractionate (adic_completion_ring r P)
            {a | ring_regular (adic_completion_ring r P) a})
          {u | ring_unit (adic_completion_ring r P) u}`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_MONOMORPHISM_UNITS_IMAGE th)]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
      `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_UNIT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_valuation r P
     (ring_sub (finite_adele_ring r)
       (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
       (ring_1(finite_adele_ring r))) =
    dedekind_valuation
     (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
     (ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r P) a})
     (ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) P))
     (ring_sub (fraction_ring(adic_completion_ring r P)) (x P)
       (ring_1(fraction_ring(adic_completion_ring r P))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[finite_adele_valuation; FINITE_ADELE_RING_SUB;
                FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x P = ring_1(fraction_ring(adic_completion_ring r P)) \/
     &n <= dedekind_valuation
            (adic_completion_ring r P,
             fraction_ring(adic_completion_ring r P))
            (ring_fractionate (adic_completion_ring r P)
              {a | ring_regular (adic_completion_ring r P) a})
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) P))
            (ring_sub (fraction_ring(adic_completion_ring r P)) (x P)
              (ring_1(fraction_ring(adic_completion_ring r P))))) <=>
    ring_sub (fraction_ring(adic_completion_ring r P))
      ((x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)
      (ring_1(fraction_ring(adic_completion_ring r P))) IN
    IMAGE (ring_fractionate (adic_completion_ring r P)
            {a | ring_regular (adic_completion_ring r P) a})
          (ideal_pow (adic_completion_ring r P)
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) P)) n)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`adic_completion_ring (r:A ring) P`;
      `fraction_ring(adic_completion_ring (r:A ring) P)`;
      `ring_fractionate (adic_completion_ring r P)
         {a | ring_regular (adic_completion_ring (r:A ring) P) a}`;
      `ideal_generated (adic_completion_ring r P)
         (IMAGE (adic_completion_ring_map r P) (P:A->bool))`; `n:num`]
     DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[higher_units_at; PRINCIPAL_UNITS_0; UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[higher_units_at; principal_units; IN_IMAGE; IN_ELIM_THM] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:num->A->bool` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_sub (adic_completion_ring r P) (u:num->A->bool)
               (ring_1(adic_completion_ring r P))` THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_1];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:num->A->bool` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `c:num->A->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u:num->A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub (adic_completion_ring r P) (u:num->A->bool)
             (ring_1(adic_completion_ring r P)) = c`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_UNIT_IN_CARRIER] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET; SUBSET];
    ASM_SMT_TAC[]]);;

let CONTINUOUS_MAP_RESTRICTED_PRODUCT_SINGLE = prove
 (`!k (tops:K->A topology) u i (c:K->A).
        (!j. j IN k ==> open_in (tops j) (u j)) /\ i IN k /\
        (!j. j IN k /\ ~(j = i) ==> c j IN topspace(tops j)) /\
        FINITE {j | j IN k /\ ~(c j IN u j)}
        ==> continuous_map (tops i,restricted_product_topology k tops u)
                           (\x. RESTRICTION k (\j. if j = i then x else c j))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[continuous_map; TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(i:K) INSERT {j | j IN k /\ ~((c:K->A) j IN u j)}` THEN
      ASM_REWRITE_TAC[FINITE_INSERT; SUBSET; IN_ELIM_THM; IN_INSERT;
                      RESTRICTION] THEN
      X_GEN_TAC `j:K` THEN ASM_CASES_TAC `j:K = i` THEN
      ASM_CASES_TAC `(j:K) IN k` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `s:(K->A)->bool` THEN
  ASM_SIMP_TAC[OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION k (\j. if j = i then x else (c:K->A) j)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:K->A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(v:K->A->bool) i` THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [RESTRICTION_IN_CARTESIAN_PRODUCT]) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:K`) THEN
  ASM_CASES_TAC `j:K = i` THEN ASM_REWRITE_TAC[]);;

let LOCAL_IDELES_CONTINUOUS = prove
 (`!(k:A ring) P.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> continuous_map
             (subtopology
               (adic_completion_field_topology (ring_of_integers k) P)
               {x | ring_unit (fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P)) x},
              idele_topology k)
             (\c:(num->A->bool)#(num->A->bool)->bool.
                ring_1(infinite_adele_ring k),
                RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                 ~(Q = {ring_0 k})}
                 (\Q. if Q = P then c
                      else ring_1(fraction_ring(adic_completion_ring
                                                (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_INFINITE_IDELE_TOPOLOGY;
                IN_ELIM_THM; RING_UNIT_1];
    ALL_TAC] THEN
  REWRITE_TAC[finite_idele_topology] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_SINGLE THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_INTEGRAL_UNITS] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `Q:A->bool`]
      ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SIMP_TAC[topological_group; UNIT_GROUP; IN_ELIM_THM; RING_UNIT_1];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[FINITE_EMPTY] `(s:B->bool) = {} ==> FINITE s`) THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  X_GEN_TAC `Q:A->bool` THEN
  MP_TAC(ISPEC
   `subring_generated
     (fraction_ring (adic_completion_ring (ring_of_integers k) Q))
     (IMAGE
       (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
         {a | ring_regular (adic_completion_ring (ring_of_integers k) Q)
                a})
       (ring_carrier (adic_completion_ring (ring_of_integers k)
                       (Q:A->bool))))` RING_UNIT_1) THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN MESON_TAC[]);;

let IDELE_TOPOLOGY_NEIGHBOURHOOD = prove
 (`!(k:A ring)
    (v:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool).
        number_field k /\ open_in (idele_topology k) v /\
        ring_1(adele_ring k) IN v
        ==> ?(w:((A->complex)->complex)->bool) (n:(A->bool)->num).
              open_in (infinite_idele_topology k) w /\
              ring_1(infinite_adele_ring k) IN w /\
              FINITE {P | prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k}) /\ ~(n P = 0)} /\
              !x. x IN group_carrier(unit_group(adele_ring k)) /\
                  FST x IN w /\
                  (!P. prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k})
                       ==> SND x P IN
                           higher_units_at (ring_of_integers k) P (n P))
                  ==> x IN v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  UNDISCH_TAC
   `open_in (idele_topology k)
     (v:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` THEN
  REWRITE_TAC[idele_topology; OPEN_IN_PROD_TOPOLOGY_ALT] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_1(infinite_adele_ring(k:A ring))`;
    `ring_1(finite_adele_ring(ring_of_integers(k:A ring)))`]) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `ring_1(adele_ring k) IN
      (v:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` THEN
    REWRITE_TAC[adele_ring; PROD_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((A->complex)->complex)->bool`
   (X_CHOOSE_THEN
     `vf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
     STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC
   `open_in (finite_idele_topology (ring_of_integers k))
     (vf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` THEN
  REWRITE_TAC[finite_idele_topology] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
    OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_INTEGRAL_UNITS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_1(finite_adele_ring(ring_of_integers(k:A ring)))`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `bv:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!P. ?m. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            ==> !z. ring_unit (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) P)) z /\
                    ring_sub (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) P))
                      (ring_1(fraction_ring(adic_completion_ring
                                 (ring_of_integers k) P))) z IN
                    IMAGE (ring_fractionate
                             (adic_completion_ring (ring_of_integers k) P)
                             {a | ring_regular (adic_completion_ring
                                    (ring_of_integers k) P) a})
                          (ideal_pow (adic_completion_ring
                                        (ring_of_integers k) P)
                            (ideal_generated (adic_completion_ring
                                               (ring_of_integers k) P)
                              (IMAGE (adic_completion_ring_map
                                       (ring_of_integers k) P) P)) m)
                    ==> z IN (bv:(A->bool)->((num->A->bool)#(num->A->bool)
                                               ->bool)->bool) P`
  MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0(k:A ring)})` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `open_in (subtopology
               (adic_completion_field_topology (ring_of_integers k) P)
               {x | ring_unit (fraction_ring(adic_completion_ring
                                (ring_of_integers k) P)) x})
              ((bv:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P) /\
      ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)) IN
      bv P`
    MP_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o
          check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        UNDISCH_TAC
         `ring_1(finite_adele_ring(ring_of_integers k)) IN
          cartesian_product
           {P | prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0(k:A ring)})}
           (bv:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool)` THEN
        ASM_REWRITE_TAC[FINITE_ADELE_RING;
                         RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `w':((num->A->bool)#(num->A->bool)->bool)->bool`
        STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
       `w':((num->A->bool)#(num->A->bool)->bool)->bool`;
       `ring_1(fraction_ring(adic_completion_ring
                 (ring_of_integers(k:A ring)) P))`]
      ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
    DISCH_THEN(MP_TAC o SPEC `m:num`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_TAC THEN X_GEN_TAC `z:(num->A->bool)#(num->A->bool)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:(A->bool)->num` THEN DISCH_TAC THEN
  EXISTS_TAC `w:((A->complex)->complex)->bool` THEN
  EXISTS_TAC
   `\P:A->bool. if ~((bv:(A->bool)->((num->A->bool)#(num->A->bool)->bool)
                        ->bool) P =
                     {y | ring_unit
                           (subring_generated
                             (fraction_ring(adic_completion_ring
                                             (ring_of_integers k) P))
                             (IMAGE (ring_fractionate
                                       (adic_completion_ring
                                         (ring_of_integers k) P)
                                       {a | ring_regular
                                             (adic_completion_ring
                                               (ring_of_integers k) P) a})
                                    (ring_carrier(adic_completion_ring
                                                   (ring_of_integers k) P))))
                           y})
                then m P else 0` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET) o check (fun th -> is_comb(concl th) &&
         fst(dest_const(rator(concl th))) = "FINITE")) THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(A->complex)->complex`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    check (fun th -> can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "CROSS")) (concl th))) THEN
  ASM_REWRITE_TAC[IN_CROSS] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_unit (finite_adele_ring(ring_of_integers k))
                (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_SIMP_TAC[RING_UNIT_FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "higher_units_at")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "ring_sub")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `higher_units_at (ring_of_integers k) P (m P) subgroup_of
      unit_group(fraction_ring(adic_completion_ring
                                 (ring_of_integers(k:A ring)) P))`
    MP_TAC THENL [REWRITE_TAC[HIGHER_UNITS_AT_SUBGROUP]; ALL_TAC] THEN
    REWRITE_TAC[subgroup_of; SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(b:(A->bool)->(num->A->bool)#(num->A->bool)
                                ->bool) P` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
      higher_units_at (ring_of_integers k) P (m P)` THEN
    REWRITE_TAC[higher_units_at; principal_units; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num->A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_sub (adic_completion_ring (ring_of_integers k) P)
        (ring_1(adic_completion_ring (ring_of_integers k) P))
        (u:num->A->bool)` THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1; RING_UNIT_IN_CARRIER] THEN
    SUBGOAL_THEN
     `ring_sub (adic_completion_ring (ring_of_integers k) P)
        (ring_1(adic_completion_ring (ring_of_integers k) P))
        (u:num->A->bool) =
      ring_neg (adic_completion_ring (ring_of_integers k) P)
       (ring_sub (adic_completion_ring (ring_of_integers k) P) u
         (ring_1(adic_completion_ring (ring_of_integers k) P)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_NEG_SUB THEN
      ASM_SIMP_TAC[RING_1; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_UNITS_IMAGE o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC
     `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
      higher_units_at (ring_of_integers k) P 0` THEN
    REWRITE_TAC[higher_units_at; PRINCIPAL_UNITS_0; UNIT_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* For a number field k and a nonzero prime p of its ring of integers, let F *)
(* be the fraction field of the p-adic completion with its topology T. A     *)
(* function ph from F x F to the complex numbers that is locally constant    *)
(* (open preimages of all sets in T x T) and whose support has compact       *)
(* closure in T x T is invariant under ph(b,z) |-> ph(b t,z) for all t in    *)
(* some open subgroup u of the units of F (subspace topology). The subgroup  *)
(* is a group of higher units higher_units_at n, with n bounding the levels  *)
(* of a finite subcover of the closed support; outside the support both      *)
(* values are 0.                                                             *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_CHARACTER_HOMOMORPHISM = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        hecke_character k chi
        ==> group_homomorphism
             (unit_group(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P)),
              unit_group complex_ring)
             (hecke_local_character k chi P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke_local_character k chi P =
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) o
    (\c:(num->A->bool)#(num->A->bool)->bool.
       ring_1(infinite_adele_ring k),
       RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                        ~(Q = {ring_0 k})}
        (\Q. if Q = P then c
             else ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) Q))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_local_character]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[hecke_character]] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
    REWRITE_TAC[RING_UNIT_1; RING_UNIT_FINITE_ADELE_RING] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_UNIT_1];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC
       `subring_generated
         (fraction_ring (adic_completion_ring (ring_of_integers k) Q))
         (IMAGE
           (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) Q)
                    a})
           (ring_carrier (adic_completion_ring (ring_of_integers k)
                           (Q:A->bool))))` RING_UNIT_1) THEN
      REWRITE_TAC[SUBRING_GENERATED]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
    [`c:(num->A->bool)#(num->A->bool)->bool`;
     `d:(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[adele_ring; PROD_RING] THEN
  REWRITE_TAC[PAIR_EQ; FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; RESTRICTION; IN_ELIM_THM] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN REWRITE_TAC[RING_1]);;

let HECKE_LOCAL_CHARACTER_UNIFORMIZER = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P.
        chi(uniformizer_idele k P) =
        hecke_local_character k chi P
         (finite_adele_map (ring_of_integers k,k) I
           (@w. w IN ring_carrier(ring_of_integers k) /\
                ~(w = ring_0 k) /\
                dedekind_valuation (ring_of_integers k,k) I P w = &1) P)`,
  REWRITE_TAC[uniformizer_idele; hecke_local_character]);;

(* If chi is a group homomorphism on the ideles that is unramified at P,     *)
(* then on every unit t of the completion at P of valuation 1 the local      *)
(* character of chi at P takes the value chi(uniformizer_idele k P).         *)
let HECKE_LOCAL_CHARACTER_EQ_UNIFORMIZER_IDELE = prove
 (`!(k:A ring)
   (chi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
   P (t:(num->A->bool)#(num->A->bool)->bool).
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        hecke_unramified_at k chi P /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  t /\
        dedekind_valuation
         (adic_completion_ring (ring_of_integers k) P,
          fraction_ring(adic_completion_ring (ring_of_integers k) P))
         (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
           {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
         (ideal_generated (adic_completion_ring (ring_of_integers k) P)
           (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
         t = &1
        ==> hecke_local_character k chi P t = chi(uniformizer_idele k P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (unit_group(fraction_ring(adic_completion_ring (ring_of_integers k) P)),
      unit_group complex_ring)
     (hecke_local_character k
       (chi:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P)`
  ASSUME_TAC THENL
   [
    SUBGOAL_THEN
     `hecke_local_character k chi P =
      (chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) o
      (\c:(num->A->bool)#(num->A->bool)->bool.
         ring_1(infinite_adele_ring k),
         RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                          ~(Q = {ring_0 k})}
          (\Q. if Q = P then c
               else ring_1(fraction_ring(adic_completion_ring
                                         (ring_of_integers k) Q))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_local_character]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
      REWRITE_TAC[RING_UNIT_1; RING_UNIT_FINITE_ADELE_RING] THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
        X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_UNIT_1];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
        REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
        ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPEC
         `subring_generated
           (fraction_ring (adic_completion_ring (ring_of_integers k) Q))
           (IMAGE
             (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
               {a | ring_regular (adic_completion_ring (ring_of_integers k) Q)
                      a})
             (ring_carrier (adic_completion_ring (ring_of_integers k)
                             (Q:A->bool))))` RING_UNIT_1) THEN
        REWRITE_TAC[SUBRING_GENERATED]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
      [`c:(num->A->bool)#(num->A->bool)->bool`;
       `d:(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[adele_ring; PROD_RING] THEN
    REWRITE_TAC[PAIR_EQ; FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
       REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[HECKE_LOCAL_CHARACTER_UNIFORMIZER] THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
          dedekind_valuation (ring_of_integers k,k) I P w = &1`
  MP_TAC THENL
   [SUBGOAL_THEN `ring_ideal (ring_of_integers k) (P:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(t = ring_0(ring_of_integers(k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((t:A) IN ideal_pow (ring_of_integers k) P 2)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `t:A`] DEDEKIND_VALUATION_IMAGE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC IDEAL_VALUATION_UNIQUE THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
      REWRITE_TAC[ARITH_RULE `SUC 1 = 2`] THEN
      DISCH_THEN(MP_TAC o SPEC `t:A` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_SING; SING_SUBSET]];
    DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
  ABBREV_TAC
   `w = @w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
              dedekind_valuation (ring_of_integers k,k) I P w = &1` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET; RING_OF_INTEGERS;
                  IN_ELIM_THM];
    ALL_TAC] THEN
  ALL_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers k))
              (finite_adele_map (ring_of_integers k,k) I (w:A))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit k (w:A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    EXISTS_TAC
     `finite_adele_map (ring_of_integers k,k) I (ring_inv k (w:A))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `finite_adele_map (ring_of_integers k,k) I
        (ring_mul k (w:A) (ring_inv k w))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_INV];
      ASM_SIMP_TAC[RING_MUL_RINV] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
    ALL_TAC] THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `w:A`] FINITE_ADELE_VALUATION_MAP) THEN
  ASM_REWRITE_TAC[finite_adele_valuation] THEN
  SPEC_TAC(`finite_adele_map (ring_of_integers k,k) I (w:A) P`,
           `u:(num->A->bool)#(num->A->bool)->bool`) THEN
  X_GEN_TAC `u:(num->A->bool)#(num->A->bool)->bool` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k)
                                  (P:A->bool))) c
        ==> ring_unit (finite_adele_ring(ring_of_integers k))
             (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                               ~(Q = {ring_0 k})}
               (\Q. if Q = P then c
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_UNIT_1];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC
       `subring_generated
         (fraction_ring (adic_completion_ring (ring_of_integers k) Q))
         (IMAGE
           (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) Q)
                    a})
           (ring_carrier (adic_completion_ring (ring_of_integers k)
                           (Q:A->bool))))` RING_UNIT_1) THEN
      REWRITE_TAC[SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t IN ring_carrier(fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool))) /\
    u IN ring_carrier(fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool))) /\
    ~(t = ring_0(fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool)))) /\
    ~(u = ring_0(fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool)))) /\
    ring_unit (fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool)))
      (ring_div (fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool))) t u)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    ASM_SMT_TAC[ring_unit; FIELD_UNIT; field_of_fractions; RING_UNIT_MUL;
                  RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_local_character k
     (chi:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P
     (ring_div (fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool))) t u) =
           Cx(&1)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[hecke_unramified_at]) THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`;
      `RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                        ~(Q = {ring_0 k})}
        (\Q. if Q = P then ring_div (fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool))) t u
             else ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) Q)))`]
      HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; finite_adele_valuation] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring
         (ring_of_integers k) (P:A->bool)`; `fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool))`;
      `ring_fractionate (adic_completion_ring
         (ring_of_integers k) (P:A->bool))
        {a | ring_regular (adic_completion_ring
         (ring_of_integers k) (P:A->bool)) a}`;
      `ideal_generated (adic_completion_ring
         (ring_of_integers k) (P:A->bool))
        (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`;
      `t:(num->A->bool)#(num->A->bool)->bool`;
      `u:(num->A->bool)#(num->A->bool)->bool`] DEDEKIND_VALUATION_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t = ring_mul (fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool)))
      (ring_div (fraction_ring
         (adic_completion_ring (ring_of_integers k) (P:A->bool))) t u) u`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RID];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; UNIT_GROUP_COMPLEX_RING])
    THEN
  RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LID]);;

let IDELE_NORM_UNIFORMIZER_IDELE = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> idele_norm k (uniformizer_idele k P) =
            inv(&(ideal_norm (ring_of_integers k) P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `infinite_idele_norm (k:A ring) (ring_1(infinite_adele_ring k)) = &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_idele_norm; INFINITE_ADELE_RING] THEN
    MATCH_MP_TAC PRODUCT_EQ_1 THEN
    SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[uniformizer_idele; idele_norm] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
          dedekind_valuation (ring_of_integers k,k) I P w = &1`
  MP_TAC THENL
   [SUBGOAL_THEN `ring_ideal (ring_of_integers k) (P:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(t = ring_0(ring_of_integers(k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((t:A) IN ideal_pow (ring_of_integers k) P 2)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `t:A`] DEDEKIND_VALUATION_IMAGE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC IDEAL_VALUATION_UNIQUE THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
      REWRITE_TAC[ARITH_RULE `SUC 1 = 2`] THEN
      DISCH_THEN(MP_TAC o SPEC `t:A` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_SING; SING_SUBSET]];
    DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
  ABBREV_TAC
   `w = @w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
              dedekind_valuation (ring_of_integers k,k) I P w = &1` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET; RING_OF_INTEGERS;
                  IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_IDELE_NORM_UNIFORMIZER THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `finite_adele_valuation (ring_of_integers k) P
        (finite_adele_map (ring_of_integers k,k) I (w:A))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
      ASM_SIMP_TAC[FINITE_ADELE_VALUATION_MAP]];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `finite_adele_valuation (ring_of_integers k) Q
        (ring_1(finite_adele_ring(ring_of_integers(k:A ring))))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      MATCH_MP_TAC FINITE_ADELE_VALUATION_1 THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* norm_power_character k t: the character u |-> |u| cpow (ii *              *)
(* t) of the ideles, |u| = idele_norm k u.                                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_ADMITS_MODULUS_MONO = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) m m'.
        number_field k /\
        ring_ideal (ring_of_integers k) m /\
        ring_ideal (ring_of_integers k) m' /\ ~(m' = {ring_0 k}) /\
        m' SUBSET m /\ hecke_admits_modulus k chi m
        ==> hecke_admits_modulus k chi m'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_admits_modulus] THEN STRIP_TAC THEN
  X_GEN_TAC
   `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m:A->bool = {ring_0 k})` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(m':A->bool = {ring_0 k})` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SING_SUBSET] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `m':A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  UNDISCH_TAC `idele_adjuster k (m':A->bool) u (ring_1 k)` THEN
  REWRITE_TAC[idele_adjuster] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(INT_ARITH `a:int <= b ==> b <= x ==> a <= x`) THEN
  REWRITE_TAC[INT_OF_NUM_LE] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `m':A->bool`; `m:A->bool`]
    DEDEKIND_IDEAL_SUBSET_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_MESON_TAC[]);;

let HECKE_CHARACTER_EXISTS_ADMITS_MODULUS = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        continuous_map (idele_topology k,euclidean) chi
        ==> ?(m:A->bool). ring_ideal (ring_of_integers k) m /\
                          ~(m = {ring_0 k}) /\
                          hecke_admits_modulus k chi m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{x | x IN topspace(idele_topology k) /\
          (chi:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x
          IN ball(Cx(&1),&1)}`] IDELE_TOPOLOGY_NEIGHBOURHOOD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclidean:complex topology` THEN
      ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL];
      ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_IDELE_TOPOLOGY; RING_UNIT_1] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[UNIT_GROUP_COMPLEX_RING] THEN REWRITE_TAC[UNIT_GROUP] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CENTRE_IN_BALL; REAL_LT_01]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((A->complex)->complex)->bool`
   (X_CHOOSE_THEN `n:(A->bool)->num` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `bx = {x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool) |
          x IN group_carrier(unit_group(adele_ring k)) /\
          FST x = ring_1(infinite_adele_ring k) /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
              ==> SND x P IN higher_units_at (ring_of_integers k) P
                               ((n:(A->bool)->num) P)}` THEN
  SUBGOAL_THEN `bx subgroup_of unit_group(adele_ring(k:A ring))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_homomorphism (unit_group(adele_ring k),
                          unit_group(infinite_adele_ring(k:A ring))) FST`
    MP_TAC THENL
     [REWRITE_TAC[adele_ring] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_FST];
      REWRITE_TAC[group_homomorphism] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> group_homomorphism
               (unit_group(adele_ring k),
                unit_group(fraction_ring(adic_completion_ring
                             (ring_of_integers(k:A ring)) P)))
               (\x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
                   SND x P)`
    MP_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM] THEN
      REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING;
                  PROD_RING; RING_UNIT_FINITE_ADELE_RING; FINITE_ADELE_RING;
                  cartesian_product; IN_ELIM_THM; RESTRICTION] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[group_homomorphism] THEN DISCH_TAC] THEN
    MP_TAC(GEN `P:A->bool` (ISPECL
     [`ring_of_integers(k:A ring)`; `P:A->bool`; `(n:(A->bool)->num) P`]
     HIGHER_UNITS_AT_SUBGROUP)) THEN
    REWRITE_TAC[subgroup_of] THEN DISCH_TAC THEN
    EXPAND_TAC "bx" THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
    REWRITE_TAC[UNIT_GROUP; RING_INV_1] THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN bx
        ==> (chi:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
            u = Cx(&1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (chi:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
            bx = {Cx(&1)}`
    MP_TAC THENL
     [MATCH_MP_TAC COMPLEX_NO_SMALL_SUBGROUPS THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "bx" THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC
         `x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC
         `x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
        REWRITE_TAC[dist] THEN SIMP_TAC[]];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_SING] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m:A->bool. ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k}) /\
                !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                    ==> ideal_valuation (ring_of_integers k) P m =
                        (n:(A->bool)->num) P`
  STRIP_ASSUME_TAC THENL
   [ABBREV_TAC
     `e = \P:A->bool. if prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})
                      then (n:(A->bool)->num) P else 0` THEN
    SUBGOAL_THEN
     `monomial {P:A->bool | prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0 k})} (e:(A->bool)->num)`
    ASSUME_TAC THENL
     [REWRITE_TAC[monomial] THEN
      SUBGOAL_THEN
       `monomial_vars (e:(A->bool)->num) =
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~((n:(A->bool)->num) P = 0)}`
      SUBST1_TAC THENL
       [EXPAND_TAC "e" THEN
        REWRITE_TAC[monomial_vars; EXTENSION; IN_ELIM_THM] THEN
        X_GEN_TAC `P:A->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[];
        ASM_REWRITE_TAC[] THEN SET_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC
     `ideal_product (ring_of_integers k) (monomial_vars e)
        (\q:A->bool. ideal_pow (ring_of_integers(k:A ring)) q (e q))` THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT] THEN CONJ_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
      ASM_SIMP_TAC[REWRITE_RULE[RING_OF_INTEGERS]
         (ISPEC `ring_of_integers(k:A ring)` IDEAL_PRODUCT_EQ_ZERO);
        DEDEKIND_IMP_INTEGRAL_DOMAIN; RING_IDEAL_IDEAL_POW] THEN
      REWRITE_TAC[NOT_EXISTS_THM; monomial_vars; IN_ELIM_THM] THEN
      X_GEN_TAC `i:A->bool` THEN EXPAND_TAC "e" THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REWRITE_RULE[RING_OF_INTEGERS]
         (ISPEC `ring_of_integers(k:A ring)` IDEAL_POW_EQ_ZERO);
        DEDEKIND_IMP_INTEGRAL_DOMAIN; PRIME_IMP_RING_IDEAL];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `e:(A->bool)->num`;
                     `P:A->bool`] IDEAL_VALUATION_IDEAL_PRODUCT_MONOMIAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "e" THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[hecke_admits_modulus] THEN
  X_GEN_TAC
   `u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXPAND_TAC "bx" THEN REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(n:(A->bool)->num) P = 0` THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`;
                   `SND(u:((A->complex)->complex)#
                          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
      HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET P` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `m:A->bool`]
      IDEAL_VALUATION_EQ_0) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [idele_adjuster]) THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[IDELE_ADJUSTER_DIV_ONE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                 `(n:(A->bool)->num) P`;
                 `SND(u:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
    HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[]);;

let HECKE_ADMITS_MODULUS_LOCAL = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (m:A->bool) P t.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        hecke_admits_modulus k chi m /\
        t IN higher_units_at (ring_of_integers k) P 0 /\
        (m SUBSET P
         ==> t IN higher_units_at (ring_of_integers k) P
                   (if m = {ring_0 k} then 0
                    else ideal_valuation (ring_of_integers k) P m))
        ==> hecke_local_character k chi P t = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[hecke_local_character] THEN
  ABBREV_TAC
   `y = RESTRICTION {Q | prime_ideal (ring_of_integers(k:A ring)) Q /\
                         ~(Q = {ring_0 k})}
         (\Q. if Q = P then (t:(num->A->bool)#(num->A->bool)->bool)
              else ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) Q)))` THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q =
            if Q = P then t
            else ring_1(fraction_ring(adic_completion_ring
                                      (ring_of_integers k) Q))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (t:(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
      (ring_1(infinite_adele_ring k),
       (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] LOCAL_IDELES_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
    SUBGOAL_THEN
     `topspace(adic_completion_field_topology (ring_of_integers k) P) =
      ring_carrier(fraction_ring(adic_completion_ring
                     (ring_of_integers(k:A ring)) P))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
        ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[topological_ring];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_INTER;
                 IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:(num->A->bool)#(num->A->bool)->bool`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q IN
            higher_units_at (ring_of_integers k) Q 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `Q:A->bool`; `0`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    SIMP_TAC[subgroup_of; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers k))
              (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (adele_ring k)
        (ring_1(infinite_adele_ring k),
         (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
    SIMP_TAC[adele_ring; RING_UNIT_PROD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) Q
              (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `Q:A->bool`; `0`;
                   `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [hecke_admits_modulus]) THEN
  ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM; FINITE_UNIT_IDELES_OUTSIDE;
               NOT_IN_EMPTY] THEN
  REWRITE_TAC[idele_adjuster] THEN
  SIMP_TAC[IDELE_ADJUSTER_DIV_ONE; RING_1; ASSUME `number_field(k:A ring)`;
    ASSUME `ring_unit (adele_ring k)
             (ring_1(infinite_adele_ring k),
              (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_NONTRIVIAL];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `Q:A->bool = P` THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
       `if (m:A->bool) = {ring_0(k:A ring)} then 0
        else ideal_valuation (ring_of_integers k) P m`;
       `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[real_embeddings; IN_ELIM_THM; INFINITE_ADELE_RING;
                RESTRICTION] THEN
    SIMP_TAC[RE_CX; REAL_LT_01]]);;

let HECKE_ADMITS_MODULUS_UNRAMIFIED = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (m:A->bool) P.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        hecke_admits_modulus k chi m /\ ~(m SUBSET P)
        ==> hecke_unramified_at k chi P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_unramified_at] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_ADMITS_MODULUS_LOCAL THEN
  EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[]);;

let HECKE_CHARACTER_FINITELY_RAMIFIED = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        continuous_map (idele_topology k,euclidean) chi
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ~hecke_unramified_at k chi P}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
    HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(ideal_valuation (ring_of_integers k) P (m:A->bool) = 0)}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `m:A->bool`]
      IDEAL_VALUATION_FINITE_SUPPORT) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IDEAL_VALUATION_EQ_0; DEDEKIND_RING_OF_INTEGERS;
                 RING_OF_INTEGERS] THEN
    ASM_MESON_TAC[HECKE_ADMITS_MODULUS_UNRAMIFIED]]);;

let UNIT_IDELES_OUTSIDE_SPLIT = prove
 (`!(k:A ring) u F.
        number_field k /\ u IN unit_ideles_outside k {}
        ==> (FST u,
             RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k})}
              (\P. if P IN F
                   then ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) P))
                   else SND u P)) IN unit_ideles_outside k {} /\
            (ring_1(infinite_adele_ring k),
             RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k})}
              (\P. if P IN F then SND u P
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) P))))
            IN unit_ideles_outside k {} /\
            ring_mul (adele_ring k)
             (FST u,
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN F
                    then ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                    else SND u P))
             (ring_1(infinite_adele_ring k),
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN F then SND u P
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P)))) =
            u`,
  let lemma1 = prove
   (`!r (s:A->bool). ring_unit (subring_generated r s) (ring_1 r)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPEC `subring_generated r (s:A->bool)` RING_UNIT_1) THEN
    REWRITE_TAC[SUBRING_GENERATED]) in
  let lemma3 = prove
   (`!(r:A ring) S x.
        (ring_unit (finite_adele_ring r) x /\
         x IN finite_unit_ideles_outside r S <=>
         x IN finite_unit_ideles_outside r S) /\
        (!p. ring_unit (finite_adele_ring r) x /\
             x IN finite_unit_ideles_outside r S /\ p <=>
             x IN finite_unit_ideles_outside r S /\ p)`,
    REWRITE_TAC[finite_unit_ideles_outside; IN_ELIM_THM] THEN
    SMT_TAC[]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `a:(A->complex)->complex`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `fs:(A->bool)->bool`] THEN
  REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM; adele_ring;
              RING_UNIT_PROD_RING; PROD_RING; FST; SND; PAIR_EQ;
              RING_UNIT_1; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[lemma3] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER] THEN
  UNDISCH_TAC
   `b IN finite_unit_ideles_outside (ring_of_integers(k:A ring)) {}` THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS; FINITE_EMPTY;
               NOT_IN_EMPTY; RESTRICTION_IN_CARTESIAN_PRODUCT;
               FINITE_ADELE_RING] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THEN (TRY(GEN_REWRITE_TAC I [FUN_EQ_THM]) THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k})` THENL
   [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_UNIT_IN_CARRIER;
                 RING_UNIT_1; lemma1];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]));;

let HECKE_UNRAMIFIED_FINITE_SUPPORT = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    F w.
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        FINITE F /\
        (!P. P IN F
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 hecke_unramified_at k chi P) /\
        w IN unit_ideles_outside k {} /\
        FST w = ring_1(infinite_adele_ring k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN F)
             ==> SND w P =
                 ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)))
        ==> chi w = Cx(&1)`,
  let lemma_unit = prove
   (`!(k:A ring) x.
        x IN unit_ideles_outside k {} ==> ring_unit (adele_ring k) x`,
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] o
    REWRITE_RULE[group_homomorphism; UNIT_GROUP_COMPLEX_RING]) THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC
     [`a:(A->complex)->complex`;
      `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    ASM_REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM; adele_ring;
                    RING_UNIT_PROD_RING; RING_UNIT_FINITE_ADELE_RING;
                    IN_CARTESIAN_PRODUCT; EXTENSIONAL; SND] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:(A->complex)->complex,
       b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) =
      ring_1(adele_ring k)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING; PAIR_EQ] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Q:A->bool`; `s:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ih -> DISCH_THEN(fun th ->
    ASSUME_TAC(MP ih (CONJUNCT2 th)) THEN STRIP_ASSUME_TAC th)) THEN
  MAP_EVERY X_GEN_TAC
   [`a:(A->complex)->complex`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    finite_unit_ideles_outside (ring_of_integers k) {}`
  MP_TAC THENL
   [UNDISCH_TAC
     `(ring_1(infinite_adele_ring k),
       b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      unit_ideles_outside (k:A ring) {}` THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM; SND];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke_local_character k chi Q
     ((b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q) = Cx(&1)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[hecke_unramified_at]) THEN
    ASM_SIMP_TAC[HIGHER_UNITS_AT_FINITE_ADELE_VALUATION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(ring_1(infinite_adele_ring(k:A ring)),
      b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `{Q:A->bool}`] UNIT_IDELES_OUTSIDE_SPLIT) THEN
  ASM_SIMP_TAC[FST; SND; IN_SING] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[lemma_unit] THEN
  REWRITE_TAC[GSYM hecke_local_character] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    S u.
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        continuous_map (idele_topology k,euclidean) chi /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN S)
             ==> hecke_unramified_at k chi P) /\
        u IN unit_ideles_outside k {} /\
        FST u = ring_1(infinite_adele_ring k) /\
        (!P. P IN S /\ prime_ideal (ring_of_integers k) P /\
             ~(P = {ring_0 k})
             ==> SND u P =
                 ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)))
        ==> chi u = Cx(&1)`,
  let lemma_unit = prove
   (`!(k:A ring) x.
        x IN unit_ideles_outside k {} ==> ring_unit (adele_ring k) x`,
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `ss:(A->bool)->bool`; `a:(A->complex)->complex`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `a = ring_1(infinite_adele_ring(k:A ring))` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
    HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a' (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P.
        (a',y) IN unit_ideles_outside k {} /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) P y = &0`
  ASSUME_TAC THENL
   [REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM; SND] THEN
    ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE; NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?fs. FINITE fs /\
         (!P. P IN fs
              ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN ss)) /\
         (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              (m:A->bool) SUBSET P /\ ~(P IN ss)
              ==> P IN fs)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           (m:A->bool) SUBSET P /\ ~(P IN ss)}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(ideal_valuation (ring_of_integers k) P (m:A->bool) = 0)}` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `m:A->bool`]
        IDEAL_VALUATION_FINITE_SUPPORT) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[IDEAL_VALUATION_EQ_0; DEDEKIND_RING_OF_INTEGERS;
                   RING_OF_INTEGERS; SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(ring_1(infinite_adele_ring(k:A ring)),
      b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `fs:(A->bool)->bool`] UNIT_IDELES_OUTSIDE_SPLIT) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!x y. x IN unit_ideles_outside (k:A ring) {} /\
          y IN unit_ideles_outside k {} /\
          chi x = Cx(&1) /\ chi y = Cx(&1)
          ==> chi(ring_mul (adele_ring k) x y) = Cx(&1)`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
       (chi:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)` THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP_COMPLEX_RING] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[lemma_unit; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[hecke_admits_modulus]) THEN
    REWRITE_TAC[FST] THEN
    CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[idele_adjuster] THEN
    ASM_SIMP_TAC[IDELE_ADJUSTER_DIV_ONE; lemma_unit; RING_1] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_NONTRIVIAL];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      DISJ1_TAC THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[real_embeddings; IN_ELIM_THM; INFINITE_ADELE_RING;
                  RESTRICTION] THEN
      SIMP_TAC[RE_CX; REAL_LT_01]];
    MATCH_MP_TAC HECKE_UNRAMIFIED_FINITE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `fs:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[FST; SND] THEN CONJ_TAC THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* CONTINUOUS_MAP_PLACES_TO_IDELES: for a finite set S of nonzero primes,    *)
(* z |-> (FST z, SND z on S and 1 off S) is a continuous map from the        *)
(* units of K_inf x prod_{P in S} K_P (subtopology of the product            *)
(* topology) to the ideles. Its local lemma1 is the local lemma1 of          *)
(* UNIT_IDELES_OUTSIDE_SPLIT.                                                *)

let CONTINUOUS_MAP_PLACES_TO_IDELES = prove
 (`!(k:A ring) S.
     number_field k /\ FINITE S /\
     (!P. P IN S ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}))
     ==> continuous_map
          (subtopology
            (prod_topology (infinite_adele_topology k)
              (product_topology S
                (adic_completion_field_topology (ring_of_integers k))))
            {z | ring_unit (infinite_adele_ring k) (FST z) /\
                 !P. P IN S
                     ==> ring_unit (fraction_ring(adic_completion_ring
                                                   (ring_of_integers k) P))
                                   (SND z P)},
           idele_topology k)
          (\z. FST z,
               RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                                ~(P = {ring_0 k})}
                (\P. if P IN S then SND z P
                     else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))))`,
  let lemma1 = prove
   (`!r (s:A->bool). ring_unit (subring_generated r s) (ring_1 r)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPEC `subring_generated r (s:A->bool)` RING_UNIT_1) THEN
    REWRITE_TAC[SUBRING_GENERATED]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers(k:A ring)) P /\ ~(P = {ring_0 k})
        ==> topspace(subtopology
                      (adic_completion_field_topology (ring_of_integers k) P)
                      {x | ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) x}) =
            {x | ring_unit (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) x}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[topological_group; UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND;
              ETA_AX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_FST] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[finite_idele_topology] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_FULLTOPOLOGY THEN
  EXISTS_TAC
   `cartesian_product
     {P | prime_ideal (ring_of_integers(k:A ring)) P /\ ~(P = {ring_0 k})}
     (\P. if P IN (S:(A->bool)->bool)
          then {x | ring_unit (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) P)) x}
          else {y | ring_unit
                     (subring_generated
                       (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P))
                       (IMAGE (ring_fractionate
                                (adic_completion_ring (ring_of_integers k) P)
                                {a | ring_regular (adic_completion_ring
                                       (ring_of_integers k) P) a})
                              (ring_carrier(adic_completion_ring
                                             (ring_of_integers k) P))))
                     y})` THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
    SUBTOPOLOGY_RESTRICTED_PRODUCT_TOPOLOGY (rand(lhand w)))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `(P:A->bool) IN S` THEN ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[SUBSET_REFL];
        MATCH_MP_TAC OPEN_IN_SUBSET THEN
        ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS]];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [SUBSET] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
      ASM_CASES_TAC `(P:A->bool) IN S` THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[SUBSET_REFL]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; CONTINUOUS_MAP_COMPONENTWISE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
              IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(P:A->bool) IN S` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        SUBGOAL_THEN
         `(\z:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND z P) =
          (\y. y P) o SND`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC
         `product_topology S
           (adic_completion_field_topology (ring_of_integers(k:A ring)))` THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_SND; CONTINUOUS_MAP_PRODUCT_PROJECTION];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                    IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; IN_ELIM_THM; RING_UNIT_1] THEN
      DISJ2_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; EXTENSION; IN_INTER;
                      IN_ELIM_THM] THEN
      MESON_TAC[RING_UNIT_1]];
    GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(P:A->bool) IN S` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; lemma1]]);;

(* UNIT_IDELE_SPLIT_AT_PLACES: a unit idele u is the product of its cut      *)
(* along fs (components 1 on fs) and its fs-part (1 at infinity and off      *)
(* fs), both unit ideles. The ring_unit (adele_ring k) form of               *)
(* UNIT_IDELES_OUTSIDE_SPLIT (there u IN unit_ideles_outside k {}), proved   *)
(* directly; its local lemma1 is the local lemma1 of that theorem.           *)

let UNIT_IDELE_SPLIT_AT_PLACES = prove
 (`!(k:A ring) u fs.
        number_field k /\ ring_unit (adele_ring k) u
        ==> ring_unit (adele_ring k)
             (FST u,
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN fs
                    then ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                    else SND u P)) /\
            ring_unit (adele_ring k)
             (ring_1(infinite_adele_ring k),
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN fs then SND u P
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P)))) /\
            ring_mul (adele_ring k)
             (FST u,
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN fs
                    then ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                    else SND u P))
             (ring_1(infinite_adele_ring k),
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN fs then SND u P
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P)))) =
            u`,
  let lemma1 = prove
   (`!r (s:A->bool). ring_unit (subring_generated r s) (ring_1 r)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPEC `subring_generated r (s:A->bool)` RING_UNIT_1) THEN
    REWRITE_TAC[SUBRING_GENERATED]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `a:(A->complex)->complex`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `fs:(A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; PROD_RING; FST; SND; PAIR_EQ;
              RING_UNIT_1] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER] THEN
  UNDISCH_TAC
   `ring_unit (finite_adele_ring(ring_of_integers k))
      (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  ASM_REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING] THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
                  FINITE_ADELE_RING] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET) th)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; RESTRICTION] THEN
    X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k})` THEN
    ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN
    ASM_REWRITE_TAC[lemma1] THEN ASM_SMT_TAC[];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k})` THEN
    ASM_REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_UNIT_IN_CARRIER;
                   RING_UNIT_1];
      ASM_SMT_TAC[]];
    X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_UNIT_1]]);;

(* HECKE_CHARACTER_TRIVIAL_FINITE_SUPPORT: chi is 1 on a unit idele          *)
(* that is 1 at infinity and off a finite set fs of nonzero primes at        *)
(* each of which the local character of chi is 1 on all units of K_P         *)
(* (the route of HECKE_UNRAMIFIED_FINITE_SUPPORT, with all units of K_P      *)
(* for the higher units).                                                    *)

let HECKE_CHARACTER_TRIVIAL_FINITE_SUPPORT = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    fs w.
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        FINITE fs /\
        (!P. P IN fs
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 (!t. ring_unit (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P)) t
                      ==> hecke_local_character k chi P t = Cx(&1))) /\
        ring_unit (adele_ring k) w /\
        FST w = ring_1(infinite_adele_ring k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN fs)
             ==> SND w P =
                 ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)))
        ==> chi w = Cx(&1)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] o
    REWRITE_RULE[group_homomorphism; UNIT_GROUP_COMPLEX_RING]) THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC
     [`a:(A->complex)->complex`;
      `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; adele_ring;
                    RING_UNIT_PROD_RING; RING_UNIT_FINITE_ADELE_RING;
                    IN_CARTESIAN_PRODUCT; EXTENSIONAL; SND] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:(A->complex)->complex,
       b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) =
      ring_1(adele_ring k)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING; PAIR_EQ] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Q:A->bool`; `s:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ih -> DISCH_THEN(fun th ->
    ASSUME_TAC(MP ih (CONJUNCT2 th)) THEN STRIP_ASSUME_TAC th)) THEN
  MAP_EVERY X_GEN_TAC
   [`a:(A->complex)->complex`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `hecke_local_character k chi Q
     ((b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q) = Cx(&1)`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC
     `ring_unit (adele_ring k)
       (ring_1(infinite_adele_ring k),
        b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING;
                    RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                    IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(ring_1(infinite_adele_ring(k:A ring)),
      b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `{Q:A->bool}`] UNIT_IDELE_SPLIT_AT_PLACES) THEN
  ASM_SIMP_TAC[FST; SND; IN_SING] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM hecke_local_character] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* HECKE_CHARACTER_TRIVIAL_OFF_PLACES: a Hecke character whose local         *)
(* characters are 1 on all units of K_P at every nonzero prime P outside     *)
(* S is 1 on every unit idele that is 1 at infinity and on S (S need not     *)
(* be finite; the part off a finite set by                                   *)
(* HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL, the rest by                   *)
(* HECKE_CHARACTER_TRIVIAL_FINITE_SUPPORT). The local lemma_unram: if the    *)
(* local character at P is 1 on all units of K_P, chi is unramified at P.    *)
(* The local lemma0 is the first conjunct of RING_OF_INTEGERS and lemma1     *)
(* the local lemma1 of UNIT_IDELES_OUTSIDE_SPLIT.                            *)

let HECKE_CHARACTER_TRIVIAL_OFF_PLACES = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) S y.
     number_field k /\ hecke_character k chi /\
     (!P t. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN S) /\
            ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) t
            ==> hecke_local_character k chi P t = Cx(&1)) /\
     ring_unit (adele_ring k) y /\
     FST y = ring_1(infinite_adele_ring k) /\
     (!P. P IN S /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> SND y P = ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P)))
     ==> chi y = Cx(&1)`,
  let lemma_unram = prove
   (`!(k:A ring)
      (chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P.
       number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\
       (!t. ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) t
            ==> hecke_local_character k chi P t = Cx(&1))
       ==> hecke_unramified_at k chi P`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_unramified_at] THEN
    X_GEN_TAC `t:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]) in
  let lemma0 = prove
   (`!k:A ring. ring_0(ring_of_integers k) = ring_0 k`,
    REWRITE_TAC[RING_OF_INTEGERS])
  and lemma1 = prove
   (`!r (s:A->bool). ring_unit (subring_generated r s) (ring_1 r)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPEC `subring_generated r (s:A->bool)` RING_UNIT_1) THEN
    REWRITE_TAC[SUBRING_GENERATED]) in
  REWRITE_TAC[hecke_character; FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `S:(A->bool)->bool`; `a:(A->complex)->complex`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC
   (REWRITE_RULE[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]
     (REWRITE_RULE[group_homomorphism; UNIT_GROUP_COMPLEX_RING] th))) THEN
  REPEAT DISCH_TAC THEN
  UNDISCH_TAC `(a:(A->complex)->complex) = ring_1(infinite_adele_ring k)` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ASSUME
   `ring_unit (adele_ring k)
     (ring_1(infinite_adele_ring k),
      b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  REWRITE_TAC[lemma0; adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
              RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `fs = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN S) /\
              ~ring_unit
                (subring_generated
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  (IMAGE (ring_fractionate
                           (adic_completion_ring (ring_of_integers k) P)
                           {a | ring_regular
                                 (adic_completion_ring (ring_of_integers k) P)
                                 a})
                         (ring_carrier
                           (adic_completion_ring (ring_of_integers k) P))))
                ((b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)}` THEN
  SUBGOAL_THEN `FINITE (fs:(A->bool)->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET) th)) THEN
    EXPAND_TAC "fs" THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(ring_1(infinite_adele_ring(k:A ring)),
      b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `fs:(A->bool)->bool`] UNIT_IDELE_SPLIT_AT_PLACES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(MESON[COMPLEX_MUL_LID]
   `!x y:complex. x = Cx(&1) /\ y = Cx(&1) ==> x * y = Cx(&1)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `S:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC lemma_unram THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[SND] THEN
      ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS; FINITE_EMPTY;
                   NOT_IN_EMPTY; RESTRICTION_IN_CARTESIAN_PRODUCT; lemma0;
                   IN_ELIM_THM] THEN
      CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_UNIT_1; lemma1] THEN
      ASM_CASES_TAC `(P:A->bool) IN S` THEN ASM_SIMP_TAC[lemma1] THEN
      UNDISCH_TAC `~((P:A->bool) IN fs)` THEN EXPAND_TAC "fs" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC HECKE_CHARACTER_TRIVIAL_FINITE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `fs:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[FST; SND] THEN CONJ_TAC THEN X_GEN_TAC `P:A->bool` THENL
     [EXPAND_TAC "fs" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]]]);;

(* HECKE_CHARACTER_PRINCIPAL_PLACES_PART: under the hypotheses of            *)
(* HECKE_CHARACTER_TRIVIAL_OFF_PLACES, chi is 1 on the part at infinity      *)
(* and on S of the principal idele of each a in k whose infinite             *)
(* component is a unit (chi is 1 on the principal idele and on its part      *)
(* off S).                                                                   *)

let HECKE_CHARACTER_PRINCIPAL_PLACES_PART = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) S a.
     number_field k /\ hecke_character k chi /\
     (!P t. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN S) /\
            ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) t
            ==> hecke_local_character k chi P t = Cx(&1)) /\
     a IN ring_carrier k /\
     ring_unit (infinite_adele_ring k) (infinite_adele_map k a)
     ==> chi (FST(adele_map k a),
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if ~(P IN S)
                    then ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                    else SND(adele_map k a) P)) =
         Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
   (CONJUNCT2(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
  UNDISCH_TAC `hecke_character (k:A ring) chi` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(REWRITE_RULE[hecke_character] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o
    REWRITE_RULE[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] o
    REWRITE_RULE[group_homomorphism; UNIT_GROUP_COMPLEX_RING])
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(a = ring_0(k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_INFINITE_ADELE_MAP) THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ring_unit (infinite_adele_ring k)
        (infinite_adele_map k (ring_0(k:A ring)))` THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_1 k = ring_0(k:A ring)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_0; RING_1] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[field_of_fractions; field]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (a:A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map k (a:A))` ASSUME_TAC THENL
   [REWRITE_TAC[adele_map; adele_ring; RING_UNIT_PROD_RING] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `chi(adele_map k (a:A)) = Cx(&1)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `adele_map k (a:A)`; `{P:A->bool | ~(P IN S)}`]
    UNIT_IDELE_SPLIT_AT_PLACES) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
   `chi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
  SUBGOAL_THEN
   `chi(ring_1(infinite_adele_ring k),
        RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})}
         (\P. if ~(P IN S) then SND(adele_map k (a:A)) P
              else ring_1(fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)))) =
    Cx(&1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_CHARACTER_TRIVIAL_OFF_PLACES THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `S:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[FST; SND; RESTRICTION; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RID]);;

(* HECKE_CHARACTER_PLACES_PART_TRIVIAL: for a finite set S of nonzero        *)
(* primes and g a unit of K_inf x prod_{P in S} K_P, chi is 1 on the         *)
(* idele (FST g, SND g on S and 1 off S): the parts of principal ideles      *)
(* are dense there (DENSE_INFINITE_ADELES_PROD_COMPLETIONS_OPEN), chi is 1   *)
(* on them (HECKE_CHARACTER_PRINCIPAL_PLACES_PART) and chi composed with     *)
(* CONTINUOUS_MAP_PLACES_TO_IDELES is continuous. The local lemma_open: a    *)
(* box U x prod_{P in S} V P of open sets is open in prod_topology top1      *)
(* (product_topology S tops) for S finite.                                   *)

let HECKE_CHARACTER_PLACES_PART_TRIVIAL = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) S g.
     number_field k /\ hecke_character k chi /\ FINITE S /\
     (!P. P IN S
          ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
     (!P t. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN S) /\
            ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) t
            ==> hecke_local_character k chi P t = Cx(&1)) /\
     g IN topspace(prod_topology (infinite_adele_topology k)
                    (product_topology S
                      (adic_completion_field_topology
                        (ring_of_integers k)))) /\
     ring_unit (infinite_adele_ring k) (FST g) /\
     (!P. P IN S
          ==> ring_unit (fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P)) (SND g P))
     ==> chi (FST g,
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN S then SND g P
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P)))) =
         Cx(&1)`,
  let lemma_open = prove
   (`!(top1:A topology) (tops:K->B topology) S U V.
          open_in top1 U /\ FINITE S /\ (!P. P IN S ==> open_in (tops P) (V P))
          ==> open_in (prod_topology top1 (product_topology S tops))
               {z | z IN topspace(prod_topology top1
                                  (product_topology S tops)) /\
                    FST z IN U /\ !P. P IN S ==> SND z P IN V P}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{z | z IN topspace(prod_topology top1 (product_topology S tops)) /\
           FST z IN U /\ !P. P IN S ==> SND z P IN V P} =
      {z | z IN topspace(prod_topology (top1:A topology)
             (product_topology (S:K->bool) (tops:K->B topology))) /\
           FST z IN (U:A->bool)} INTER
      {z | z IN topspace(prod_topology (top1:A topology)
             (product_topology (S:K->bool) (tops:K->B topology))) /\
           SND z IN cartesian_product S (V:K->B->bool)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; FORALL_PAIR_THM;
                  TOPSPACE_PROD_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS;
                  cartesian_product; o_THM] THEN SMT_TAC[];
      MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THENL
       [EXISTS_TAC `top1:A topology` THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
        EXISTS_TAC `product_topology S (tops:K->B topology)` THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_SND; OPEN_IN_CARTESIAN_PRODUCT]]]) in
  MAP_EVERY X_GEN_TAC
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `S:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`x:(A->complex)->complex`;
    `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
   (CONJUNCT2(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
  SUBGOAL_THEN
   `continuous_map (idele_topology (k:A ring),euclidean)
     (chi:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `hecke_character (k:A ring) chi` THEN
    SIMP_TAC[hecke_character];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in (prod_topology (infinite_adele_topology (k:A ring))
              (product_topology S
                (adic_completion_field_topology (ring_of_integers k))))
     {z | z IN topspace(prod_topology (infinite_adele_topology k)
                         (product_topology S
                           (adic_completion_field_topology
                             (ring_of_integers k)))) /\
          ring_unit (infinite_adele_ring k) (FST z) /\
          !P. P IN S
              ==> ring_unit (fraction_ring(adic_completion_ring
                                            (ring_of_integers k) P))
                            (SND z P)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`infinite_adele_topology (k:A ring)`;
      `adic_completion_field_topology (ring_of_integers (k:A ring))`;
      `S:(A->bool)->bool`;
      `{z | ring_unit (infinite_adele_ring (k:A ring)) z}`;
      `\P. {x | ring_unit (fraction_ring(adic_completion_ring
                                (ring_of_integers (k:A ring)) P)) x}`]
     lemma_open) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[OPEN_IN_INFINITE_IDELES] THEN
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
        ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS];
      SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`]
    CONTINUOUS_MAP_PLACES_TO_IDELES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o
    MATCH_MP CONTINUOUS_MAP_COMPOSE o CONJ th)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP OPEN_IN_CONTINUOUS_MAP_PREIMAGE o C CONJ
    (prove(`open_in euclidean ((:complex) DIFF {Cx(&1)})`,
           REWRITE_TAC[GSYM OPEN_IN; GSYM closed; CLOSED_SING]))) THEN
  REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o GEN_REWRITE_RULE I [EXTENSION]))) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_INTER; IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY;
              o_THM; IN_DIFF; IN_UNIV; IN_SING; FST; SND] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `S:(A->bool)->bool`;
    `t INTER
     {z | z IN topspace(prod_topology (infinite_adele_topology k)
                         (product_topology S
                           (adic_completion_field_topology
                             (ring_of_integers (k:A ring))))) /\
          ring_unit (infinite_adele_ring k) (FST z) /\
          !P. P IN S
              ==> ring_unit (fraction_ring(adic_completion_ring
                                            (ring_of_integers k) P))
                            (SND z P)}`]
   DENSE_INFINITE_ADELES_PROD_COMPLETIONS_OPEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_INTER] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_ELIM_THM;
                EXISTS_PAIR_THM; FST; SND] THEN
    MAP_EVERY EXISTS_TAC
     [`x:(A->complex)->complex`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`x:(A->complex)->complex`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(FST(adele_map k (a:A)),
     RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
      (\P. if ~(P IN S)
           then ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) P))
           else SND(adele_map k a) P)) =
    (infinite_adele_map k a,
     RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
      (\P. if P IN S
           then RESTRICTION S
                 (\P. finite_adele_map (ring_of_integers k,k) I a P) P
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) P))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_map; PAIR_EQ; FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `P:A->bool` THEN ASM_CASES_TAC `(P:A->bool) IN S` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                 `S:(A->bool)->bool`; `a:A`]
    HECKE_CHARACTER_PRINCIPAL_PLACES_PART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`infinite_adele_map k (a:A)`;
    `RESTRICTION S
      (\P. finite_adele_map (ring_of_integers k,k) I (a:A) P)`]) THEN
  ASM_REWRITE_TAC[]);;

(* HECKE_CHARACTER_LOCAL_TRIVIAL_OUTSIDE_EQ_1: a Hecke character whose local *)
(* character at every nonzero prime P outside a finite set S is 1 on all     *)
(* units of K_P is 1 on every unit idele. Route: split x at S                *)
(* (UNIT_IDELE_SPLIT_AT_PLACES); its part off S by                           *)
(* HECKE_CHARACTER_TRIVIAL_OFF_PLACES, its part at infinity and on S by      *)
(* HECKE_CHARACTER_PLACES_PART_TRIVIAL.                                      *)

let HECKE_CHARACTER_LOCAL_TRIVIAL_OUTSIDE_EQ_1 = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) S.
     number_field k /\ hecke_character k chi /\ FINITE S /\
     (!P t. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN S) /\
            ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) t
            ==> hecke_local_character k chi P t = Cx(&1))
     ==> !x. ring_unit (adele_ring k) x ==> chi x = Cx(&1)`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `S:(A->bool)->bool`] THEN
  STRIP_TAC THEN
  X_GEN_TAC `x:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
   (CONJUNCT2(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
  SUBGOAL_THEN
   `?SS. FINITE SS /\
         (!P. P IN SS
              ==> prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 (k:A ring)})) /\
         (!P t. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ~(P IN SS) /\
                ring_unit (fraction_ring(adic_completion_ring
                                           (ring_of_integers k) P)) t
                ==> hecke_local_character k chi P t = Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `{P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 (k:A ring)})}` THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (infinite_adele_ring k) (FST x) /\
    !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})
        ==> ring_unit (fraction_ring(adic_completion_ring
                                      (ring_of_integers k) P)) (SND x P)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (adele_ring k) (x:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
    REWRITE_TAC[adele_ring] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[RING_UNIT_PROD_RING; RING_UNIT_FINITE_ADELE_RING;
                IN_CARTESIAN_PRODUCT; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN SS
        ==> SND x P IN topspace(adic_completion_field_topology
                                 (ring_of_integers k) P) /\
            ring_unit (fraction_ring(adic_completion_ring
                                      (ring_of_integers (k:A ring)) P))
                      (SND (x:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 (k:A ring)})` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; topological_ring] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                 `{P:A->bool | ~(P IN SS)}`] UNIT_IDELE_SPLIT_AT_PLACES) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `hecke_character (k:A ring) chi` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(REWRITE_RULE[hecke_character] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o
    REWRITE_RULE[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] o
    REWRITE_RULE[group_homomorphism; UNIT_GROUP_COMPLEX_RING])
   STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a = Cx(&1) /\ b = Cx(&1) ==> a * b = Cx(&1)`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                   `SS:(A->bool)->bool`;
                   `(FST(x:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)),
                     RESTRICTION SS (SND x))`]
      HECKE_CHARACTER_PLACES_PART_TRIVIAL) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS;
                   TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT;
                   RESTRICTION_IN_EXTENSIONAL; o_THM; RESTRICTION] THEN
      MP_TAC(ISPEC `k:A ring` TOPSPACE_INFINITE_IDELE_TOPOLOGY) THEN
      REWRITE_TAC[infinite_idele_topology; TOPSPACE_SUBTOPOLOGY] THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `FST(x:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`) THEN
      ASM_REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION] THEN
      X_GEN_TAC `P:A->bool` THEN ASM_CASES_TAC `(P:A->bool) IN SS` THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC HECKE_CHARACTER_TRIVIAL_OFF_PLACES THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `SS:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[FST; SND; RESTRICTION; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS: if chi is unramified at every  *)
(* nonzero prime outside a finite S, T is finite and disjoint from S and z   *)
(* is a unit idele of valuation 0 outside S UNION T, then chi z = chi(the    *)
(* S-part of z: z at infinity and on S, 1 elsewhere) * the product over P in *)
(* T of chi(uniformizer_idele k P) to the power v_P(z). Route: split z at    *)
(* the places off S (UNIT_IDELE_SPLIT_AT_PLACES) and induct on T (the local  *)
(* lemma_induct), one place by lemma_single; there the local character at an *)
(* unramified P is t |-> chi(uniformizer_idele k P)^(v_P t) (lemma_lc_zpow,  *)
(* from lemma_lc_hom, lemma_val0, lemma_unif, lemma_vhom and the generic     *)
(* lemma_zpow: a hom that is 1 on the kernel of a valuation v with v u = 1   *)
(* is t |-> f(u)^(v t)).                                                     *)
let HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS = prove
 (`!(k:A ring)
     (chi:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) S T z.
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        continuous_map (idele_topology k,euclidean) chi /\
        FINITE S /\ FINITE T /\ DISJOINT T S /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN S)
             ==> hecke_unramified_at k chi P) /\
        z IN unit_ideles_outside k (S UNION T)
        ==> chi z =
            chi (FST z,
                 RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                                  ~(P = {ring_0 k})}
                  (\P. if P IN S then SND z P
                       else ring_1(fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) P)))) *
            cproduct T
             (\P. group_zpow (unit_group complex_ring)
                    (chi(uniformizer_idele k P))
                    (finite_adele_valuation (ring_of_integers k) P (SND z)))`,
  let lemma_lc_hom = prove
   (`!(k:A ring)
      (chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P.
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          group_homomorphism
           (unit_group(adele_ring k),unit_group complex_ring)
                             chi
          ==> group_homomorphism
               (unit_group(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P)),
                unit_group complex_ring)
               (hecke_local_character k chi P)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `hecke_local_character k chi P =
        (chi:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) o
        (\c:(num->A->bool)#(num->A->bool)->bool.
           ring_1(infinite_adele_ring k),
           RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                            ~(Q = {ring_0 k})}
            (\Q. if Q = P then c
                 else ring_1(fraction_ring(adic_completion_ring
                                           (ring_of_integers k) Q))))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_local_character]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
        REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
        REWRITE_TAC[RING_UNIT_1; RING_UNIT_FINITE_ADELE_RING] THEN
        REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
         [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
          X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_UNIT_1];
          MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
          REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
          X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
          ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`] THEN
          STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPEC
           `subring_generated
             (fraction_ring (adic_completion_ring (ring_of_integers k) Q))
             (IMAGE
               (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
                 {a | ring_regular (adic_completion_ring (ring_of_integers k) Q)
                        a})
               (ring_carrier (adic_completion_ring (ring_of_integers k)
                               (Q:A->bool))))` RING_UNIT_1) THEN
          REWRITE_TAC[SUBRING_GENERATED]];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC
        [`c:(num->A->bool)#(num->A->bool)->bool`;
         `d:(num->A->bool)#(num->A->bool)->bool`] THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[adele_ring; PROD_RING] THEN
      REWRITE_TAC[PAIR_EQ; FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
         REWRITE_TAC[RING_1];
        ALL_TAC] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; RESTRICTION; IN_ELIM_THM] THEN
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN REWRITE_TAC[RING_1]
    ) in
  let lemma_val0 = prove
   (`!(k:A ring) P (y:(num->A->bool)#(num->A->bool)->bool).
          number_field k /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                    y /\
          dedekind_valuation
           (adic_completion_ring (ring_of_integers k) P,
            fraction_ring(adic_completion_ring (ring_of_integers k) P))
           (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
           (ideal_generated (adic_completion_ring (ring_of_integers k) P)
             (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
           y = &0
          ==> y IN higher_units_at (ring_of_integers k) P 0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k)
                                    (P:A->bool))) c
          ==> ring_unit (finite_adele_ring(ring_of_integers k))
               (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                 ~(Q = {ring_0 k})}
                 (\Q. if Q = P then c
                      else ring_1(fraction_ring(adic_completion_ring
                                                (ring_of_integers k) Q))))`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING] THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
        X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_UNIT_1];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
        REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
        ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPEC
         `subring_generated
           (fraction_ring (adic_completion_ring (ring_of_integers k) Q))
           (IMAGE
             (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
               {a | ring_regular (adic_completion_ring (ring_of_integers k) Q)
                      a})
             (ring_carrier (adic_completion_ring (ring_of_integers k)
                             (Q:A->bool))))` RING_UNIT_1) THEN
        REWRITE_TAC[SUBRING_GENERATED]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`;
      `RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                        ~(Q = {ring_0 k})}
        (\Q. if Q = (P:A->bool) then (y:(num->A->bool)#(num->A->bool)->bool)
             else ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) Q)))`]
      HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; finite_adele_valuation]) in
  let lemma_unif = prove
   (`!(k:A ring) P.
          number_field k /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P))
           (finite_adele_map (ring_of_integers k,k) I
             (@w. w IN ring_carrier(ring_of_integers k) /\
                  ~(w = ring_0 k) /\
                  dedekind_valuation (ring_of_integers k,k) I P w = &1) P)
              /\
          dedekind_valuation
           (adic_completion_ring (ring_of_integers k) P,
            fraction_ring(adic_completion_ring (ring_of_integers k) P))
           (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
           (ideal_generated (adic_completion_ring (ring_of_integers k) P)
             (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
           (finite_adele_map (ring_of_integers k,k) I
             (@w. w IN ring_carrier(ring_of_integers k) /\
                  ~(w = ring_0 k) /\
                  dedekind_valuation (ring_of_integers k,k) I P w = &1) P)
           = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P w = &1`
    MP_TAC THENL
     [SUBGOAL_THEN `ring_ideal (ring_of_integers k) (P:A->bool)` ASSUME_TAC
      THENL
       [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
        DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(t:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `~(t = ring_0(ring_of_integers(k:A ring)))` ASSUME_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~((t:A) IN ideal_pow (ring_of_integers k) P 2)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_POW];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                     `P:A->bool`; `t:A`] DEDEKIND_VALUATION_IMAGE) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_OF_NUM_EQ] THEN
      MATCH_MP_TAC IDEAL_VALUATION_UNIQUE THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
        REWRITE_TAC[ARITH_RULE `SUC 1 = 2`] THEN
        DISCH_THEN(MP_TAC o SPEC `t:A` o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_SING; SING_SUBSET]];
      DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
    ABBREV_TAC
     `w = @w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
                dedekind_valuation (ring_of_integers k,k) I P w = &1` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET; RING_OF_INTEGERS;
                    IN_ELIM_THM];
      ALL_TAC] THEN
    ALL_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers k))
                (finite_adele_map (ring_of_integers k,k) I (w:A))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit k (w:A)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
      REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      EXISTS_TAC
       `finite_adele_map (ring_of_integers k,k) I (ring_inv k (w:A))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `finite_adele_map (ring_of_integers k,k) I
          (ring_mul k (w:A) (ring_inv k w))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_INV];
        ASM_SIMP_TAC[RING_MUL_RINV] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `w:A`] FINITE_ADELE_VALUATION_MAP) THEN
    ASM_REWRITE_TAC[finite_adele_valuation] THEN
    MESON_TAC[]) in
  let lemma_vhom = prove
   (`!(k:A ring) P.
          number_field k /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> group_homomorphism
               (unit_group(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P)),
                integer_group)
               (dedekind_valuation
                 (adic_completion_ring (ring_of_integers k) P,
                  fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                   {a | ring_regular (adic_completion_ring
                                       (ring_of_integers k) P) a})
                 (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                   (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                          P)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; INTEGER_GROUP; SUBSET; IN_UNIV;
                UNIT_GROUP; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`x:(num->A->bool)#(num->A->bool)->bool`;
      `y:(num->A->bool)#(num->A->bool)->bool`] THEN
    STRIP_TAC THEN MATCH_MP_TAC DEDEKIND_VALUATION_MUL THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ring_unit; FIELD_UNIT; field_of_fractions]) in
  let lemma_zpow = prove
   (`!G H (f:A->B) (v:A->int) u t.
          group_homomorphism (G,H) f /\
          group_homomorphism (G,integer_group) v /\
          u IN group_carrier G /\ v u = &1 /\ t IN group_carrier G /\
          (!a. a IN group_carrier G /\ v a = &0 ==> f a = group_id H)
          ==> f t = group_zpow H (f u) (v t)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `H:B group`; `f:A->B`]
      GROUP_HOMOMORPHISM_ZPOW) THEN
    MP_TAC(ISPECL [`G:A group`; `integer_group`; `v:A->int`]
      GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_INTEGER_GROUP] THEN REPEAT DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; INTEGER_GROUP; SUBSET;
                                FORALL_IN_IMAGE; IN_UNIV]) THEN
    SUBGOAL_THEN
     `?a. a IN group_carrier G /\ (f:A->B) a = group_id H /\
          t = group_mul G a (group_zpow G u ((v:A->int) t))`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `group_mul G t (group_zpow G u (--((v:A->int) t)))` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW] THEN
        INT_ARITH_TAC;
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_ZPOW; GSYM GROUP_ZPOW_ADD;
                     INT_ADD_LINV; GROUP_ZPOW_0; GROUP_MUL_RID]];
      ALL_TAC] THEN
    UNDISCH_TAC `t = group_mul G a (group_zpow G u ((v:A->int) t))` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    ASM_SIMP_TAC[GROUP_ZPOW; GROUP_MUL_LID]) in
  let lemma_lc_zpow = prove
   (`!(k:A ring)
      (chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P t.
          number_field k /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                             chi /\
          hecke_unramified_at k chi P /\
          ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                    t
          ==> hecke_local_character k chi P t =
              group_zpow (unit_group complex_ring) (chi(uniformizer_idele k P))
               (dedekind_valuation
                 (adic_completion_ring (ring_of_integers k) P,
                  fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                   {a | ring_regular (adic_completion_ring
                                       (ring_of_integers k) P) a})
                 (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                   (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                          P))
                 t)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[HECKE_LOCAL_CHARACTER_UNIFORMIZER] THEN
    MATCH_MP_TAC lemma_zpow THEN
    EXISTS_TAC
     `unit_group(fraction_ring(adic_completion_ring (ring_of_integers k)
                                                    (P:A->bool)))` THEN
    ASM_SIMP_TAC[lemma_lc_hom; lemma_vhom; lemma_unif;
                 UNIT_GROUP; IN_ELIM_THM] THEN
    REWRITE_TAC[UNIT_GROUP_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[hecke_unramified_at]) THEN
    MATCH_MP_TAC lemma_val0 THEN ASM_REWRITE_TAC[]) in
  let lemma_single = prove
   (`!(k:A ring)
      (chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) S p0 w.
          number_field k /\
          group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                             chi /\
          (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S)
               ==> hecke_unramified_at k chi P) /\
          ~(p0 IN S) /\ ring_unit (adele_ring k) w
          ==> chi(ring_1(infinite_adele_ring k),
                  RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                                   ~(P = {ring_0 k})}
                   (\P. if P IN {p0} then SND w P
                        else ring_1(fraction_ring(adic_completion_ring
                                                  (ring_of_integers k) P)))) =
              group_zpow (unit_group complex_ring) (chi(uniformizer_idele k p0))
               (finite_adele_valuation (ring_of_integers k) p0 (SND w))`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC
     [`k:A ring`;
      `chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `S:(A->bool)->bool`; `p0:A->bool`; `a:(A->complex)->complex`;
      `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
    THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
       (ring_1(adele_ring k)) = Cx(&1) /\
      group_zpow (unit_group complex_ring) (Cx(&1)) =
      (\n:int. Cx(&1))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
                    GEN_REWRITE_RULE I [group_homomorphism]) THEN
        REWRITE_TAC[UNIT_GROUP; COMPLEX_RING_CLAUSES];
        REWRITE_TAC[FUN_EQ_THM] THEN
        REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 UNIT_GROUP_COMPLEX_RING));
                    GROUP_ZPOW_ID]];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) (p0:A->bool) /\ ~(p0 = {ring_0 k})`
    THENL
     [SUBGOAL_THEN
       `RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})}
         (\P. if P IN {p0:A->bool}
              then (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
              else ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P))) =
        RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})}
         (\Q. if Q = p0 then b p0
              else ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) Q)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[RESTRICTION_EXTENSION; IN_SING] THEN MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM hecke_local_character] THEN
      REWRITE_TAC[finite_adele_valuation] THEN
      MATCH_MP_TAC lemma_lc_zpow THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `ring_unit (adele_ring k) (a:(A->complex)->complex,b)` THEN
      REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
      ASM_REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                      IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      SUBGOAL_THEN
       `uniformizer_idele k (p0:A->bool) = ring_1(adele_ring k) /\
        (ring_1(infinite_adele_ring k),
         RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})}
          (\P. if P IN {p0:A->bool}
               then (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
               else ring_1(fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)))) =
        ring_1(adele_ring k)`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[uniformizer_idele; adele_ring; PROD_RING; PAIR_EQ;
                  FINITE_ADELE_RING] THEN
      ASM_REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM; IN_SING] THEN
      ASM_SMT_TAC[]]) in
  let lemma_induct = prove
   (`!(k:A ring)
      (chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) S ts.
          number_field k /\
          group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                             chi /\
          continuous_map (idele_topology k,euclidean) chi /\
          (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S)
               ==> hecke_unramified_at k chi P) /\
          FINITE ts
          ==> !w. DISJOINT ts S /\ w IN unit_ideles_outside k (S UNION ts) /\
                  FST w = ring_1(infinite_adele_ring k) /\
                  (!P. P IN S /\ prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k})
                       ==> SND w P =
                           ring_1(fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) P)))
                  ==> chi w =
                      cproduct ts
                       (\P. group_zpow (unit_group complex_ring)
                             (chi(uniformizer_idele k P))
                             (finite_adele_valuation (ring_of_integers k) P
                                                     (SND w)))`,
    let fav1 = prove
     (`!(k:A ring) P b.
          number_field k /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          b P = ring_1(fraction_ring(adic_completion_ring
                                      (ring_of_integers k) P))
          ==> finite_adele_valuation (ring_of_integers k) P b = &0`,
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[finite_adele_valuation] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] lemma_vhom) THEN
      ASM_REWRITE_TAC[group_homomorphism; UNIT_GROUP; INTEGER_GROUP] THEN
      SMT_TAC[]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `FINITE (ts:(A->bool)->bool)` THEN
    SPEC_TAC(`ts:(A->bool)->bool`,`ts:(A->bool)->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[CPRODUCT_CLAUSES; UNION_EMPTY] THEN
      X_GEN_TAC
       `w:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      STRIP_TAC THEN
      MATCH_MP_TAC HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `S:(A->bool)->bool`] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_unit (adele_ring k)
        (w:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC
      THENL [ASM_MESON_TAC[unit_ideles_outside; IN_ELIM_THM]; ALL_TAC] THEN
      UNDISCH_TAC
       `(w:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
        unit_ideles_outside k S` THEN
      ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; NOT_IN_EMPTY] THEN
      DISCH_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `(P:A->bool) IN S` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC fav1 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p0:A->bool`; `ts:(A->bool)->bool`] THEN
    REWRITE_TAC[DISJOINT_INSERT] THEN STRIP_TAC THEN
    X_GEN_TAC
     `w:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    SUBGOAL_THEN `ring_unit (adele_ring k)
      (w:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC
    THENL [ASM_MESON_TAC[unit_ideles_outside; IN_ELIM_THM]; ALL_TAC] THEN
    UNDISCH_TAC
     `(w:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      unit_ideles_outside k (S UNION (p0 INSERT ts))` THEN
    ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; IN_UNION; IN_INSERT; DE_MORGAN_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
       `w:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
       `{p0:A->bool}`] UNIT_IDELE_SPLIT_AT_PLACES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `w1:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool) =
      (FST w,
       RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})}
        (\P. if P IN {p0}
             then ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P))
             else SND w P))` THEN
    ABBREV_TAC
     `w2:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool) =
      (ring_1(infinite_adele_ring k),
       RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})}
        (\P. if P IN {p0}
             then SND(w:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P
             else ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P))))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      (w:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
      chi w1 * chi w2` SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> rand(concl th) =
          `w:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`)) THEN
      MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
                     `unit_group complex_ring`;
                     `chi:((A->complex)->complex)#
                          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                          ->complex`] GROUP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) w2 =
      group_zpow (unit_group complex_ring) (chi(uniformizer_idele k p0))
       (finite_adele_valuation (ring_of_integers k) p0
         (SND(w:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))))`
    SUBST1_TAC THENL
     [EXPAND_TAC "w2" THEN MATCH_MP_TAC lemma_single THEN
      EXISTS_TAC `S:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `w1:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; IN_UNION; DE_MORGAN_THM] THEN
      EXPAND_TAC "w1" THEN REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM; IN_SING] THEN CONJ_TAC THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [ASM_CASES_TAC `P:A->bool = p0` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC fav1 THEN
          ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
          REWRITE_TAC[finite_adele_valuation] THEN
          ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
          RULE_ASSUM_TAC(REWRITE_RULE[finite_adele_valuation]) THEN
          ASM_SMT_TAC[]];
        COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
    EXPAND_TAC "w1" THEN
      REWRITE_TAC[SND; RESTRICTION; IN_ELIM_THM; IN_SING] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_unit (adele_ring k)
      (w:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
    SUBST1_TAC(GSYM(ISPEC
     `w:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` PAIR)) THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; SND] THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                EXTENSIONAL; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring (ring_of_integers (k:A ring)))
        (SND(w:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`infinite_adele_ring (k:A ring)`;
        `finite_adele_ring (ring_of_integers (k:A ring))`;
        `FST(w:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
        `SND(w:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
       RING_UNIT_PROD_RING) THEN
      ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                EXTENSIONAL; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  MAP_EVERY X_GEN_TAC
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `S:(A->bool)->bool`; `TT:(A->bool)->bool`;
    `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring k)
    (z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC
  THENL [ASM_MESON_TAC[unit_ideles_outside; IN_ELIM_THM]; ALL_TAC] THEN
  UNDISCH_TAC
   `(z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
    unit_ideles_outside k (S UNION TT)` THEN
  ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; IN_UNION; DE_MORGAN_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
     `z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
     `{P:A->bool | ~(P IN S)}`] UNIT_IDELE_SPLIT_AT_PLACES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; COND_SWAP] THEN
  ABBREV_TAC
   `w1:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool) =
    (FST z,
     RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
      (\P. if P IN S then SND z P
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) P))))` THEN
  ABBREV_TAC
   `w2:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool) =
    (ring_1(infinite_adele_ring k),
     RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
      (\P. if P IN S
           then ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) P))
           else SND(z:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P))`
  THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
    chi w1 * chi w2` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      (fun th -> rand(concl th) =
        `z:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`)) THEN
    MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
                   `unit_group complex_ring`;
                   `chi:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                        ->complex`] GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `S:(A->bool)->bool`; `TT:(A->bool)->bool`] lemma_induct) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `w2:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; IN_UNION; DE_MORGAN_THM] THEN
    EXPAND_TAC "w2" THEN REWRITE_TAC[FST; SND] THEN
    REWRITE_TAC[finite_adele_valuation; RESTRICTION; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[finite_adele_valuation]) THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~((P:A->bool) IN S)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_DISJOINT]; ALL_TAC] THEN
  EXPAND_TAC "w2" THEN REWRITE_TAC[SND; RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_unit (adele_ring k)
    (z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
  REWRITE_TAC[adele_ring] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers (k:A ring)))
      (SND(z:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`;
      `finite_adele_ring (ring_of_integers (k:A ring))`;
      `FST(z:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
      `SND(z:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
     RING_UNIT_PROD_RING) THEN
    ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
              EXTENSIONAL; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let HECKE_ADMITS_MODULUS_CONDUCTOR = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (m:A->bool) P.
        number_field k /\
        ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        hecke_admits_modulus k chi m
        ==> (!t. t IN higher_units_at (ring_of_integers k) P
                       (ideal_valuation (ring_of_integers k) P m)
                 ==> hecke_local_character k chi P t = Cx(&1)) /\
            local_character_conductor (ring_of_integers k) P
             (hecke_local_character k chi P) <=
            ideal_valuation (ring_of_integers k) P m /\
            (!t. t IN higher_units_at (ring_of_integers k) P
                       (local_character_conductor (ring_of_integers k) P
                         (hecke_local_character k chi P))
                 ==> hecke_local_character k chi P t = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN higher_units_at (ring_of_integers k) P
               (ideal_valuation (ring_of_integers k) P m)
        ==> hecke_local_character k
             (chi:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
             P t = Cx(&1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_ADMITS_MODULUS_LOCAL THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`;
                   `ideal_valuation (ring_of_integers k) P (m:A->bool)`]
      HIGHER_UNITS_AT_ANTIMONO) THEN
    ASM_REWRITE_TAC[LE_0; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[local_character_conductor] THEN
  MP_TAC(ISPEC
   `\c. !t. t IN higher_units_at (ring_of_integers k) P c
            ==> hecke_local_character k
                 (chi:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                      complex)
                 P t = Cx(&1)` MINIMAL) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* chi unramified at P has conductor exponent 0 (chi = 1 on U_P^(0) and      *)
(* local_character_conductor = 0), then the exponent alone.                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_UNRAMIFIED_AT_CONDUCTOR_ZERO = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (P:A->bool).
        hecke_unramified_at k chi P
        ==> (!t. t IN higher_units_at (ring_of_integers k) P 0
                 ==> hecke_local_character k chi P t = Cx(&1)) /\
            local_character_conductor (ring_of_integers k) P
             (hecke_local_character k chi P) = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_unramified_at] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[local_character_conductor] THEN
  MP_TAC(ISPEC
   `\c. !t. t IN higher_units_at (ring_of_integers k) P c
            ==> hecke_local_character k
                 (chi:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                      complex)
                 P t = Cx(&1)` MINIMAL) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let LOCAL_CHARACTER_CONDUCTOR_EQ_ZERO_OF_HECKE_UNRAMIFIED = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (P:A->bool).
        hecke_unramified_at k chi P
        ==> local_character_conductor (ring_of_integers k) P
             (hecke_local_character k chi P) = 0`,
  SIMP_TAC[HECKE_UNRAMIFIED_AT_CONDUCTOR_ZERO]);;
