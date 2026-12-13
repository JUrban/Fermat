(* ========================================================================= *)
(* The newform theory in the vocabulary of FLT (mf_newforms.ml and           *)
(* mf_newchar.ml with the files around them: forms as predicates on          *)
(* functions, matrices of type mat2, weights that are natural numbers) read  *)
(* off the library Modular/: the transports between the two vocabularies.    *)
(*                                                                           *)
(* The Petersson products. For cusp forms f and g of level N > 0 with the    *)
(* same character chi                                                        *)
(*   petersson0 N k f g = [SL2(Z) : Gamma0(N)] *                             *)
(*                        petersson_product_on (congruence_subgroup_1 N)     *)
(*                                             (&k) f g                      *)
(* (NFT_PETERSSON0_CHAR): FLT sums over the cosets of Gamma0(N), the         *)
(* library takes the mean over the cosets of Gamma1(N); the representatives  *)
(* g0rep N C of FLT are representatives in the library's sense               *)
(* (NFT_G0REP_REPRESENTATIVES), and a common multiplier of absolute value 1  *)
(* does not change a Petersson product                                       *)
(* (NFT_PETERSSON_PRODUCT_ON_MULTIPLIER).                                    *)
(*                                                                           *)
(* Old and new. For a Dirichlet character chi mod N                          *)
(*   f IN oldspace_char N k chi <=> f IN cusp_oldforms (&k) N /\             *)
(*                                  f IN cusp_forms_character (&k) N chi     *)
(* (NFT_OLDSPACE_CHAR), the same for newspace_char and cusp_newforms         *)
(* (NFT_NEWSPACE_CHAR), and for 1 <= k                                       *)
(*   normnew_char N k chi f <=> f IN hecke_newforms (&k) N /\                *)
(*                              f IN cusp_forms_character (&k) N chi         *)
(* (NFT_NORMNEW_CHAR). The forms on Gamma0(N) are the case of the principal  *)
(* character chi_0 N (NFT_OLDSPACE, NFT_NEWSPACE, NFT_NORMNEW,               *)
(* NFT_PETERSSON0_1). With these the theorems of the newform theory of       *)
(* FLT are those of the library (the first: NORMNEW_QCOEFF_UOP).             *)
(*                                                                           *)
(* The numeral priorities num, real, complex are pinned after the needs      *)
(* lines and the interface is restored at the end of the file.               *)
(* ========================================================================= *)
(* Pruned for this repository: 69 of the 77 theorems of this file are kept.  *)

needs "FLT/mf_newform_tools.ml";;
needs "Modular/newform_basis.ml";;
needs "FLT/mf_bridge_base.ml";;

let mf_newform_transport_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The cosets of Gamma0(N) and their representatives.                        *)
(* ------------------------------------------------------------------------- *)

let NFT_G0REP_COSET = prove
 (`!N C. C IN group_cosets modular_group (congruence_subgroup_0 N)
         ==> right_coset modular_group (congruence_subgroup_0 N)
                         ((g0rep N C)) =
             C`,
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[G0REP]);;

let NFT_G0REP_INJ = prove
 (`!N C D. C IN group_cosets modular_group (congruence_subgroup_0 N) /\
  D IN group_cosets modular_group (congruence_subgroup_0 N) /\
           (g0rep N C) = (g0rep N D)
           ==> C = D`,
  REWRITE_TAC[] THEN MESON_TAC[G0REP]);;

let NFT_G0REP_REPRESENTATIVES = prove
 (`!N. ~(N = 0)
       ==>
       FINITE(IMAGE (g0rep N)
              (group_cosets modular_group (congruence_subgroup_0 N))) /\
           IMAGE (g0rep N)
               (group_cosets modular_group (congruence_subgroup_0 N)) SUBSET
           group_carrier modular_group /\
           (!x. x IN group_carrier modular_group
                ==> ?!y. y IN IMAGE (g0rep N)
                                    (group_cosets modular_group
                                     (congruence_subgroup_0 N)) /\
                         x IN right_coset modular_group
                                (congruence_subgroup_0 N) y)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[G0REP];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`modular_group`; `congruence_subgroup_0 N`;
    `IMAGE (g0rep N)
        (group_cosets modular_group (congruence_subgroup_0 N))`]
   RIGHT_COSET_REPRESENTATIVES_ALT) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `A:mat2` THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_IN_IMAGE] THEN
    EXISTS_TAC `right_coset modular_group (congruence_subgroup_0 N) A` THEN
    ASM_SIMP_TAC[RIGHT_COSET_IN_GAMMA0_COSETS; NFT_G0REP_COSET] THEN
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SL2Z_GROUP];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `D:mat2->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NFT_G0REP_COSET]]);;

let NFT_GAMMA0_INDEX_NZ = prove
 (`!N. ~(N = 0)
  ==> ~(CARD (group_cosets modular_group (congruence_subgroup_0 N)) = 0)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CARD_EQ_0; FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; NOT_FORALL_THM] THEN
  EXISTS_TAC `right_coset modular_group (congruence_subgroup_0 N)
      (ring_matrix_1 integer_ring)` THEN
  SIMP_TAC[RIGHT_COSET_IN_GAMMA0_COSETS; MAT2_ID_IN_SL2Z]);;

(* ------------------------------------------------------------------------- *)
(* A common factor of absolute value 1 does not change a Petersson product.  *)
(* So for two functions that are invariant under a subgroup G' of G and      *)
(* have the same multiplier of absolute value 1 on G, the Petersson product  *)
(* on G' is the mean over any representatives of the cosets of G.            *)
(* ------------------------------------------------------------------------- *)

let NFT_PETERSSON_PRODUCT_UNIT = prove
 (`!k c u v u' v'.
        norm c = &1 /\
        (!z. z IN upper_halfplane ==> u' z = c * u z) /\
        (!z. z IN upper_halfplane ==> v' z = c * v z)
        ==> petersson_product k u' v' = petersson_product k u v`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `petersson_product k (\z. c * u z) (\z. c * v z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[petersson_product] THEN AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[CNJ_MUL] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `c * c' = Cx(&1) ==> (c * a) * (c' * b) * w = a * b * w`) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_CNJ; COMPLEX_POW_ONE]);;

let NFT_SLASH_MULTIPLIER = prove
 (`!k c f x y z.
        x IN group_carrier modular_group /\
        y IN group_carrier modular_group /\ z IN upper_halfplane /\
        (!w. w IN upper_halfplane ==> modular_slash k y f w = c * f w)
        ==> modular_slash k (group_mul modular_group y x) f z =
            c * modular_slash k x f z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULAR_SLASH_MUL_MODULAR] THEN
  TRANS_TAC EQ_TRANS `modular_slash k x (\w. c * f w) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[MODULAR_SLASH_CMUL]]);;

let NFT_PETERSSON_PRODUCT_ON_MULTIPLIER = prove
 (`!G G' k m r f1 f2.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ FINITE(group_cosets modular_group G') /\
        (!g z. g IN G' /\ z IN upper_halfplane
               ==> modular_slash k g f1 z = f1 z) /\
        (!g z. g IN G' /\ z IN upper_halfplane
               ==> modular_slash k g f2 z = f2 z) /\
        (!g. g IN G ==> norm(m g:complex) = &1) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f1 z = m g * f1 z) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f2 z = m g * f2 z) /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x)
        ==> petersson_product_on G' k f1 f2 =
            inv(Cx(&(CARD r))) *
            vsum r (\x. petersson_product k (modular_slash k x f1)
                                            (modular_slash k x f2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (G:int^2^2->bool)`;
    `G':int^2^2->bool`] RIGHT_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
               RIGHT_COSET_SUBGROUP_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(s:int^2^2->bool = {})` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `group_id modular_group` o
      check (free_in `s:int^2^2->bool` o concl) o
      check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_SUBGROUP_ID];
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:int^2^2->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`modular_group`; `G:int^2^2->bool`; `G':int^2^2->bool`;
      `s:int^2^2->bool`; `r:int^2^2->bool`]
     RIGHT_COSET_REPRESENTATIVES_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM o CONJUNCT2))) THEN
    MP_TAC(ISPECL
     [`modular_group`; `G':int^2^2->bool`;
      `{group_mul modular_group y x |
        y IN (s:int^2^2->bool) /\ x IN (r:int^2^2->bool)}`]
     RIGHT_COSET_REPRESENTATIVES_CARD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `G':int^2^2->bool`; `k:int`; `s:int^2^2->bool`;
    `r:int^2^2->bool`; `f1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN r /\ y IN s
          ==> petersson_product k
                (modular_slash k (group_mul modular_group y x) f1)
                (modular_slash k (group_mul modular_group y x) f2) =
              petersson_product k (modular_slash k x f1)
                                  (modular_slash k x f2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `x IN group_carrier modular_group /\ (y:int^2^2) IN G /\
      y IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC NFT_PETERSSON_PRODUCT_UNIT THEN
    EXISTS_TAC `(m:int^2^2->complex) y` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NFT_SLASH_MULTIPLIER THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum r (\x. vsum s
      (\y. petersson_product k
             (modular_slash k (group_mul modular_group y x) f1)
             (modular_slash k (group_mul modular_group y x) f2))) =
    Cx(&(CARD(s:int^2^2->bool))) *
    vsum r (\x. petersson_product k (modular_slash k x f1)
                                    (modular_slash k x f2))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `vsum s (\y:int^2^2. petersson_product k (modular_slash k x f1)
                                              (modular_slash k x f2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(s:int^2^2->bool) = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0];
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; GSYM REAL_OF_NUM_EQ;
                GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Petersson product of two cusp forms of level N with the same          *)
(* character.                                                                *)
(* ------------------------------------------------------------------------- *)

let NFT_PETERSSON_PRODUCT_ON_CHARACTER = prove
 (`!N k c r f1 f2.
        ~(N = 0) /\ dirichlet_character N c /\
        f1 IN cusp_forms_character k N c /\
        f2 IN cusp_forms_character k N c /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\
                      g IN right_coset modular_group
                             (congruence_subgroup_0 N) x)
        ==> petersson_product_on (congruence_subgroup_1 N) k f1 f2 =
            inv(Cx(&(CARD r))) *
            vsum r (\x. petersson_product k (modular_slash k x f1)
                                            (modular_slash k x f2))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NFT_PETERSSON_PRODUCT_ON_MULTIPLIER THEN
  MAP_EVERY EXISTS_TAC
   [`congruence_subgroup_0 N`;
    `\g:int^2^2. (c:num->complex)(num_of_int(g$2$2 rem &N))`] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               CONGRUENCE_SUBGROUPS_SUBSET;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER; IN_CUSP_FORMS];
    ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER; IN_CUSP_FORMS];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_NORM th]) THEN
    ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0_RESIDUE; COPRIME_SYM];
    ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER];
    ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER]]);;

let NFT_PETERSSON0_CHAR = prove
 (`!N k chi f g.
        ~(N = 0) /\ dirichlet_character N chi /\
        cusp_form_char k N chi f /\ cusp_form_char k N chi g
        ==> petersson0 N k f g =
            Cx(&(CARD (group_cosets modular_group (congruence_subgroup_0 N))))
                *
            petersson_product_on (congruence_subgroup_1 N) (&k) f g`,
  REWRITE_TAC[cusp_form_char] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` NFT_G0REP_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `&k:int`; `chi:num->complex`;
    `IMAGE (g0rep N)
        (group_cosets modular_group (congruence_subgroup_0 N))`;
    `f:complex->complex`; `g:complex->complex`]
   NFT_PETERSSON_PRODUCT_ON_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`g0rep N`;
    `\x. petersson_product (&k) (modular_slash (&k) x f)
                                (modular_slash (&k) x g)`;
    `group_cosets modular_group (congruence_subgroup_0 N)`] VSUM_IMAGE) THEN
  MP_TAC(ISPECL
   [`g0rep N`; `group_cosets modular_group (congruence_subgroup_0 N)`]
   CARD_IMAGE_INJ) THEN
  ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[NFT_G0REP_INJ] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[petersson0; o_DEF; ] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(c = Cx(&0)) ==> x = c * inv c * x`) THEN
  ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; NFT_GAMMA0_INDEX_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Characters of lower level. A character c' mod M that agrees with chi on   *)
(* the numbers prime to N is the liftchar M N chi of FLT, and the forms      *)
(* of level M that FLT attaches to chi (cusp_form_lchar) are the cusp        *)
(* forms of level M with character c'.                                       *)
(* ------------------------------------------------------------------------- *)

let NFT_LIFTCHAR = prove
 (`!M N chi c'.
        ~(N = 0) /\ dirichlet_character M c' /\
        (!j. coprime(j,N) ==> chi j = c' j)
        ==> charlev M N chi /\ liftchar M N chi = c'`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[charlev] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LIFTCHAR_UNIQUE THEN
    ASM_SIMP_TAC[]]);;

let NFT_LCHAR = prove
 (`!k M N chi c' g.
        ~(N = 0) /\ M divides N /\ dirichlet_character M c' /\
        (!j. coprime(j,N) ==> chi j = c' j)
        ==> (cusp_form_lchar k M N chi g <=>
             g IN cusp_forms_character (&k) M c')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `N:num`; `chi:num->complex`; `c':num->complex`]
    NFT_LIFTCHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LCHAR_LIFTCHAR; cusp_form_char]);;

let NFT_LCHAR_GAMMA1 = prove
 (`!k M N chi g.
        dirichlet_character N chi /\ cusp_form_lchar k M N chi g
        ==> g IN cusp_forms (&k) (congruence_subgroup_1 M)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA1; cusp_form_lchar; CUSP_FORM_ALT;
              cusp_form_mult; COMPLEX_MUL_LID] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`A:mat2`; `z:complex`; `1`]) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP DIRICHLET_CHARACTER_EQ_1) THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[COPRIME_1] THEN
  UNDISCH_TAC `(A:mat2) IN congruence_subgroup_1 M` THEN
  REWRITE_TAC[CONGRUENCE_SUBGROUP_1_ALT; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[INT_CONG_SYM] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The old spaces. The components of an old form of the library with         *)
(* character chi have characters mod N / p that agree with chi on the        *)
(* numbers prime to N.                                                       *)
(* ------------------------------------------------------------------------- *)

let NFT_DIV_DIVISOR = prove
 (`!N q. ~(N = 0) /\ q divides N ==> (N DIV q) divides N /\ ~(N DIV q = 0)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q = 0` THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE);;

let NFT_OLDSPACE_CHAR = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi
        ==> (f IN oldspace_char N k chi <=>
             f IN cusp_oldforms (&k) N /\
             f IN cusp_forms_character (&k) N chi)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oldspace_char; IN_ELIM_THM; pdivs; 
              cusp_form_char] THEN
  ASM_CASES_TAC `f IN cusp_forms_character (&k) N chi` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:num->complex->complex`
     (X_CHOOSE_THEN `v:num->complex->complex` STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[IN_CUSP_OLDFORMS] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`u:num->complex->complex`; `v:num->complex->complex`] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[NFT_LCHAR_GAMMA1]; FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`&k:int`; `N:num`; `chi:num->complex`;
                 `f:complex->complex`] CUSP_OLDFORMS_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->complex->complex`
   (X_CHOOSE_THEN `v:num->complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "uv") (LABEL_TAC "sum")))) THEN
  EXISTS_TAC
   `\p. if !z. z IN upper_halfplane ==> u p z = Cx(&0) /\ v p z = Cx(&0)
        then (\z:complex. Cx(&0)) else (u:num->complex->complex) p` THEN
  EXISTS_TAC
   `\p. if !z. z IN upper_halfplane ==> u p z = Cx(&0) /\ v p z = Cx(&0)
        then (\z:complex. Cx(&0)) else (v:num->complex->complex) p` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[LCHAR_ZERO_FORM] THEN
    REMOVE_THEN "uv" (MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`N:num`; `q:num`] NFT_DIV_DIVISOR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `N DIV q`; `N:num`; `chi:num->complex`;
                  `c':num->complex`] NFT_LCHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "sum" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `Cx(&p) * z IN upper_halfplane` ASSUME_TAC THENL
     [UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN
      DISCH_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_SMT_TAC[PRIME_IMP_NZ; LT_NZ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The new spaces. In the library's decomposition of a cusp form with        *)
(* character chi into an old and a new form the old part has character chi:  *)
(* the diamond operators map both parts to parts, and the decomposition is   *)
(* unique. For f new in the sense of FLT the old part g of f is then         *)
(* old in the sense of FLT, so f is orthogonal to g, and g is                *)
(* orthogonal to itself.                                                     *)
(* ------------------------------------------------------------------------- *)

let NFT_OLD_PART_CHAR = prove
 (`!N k chi f g h.
        ~(N = 0) /\ dirichlet_character N chi /\
        f IN cusp_forms_character (&k) N chi /\
        g IN cusp_oldforms (&k) N /\ h IN cusp_newforms (&k) N /\
        (!z. z IN upper_halfplane ==> f z = g z + h z)
        ==> g IN cusp_forms_character (&k) N chi`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&k:int`; `N:num`; `chi:num->complex`; `f:complex->complex`]
    CUSP_FORMS_CHARACTER_DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_DIAMOND_OPERATOR] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[CUSP_OLDFORMS_SUBSET_CUSP_FORMS; SUBSET]; ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN
  MP_TAC(ISPECL [`&k:int`; `N:num`;
     `diamond_operator N (&k) d g`; `\z:complex. (chi:num->complex) d * g z`;
     `diamond_operator N (&k) d h`; `\z:complex. (chi:num->complex) d * h z`]
     CUSP_FORMS_OLDFORMS_NEWFORMS_DECOMPOSITION_UNIQUE) THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_CUSP_OLDFORMS; DIAMOND_OPERATOR_CUSP_NEWFORMS;
               CUSP_OLDFORMS_CMUL; CUSP_NEWFORMS_CMUL] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `d:num`;
     `\w:complex. (g:complex->complex) w + h w`; `f:complex->complex`;
     `z:complex`] DIAMOND_OPERATOR_EQ) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[DIAMOND_OPERATOR_ADD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let NFT_NEWSPACE_CHAR = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi
        ==> (f IN newspace_char N k chi <=>
             f IN cusp_newforms (&k) N /\
             f IN cusp_forms_character (&k) N chi)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_NEWSPACE_CHAR; cusp_form_char;
               NFT_OLDSPACE_CHAR] THEN
  ASM_CASES_TAC `f IN cusp_forms_character (&k) N chi` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN cusp_forms_character (&k) N chi
        ==> petersson0 N k f g =
            Cx(&(CARD (group_cosets modular_group (congruence_subgroup_0 N))))
                *
            petersson_product_on (congruence_subgroup_1 N) (&k) f g`
  (LABEL_TAC "pet") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NFT_PETERSSON0_CHAR THEN
    EXISTS_TAC `chi:num->complex` THEN
    ASM_REWRITE_TAC[cusp_form_char];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "orth");
    REWRITE_TAC[IN_CUSP_NEWFORMS] THEN STRIP_TAC THEN
    X_GEN_TAC `g:complex->complex` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO]] THEN
  MP_TAC(ISPECL [`&k:int`; `N:num`; `f:complex->complex`]
    CUSP_FORMS_OLDFORMS_NEWFORMS_DECOMPOSITION) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `g IN cusp_forms_character (&k) N chi` ASSUME_TAC THENL
   [MATCH_MP_TAC NFT_OLD_PART_CHAR THEN
    MAP_EVERY EXISTS_TAC [`f:complex->complex`; `h:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g IN cusp_forms (&k) (congruence_subgroup_1 N) /\
    h IN cusp_forms (&k) (congruence_subgroup_1 N)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CUSP_OLDFORMS_SUBSET_CUSP_FORMS; SUBSET; IN_CUSP_NEWFORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product_on (congruence_subgroup_1 N) (&k) f g = Cx(&0)`
  ASSUME_TAC THENL
   [REMOVE_THEN "orth" (MP_TAC o SPEC `g:complex->complex`) THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "pet" (MP_TAC o SPEC `g:complex->complex`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ;
                 NFT_GAMMA0_INDEX_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product_on (congruence_subgroup_1 N) (&k) g g = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`congruence_subgroup_1 N`; `&k:int`;
                   `g:complex->complex`; `h:complex->complex`;
                   `g:complex->complex`] PETERSSON_PRODUCT_ON_LADD) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    SUBGOAL_THEN
     `petersson_product_on (congruence_subgroup_1 N) (&k)
        (\z. g z + h z) g =
      petersson_product_on (congruence_subgroup_1 N) (&k) f g`
    SUBST1_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
      ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `petersson_product_on (congruence_subgroup_1 N) (&k) h g = Cx(&0)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `h IN cusp_newforms (&k) N` THEN
      REWRITE_TAC[IN_CUSP_NEWFORMS] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_RID] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 N`; `&k:int`; `g:complex->complex`]
    PETERSSON_PRODUCT_ON_POS_LT) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               RE_CX; REAL_LT_REFL] THEN
  DISCH_TAC THEN MATCH_MP_TAC CUSP_NEWFORMS_EQ THEN
  EXISTS_TAC `h:complex->complex` THEN
  ASM_SIMP_TAC[COMPLEX_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* The normalized newforms of FLT with character chi are the newforms        *)
(* of the library with character chi.                                        *)
(* ------------------------------------------------------------------------- *)

let NFT_NORMNEW_CHAR = prove
 (`!N k chi f.
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi
        ==> (normnew_char N k chi f <=>
             f IN hecke_newforms (&k) N /\
             f IN cusp_forms_character (&k) N chi)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[normnew_char; newform_char; NFT_NEWSPACE_CHAR] THEN
  ASM_CASES_TAC `f IN cusp_forms_character (&k) N chi` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n z. ~(n = 0) /\ z IN upper_halfplane
          ==> heckew chi n k f z = hecke_operator_level N n (&k) f z`
  (LABEL_TAC "hk") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR THEN
    ASM_SIMP_TAC[modular_form_char;
                 CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&k:int`; `N:num`; `chi:num->complex`; `f:complex->complex`]
    CUSP_FORMS_CHARACTER_DIAMOND_OPERATOR) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(LABEL_TAC "dia" o CONJUNCT2) THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `&k:int`; `f:complex->complex`]
      HECKE_NEWFORMS_NORMALIZE) THEN
    ASM_REWRITE_TAC[COMPLEX_DIV_1; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    EXISTS_TAC `(chi:num->complex) d` THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_NONZERO) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [IN_HECKE_NEWFORMS]) THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    EXISTS_TAC `qcoefficient (&1) f m` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The forms on Gamma0(N): the case of the principal character.              *)
(* ------------------------------------------------------------------------- *)

let NFT_CUSP_FORM_CHI_0 = prove
 (`!k N f. ~(N = 0)
           ==>
           (cusp_form_char k N (chi_0 N) f
            <=> cusp_form k (congruence_subgroup_0 N) f)`,
  SIMP_TAC[cusp_form_char; MF_BRIDGE_CUSP_FORM_GAMMA0;
           CUSP_FORMS_CHARACTER_CHI_0]);;

let NFT_LCHAR_CHI_0 = prove
 (`!k M N g.
        ~(N = 0) /\ M divides N
        ==>
        (cusp_form_lchar k M N (chi_0 N) g
         <=> cusp_form k (congruence_subgroup_0 M) g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `M:num`; `N:num`; `chi_0 N`; `chi_0 M`;
                `g:complex->complex`] NFT_LCHAR) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; MF_BRIDGE_CUSP_FORM_GAMMA0;
               CUSP_FORMS_CHARACTER_CHI_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[chi_0] THEN
  SUBGOAL_THEN `coprime(j,M)` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!j m n:num. coprime(j,n) /\ m divides n ==> coprime(j,m)`) THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]);;

let NFT_OLDSPACE_CHI_0 = prove
 (`!N k. ~(N = 0) ==> oldspace_char N k (chi_0 N) = oldspace N k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_OLDSPACE; oldspace_char; IN_ELIM_THM] THEN
  X_GEN_TAC `f:complex->complex` THEN ASM_SIMP_TAC[NFT_CUSP_FORM_CHI_0] THEN
  AP_TERM_TAC THEN REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (a <=> b)) ==> ((p ==> a) <=> (p ==> b))`) THEN
  REWRITE_TAC[pdivs; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NFT_LCHAR_CHI_0; NFT_DIV_DIVISOR]);;

let NFT_NEWSPACE = prove
 (`!N k f.
        ~(N = 0)
        ==> (f IN newspace N k <=>
             f IN cusp_newforms (&k) N /\
             f IN cusp_forms (&k) (congruence_subgroup_0 N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi_0 N`; `f:complex->complex`]
    NFT_NEWSPACE_CHAR) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[IN_NEWSPACE; IN_NEWSPACE_CHAR; NFT_OLDSPACE_CHI_0;
               NFT_CUSP_FORM_CHI_0]);;

let NFT_NORMNEW = prove
 (`!N k f.
        ~(N = 0) /\ 1 <= k
        ==> (normnew N k f <=>
             f IN hecke_newforms (&k) N /\
             f IN cusp_forms (&k) (congruence_subgroup_0 N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi_0 N`; `f:complex->complex`]
    NFT_NORMNEW_CHAR) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[normnew; normnew_char; newform; newform_char; 
               NFT_NEWSPACE; NFT_NEWSPACE_CHAR; DIRICHLET_CHARACTER_CHI_0;
               CUSP_FORMS_CHARACTER_CHI_0] THEN
  ASM_CASES_TAC `f IN cusp_forms (&k) (congruence_subgroup_0 N)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MF_BRIDGE_HECKEW_CHI_0; MF_BRIDGE_HECKE_GAMMA0;
               CUSP_FORMS_IMP_MODULAR_FORMS]);;

let NFT_PETERSSON0_1 = prove
 (`!N k f g.
        ~(N = 0) /\ cusp_form k (congruence_subgroup_0 N) f /\
            cusp_form k (congruence_subgroup_0 N) g
        ==> petersson0 N k f g =
            Cx(&(CARD (group_cosets modular_group (congruence_subgroup_0 N))))
                *
            petersson_product_on (congruence_subgroup_1 N) (&k) f g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NFT_PETERSSON0_CHAR THEN
  EXISTS_TAC `chi_0 N` THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; NFT_CUSP_FORM_CHI_0]);;

let NFT_CUSP_FORM_GAMMA0_1 = prove
 (`!k N f. cusp_form k (congruence_subgroup_0 N) f
           ==> f IN cusp_forms (&k) (congruence_subgroup_1 N)`,
  REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0] THEN
  MESON_TAC[CUSP_FORMS_CONGRUENCE_SUBGROUPS_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* What the normalized newforms of FLT are in the library, and the           *)
(* notions of FLT for Gamma0(N) as those for the character chi_0 N.          *)
(* ------------------------------------------------------------------------- *)

let NFT_NORMNEW_CHAR_IMP = prove
 (`!N k chi f.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        normnew_char N k chi f
        ==> f IN hecke_newforms (&k) N /\
            f IN cusp_forms_character (&k) N chi /\
            f IN modular_forms_character (&k) N chi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    NFT_NORMNEW_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER]);;

let NFT_NORMNEW_IMP = prove
 (`!N k f.
        1 <= k /\ ~(N = 0) /\ normnew N k f
        ==> f IN hecke_newforms (&k) N /\
            f IN cusp_forms (&k) (congruence_subgroup_0 N) /\
            f IN modular_forms (&k) (congruence_subgroup_0 N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`] NFT_NORMNEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]);;

let NFT_NORMNEW_CHI_0 = prove
 (`!N k f. ~(N = 0) /\ 1 <= k
           ==> (normnew_char N k (chi_0 N) f <=> normnew N k f)`,
  SIMP_TAC[NFT_NORMNEW_CHAR; NFT_NORMNEW; DIRICHLET_CHARACTER_CHI_0;
           CUSP_FORMS_CHARACTER_CHI_0]);;

let NFT_LIFTCHAR_CHI_0 = prove
 (`!M N. ~(N = 0) /\ M divides N
         ==> charlev M N (chi_0 N) /\ liftchar M N (chi_0 N) = chi_0 M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NFT_LIFTCHAR THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0; chi_0] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `coprime(j,M)` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!j m n:num. coprime(j,n) /\ m divides n ==> coprime(j,m)`) THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]);;

let NFT_PETERSSON1_LINEAR = prove
 (`!N k a b f1 f2 g.
        ~(N = 0) /\
        f1 IN cusp_forms k (congruence_subgroup_1 N) /\
        f2 IN cusp_forms k (congruence_subgroup_1 N) /\
        g IN cusp_forms k (congruence_subgroup_1 N)
        ==> petersson_product_on (congruence_subgroup_1 N) k
              (\z. a * f1 z + b * f2 z) g =
            a * petersson_product_on (congruence_subgroup_1 N) k f1 g +
            b * petersson_product_on (congruence_subgroup_1 N) k f2 g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 N`; `k:int`;
                 `\z:complex. a * (f1:complex->complex) z`;
                 `\z:complex. b * (f2:complex->complex) z`;
                 `g:complex->complex`] PETERSSON_PRODUCT_ON_LADD) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_FORMS_IMP_MODULAR_FORMS; CUSP_FORMS_CMUL;
               PETERSSON_PRODUCT_ON_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The theorems of the newform theory of FLT, with their statements,         *)
(* from the library. First for forms with a character: the eigenvalues and   *)
(* the coefficients of a newform, the eigenvalues of the Hecke operators     *)
(* prime to the level, the bound for a cusp form.                            *)
(* ------------------------------------------------------------------------- *)

let NORMNEW_CHAR_HECKE = prove
 (`!N k chi f.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        normnew_char N k chi f
        ==> !n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
                  ==> heckew chi n k f z = qcoefficient (&1) f n * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    NFT_NORMNEW_CHAR_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `hecke_operator_level N n (&k) f z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR THEN
    ASM_REWRITE_TAC[modular_form_char];
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS THEN
    ASM_REWRITE_TAC[]]);;

let NORMNEW_CHAR_QCOEFF_UOP = prove
 (`!N k chi f q m.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        normnew_char N k chi f /\ prime q /\ q divides N
        ==> qcoefficient (&1) f (q * m) =
            qcoefficient (&1) f q * qcoefficient (&1) f m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    NFT_NORMNEW_CHAR_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[HECKE_NEWFORMS_QCOEFFICIENT_PRIME_DIVIDES]);;

let NORMNEW_CHAR_HECKE_PRIME = prove
 (`!N k chi f p m.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        normnew_char N k chi f /\ prime p /\ ~(m = 0)
        ==> qcoefficient (&1) f (p * m) =
            qcoefficient (&1) f p * qcoefficient (&1) f m -
            (if p divides m
             then chi p * Cx(&p) pow (k - 1) * qcoefficient (&1) f (m DIV p)
             else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    NFT_NORMNEW_CHAR_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `chi:num->complex`; `f:complex->complex`;
                 `p:num`; `m:num`] HECKE_NEWFORMS_QCOEFFICIENT_PRIME_MUL) THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; COMPLEX_ZPOW_NUM]);;

let NEWFORM_UOP_SQUARE_CHAR = prove
 (`!N k chi f q.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        normnew_char N k chi f /\ prime q /\ q * q divides N /\
        charlev (N DIV q) N chi
        ==> qcoefficient (&1) f q = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    NFT_NORMNEW_CHAR_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `q divides N` ASSUME_TAC THENL
   [UNDISCH_TAC `q * q divides N` THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MP_TAC(SPECL [`N DIV q`; `N:num`; `chi:num->complex`] LIFTCHAR) THEN
  ASM_SIMP_TAC[NFT_DIV_DIVISOR] THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_NEWFORMS_QCOEFFICIENT_PRIME_SQUARE_DIVIDES THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `&k:int`; `chi:num->complex`; `liftchar (N DIV q) N chi`] THEN
  ASM_SIMP_TAC[]);;

let EIGENVALUE_CHAR = prove
 (`!N chi n k f c.
        ~(N = 0) /\ ~(n = 0) /\ coprime(n,N) /\ dirichlet_character N chi /\
        1 <= k /\
        cusp_form_char k N chi f /\
            ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> heckew chi n k f z = c * f z)
        ==> c = chi n * cnj c`,
  REWRITE_TAC[cusp_form_char] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `n:num`; `&k:int`; `chi:num->complex`;
                 `f:complex->complex`; `c:complex`]
    HECKE_OPERATOR_LEVEL_EIGENVALUE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP th
      (ASSUME `z IN upper_halfplane`))]) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR THEN
    ASM_SIMP_TAC[modular_form_char; 
                 CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
    REWRITE_TAC[CNJ_CNJ; CNJ_MUL]]);;

let CUSP_FORM_CHAR_PETERSSON_BOUNDED = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f
        ==> ?M. !z. z IN upper_halfplane
            ==> norm(f z) pow 2 * Im z pow k <= M`,
  REWRITE_TAC[cusp_form_char] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&k:int`; `congruence_subgroup_1 N`; `f:complex->complex`;
                 `f:complex->complex`] CUSP_FORMS_MUL_BOUNDED_GEN) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
  REWRITE_TAC[REAL_ZPOW_NUM; REAL_POW_2; REAL_MUL_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER; CUSP_FORMS_IMP_MODULAR_FORMS]);;

(* ------------------------------------------------------------------------- *)
(* An eigenform of the Hecke operators prime to the level has the            *)
(* eigenvalues of a newform of a level dividing its level; a form of lower   *)
(* level with the eigenvalues of a newform of level N is zero; an            *)
(* orthogonal basis of eigenforms.                                           *)
(* ------------------------------------------------------------------------- *)

let NEWFORM_OF_EIGEN_CHAR = prove
 (`!k. 1 <= k
       ==> !N chi g.
              ~(N = 0) /\ dirichlet_character N chi /\
              cusp_form_char k N chi g /\
              ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
              (!n. ~(n = 0) /\ coprime(n,N)
                   ==> ?c. !z. z IN upper_halfplane
                       ==> heckew chi n k g z = c * g z)
              ==> ?M h. M divides N /\ charlev M N chi /\
                        normnew_char M k (liftchar M N chi) h /\
                        !n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
                              ==> heckew chi n k g z =
                                  qcoefficient (&1) h n * g z`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[cusp_form_char] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n z. ~(n = 0) /\ z IN upper_halfplane
          ==> heckew chi n k g z = hecke_operator_level N n (&k) g z`
  (LABEL_TAC "hk") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR THEN
    ASM_SIMP_TAC[modular_form_char;
                 CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
   [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:num->complex` (LABEL_TAC "lam")) THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `N:num`; `chi:num->complex`;
                 `g:complex->complex`; `lam:num->complex`]
    CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    REMOVE_THEN "lam" (MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`l:num`; `f:complex->complex`] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `N:num`; `chi:num->complex`; `c':num->complex`]
    NFT_LIFTCHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`l:num`; `k:num`; `c':num->complex`; `f:complex->complex`]
    NFT_NORMNEW_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `z:complex`] THEN STRIP_TAC THEN
  REMOVE_THEN "lam" (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `coprime(n,N)` THEN CONV_TAC NUMBER_RULE);;

let STRONG_MULTIPLICITY_ONE_LOWER_CHAR = prove
 (`!N M k chi f g.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        normnew_char N k chi f /\ M divides N /\ ~(M = N) /\
        cusp_form_lchar k M N chi g /\
        (!n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
               ==> heckew chi n k g z = qcoefficient (&1) f n * g z)
        ==> !z. z IN upper_halfplane ==> g z = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `charlev M N chi` THENL
   [ALL_TAC;
    REWRITE_TAC[] THEN MATCH_MP_TAC LCHAR_ZERO THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `M:num`; `N:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    NFT_NORMNEW_CHAR_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `N:num`; `chi:num->complex`] LIFTCHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `g IN cusp_forms_character (&k) M (liftchar M N chi)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM cusp_form_char] THEN
    ASM_MESON_TAC[LCHAR_LIFTCHAR];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:num`; `N:num`; `&k:int`; `N:num`; `f:complex->complex`;
                 `g:complex->complex`]
    CUSP_FORMS_EIGENVALUES_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER];
    MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `heckew (liftchar M N chi) m k g z` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR THEN
      ASM_SIMP_TAC[modular_form_char;
                   CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
      MP_TAC(ISPECL [`M:num`; `N:num`; `chi:num->complex`; `m:num`; `k:num`;
                     `g:complex->complex`] HECKEW_LIFTCHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `z:complex`]) THEN
      ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[DIVIDES_ANTISYM]]);;

let HECKE_EIGENBASIS_CHAR = prove
 (`!N chi k.
        ~(N = 0) /\ dirichlet_character N chi /\ 1 <= k
        ==> ?B. FINITE B /\
                (!f. f IN B
                     ==> cusp_form_char k N chi f /\
                         ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
                         !n. ~(n = 0) /\ coprime(n,N)
                             ==> ?c. c = chi n * cnj c /\
                                     !z. z IN upper_halfplane
                                         ==> heckew chi n k f z = c * f z) /\
                (!f g. f IN B /\ g IN B /\ ~(f = g)
                       ==> petersson0 N k f g = Cx(&0)) /\
                (!f. cusp_form_char k N chi f
                     ==> ?c. !z. z IN upper_halfplane
                         ==> f z = vsum B (\g. c g * g z)) /\
                (!c.
                 (!z. z IN upper_halfplane ==> vsum B (\g. c g * g z) = Cx(&0))
                     ==> !g. g IN B ==> c g = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cusp_form_char] THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `chi:num->complex`]
    CUSP_FORMS_CHARACTER_HECKE_EIGENBASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "mem")
     (CONJUNCTS_THEN2 (LABEL_TAC "eig") (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "orth") (CONJUNCTS_THEN2
        (LABEL_TAC "expn") (LABEL_TAC "uniq")))))))))) THEN
  EXISTS_TAC `b:(complex->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
     ["orth"; "expn"; "uniq"] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REMOVE_THEN "mem" (MP_TAC o SPEC `f:complex->complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REMOVE_THEN "eig" (MP_TAC o SPECL [`f:complex->complex`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane ==> heckew chi n k f z = a * f z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP th
        (ASSUME `z IN upper_halfplane`))]) THEN
      MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR THEN
      ASM_SIMP_TAC[modular_form_char;
                   CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
      ALL_TAC] THEN
    EXISTS_TAC `a:complex` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EIGENVALUE_CHAR THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `k:num`; `f:complex->complex`] THEN
    ASM_REWRITE_TAC[cusp_form_char];
    MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
     ["eig"; "expn"; "uniq"] THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`;
                  `g:complex->complex`] NFT_PETERSSON0_CHAR) THEN
    ASM_SIMP_TAC[cusp_form_char; COMPLEX_MUL_RZERO];
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\g. petersson_product_on (congruence_subgroup_1 N) (&k) f g /
          petersson_product_on (congruence_subgroup_1 N) (&k) g g` THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REMOVE_THEN "expn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
     ["mem"; "eig"; "orth"; "expn"] THEN
    X_GEN_TAC `c:(complex->complex)->complex` THEN DISCH_TAC THEN
    REMOVE_THEN "uniq" (MP_TAC o SPECL
     [`\z:complex. Cx(&0)`; `c:(complex->complex)->complex`]) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[PETERSSON_PRODUCT_ON_LZERO; complex_div;
                COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The form with the conjugate coefficients of a newform with character      *)
(* chi is the newform with character cnj o chi; the coefficients prime to    *)
(* the level and their conjugates; multiplicity one in S_k(N,chi).           *)
(* ------------------------------------------------------------------------- *)

let NEWFORM_CONJFORM = prove
 (`!N k chi f.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        normnew_char N k chi f
        ==> normnew_char N k (\n. cnj(chi n)) (conjform f) /\
            !n. qcoefficient (&1) (conjform f) n = cnj(qcoefficient (&1) f n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    NFT_NORMNEW_CHAR_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `dirichlet_character N (\n. cnj(chi n))` ASSUME_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_CNJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form_char k N chi f` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cusp_form_char]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_CUSP_CHAR THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:complex->complex` QEXP1_CONJFORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `conjform f IN cusp_forms_character (&k) N (\n. cnj(chi n))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&k:int`; `N:num`; `chi:num->complex`;
                   `f:complex->complex`] CUSP_FORMS_CHARACTER_CNJ) THEN
    ASM_REWRITE_TAC[conjform];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NFT_NORMNEW_CHAR] THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `chi:num->complex`;
                 `f:complex->complex`] FRICKE_INVOLUTION_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `a:complex` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC HECKE_NEWFORMS_EQ THEN EXISTS_TAC `g:complex->complex` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `N:num`; `g:complex->complex`;
                 `conjform f`] HECKE_NEWFORMS_EIGENSPACE_MULTIPLICITY_ONE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `heckew (\n. cnj(chi n)) m k (conjform f) z` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR THEN
      ASM_SIMP_TAC[modular_form_char;
                   CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`chi:num->complex`; `m:num`; `k:num`;
                   `f:complex->complex`] HECKEW_CONJFORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[conjform] THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`;
                  `f:complex->complex`] NORMNEW_CHAR_HECKE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:num`; `--cnj z`]) THEN
    ASM_REWRITE_TAC[UHP_NEG_CNJ] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[CNJ_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:complex`) THEN
  SUBGOAL_THEN `b = Cx(&1)` (fun th ->
    FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
    REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  SUBGOAL_THEN `qcoefficient (&1) (conjform f) 1 = b` (SUBST1_TAC o SYM) THENL
   [TRANS_TAC EQ_TRANS `qcoefficient (&1) (\z. b * g z) 1` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`&k:int`; `congruence_subgroup_1 N`; `b:complex`;
                     `g:complex->complex`; `1`]
        QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
      REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER; CUSP_FORMS_IMP_MODULAR_FORMS];
        DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `g IN hecke_newforms (&k) N` THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
      REWRITE_TAC[COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `f IN hecke_newforms (&k) N` THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
  REWRITE_TAC[CNJ_CX]);;

let NORMNEW_CHAR_CONJ = prove
 (`!N k chi f n.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        normnew_char N k chi f /\ ~(n = 0) /\ coprime(n,N)
        ==> qcoefficient (&1) f n = chi n * cnj(qcoefficient (&1) f n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    NFT_NORMNEW_CHAR_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `chi:num->complex`;
                 `f:complex->complex`; `n:num`]
    HECKE_NEWFORMS_QCOEFFICIENT_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
  REWRITE_TAC[CNJ_CNJ; CNJ_MUL]);;

let STRONG_MULTIPLICITY_ONE_CHAR = prove
 (`!N k chi f g.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        normnew_char N k chi f /\ cusp_form_char k N chi g /\
        (!n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
               ==> heckew chi n k g z = qcoefficient (&1) f n * g z)
        ==> !z. z IN upper_halfplane ==> g z = qcoefficient (&1) g 1 * f z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cusp_form_char] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    NFT_NORMNEW_CHAR_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `N:num`; `f:complex->complex`;
                 `g:complex->complex`]
    HECKE_NEWFORMS_EIGENSPACE_MULTIPLICITY_ONE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR THEN
    ASM_SIMP_TAC[modular_form_char;
                 CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
  SUBGOAL_THEN `qcoefficient (&1) g 1 = a`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS `qcoefficient (&1) (\z. a * f z) 1` THEN CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`&k:int`; `congruence_subgroup_1 N`; `a:complex`;
                   `f:complex->complex`; `1`]
      QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER; CUSP_FORMS_IMP_MODULAR_FORMS];
      DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `f IN hecke_newforms (&k) N` THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
    REWRITE_TAC[COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The same for forms on Gamma0(N): eigenvalues and coefficients of a        *)
(* newform.                                                                  *)
(* ------------------------------------------------------------------------- *)

let NORMNEW_QCOEFF_UOP = prove
 (`!N k f q m.
        1 <= k /\ ~(N = 0) /\ normnew N k f /\ prime q /\ q divides N
        ==> qcoefficient (&1) f (q * m) =
            qcoefficient (&1) f q * qcoefficient (&1) f m`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `~(N = 0) /\ 1 <= k` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP NFT_NORMNEW th] THEN STRIP_ASSUME_TAC th) THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[HECKE_NEWFORMS_QCOEFFICIENT_PRIME_DIVIDES]);;

let NORMNEW_HECKE = prove
 (`!N k f. 1 <= k /\ normnew N k f
           ==> !n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
                     ==> hecke n k f z = qcoefficient (&1) f n * f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `N = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `normnew N k f` THEN
    ASM_SIMP_TAC[normnew; HECKE_1; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`] NFT_NORMNEW_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `hecke_operator_level N n (&k) f z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MF_BRIDGE_HECKE_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS THEN
    ASM_REWRITE_TAC[]]);;

let NEWFORM_UOP = prove
 (`!N k f q.
        1 <= k /\ ~(N = 0) /\ normnew N k f /\ prime q /\ q divides N
        ==> !z. z IN upper_halfplane
            ==> uop q k f z = qcoefficient (&1) f q * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`] NFT_NORMNEW_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  TRANS_TAC EQ_TRANS `hecke_operator_level N q (&k) f z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MF_BRIDGE_UOP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS THEN
    ASM_REWRITE_TAC[]]);;

let NORMNEW_QCOEFF_MUL = prove
 (`!N k f n m.
        1 <= k /\ normnew N k f /\ ~(n = 0) /\ coprime(n,N) /\ coprime(n,m)
        ==> qcoefficient (&1) f (n * m) =
            qcoefficient (&1) f n * qcoefficient (&1) f m`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `N = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0; normnew] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_LID];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`] NFT_NORMNEW_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HECKE_NEWFORMS_QCOEFFICIENT_MUL THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `&k:int`] THEN ASM_REWRITE_TAC[]);;

let NORMNEW_REAL = prove
 (`!N k f n. 1 <= k /\ ~(N = 0) /\ normnew N k f /\ ~(n = 0) /\ coprime(n,N)
             ==> real(qcoefficient (&1) f n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`] NFT_NORMNEW_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_CNJ] THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `chi_0 N`; `f:complex->complex`; `n:num`]
    HECKE_NEWFORMS_QCOEFFICIENT_CNJ) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; MODULAR_FORMS_CHARACTER_CHI_0] THEN
  ASM_REWRITE_TAC[chi_0; CNJ_CX; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The Petersson product on the cusp forms on Gamma0(N): an inner product.   *)
(* ------------------------------------------------------------------------- *)

let PETERSSON0_LINEAR = prove
 (`!N k a b f1 f2 g.
        ~(N = 0) /\ cusp_form k (congruence_subgroup_0 N) f1 /\
            cusp_form k (congruence_subgroup_0 N) f2 /\
        cusp_form k (congruence_subgroup_0 N) g
        ==> petersson0 N k (\z. a * f1 z + b * f2 z) g =
            a * petersson0 N k f1 g + b * petersson0 N k f2 g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form k (congruence_subgroup_0 N)
      (\z. a * f1 z + b * f2 z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_ADD THEN ASM_SIMP_TAC[CUSP_FORM_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NFT_PETERSSON0_1; NFT_PETERSSON1_LINEAR;
               NFT_CUSP_FORM_GAMMA0_1] THEN
  CONV_TAC COMPLEX_RING);;

let PETERSSON0_CNJ = prove
 (`!N k f g.
        ~(N = 0) /\ cusp_form k (congruence_subgroup_0 N) f /\
            cusp_form k (congruence_subgroup_0 N) g
        ==> petersson0 N k g f = cnj(petersson0 N k f g)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NFT_PETERSSON0_1; CNJ_MUL; CNJ_CX] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_ON_CNJ THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_FORMS_IMP_MODULAR_FORMS; NFT_CUSP_FORM_GAMMA0_1]);;

let PETERSSON0_SELF_EQ_0 = prove
 (`!N k f.
        ~(N = 0) /\ cusp_form k (congruence_subgroup_0 N) f /\
            petersson0 N k f f = Cx(&0)
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 N`; `&k:int`; `f:complex->complex`]
    PETERSSON_PRODUCT_ON_EQ_0) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               NFT_CUSP_FORM_GAMMA0_1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `petersson0 N k f f = Cx(&0)` THEN
  ASM_SIMP_TAC[NFT_PETERSSON0_1; COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ;
               NFT_GAMMA0_INDEX_NZ]);;

let PETERSSON0_SCALE = prove
 (`!N k f g a b.
        ~(N = 0) /\ cusp_form k (congruence_subgroup_0 N) f /\
            cusp_form k (congruence_subgroup_0 N) g
        ==> petersson0 N k (\z. a * f z) (\z. b * g z) =
            a * cnj b * petersson0 N k f g`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NFT_PETERSSON0_1; CUSP_FORM_CMUL] THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 N`; `&k:int`; `a:complex`;
                 `f:complex->complex`;
                 `\z:complex. b * (g:complex->complex) z`]
    PETERSSON_PRODUCT_ON_LMUL) THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 N`; `&k:int`; `b:complex`;
                 `f:complex->complex`; `g:complex->complex`]
    PETERSSON_PRODUCT_ON_RMUL) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_FORMS_IMP_MODULAR_FORMS; NFT_CUSP_FORM_GAMMA0_1;
               CUSP_FORM_CMUL] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC COMPLEX_RING);;

let IPROD_PETERSSON0 = prove
 (`!N k. ~(N = 0)
         ==> iprod {f | cusp_form k (congruence_subgroup_0 N) f}
             (petersson0 N k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[iprod; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[PETERSSON0_LINEAR];
    ASM_MESON_TAC[PETERSSON0_CNJ];
    ASM_MESON_TAC[PETERSSON0_EQ];
    ASM_MESON_TAC[PETERSSON0_SELF_EQ_0]]);;

let FSPACE_NEWSPACE = prove
 (`!N k. ~(N = 0) ==> fspace (newspace N k)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[fspace; NFT_NEWSPACE] THEN
  ASM_SIMP_TAC[CUSP_NEWFORMS_0; CUSP_FORMS_0; CUSP_NEWFORMS_ADD;
               CUSP_FORMS_ADD; CUSP_NEWFORMS_CMUL; CUSP_FORMS_CMUL] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[CUSP_NEWFORMS_EQ];
    MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]]);;

(* ------------------------------------------------------------------------- *)
(* Eigenforms, multiplicity one and the orthogonal basis of eigenforms on    *)
(* Gamma0(N).                                                                *)
(* ------------------------------------------------------------------------- *)

let NEWFORM_OF_EIGEN = prove
 (`!k. 1 <= k
       ==> !N g. ~(N = 0) /\ cusp_form k (congruence_subgroup_0 N) g /\
                 ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                 (!n. ~(n = 0) /\ coprime(n,N)
                      ==> ?c. !z. z IN upper_halfplane
                          ==> hecke n k g z = c * g z)
                 ==> ?M h. M divides N /\ normnew M k h /\
                           !n z. ~(n = 0) /\ coprime(n,N) /\
                               z IN upper_halfplane
                                 ==> hecke n k g z =
                                     qcoefficient (&1) h n * g z`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `chi_0 N`; `g:complex->complex`]
    (MATCH_MP NEWFORM_OF_EIGEN_CHAR (ASSUME `1 <= k`))) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; NFT_CUSP_FORM_CHI_0;
               MF_BRIDGE_HECKEW_CHI_0_COPRIME] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  UNDISCH_TAC `normnew_char M k (liftchar M N (chi_0 N)) h` THEN
  ASM_SIMP_TAC[NFT_LIFTCHAR_CHI_0; NFT_NORMNEW_CHI_0]);;

let STRONG_MULTIPLICITY_ONE_LOWER = prove
 (`!N M k f g.
        1 <= k /\ ~(N = 0) /\ normnew N k f /\ M divides N /\ ~(M = N) /\
        cusp_form k (congruence_subgroup_0 M) g /\
        (!n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
               ==> hecke n k g z = qcoefficient (&1) f n * g z)
        ==> !z. z IN upper_halfplane ==> g z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC STRONG_MULTIPLICITY_ONE_LOWER_CHAR THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `M:num`; `k:num`; `chi_0 N`; `f:complex->complex`] THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; NFT_NORMNEW_CHI_0;
               NFT_LCHAR_CHI_0; MF_BRIDGE_HECKEW_CHI_0_COPRIME]);;

let STRONG_MULTIPLICITY_ONE = prove
 (`!N k f g.
        1 <= k /\ ~(N = 0) /\ normnew N k f /\
            cusp_form k (congruence_subgroup_0 N) g /\
        (!n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
               ==> hecke n k g z = qcoefficient (&1) f n * g z)
        ==> !z. z IN upper_halfplane ==> g z = qcoefficient (&1) g 1 * f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`] NFT_NORMNEW_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `g IN cusp_forms (&k) (congruence_subgroup_0 N)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `N:num`; `f:complex->complex`;
                 `g:complex->complex`]
    HECKE_NEWFORMS_EIGENSPACE_MULTIPLICITY_ONE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[CUSP_FORMS_CONGRUENCE_SUBGROUPS_SUBSET; SUBSET];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MF_BRIDGE_HECKE_GAMMA0 THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
  SUBGOAL_THEN `qcoefficient (&1) g 1 = a`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS `qcoefficient (&1) (\z. a * f z) 1` THEN CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`&k:int`; `congruence_subgroup_0 N`; `a:complex`;
                   `f:complex->complex`; `1`]
      QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
    REWRITE_TAC[COMPLEX_MUL_RID]]);;

let HECKE_EIGENBASIS_GAMMA0 = prove
 (`!N k.
        ~(N = 0) /\ 1 <= k
        ==> ?B. FINITE B /\
                (!f. f IN B
                     ==> cusp_form k (congruence_subgroup_0 N) f /\
                         ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
                         !n. ~(n = 0) /\ coprime(n,N)
                             ==> ?c. real c /\
                                     !z. z IN upper_halfplane
                                         ==> hecke n k f z = c * f z) /\
                (!f g. f IN B /\ g IN B /\ ~(f = g)
                       ==> petersson0 N k f g = Cx(&0)) /\
                (!f. cusp_form k (congruence_subgroup_0 N) f
                     ==> ?c. !z. z IN upper_halfplane
                         ==> f z = vsum B (\g. c g * g z)) /\
                (!c.
                 (!z. z IN upper_halfplane ==> vsum B (\g. c g * g z) = Cx(&0))
                     ==> !g. g IN B ==> c g = Cx(&0))`,
  let lemma = prove
   (`!c. c = Cx(&1) * cnj c <=> real c`,
    REWRITE_TAC[REAL_CNJ; COMPLEX_MUL_LID] THEN MESON_TAC[]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `chi_0 N`; `k:num`] HECKE_EIGENBASIS_CHAR) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; NFT_CUSP_FORM_CHI_0;
               MF_BRIDGE_HECKEW_CHI_0_COPRIME; chi_0; lemma]);;

let ALMO_ALL = prove
 (`!N k. 1 <= k /\ ~(N = 0) ==> almo N k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[almo] THEN
  MAP_EVERY X_GEN_TAC
   [`M:num`; `M':num`; `f:complex->complex`; `g:complex->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0) /\ ~(M' = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `k:num`; `f:complex->complex`] NFT_NORMNEW_IMP) THEN
  MP_TAC(SPECL [`M':num`; `k:num`; `g:complex->complex`] NFT_NORMNEW_IMP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE THEN
  MAP_EVERY EXISTS_TAC [`&k:int`; `N:num`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient of a newform on Gamma0(N) at a prime q dividing N: its    *)
(* square is q^(k-2) if q divides N exactly, and it is zero otherwise.       *)
(* ------------------------------------------------------------------------- *)

let NFT_QCOEFF_EXACT = prove
 (`!N k f q.
        ~(N = 0) /\ f IN hecke_newforms (&k) N /\
        f IN modular_forms (&k) (congruence_subgroup_0 N) /\
        prime q /\ q divides N /\ ~(q * q divides N)
        ==> qcoefficient (&1) f q pow 2 = complex_zpow (Cx(&q)) (&k - &2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`] NFT_DIV_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(q,N DIV q)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(q * q divides N)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `q divides N` THEN
    GEN_REWRITE_TAC LAND_CONV [DIVIDES_DIV_MULT] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    UNDISCH_TAC `q divides N DIV q` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `chi_0 N`; `chi_0 (N DIV q)`;
                 `f:complex->complex`; `q:num`]
    HECKE_NEWFORMS_QCOEFFICIENT_PRIME_EXACT_DIVISOR) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; MODULAR_FORMS_CHARACTER_CHI_0] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[chi_0] THEN
    SUBGOAL_THEN `coprime(j,N DIV q)` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!j m n:num. coprime(j,n) /\ m divides n ==> coprime(j,m)`) THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[chi_0; COMPLEX_MUL_LID]]);;

let NEWFORM_BAD_PRIME_COEFF = prove
 (`!N f q.
     ~(N = 0) /\ normnew N 2 f /\ prime q /\ q divides N
     ==> (~(q EXP 2 divides N) ==> qcoefficient (&1) f q pow 2 = Cx(&1)) /\
         (q EXP 2 divides N ==> qcoefficient (&1) f q = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `2`; `f:complex->complex`] NFT_NORMNEW_IMP) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN ASM_REWRITE_TAC[EXP_2] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`N:num`; `2`; `f:complex->complex`; `q:num`]
      NFT_QCOEFF_EXACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_ZPOW_0];
    MATCH_MP_TAC HECKE_NEWFORMS_QCOEFFICIENT_PRIME_SQUARE_DIVIDES_0 THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `&2:int`] THEN ASM_REWRITE_TAC[]]);;

let NEWFORM_AL_WEIGHT2 = prove
 (`!N f q.
        ~(N = 0) /\ normnew N 2 f /\ prime q /\ q divides N /\
        ~(q * q divides N)
        ==> qcoefficient (&1) f q = Cx(&1) \/
            qcoefficient (&1) f q = --Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `f:complex->complex`; `q:num`]
    NEWFORM_BAD_PRIME_COEFF) THEN
  ASM_REWRITE_TAC[EXP_2] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators prime to the level are self-adjoint for the           *)
(* Petersson product on Gamma0(N); eigenforms with different eigenvalues     *)
(* are orthogonal.                                                           *)
(* ------------------------------------------------------------------------- *)

let NFT_PETERSSON0_ZERO = prove
 (`!N k u. petersson0 N k u (\z. Cx(&0)) = Cx(&0) /\
           petersson0 N k (\z. Cx(&0)) u = Cx(&0)`,
  REWRITE_TAC[petersson0; SLASH_0; PETERSSON_PRODUCT_RZERO;
              PETERSSON_PRODUCT_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]);;

let HECKE_SELF_ADJOINT_GAMMA0 = prove
 (`!N n k f g.
        ~(n = 0) /\ coprime(n,N) /\ 1 <= k /\
        cusp_form k (congruence_subgroup_0 N) f /\
            cusp_form k (congruence_subgroup_0 N) g
        ==> petersson0 N k (hecke n k f) g = petersson0 N k f (hecke n k g)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `N = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN `hecke n k f = f /\ hecke n k g = g`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; HECKE_1];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `cusp_form k (congruence_subgroup_0 N) (hecke n k f) /\
    cusp_form k (congruence_subgroup_0 N) (hecke n k g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_CUSP_FORM_GAMMA0]; ALL_TAC] THEN
  ASM_SIMP_TAC[NFT_PETERSSON0_1] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `f IN cusp_forms (&k) (congruence_subgroup_1 N) /\
    f IN cusp_forms (&k) (congruence_subgroup_0 N) /\
    g IN cusp_forms (&k) (congruence_subgroup_0 N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NFT_CUSP_FORM_GAMMA0_1; GSYM MF_BRIDGE_CUSP_FORM_GAMMA0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h z. h IN cusp_forms (&k) (congruence_subgroup_0 N) /\
          z IN upper_halfplane
          ==> hecke n k h z = hecke_operator_level N n (&k) h z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MF_BRIDGE_HECKE_GAMMA0 THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 N) (&k)
      (hecke_operator_level N n (&k) f) g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 N) (&k)
      f (hecke_operator_level N n (&k) g)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `n:num`; `&k:int`; `chi_0 N`;
                   `f:complex->complex`; `g:complex->complex`]
      HECKE_OPERATOR_LEVEL_ADJOINT_CHARACTER) THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; MODULAR_FORMS_CHARACTER_CHI_0;
                 CUSP_FORMS_IMP_MODULAR_FORMS; chi_0; COMPLEX_MUL_LID];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1]]);;

let HECKE_PRIME_SELF_ADJOINT_GAMMA0 = prove
 (`!N p k f g.
        prime p /\ coprime(p,N) /\
        cusp_form k (congruence_subgroup_0 N) f /\
            cusp_form k (congruence_subgroup_0 N) g
        ==> petersson0 N k (hecke p k f) g = petersson0 N k f (hecke p k g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_CASES_TAC `1 <= k` THENL
   [MATCH_MP_TAC HECKE_SELF_ADJOINT_GAMMA0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `k = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[COPRIME_0]) THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
       (!z. z IN upper_halfplane ==> g z = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MF_BRIDGE_CUSP_FORM_GAMMA0]) THEN
    ASM_MESON_TAC[CUSP_FORMS_WEIGHT_ZERO_GEN;
                  SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                  FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `Cx(&0)` THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `petersson0 N 0 (hecke p 0 f) (\z. Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON0_EQ THEN ASM_SIMP_TAC[];
      REWRITE_TAC[NFT_PETERSSON0_ZERO]];
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `petersson0 N 0 (\z. Cx(&0)) (hecke p 0 g)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON0_EQ THEN ASM_SIMP_TAC[];
      REWRITE_TAC[NFT_PETERSSON0_ZERO]]]);;

let EIGEN_ORTHOGONAL = prove
 (`!N k n w g a b.
        1 <= k /\ ~(N = 0) /\ ~(n = 0) /\ coprime(n,N) /\
        cusp_form k (congruence_subgroup_0 N) w /\
            cusp_form k (congruence_subgroup_0 N) g /\
        (!z. z IN upper_halfplane ==> hecke n k w z = a * w z) /\
        (!z. z IN upper_halfplane ==> hecke n k g z = b * g z) /\ real b /\
        ~(petersson0 N k w g = Cx(&0))
        ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `w:complex->complex`;
                `g:complex->complex`] HECKE_SELF_ADJOINT_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `petersson0 N k (hecke n k w) g =
    petersson0 N k (\z. a * w z) (\z. Cx(&1) * g z) /\
    petersson0 N k w (hecke n k g) =
    petersson0 N k (\z. Cx(&1) * w z) (\z. b * g z)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC PETERSSON0_EQ THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PETERSSON0_SCALE; CNJ_CX] THEN
  UNDISCH_TAC `real b` THEN REWRITE_TAC[REAL_CNJ] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~(petersson0 N k w g = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The cusp forms on Gamma0(N) are spanned by the dilates of the newforms    *)
(* of the levels dividing N; the new space has a basis of newforms.          *)
(* ------------------------------------------------------------------------- *)

let NEWFORM_SPAN = prove
 (`!k. 1 <= k
       ==> !N S. ~(N = 0) /\ fspace S /\
                 (!M d h. ~(M = 0) /\ ~(d = 0) /\ (d * M) divides N /\
                          normnew M k h
                          ==> (\z. h(Cx(&d) * z)) IN S)
                 ==> !f. cusp_form k (congruence_subgroup_0 N) f ==> f IN S`,
  let dset =
   `{RESTRICTION upper_halfplane (\z. g (Cx(&d) * z)) |
     ?l. l * d divides N /\ g IN hecke_newforms (&k) l /\
         g IN cusp_forms (&k) (congruence_subgroup_0 l)}` in
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `f:complex->complex` THEN
  REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`N:num`; `&k:int`; `f:complex->complex`]
    CUSP_FORMS_CONGRUENCE_SUBGROUP_0_HECKE_NEWFORMS_DILATIONS_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:(complex->complex)->complex`) THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`; `\h:complex->complex. h`;
                 `a:(complex->complex)->complex`; dset] FSPACE_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`N:num`; `&k:int`]
        HAS_SIZE_HECKE_NEWFORMS_DILATIONS_CONGRUENCE_SUBGROUP_0) THEN
      ASM_REWRITE_TAC[HAS_SIZE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `d:num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FSPACE_UHP THEN
    EXISTS_TAC `\z:complex. (g:complex->complex) (Cx(&d) * z)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
      SUBGOAL_THEN `~(l = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[DIVIDES_ZERO; MULT_EQ_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[NFT_NORMNEW] THEN ASM_SMT_TAC[MULT_SYM];
      SIMP_TAC[RESTRICTION]];
    REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC FSPACE_UHP THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
    ASM_REWRITE_TAC[]]);;

let NEWBASIS_EXISTS = prove
 (`!M k. 1 <= k /\ ~(M = 0) ==> ?B. newbasis M k B`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{g | g IN {RESTRICTION upper_halfplane h | h IN hecke_newforms (&k) M} /\
         g IN cusp_forms (&k) (congruence_subgroup_0 M)}` THEN
  MP_TAC(ISPECL [`M:num`; `&k:int`] FINITE_HECKE_NEWFORMS) THEN
  MP_TAC(ISPECL [`M:num`; `&k:int`] HECKE_NEWFORMS_INDEPENDENT) THEN
  MP_TAC(ISPECL [`M:num`; `&k:int`] HECKE_NEWFORMS_EXPANSION) THEN
  MP_TAC(ISPECL [`&k:int`; `M:num`] IN_RESTRICTION_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `R = {RESTRICTION upper_halfplane h | h IN hecke_newforms (&k) M}` THEN
  DISCH_THEN(LABEL_TAC "mem") THEN DISCH_THEN(LABEL_TAC "expn") THEN
  DISCH_THEN(LABEL_TAC "indep") THEN DISCH_TAC THEN
  REWRITE_TAC[newbasis; fbasis; findep; VSUM_RESTRICT_SET] THEN
  ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; NFT_NEWSPACE; NFT_NORMNEW;
               FINITE_RESTRICT] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_NEWFORMS];
    X_GEN_TAC `c:(complex->complex)->complex` THEN DISCH_TAC THEN
    REMOVE_THEN "indep" (MP_TAC o SPEC
     `\g. if g IN cusp_forms (&k) (congruence_subgroup_0 M)
          then (c:(complex->complex)->complex) g else Cx(&0)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
       [GSYM(MATCH_MP th (ASSUME `z IN upper_halfplane`))]) THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:complex->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      DISCH_TAC THEN X_GEN_TAC `b:complex->complex` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `b:complex->complex`) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `f:complex->complex` THEN STRIP_TAC THEN
    EXISTS_TAC
     `\g. petersson_product_on (congruence_subgroup_1 M) (&k) f g /
          petersson_product_on (congruence_subgroup_1 M) (&k) g g` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `petersson_product_on (congruence_subgroup_1 M) (&k) f g = Cx(&0)`
     (fun th -> REWRITE_TAC[th; complex_div; COMPLEX_MUL_LZERO;
                            COMPLEX_VEC_0]) THEN
    SUBGOAL_THEN `g IN hecke_newforms (&k) M` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `&k:int`; `g:complex->complex`]
      HECKE_NEWFORMS_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MODULAR_FORMS_CHARACTER_ORTHOGONAL THEN
    MAP_EVERY EXISTS_TAC [`chi_0 M`; `c:num->complex`] THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; MODULAR_FORMS_CHARACTER_CHI_0;
                 CUSP_FORMS_IMP_MODULAR_FORMS;
                 CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
    CONJ_TAC THENL
     [DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      UNDISCH_TAC `g IN cusp_forms_character (&k) M (chi_0 M)` THEN
      ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_CHI_0];
      ASM_SMT_TAC[IN_CUSP_FORMS_CHARACTER]]]);;

(* ------------------------------------------------------------------------- *)
(* The bases of dilated newforms of the cusp forms on Gamma0(N): the text of *)
(* FLT/mf_albasis.ml, which rests on the theorems above.                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Eigenforms with different eigenvalues are independent, and so are the     *)
(* dilates h(dz) of a single form with a(1) <> 0.                            *)
(* ------------------------------------------------------------------------- *)

let ALFAM_INDEP = prove
 (`!N k (H:A->bool) form lev c.
        1 <= k /\ ~(N = 0) /\ FINITE H /\
        (!i. i IN H ==> lev i divides N /\ normnew (lev i) k (form i)) /\
        (!i j. i IN H /\ j IN H /\ ~(i = j)
               ==> ?n. ~(n = 0) /\ coprime(n,N) /\
                       ~(qcoefficient (&1) (form i) n =
                         qcoefficient (&1) (form j) n)) /\
        (!z. z IN upper_halfplane
             ==> vsum H (\i. vsum {d | d divides (N DIV lev i)}
                                  (\d. c i d * form i (Cx(&d) * z))) = Cx(&0))
        ==> !i d. i IN H /\ d divides (N DIV lev i) ==> c i d = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN H ==> ~((lev:A->num) i = 0) /\ ~(N DIV lev i = 0) /\
                   cusp_form k (congruence_subgroup_0 (lev i))
                     ((form:A->complex->complex) i) /\
                   FINITE {d | d divides (N DIV lev i)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:A` o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "normnew"))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `(lev:A->num) i`] DIVISOR_NZ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
    UNDISCH_TAC `normnew ((lev:A->num) i) k
      ((form:A->complex->complex) i)` THEN
    SIMP_TAC[normnew; newform; IN_NEWSPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i d. i IN H /\ d divides (N DIV lev i)
          ==> cusp_form k (congruence_subgroup_0 N)
                (\z. (form:A->complex->complex) i (Cx(&d) * z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `(lev:A->num) i`; `d:num`]
      DIVISOR_DILATE_FACTS) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC CUSP_FORM_GAMMA0_MONO THEN
    EXISTS_TAC `(lev:A->num) i * d` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:num`; `(lev:A->num) i`; `d:num`;
                  `(form:A->complex->complex) i`]
                    MODULAR_FORM_LEVEL_RAISE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `k:num`] EIGEN_SEPARATE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `H:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\i z. vsum {d | d divides (N DIV (lev:A->num) i)}
                (\d. (c:A->num->complex) i d *
                     (form:A->complex->complex) i (Cx(&d) * z))`;
    `\i:A. qcoefficient (&1) ((form:A->complex->complex) i)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC CUSP_FORM_VSUM THEN ASM_SIMP_TAC[IN_ELIM_THM];
      MAP_EVERY X_GEN_TAC [`i:A`; `n:num`; `z:complex`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`n:num`; `k:num`;
                     `\d z. (form:A->complex->complex) i (Cx(&d) * z)`;
                     `(c:A->num->complex) i`;
                     `{d | d divides (N DIV (lev:A->num) i)}`]
        HECKE_VSUM) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`N:num`; `(lev:A->num) i`; `d:num`]
        DIVISOR_DILATE_FACTS) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `coprime(n,d) /\ coprime(n,(lev:A->num) i)`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `(lev:A->num) i divides N` MP_TAC
        THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `d divides N` THEN UNDISCH_TAC `coprime(n,N)` THEN
        SPEC_TAC(`(lev:A->num) i`,`M:num`) THEN
        CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      MP_TAC(SPECL [`k:num`; `(lev:A->num) i`; `d:num`; `n:num`;
                    `(form:A->complex->complex) i`; `z:complex`]
        HECKE_DILATE) THEN
      ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [`(lev:A->num) i`; `k:num`;
                    `(form:A->complex->complex) i`] NORMNEW_HECKE) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
        [`n:num`; `Cx(&d) * z`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC UHP_CMUL_NUM THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:A`; `d:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `(lev:A->num) i`; `N:num`;
                 `(form:A->complex->complex) i`;
                 `{d | d divides (N DIV (lev:A->num) i)}`;
                 `(c:A->num->complex) i`] DILATE_INDEP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `normnew ((lev:A->num) i) k ((form:A->complex->complex) i)` MP_TAC
      THENL [ASM_SIMP_TAC[]; SIMP_TAC[normnew]] THEN
      DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`N:num`; `(lev:A->num) i`; `d':num`]
        DIVISOR_DILATE_FACTS) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN ASM_SIMP_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The h(dz) span S_k(Gamma0(N)).                                            *)
(* ------------------------------------------------------------------------- *)

let AL_SPAN = prove
 (`!N k B.
        1 <= k /\ ~(N = 0) /\ (!M. M divides N ==> newbasis M k (B M))
        ==> !f. cusp_form k (congruence_subgroup_0 N) f
                ==> ?c. !z. z IN upper_halfplane
                            ==> f z = vsum (alfam N B) (\b. c b * b z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(alfam N (B:num->(complex->complex)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_ALFAM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `M:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `M:num`) THEN
    ASM_REWRITE_TAC[newbasis; fbasis; findep] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:num` NEWFORM_SPAN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`N:num`;
    `{f | ?c. !z. z IN upper_halfplane
                  ==> f z = vsum (alfam N (B:num->(complex->complex)->bool))
                                 (\b. c b * b z)}`]) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM]] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FSPACE_FSPAN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`M:num`; `d:num`; `h:complex->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `M divides N /\ d divides (N DIV M)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(d * M) divides N` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC) THEN CONJ_TAC THENL
     [EXISTS_TAC `d * t:num` THEN REWRITE_TAC[MULT_AC];
      EXISTS_TAC `t:num` THEN
      SUBGOAL_THEN `(d * M) * t = M * (d * t:num)` SUBST1_TAC THENL
       [REWRITE_TAC[MULT_AC]; ASM_SIMP_TAC[DIV_MULT]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `M:num` o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "newbasis"))
        (concl th))) THEN
  ASM_REWRITE_TAC[newbasis; fbasis; findep] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:complex->complex` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "newspace"))
        (concl th) &&
    can (find_term is_exists) (concl th))) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `normnew M k h` THEN SIMP_TAC[normnew; newform];
    DISCH_THEN(X_CHOOSE_TAC `a:(complex->complex)->complex`)] THEN
  MATCH_MP_TAC FSPACE_UHP THEN
  EXISTS_TAC
   `\z. vsum ((B:num->(complex->complex)->bool) M)
             (\b. a b * b(Cx(&d) * z))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FSPACE_FSPAN THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`{f | ?c. !z. z IN upper_halfplane
                    ==> f z = vsum (alfam N (B:num->(complex->complex)->bool))
                                   (\b. c b * b z)}`;
      `\(b:complex->complex) w. b(Cx(&d) * w)`;
      `a:(complex->complex)->complex`;
      `(B:num->(complex->complex)->bool) M`] FSPACE_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FSPACE_FSPAN THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `b:complex->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC FSPAN_ELEMENT THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[alfam; IN_ELIM_THM]] THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `b:complex->complex`; `d:num`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC UHP_CMUL_NUM THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Under almo N k they are independent; the size of the family.              *)
(* ------------------------------------------------------------------------- *)

let AL_INDEP = prove
 (`!N k B.
        1 <= k /\ ~(N = 0) /\ almo N k /\
        (!M. M divides N ==> newbasis M k (B M))
        ==> findep (alfam N B) /\
            CARD(alfam N B) =
            nsum {M | M divides N}
                 (\M. CARD {d | d divides (N DIV M)} * CARD(B M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!M. M divides N
        ==> ~(M = 0) /\ ~(N DIV M = 0) /\ findep (B M) /\ FINITE (B M) /\
            FINITE {d | d divides (N DIV M)} /\
            (!h. h IN B M ==> normnew M k h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `M:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `M:num`] DIVISOR_NZ) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `M:num` o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "newbasis"))
          (concl th))) THEN
    ASM_REWRITE_TAC[newbasis; fbasis; findep] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `H = {M,h | M IN {M | M divides N} /\
               (h:complex->complex) IN B M}` THEN
  SUBGOAL_THEN `FINITE (H:num#(complex->complex)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN H /\ j IN H /\ ~(i = j)
          ==> ?n. ~(n = 0) /\ coprime(n,N) /\
                  ~(qcoefficient (&1) (SND i) n =
                    qcoefficient (&1) (SND (j:num#(complex->complex))) n)`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`M:num`; `h:complex->complex`;
                         `M':num`; `h':complex->complex`] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC
     `!n. ~(n = 0) /\ coprime(n,N)
          ==> qcoefficient (&1) (h:complex->complex) n =
              qcoefficient (&1) h' n` THENL
     [ALL_TAC; POP_ASSUM MP_TAC THEN MESON_TAC[]] THEN
    MP_TAC(SPECL [`M:num`; `M':num`; `h:complex->complex`;
                  `h':complex->complex`]
      (REWRITE_RULE[almo] (ASSUME `almo N k`))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `~(M':num = M' /\ (h:complex->complex) = h')` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC FINDEP_DISTINCT THEN
    EXISTS_TAC `(B:num->(complex->complex)->bool) M'` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!z. z IN upper_halfplane
             ==> vsum {i,d | i IN H /\ d IN {d | d divides (N DIV FST i)}}
                      (\p. c p * SND(FST p) (Cx(&(SND p)) * z)) = Cx(&0))
        ==> !p. p IN {i,d | i IN H /\ d IN {d | d divides (N DIV FST i)}}
                ==> c p = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:(num#(complex->complex))#num->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `H:num#(complex->complex)->bool`;
                   `SND:num#(complex->complex)->(complex->complex)`;
                   `FST:num#(complex->complex)->num`;
                   `\i d. (c:(num#(complex->complex))#num->complex) (i,d)`]
      ALFAM_INDEP) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "H" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`H:num#(complex->complex)->bool`;
                     `\i:num#(complex->complex).
                       {d | d divides (N DIV FST i)}`;
                     `\(i:num#(complex->complex)) (d:num).
                         (c:(num#(complex->complex))#num->complex) (i,d) *
                         SND i (Cx(&d) * z)`]
        VSUM_VSUM_PRODUCT) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
        REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
      REWRITE_TAC[FORALL_PAIR_THM];
      REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{i,d | i IN H /\ d IN {d | d divides (N DIV FST i)}}:
     (num#(complex->complex))#num->bool`;
    `\(p:(num#(complex->complex))#num) z. SND(FST p) (Cx(&(SND p)) * z)`]
   IINDEP_IMAGE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[ALFAM_IMAGE] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`H:num#(complex->complex)->bool`;
                 `\i:num#(complex->complex). {d | d divides (N DIV FST i)}`]
    CARD_DEPENDENT_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "H" THEN
  MP_TAC(ISPECL [`{M | M divides N}`; `B:num->(complex->complex)->bool`;
                 `\M. CARD {d | d divides (N DIV M)}`] NSUM_DEPENDENT_FST) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[]);;

the_interface := mf_newform_transport_saved_interface;;
