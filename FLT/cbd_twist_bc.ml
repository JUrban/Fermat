(* ========================================================================= *)
(* Langlands-Tunnell at 3: twists by a Hecke character of finite order in    *)
(* the vocabulary of the                                                     *)
(* tree (no constant of FLT/cbd_defs.ml).                                    *)
(*                                                                           *)
(* PART 1, GENERAL LEMMAS.                                                   *)
(*   SATAKE_POW_SCALE:                                                       *)
(*     the Satake power sums are homogeneous,                                *)
(*     P_n(c s, c^2 e) = c^n P_n(s,e), in every commutative ring             *)
(*   INFINITE_IDELE_ROOT_POSITIVE: an infinite idele                         *)
(*     that is positive at the real embeddings is an n-th power, for every   *)
(*     n > 0 (roots on one embedding of each conjugate pair, real positive   *)
(*     roots at the real embeddings)                                         *)
(*                                                                           *)
(* PART 2, GENERAL STATEMENTS OF FLT.                                        *)
(*   HECKE_CHARACTER_TWIST_POW          xi om^m is a Hecke character         *)
(*   HECKE_CHARACTER_TWIST_FINITE_ORDER the twist of xi by an even power of  *)
(*                                      a character of finite order is a     *)
(*                                      Hecke character with the modulus of  *)
(*                                      xi                                   *)
(*   FINITE_ORDER_HECKE_CHARACTER_INFINITE_POSITIVE                          *)
(*                                      a character of finite order is 1 on  *)
(*                                      the ideles with finite part 1 that   *)
(*                                      are positive at the real embeddings  *)
(*   FINITE_ORDER_HECKE_CHARACTER_INFINITE                                   *)
(*                                      on the ideles with finite part 1 its *)
(*                                      square is 1, and it is 1 when there  *)
(*                                      is no real embedding                 *)
(*   HECKE_CHARACTER_NORM_TRIVIAL_UNIFORMIZER_POW                            *)
(*                                      a Hecke character om of k that is 1  *)
(*                                      on the norms from l and unramified   *)
(*                                      at P has om(uniformizer at P)^f = 1  *)
(*                                      for the residue degree f of every    *)
(*                                      prime of l above P                   *)
(*   FORMAL_BASE_CHANGE_TWIST_NORM      the formal base change to l of an    *)
(*                                      eigensystem and of its twist by a    *)
(*                                      power of such a character agree      *)
(*                                      away from a finite set (any          *)
(*                                      extension of number fields, no       *)
(*                                      Galois hypothesis)                   *)
(*                                                                           *)
(* A LOCAL COPY in PART 2 (general, under the prefix CBD_TWIST_):            *)
(*   CBD_TWIST_IDELIC_NORM_PRIME_IDELE_RESIDUE_DEGREE: the idelic norm of a  *)
(*     prime idele at Q is 1 at infinity and at the primes other than the    *)
(*     prime P below Q, and has valuation f(Q|P) at P. The same statement is *)
(*     IDELIC_NORM_PRIME_IDELE_RESIDUE_DEGREE of                             *)
(*     FLT/cbd_cmp_tables_leaves.ml, a file above                            *)
(*     FLT/cbd_defs.ml that this file cannot load                            *)
(*     (IDELIC_NORM_PRIME_IDELE of FLT/artin_symbol.ml is the case of        *)
(*     residue degree 1).                                                    *)
(*                                                                           *)
(* Method. The root lemma follows TLVL_INFINITE_IDELE_ROOT of                *)
(* FLT/thetalevel.ml (fields without real embedding; that file is not        *)
(* in this closure) with the real embeddings added. The norm of a prime      *)
(* idele follows the proof of IDELIC_NORM_PRIME_IDELE of                     *)
(* FLT/artin_symbol.ml with FINITE_IDELIC_NORM_VALUATION for a general       *)
(* residue degree; the character is then read off by                         *)
(* HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS of FLT/heckechar.ml.            *)
(*                                                                           *)
(* Loading: the needs lines below are the first thirteen needs lines of      *)
(* FLT/cbd_defs.ml, in its order (FLT/heckechar.ml loaded before             *)
(* FLT/cuspspectral.ml is a known trap). Used from them:                     *)
(* FLT/heckechar.ml, eigensystem.ml, adele_basechange.ml,                    *)
(* semilocal_ideles.ml, spectralcarrier.ml (has_modulus), artin_symbol.ml    *)
(* (PRIME_IDELE_EXISTS). The file pins the numeral priorities after them and *)
(* restores the interface at its end.                                        *)
(* ========================================================================= *)

let cbd_twist_bc_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := true;;

let cbd_twist_bc_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Types of the adeles of k:A ring and of l:B ring (parsing only; removed at *)
(* the end of the file).                                                     *)
new_type_abbrev("cbdtb_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("cbdtb_bd",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;

(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Satake power sums are homogeneous.                                    *)
(* Two-step induction that carries the membership in the carrier.            *)
(* ------------------------------------------------------------------------- *)

let SATAKE_POW_SCALE = prove
 (`!(r:A ring) a b c n.
   a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
   ==> satake_pow r n (ring_mul r c a) (ring_mul r (ring_pow r c 2) b) =
       ring_mul r (ring_pow r c n) (satake_pow r n a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (satake_pow r n (a:A) b IN ring_carrier r /\
         satake_pow r (n + 1) a b IN ring_carrier r) /\
        satake_pow r n (ring_mul r c a) (ring_mul r (ring_pow r c 2) b) =
        ring_mul r (ring_pow r c n) (satake_pow r n a b) /\
        satake_pow r (n + 1) (ring_mul r c a)
                   (ring_mul r (ring_pow r c 2) b) =
        ring_mul r (ring_pow r c (n + 1)) (satake_pow r (n + 1) a b)`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; satake_pow] THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    REWRITE_TAC[num_CONV `1`; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_OF_NUM];
    FIRST_X_ASSUM(CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ADD1; ARITH_RULE `(n + 1) + 1 = n + 2`; satake_pow] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow r (c:A) n IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    ABBREV_TAC `p:A = satake_pow r n a b` THEN
    ABBREV_TAC `q:A = satake_pow r (n + 1) a b` THEN
    REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`; GSYM ADD1; ring_pow;
                num_CONV `2`; num_CONV `1`] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Roots of infinite ideles.                                                 *)
(* A unit z of the infinite adele ring that is positive at the real          *)
(* embeddings is the n-th power of a unit w: the positive real root at a     *)
(* real embedding, any complex root on one embedding of each pair of         *)
(* conjugate embeddings and its conjugate on the other. (For fields without  *)
(* real embedding this is TLVL_INFINITE_IDELE_ROOT of                        *)
(* FLT/thetalevel.ml, whose proof this one follows.)                         *)
(* ------------------------------------------------------------------------- *)

let INFINITE_IDELE_ROOT_POSITIVE = prove
 (`!(k:A ring) n z.
        ~(n = 0) /\
        ring_unit (infinite_adele_ring k) z /\
        (!g. g IN real_embeddings k ==> &0 < Re(z g))
        ==> ?w. ring_unit (infinite_adele_ring k) w /\
                !g. g IN complex_embeddings k ==> w g pow n = z g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
              IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Z"))
                    (LABEL_TAC "NZ"))
   (LABEL_TAC "POS"))) THEN
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> RESTRICTION (ring_carrier k) (cnj o g) IN complex_embeddings k /\
            RESTRICTION (ring_carrier k)
              (cnj o RESTRICTION (ring_carrier k) (cnj o g)) = g /\
            (RESTRICTION (ring_carrier k) (cnj o g) = g <=>
             g IN real_embeddings k)`
  (LABEL_TAC "F") THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ] THEN
    ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\g:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o g)`;
    `{e:A->complex | e IN complex_embeddings k /\
                     ~(e IN real_embeddings k)}`]
   INVOLUTION_SECTION_NOFIXPOINTS) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(A->complex)->bool`
   (LABEL_TAC "T" o CONJUNCT2)) THEN
  MP_TAC(GEN `a:complex`
   (SPECL [`a:complex`; `n:num`] EXISTS_COMPLEX_ROOT)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `rt:complex->complex` (LABEL_TAC "RT")) THEN
  ABBREV_TAC
   `w = RESTRICTION (complex_embeddings (k:A ring))
          (\g. if g IN real_embeddings k
               then Cx(root n (Re((z:(A->complex)->complex) g)))
               else if g IN t then (rt:complex->complex) (z g)
               else cnj(rt(z(RESTRICTION (ring_carrier k) (cnj o g)))))` THEN
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> (w:(A->complex)->complex) g =
            if g IN real_embeddings k
            then Cx(root n (Re((z:(A->complex)->complex) g)))
            else if g IN t then (rt:complex->complex) (z g)
            else cnj(rt(z(RESTRICTION (ring_carrier k) (cnj o g))))`
  (LABEL_TAC "W") THENL
   [EXPAND_TAC "w" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  EXISTS_TAC `w:(A->complex)->complex` THEN
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> (w:(A->complex)->complex) g pow n =
            (z:(A->complex)->complex) g`
  (LABEL_TAC "P") THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[GSYM CX_POW] THEN
      SUBGOAL_THEN
       `root n (Re((z:(A->complex)->complex) e)) pow n = Re(z e)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC REAL_POW_ROOT THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LT_IMP_LE THEN
        USE_THEN "POS" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL; REAL_CNJ] THEN
      USE_THEN "Z" (MP_TAC o SPEC `e:A->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "F" (MP_TAC o SPEC `e:A->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM CNJ_POW] THEN
      ASM_SIMP_TAC[CNJ_CNJ]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    USE_THEN "F" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_CASES_TAC `(e:A->complex) IN real_embeddings k` THENL
     [SUBGOAL_THEN
       `RESTRICTION (ring_carrier (k:A ring)) (cnj o (e:A->complex)) = e`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CNJ_CX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(RESTRICTION (ring_carrier (k:A ring)) (cnj o (e:A->complex)) IN
        real_embeddings k)`
    ASSUME_TAC THENL
     [USE_THEN "F" (MP_TAC o SPEC
       `RESTRICTION (ring_carrier (k:A ring)) (cnj o (e:A->complex))`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "T" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_CASES_TAC `(e:A->complex) IN t` THEN
    ASM_SIMP_TAC[CNJ_CNJ];
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "P" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO] THEN
    USE_THEN "NZ" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MESON_TAC[]]);;

(* ========================================================================= *)
(* PART 2. GENERAL STATEMENTS OF FLT.                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A multiplicative function of exponent n on the ideles is 1 on the ideles  *)
(* with finite part 1 whose infinite part is positive at the real            *)
(* embeddings: such an idele is an n-th power.                               *)
(* The proof is that of TLVL_FINITE_ORDER_CHARACTER_INFINITE of              *)
(* FLT/thetalevel.ml (fields without real embedding) with                    *)
(* INFINITE_IDELE_ROOT_POSITIVE.                                             *)
(* ------------------------------------------------------------------------- *)

let IDELE_CHARACTER_EXPONENT_INFINITE_POSITIVE = prove
 (`!(k:A ring) (chi:cbdtb_ad->complex) n.
        ~(n = 0) /\
        (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
               ==> chi(ring_mul (adele_ring k) x y) = chi x * chi y) /\
        (!x. ring_unit (adele_ring k) x ==> chi x pow n = Cx(&1))
        ==> !z. ring_unit (infinite_adele_ring k) z /\
                (!g. g IN real_embeddings k ==> &0 < Re(z g))
                ==> chi(z,ring_1(finite_adele_ring(ring_of_integers k))) =
                    Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:(A->complex)->complex` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:(A->complex)->complex`]
    INFINITE_IDELE_ROOT_POSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `u1 = ring_1(finite_adele_ring(ring_of_integers (k:A ring)))` THEN
  SUBGOAL_THEN
   `!y:(A->complex)->complex.
        ring_unit (infinite_adele_ring k) y
        ==> ring_unit (adele_ring k)
              (y,(u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "u1" THEN
    SIMP_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y y':(A->complex)->complex.
        ring_mul (adele_ring k)
          (y,(u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) (y',u1) =
        (ring_mul (infinite_adele_ring k) y y',u1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "u1" THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  ABBREV_TAC `c = (chi:cbdtb_ad->complex) (w,u1)` THEN
  SUBGOAL_THEN
   `(chi:cbdtb_ad->complex) (ring_1(infinite_adele_ring k),u1) = Cx(&1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_unit (adele_ring k)
        (ring_1(infinite_adele_ring (k:A ring)),
         (u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_1]; ALL_TAC] THEN
    UNDISCH_TAC
     `!x. ring_unit (adele_ring (k:A ring)) x
          ==> (chi:cbdtb_ad->complex) x pow n = Cx(&1)` THEN
    DISCH_THEN(MP_TAC o SPEC
     `(ring_1(infinite_adele_ring (k:A ring)),
       (u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`) THEN
    UNDISCH_TAC
     `!x y. ring_unit (adele_ring (k:A ring)) x /\ ring_unit (adele_ring k) y
            ==> (chi:cbdtb_ad->complex) (ring_mul (adele_ring k) x y) =
                chi x * chi y` THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(ring_1(infinite_adele_ring (k:A ring)),
        (u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
      `(ring_1(infinite_adele_ring (k:A ring)),
        (u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`]) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1] THEN
    SPEC_TAC(`(chi:cbdtb_ad->complex) (ring_1(infinite_adele_ring k),u1)`,
             `d:complex`) THEN
    GEN_TAC THEN ASM_CASES_TAC `d = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_ZERO] THEN CONV_TAC COMPLEX_RING;
      DISCH_TAC THEN DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
      UNDISCH_TAC `~(d = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_unit (infinite_adele_ring k)
          (RESTRICTION (complex_embeddings (k:A ring))
             (\g. (w:(A->complex)->complex) g pow j)) /\
        (chi:cbdtb_ad->complex)
        (RESTRICTION (complex_embeddings k) (\g. w g pow j),u1) = c pow j`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[complex_pow; GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
        INFINITE_ADELE_RING)))] THEN
      ASM_REWRITE_TAC[RING_UNIT_1];
      ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `RESTRICTION (complex_embeddings (k:A ring))
        (\g. (w:(A->complex)->complex) g pow (SUC j)) =
      ring_mul (infinite_adele_ring k) w
        (RESTRICTION (complex_embeddings k) (\g. w g pow j))`
    SUBST1_TAC THENL
     [REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; complex_pow];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    ASM_SIMP_TAC[complex_pow];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z = RESTRICTION (complex_embeddings (k:A ring))
          (\g. (w:(A->complex)->complex) g pow n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ring_unit (infinite_adele_ring (k:A ring)) z` THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "c" THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let FINITE_ORDER_HECKE_CHARACTER_INFINITE_POSITIVE = prove
 (`!(k:A ring) om y.
        finite_order_hecke_character k om /\
        ring_unit (infinite_adele_ring k) y /\
        (!g. g IN real_embeddings k ==> &0 < Re(y g))
        ==> om(y,ring_1(finite_adele_ring(ring_of_integers k))) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_order_hecke_character; HECKE_CHARACTER; UNIT_GROUP;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `om:cbdtb_ad->complex`; `n:num`]
    IDELE_CHARACTER_EXPONENT_INFINITE_POSITIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An infinite idele is real and not zero at a real embedding.               *)
(* ------------------------------------------------------------------------- *)

let INFINITE_IDELE_REAL_EMBEDDING = prove
 (`!(k:A ring) y g.
        ring_unit (infinite_adele_ring k) y /\ g IN real_embeddings k
        ==> real(y g) /\ ~(y g = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
              IN_ELIM_THM; REAL_EMBEDDINGS_CNJ] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_CNJ] THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* FINITE_ORDER_HECKE_CHARACTER_INFINITE: on the ideles with finite part 1   *)
(* the square of a character of finite order is 1 (the square of such an     *)
(* idele is positive at the real embeddings), and the character itself is    *)
(* 1 when there is no real embedding.                                        *)
(* ------------------------------------------------------------------------- *)

let FINITE_ORDER_HECKE_CHARACTER_INFINITE = prove
 (`!(k:A ring) om z.
   number_field k /\ finite_order_hecke_character k om /\
   ring_unit (adele_ring k) z /\
   SND z = ring_1(finite_adele_ring(ring_of_integers k))
   ==> om z pow 2 = Cx(&1) /\
       (real_embeddings k = {} ==> om z = Cx(&1))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`y:(A->complex)->complex`;
    `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC))) THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MATCH_MP_TAC FINITE_ORDER_HECKE_CHARACTER_INFINITE_POSITIVE THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY]] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_order_hecke_character]) THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(y:(A->complex)->complex,
      ring_1(finite_adele_ring(ring_of_integers (k:A ring))))`;
    `(y:(A->complex)->complex,
      ring_1(finite_adele_ring(ring_of_integers (k:A ring))))`] o
   CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1] THEN
  REWRITE_TAC[PROD_RING; COMPLEX_POW_2] THEN
  SIMP_TAC[RING_MUL_LID; RING_1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FINITE_ORDER_HECKE_CHARACTER_INFINITE_POSITIVE THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:(A->complex)->complex`; `e:A->complex`]
    INFINITE_IDELE_REAL_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_EMBEDDINGS_CNJ]; ALL_TAC] THEN
  ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
  REWRITE_TAC[REAL_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:real` SUBST1_TAC) THEN
  REWRITE_TAC[GSYM CX_MUL; RE_CX; CX_INJ; REAL_LT_SQUARE]);;

(* ------------------------------------------------------------------------- *)
(* Twists. The product of a Hecke character and a power of another is one;   *)
(* HECKE_CHARACTER_TWIST_FINITE_ORDER: for an even power of a character of   *)
(* finite order the modulus is kept, because a character of finite order     *)
(* has absolute value 1.                                                     *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_TWIST_POW = prove
 (`!(k:A ring) (xi:cbdtb_ad->complex) om m.
        hecke_character k xi /\ hecke_character k om
        ==> hecke_character k (\z. xi z * om z pow m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HECKE_CHARACTER] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; COMPLEX_POW_MUL;
               COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_POW THEN ASM_REWRITE_TAC[]);;

let HECKE_CHARACTER_TWIST_FINITE_ORDER = prove
 (`!(k:A ring) xi om md n.
   hecke_character k xi /\ has_modulus k xi md /\
   finite_order_hecke_character k om
   ==> hecke_character k (\z. xi z * om z pow (2 * n)) /\
       has_modulus k (\z. xi z * om z pow (2 * n)) md`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_CHARACTER_TWIST_POW THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ORDER_HECKE_CHARACTER_UNITARY) THEN
  REWRITE_TAC[unitary_hecke_character; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [has_modulus]) THEN
  REWRITE_TAC[has_modulus] THEN
  X_GEN_TAC `z:cbdtb_ad` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_ONE;
               REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The idelic norm of a prime idele at a prime Q of l above the prime P of   *)
(* k: it is 1 at infinity and at the primes other than P, and its valuation  *)
(* at P is the residue degree of Q. A local copy under the prefix            *)
(* CBD_TWIST_: the same statement is IDELIC_NORM_PRIME_IDELE_RESIDUE_DEGREE  *)
(* of FLT/cbd_cmp_tables_leaves.ml, which is above FLT/cbd_defs.ml           *)
(* and cannot be loaded here.                                                *)
(* ------------------------------------------------------------------------- *)

let CBD_TWIST_IDELIC_NORM_PRIME_IDELE_RESIDUE_DEGREE = prove
 (`!k:A ring l:B ring h P Q y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        y IN group_carrier(unit_group(adele_ring l)) /\
        FST y = ring_1(infinite_adele_ring l) /\
        (!Q'. prime_ideal (ring_of_integers l) Q' /\ ~(Q' = {ring_0 l}) /\
              ~(Q' = Q)
              ==> SND y Q' =
                  ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers l) Q'))) /\
        finite_adele_valuation (ring_of_integers l) Q (SND y) = &1
        ==> idelic_norm (k,l) h y IN group_carrier(unit_group(adele_ring k)) /\
            FST(idelic_norm (k,l) h y) = ring_1(infinite_adele_ring k) /\
            (!P'. prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k}) /\
                  ~(P' = P)
                  ==> SND(idelic_norm (k,l) h y) P' =
                      ring_1(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) P'))) /\
            finite_adele_valuation (ring_of_integers k) P
             (SND(idelic_norm (k,l) h y)) =
            &(residue_degree (ring_of_integers k,ring_of_integers l) h Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ dedekind_domain(ring_of_integers(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers (l:B ring)))
      (SND(y:((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `y IN group_carrier(unit_group(adele_ring (l:B ring)))` THEN
    SPEC_TAC(`y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`,
             `y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; UNIT_GROUP; IN_ELIM_THM; adele_ring;
                RING_UNIT_PROD_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q'. prime_ideal (ring_of_integers l) Q' /\ IMAGE (h:A->B) P SUBSET Q'
         ==> ~(Q' = {ring_0 l})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                   `Q':B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[idelic_norm; infinite_idelic_norm;
                    INFINITE_ADELE_RING] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `e:A->complex` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CPRODUCT_EQ_1 THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; complex_embeddings;
                                          IN_ELIM_THM];
    X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[idelic_norm; finite_idelic_norm; SND] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Q':B->bool = Q)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                     `Q:B->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':A->bool`;
                     `Q:B->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Q' = {ring_0(l:B ring)})` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P':A->bool`;
                     `Q':B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ALGEBRA_NORM_1 THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':A->bool`;
                   `Q':B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[idelic_norm; SND] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `SND(y:((B->complex)->complex)#
                          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`;
                   `P:A->bool`] FINITE_IDELIC_NORM_VALUATION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `isum {Q' | prime_ideal (ring_of_integers l) Q' /\
                 IMAGE (h:A->B) P SUBSET Q'}
           (\Q'. if Q' = Q
                 then &(residue_degree
                         (ring_of_integers k,ring_of_integers l) h Q)
                 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `Q':B->bool = Q` THEN ASM_REWRITE_TAC[] THENL
       [REWRITE_TAC[INT_MUL_RID]; ALL_TAC] THEN
      SUBGOAL_THEN
       `finite_adele_valuation (ring_of_integers l) Q'
         (SND(y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool))) = &0`
      (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q':B->bool`]
        FINITE_ADELE_VALUATION_1) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS] THEN
      REWRITE_TAC[finite_adele_valuation; FINITE_ADELE_RING] THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
      REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A Hecke character om of k that is 1 on the norms from l and unramified at *)
(* a prime P satisfies om(uniformizer at P)^f = 1 for the residue degree f   *)
(* of every prime Q of l above P: the norm z of a prime idele at Q is 1      *)
(* outside P and has valuation f at P, so om z = om(uniformizer at P)^f      *)
(* (HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS for the set of the ramified    *)
(* primes of om and the set {P}).                                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_NORM_TRIVIAL_UNIFORMIZER_POW = prove
 (`!(k:A ring) (l:B ring) (h:A->B) om P Q.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        hecke_character k om /\
        (!z. ring_unit (adele_ring l) z
             ==> om(idelic_norm (k,l) h z) = Cx(&1)) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        hecke_unramified_at k om P
        ==> om(uniformizer_idele k P) pow
            (residue_degree (ring_of_integers k,ring_of_integers l) h Q) =
            Cx(&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "hc" (el 3 ths) THEN LABEL_TAC "nm" (el 4 ths) THEN
    MAP_EVERY ASSUME_TAC
     [el 5 ths; el 6 ths; el 7 ths; el 8 ths; el 9 ths]) THEN
  SUBGOAL_THEN `~(Q = {ring_0 (l:B ring)})` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`] PRIME_IDELE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:cbdtb_bd` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
                 `y:cbdtb_bd`]
      CBD_TWIST_IDELIC_NORM_PRIME_IDELE_RESIDUE_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(om:cbdtb_ad->complex) (idelic_norm (k,l) (h:A->B) (y:cbdtb_bd)) = Cx(&1)`
  MP_TAC THENL
   [USE_THEN "nm" MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(y:cbdtb_bd) IN group_carrier(unit_group(adele_ring (l:B ring)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SPEC_TAC(`idelic_norm (k,l) (h:A->B) (y:cbdtb_bd):cbdtb_ad`,
           `z:cbdtb_ad`) THEN
  X_GEN_TAC `z:cbdtb_ad` THEN
  ABBREV_TAC
   `f = residue_degree (ring_of_integers (k:A ring),
                        ring_of_integers (l:B ring)) (h:A->B) Q` THEN
  DISCH_TAC THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "one" (el 2 ths) THEN ASSUME_TAC(el 3 ths)) THEN
  USE_THEN "hc" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  ABBREV_TAC
   `rs = {P':A->bool | prime_ideal (ring_of_integers k) P' /\
                       ~(P' = {ring_0 k}) /\
                       ~hecke_unramified_at k (om:cbdtb_ad->complex) P'}` THEN
  SUBGOAL_THEN `FINITE (rs:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "rs" THEN MATCH_MP_TAC HECKE_CHARACTER_FINITELY_RAMIFIED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((P:A->bool) IN rs)` ASSUME_TAC THENL
   [EXPAND_TAC "rs" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `om:cbdtb_ad->complex`; `rs:(A->bool)->bool`;
    `{P:A->bool}`; `z:cbdtb_ad`]
   HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[DISJOINT_INSERT; DISJOINT_EMPTY];
      EXPAND_TAC "rs" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; IN_UNION; IN_SING; DE_MORGAN_THM] THEN
      X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P':A->bool`]
        FINITE_ADELE_VALUATION_1) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
      REWRITE_TAC[finite_adele_valuation; FINITE_ADELE_RING] THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(FST(z:cbdtb_ad),
     RESTRICTION {P':A->bool | prime_ideal (ring_of_integers k) P' /\
                               ~(P' = {ring_0 k})}
       (\P'. if P' IN rs then SND z P'
             else ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P')))) =
    ring_1(adele_ring k)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
                    RING_OF_INTEGERS; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(P:A->bool) IN rs` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(om:cbdtb_ad->complex) (ring_1(adele_ring k)) = Cx(&1)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[UNIT_GROUP; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CPRODUCT_SING; GROUP_ZPOW_POW; UNIT_GROUP_POW;
                  COMPLEX_RING_POW; COMPLEX_MUL_LID] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* FORMAL_BASE_CHANGE_TWIST_NORM: the formal base change to l of the twist   *)
(* of an eigensystem of k by a power of a character of finite order that is  *)
(* 1 on the norms from l agrees with the formal base change of the           *)
(* eigensystem, outside the primes of l above the ramified primes of the     *)
(* character. At a prime Q of residue degree f above P the twist multiplies  *)
(* the two values by c^f and c^(2f) for c = om(uniformizer at P)^n           *)
(* (SATAKE_POW_SCALE), and c^f = 1.                                          *)
(* ------------------------------------------------------------------------- *)

let FORMAL_BASE_CHANGE_TWIST_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) N a b om n.
   number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
   finite_order_hecke_character k om /\
   (!z. ring_unit (adele_ring l) z ==> om(idelic_norm (k,l) h z) = Cx(&1))
   ==> agrees_away_from_finite l
         (formal_base_change (k,l) h complex_ring
            (N,(\P. om(uniformizer_idele k P) pow n * a P),
               (\P. om(uniformizer_idele k P) pow (2 * n) * b P)))
         (formal_base_change (k,l) h complex_ring (N,a,b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[formal_base_change; agrees_away_from_finite] THEN
  SUBGOAL_THEN `hecke_character (k:A ring) (om:cbdtb_ad->complex)`
  (LABEL_TAC "hc") THENL
   [ASM_SMT_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  ABBREV_TAC
   `rs = {P':A->bool | prime_ideal (ring_of_integers k) P' /\
                       ~(P' = {ring_0 k}) /\
                       ~hecke_unramified_at k (om:cbdtb_ad->complex) P'}` THEN
  SUBGOAL_THEN `FINITE (rs:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "rs" THEN MATCH_MP_TAC HECKE_CHARACTER_FINITELY_RAMIFIED THEN
    USE_THEN "hc"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `UNIONS {prime_fibre (k:A ring,l:B ring) (h:A->B) p | p IN rs}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    X_GEN_TAC `p:A->bool` THEN EXPAND_TAC "rs" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  X_GEN_TAC `Q:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "ns"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `p = {x:A | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN Q}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `hecke_unramified_at k (om:cbdtb_ad->complex) p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
    USE_THEN "ns" MP_TAC THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
    EXISTS_TAC `p:A->bool` THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "rs" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `om:cbdtb_ad->complex`; `p:A->bool`;
    `Q:B->bool`] HECKE_CHARACTER_NORM_TRIVIAL_UNIFORMIZER_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `f = residue_degree (ring_of_integers (k:A ring),
                        ring_of_integers (l:B ring)) (h:A->B) Q` THEN
  ABBREV_TAC `c = (om:cbdtb_ad->complex) (uniformizer_idele k p)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(c pow n) pow 2 = c pow (2 * n) /\
    (c pow n) pow f = Cx(&1) /\
    (c pow (2 * n)) pow f = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_POW] THEN REPEAT CONJ_TAC THENL
     [AP_TERM_TAC THEN ARITH_TAC;
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE];
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `(a:(A->bool)->complex) p`; `(b:(A->bool)->complex) p`;
    `(c:complex) pow n`; `f:num`] SATAKE_POW_SCALE) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; IN_UNIV] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_LID]);;

remove_type_abbrev "cbdtb_ad";;
remove_type_abbrev "cbdtb_bd";;
the_interface := cbd_twist_bc_saved_interface;;
type_invention_error := cbd_twist_bc_saved_tie;;
