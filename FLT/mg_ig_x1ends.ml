(* ========================================================================= *)
(* The orders of j, of j - 1728 and of x^12 / Delta at the places of the     *)
(* field of the level M over an algebraically closed field kf of             *)
(* characteristic p not dividing M (5 <= M).                                 *)
(*                                                                           *)
(* Let T = x^12 / D for the image x in kf((t)) of a form of weight one on    *)
(* Gamma_1(M) with an integral q-expansion and the image D of the            *)
(* q-expansion of Delta. Then ord T >= min(0, ord j) at every place, and the *)
(* floor divisor E of 7 (ord T - min(0, ord j)) / 12 has the ratios y / x^7  *)
(* in L(E) for the images y of the forms of weight 7. There are enough of    *)
(* them, independent over kf, for the theorem on exact floors                *)
(* (FLT/mg_ig_exactfloor.ml): every floor is exact, so 12 divides ord T      *)
(* at the places where j is integral (TWELVE_DVD_ORD_OF_ORD_NONNEG_X1), and  *)
(* at each such place some form of weight 7 has D^7 / y^12 of order 0        *)
(* (X1_WEIGHT_SEVEN_FORM_ORD_ZERO), whence 3 divides the order of j and 2    *)
(* that of j - 1728 there (X1_THREE_DVD_ORD_AND_TWO_DVD_ORD_SUB). For p >= 5 *)
(* the genus formula and the bounds on the numbers of places over 0, 1728    *)
(* and infinity then leave no room in the bound of Hurwitz: a zero of        *)
(* j - j0 has the order 3 at j0 = 0, 2 at j0 = 1728 and 1 elsewhere          *)
(* (ORD_SUB_CONST_EQ_JWIDTH_X1, from the statement with the two              *)
(* divisibilities as antecedents).                                           *)
(*                                                                           *)
(* The independent forms of weight 7 are those of FLT/mg_ig_dimform.ml.      *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

let mg_ig_x1ends_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_x1div.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_exactfloor.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ig_w1form.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecautstab.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_dimform.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_x1red.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_x1width.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_x1ff.ml";;
type_invention_error := mg_ig_x1ends_saved_tie;;

let mg_ig_x1ends_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Divisibility by 12, 3 and 2 of an integer from that of its multiple by    *)
(* 7; a product of two ratios in a field.                                    *)
(* ------------------------------------------------------------------------- *)

let INT_TWELVE_DIVIDES_SEVEN_MUL = prove
 (`!t:int. (&12 divides &7 * t ==> &12 divides t) /\
           (&3 divides &7 * t ==> &3 divides t) /\
           (&2 divides &7 * t ==> &2 divides t)`,
  GEN_TAC THEN REWRITE_TAC[int_divides] THEN REPEAT CONJ_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `q:int`) THENL
   [EXISTS_TAC `&3 * t - &5 * q:int`;
    EXISTS_TAC `q - &2 * t:int`;
    EXISTS_TAC `q - &3 * t:int`] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* In a field (a / b) (b / a) = 1.                                           *)
let FIELD_DIV_MUL_DIV_SWAP = prove
 (`!r (a:A) b.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(a = ring_0 r) /\ ~(b = ring_0 r)
        ==> ring_mul r (ring_div r a b) (ring_div r b a) = ring_1 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC(RING_RULE
   `a IN ring_carrier r /\ b IN ring_carrier r /\ u IN ring_carrier r /\
    v IN ring_carrier r /\
    ring_mul r u a = ring_1 r /\ ring_mul r v b = ring_1 r
    ==> ring_mul r (ring_mul r a v) (ring_mul r b u) = ring_1 (r:A ring)`) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]);;

(* ------------------------------------------------------------------------- *)
(* The counts: the index is 3 n3 = 2 n2, the genus formula and the number r  *)
(* of forms of weight 7 give what the theorem on exact floors asks for.      *)
(* ------------------------------------------------------------------------- *)

let X1_GENUS_COUNT_ARITH = prove
 (`!ix n3 n2 cu gg r.
        6 * ix + 6 * cu <= 12 * r
        ==> ix = 3 * n3 /\ ix = 2 * n2
            ==> 2 * gg + n3 + n2 + cu = ix + 2
                ==> ~(ix = 0)
                    ==> 7 * ix + 12 <= 12 * (r + gg) /\
                        2 * gg <= r /\ ~(r = 0)`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `n3 = 2 * (n2 - n3)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(n2 - n3 = 0)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The floors of 7 (ord T - min(0, ord j)) / 12 are exact, and at every      *)
(* place a form of weight 7 has the least order that is possible.            *)
(* ------------------------------------------------------------------------- *)

let X1_WEIGHT_SEVEN_EXACT =
  let AT lab tms =
    USE_THEN lab (MP_TAC o SPECL tms) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  prove
 (`!p (kf:C ring) M f pf (pd:(1->num)->int) w.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf) /\
     is_integral_qexp modular_discriminant pd /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) w
     ==> &12 divides
         &7 * (curve_ord (x1_function_field_c kf M) w
                 (ring_div (laurent_field kf)
                    (ring_pow (laurent_field kf) (int_series_c kf pf) 12)
                    (int_series_c kf pd)) -
               min (&0) (curve_ord (x1_function_field_c kf M) w
                           (modular_jq kf))) /\
         ?gf pg. modular_form 7 (congruence_subgroup_1 M) gf /\
             is_integral_qexp gf pg /\
                 ~(int_series_c kf pg = ring_0 (laurent_field kf)) /\
                 curve_ord (x1_function_field_c kf M) w
                   (ring_div (laurent_field kf)
                      (ring_pow (laurent_field kf) (int_series_c kf pg) 12)
                      (ring_pow (laurent_field kf) (int_series_c kf pd) 7)) =
                 &7 * min (&0) (curve_ord (x1_function_field_c kf M) w
                                  (modular_jq kf))`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp ak ch m0 m5 pm wf qd pl" THEN
  USE_THEN "ak" (LABEL_TAC "fk" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hom" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ffn")
   (CONJUNCTS_THEN2 (LABEL_TAC "fx") (CONJUNCTS_THEN2 (LABEL_TAC "jc")
     (CONJUNCTS_THEN2 (LABEL_TAC "tr") (LABEL_TAC "fin"))))) THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`]
    X1_FUNCTION_FIELD_C_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(LABEL_TAC "sep" o last o CONJUNCTS) THEN
  USE_THEN "wf" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [integral_weight_one_form]) THEN
  SUBGOAL_THEN
   `int_series_c (kf:C ring) pf IN ring_carrier (laurent_field kf) /\
    int_series_c kf pd IN ring_carrier (laurent_field kf) /\
    ~(int_series_c kf pd = ring_0 (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; INT_SERIES_C_DELTA_NONZERO];
    ALL_TAC] THEN
  ABBREV_TAC `xs = int_series_c (kf:C ring) pf` THEN
  ABBREV_TAC `ds = int_series_c (kf:C ring) pd` THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`; `1`; `f:complex->complex`;
    `pf:(1->num)->int`; `pd:(1->num)->int`]
   EXISTS_DIV_POW_MIN_ORD_LE_ORD_X1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[RING_POW_1] THEN
  ABBREV_TAC
   `tt = ring_div (laurent_field (kf:C ring))
           (ring_pow (laurent_field kf) xs 12) ds` THEN
  REWRITE_TAC[INT_MUL_LID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc") (LABEL_TAC "t3")) THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`]
    EXISTS_LINEAR_INDEPENDENT_INT_SERIES_GAMMA1_OF_LE_WEIGHT7) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `7 - 1 = 6`] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `gf:num->complex->complex`
   (X_CHOOSE_THEN `pg:num->(1->num)->int`
     (CONJUNCTS_THEN2 (LABEL_TAC "g7")
       (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "cnt")))))) THEN
  SUBGOAL_THEN
   `7 * extension_degree
         (subfield_generated (x1_function_field_c (kf:C ring) M)
           (modular_jq kf INSERT IMAGE (laurent_const kf) (ring_carrier kf)),
          x1_function_field_c kf M) I + 12 <=
    12 * (r + curve_genus (kf,x1_function_field_c kf M) (laurent_const kf)) /\
    2 * curve_genus (kf,x1_function_field_c kf M) (laurent_const kf) <= r /\
    ~(r = 0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "num")
    (CONJUNCTS_THEN2 (LABEL_TAC "gn") (LABEL_TAC "rnz"))) THENL
   [SUBGOAL_THEN
     `~(extension_degree
         (subfield_generated (x1_function_field_c (kf:C ring) M)
           (modular_jq kf INSERT IMAGE (laurent_const kf) (ring_carrier kf)),
          x1_function_field_c kf M) I = 0)`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`I:(((1->num)->C)#((1->num)->C)->bool)->
           (((1->num)->C)#((1->num)->C)->bool)`;
        `subfield_generated (x1_function_field_c (kf:C ring) M)
           (modular_jq kf INSERT IMAGE (laurent_const kf) (ring_carrier kf))`;
        `x1_function_field_c (kf:C ring) M`] EXTENSION_DEGREE_EQ_0) THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`]
      FINRANK_ADJOIN_X1_EQ_INDEX_OF_ALGCLOSED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`]
      TWO_MUL_GENUS_X1_CHAR_P) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `M:num` SL2Z_INDEX_GAMMA1_PLUS_MINUS_DOUBLE_COSETS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "cnt" MP_TAC THEN MATCH_ACCEPT_TAC X1_GENUS_COUNT_ARITH;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `laurent_field (kf:C ring)`; `laurent_const (kf:C ring)`;
    `r:num`; `\i:num. int_series_c (kf:C ring) ((pg:num->(1->num)->int) i)`]
   RING_INDEPENDENT_FAMILY_NONZERO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD];
    DISCH_THEN(LABEL_TAC "ynz")] THEN
  SUBGOAL_THEN
   `!i. i < r
        ==> ring_div (laurent_field (kf:C ring))
              (ring_pow (laurent_field kf)
                 (int_series_c kf ((pg:num->(1->num)->int) i)) 12)
              (ring_pow (laurent_field kf) ds 7) IN
            ring_carrier (x1_function_field_c kf M) /\
            (!v. curve_place (kf,x1_function_field_c kf M) (laurent_const kf) v
                 ==> &7 * min (&0) (curve_ord (x1_function_field_c kf M) v
                                      (modular_jq kf)) <=
                     curve_ord (x1_function_field_c kf M) v
                       (ring_div (laurent_field kf)
                          (ring_pow (laurent_field kf)
                             (int_series_c kf (pg i)) 12)
                          (ring_pow (laurent_field kf) ds 7)))`
  (LABEL_TAC "c37") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `kf:C ring`; `M:num`; `7`; `(gf:num->complex->complex) i`;
      `(pg:num->(1->num)->int) i`; `pd:(1->num)->int`]
     EXISTS_DIV_POW_MIN_ORD_LE_ORD_X1) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN
    X_GEN_TAC `v:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (x1_function_field_c (kf:C ring) M)
        ==> z IN ring_carrier (laurent_field kf)`
  (LABEL_TAC "sub") THENL
   [REWRITE_TAC[GSYM SUBSET; X1_FIELD_CARRIER_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tt IN ring_carrier (laurent_field (kf:C ring)) /\
    ~(tt = ring_0 (laurent_field kf))`
  (CONJUNCTS_THEN2 (LABEL_TAC "tl") (LABEL_TAC "tnz")) THENL
   [CONJ_TAC THENL
     [USE_THEN "sub" MATCH_MP_TAC THEN USE_THEN "tc" ACCEPT_TAC;
      EXPAND_TAC "tt" THEN
      ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; FIELD_POW_EQ_0]];
    ALL_TAC] THEN
  ABBREV_TAC
   `bs = \i:num. ring_div (laurent_field (kf:C ring))
                   (int_series_c kf ((pg:num->(1->num)->int) i))
                   (ring_pow (laurent_field kf) xs 7)` THEN
  SUBGOAL_THEN
   `!i. i < r
        ==> (bs:num->((1->num)->C)#((1->num)->C)->bool) i IN
            ring_carrier (x1_function_field_c kf M) /\
            bs i IN ring_carrier (laurent_field kf) /\
            ~(bs i = ring_0 (laurent_field kf)) /\
            ring_mul (laurent_field kf)
              (ring_pow (laurent_field kf) (bs i) 12)
              (ring_pow (laurent_field kf) tt 7) =
            ring_div (laurent_field kf)
              (ring_pow (laurent_field kf)
                 (int_series_c kf ((pg:num->(1->num)->int) i)) 12)
              (ring_pow (laurent_field kf) ds 7)`
  (LABEL_TAC "bf") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `int_series_c (kf:C ring) ((pg:num->(1->num)->int) i) IN
      ring_carrier (laurent_field kf) /\
      ~(int_series_c kf (pg i) = ring_0 (laurent_field kf))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c /\ d ==> a /\ b /\ c /\ d`) THEN
    EXPAND_TAC "bs" THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`kf:C ring`; `M:num`; `7`; `1`; `(gf:num->complex->complex) i`;
        `f:complex->complex`; `(pg:num->(1->num)->int) i`;
        `pf:(1->num)->int`; `1`; `7`] X1_FIELD_POW_RATIO) THEN
      ASM_SIMP_TAC[RING_POW_1; ARITH];
      USE_THEN "sub" MATCH_ACCEPT_TAC;
      ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; FIELD_POW_EQ_0];
      MP_TAC(ISPECL
       [`laurent_field (kf:C ring)`; `xs:((1->num)->C)#((1->num)->C)->bool`;
        `int_series_c (kf:C ring) ((pg:num->(1->num)->int) i)`;
        `ds:((1->num)->C)#((1->num)->C)->bool`; `7`; `12`]
       FIELD_POW_RATIO_MUL) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i v. i < r /\
          curve_place (kf,x1_function_field_c (kf:C ring) M)
            (laurent_const kf) v
          ==> &12 * curve_ord (x1_function_field_c kf M) v
                      ((bs:num->((1->num)->C)#((1->num)->C)->bool) i) +
              &7 * curve_ord (x1_function_field_c kf M) v tt =
              curve_ord (x1_function_field_c kf M) v
                (ring_div (laurent_field kf)
                   (ring_pow (laurent_field kf)
                      (int_series_c kf ((pg:num->(1->num)->int) i)) 12)
                   (ring_pow (laurent_field kf) ds 7))`
  (LABEL_TAC "bord") THENL
   [MAP_EVERY X_GEN_TAC
     [`i:num`; `v:(((1->num)->C)#((1->num)->C)->bool)->bool`] THEN
    STRIP_TAC THEN AT "bf" [`i:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_pow (laurent_field (kf:C ring))
        ((bs:num->((1->num)->C)#((1->num)->C)->bool) i) 12 IN
      ring_carrier (x1_function_field_c kf M) /\
      ring_pow (laurent_field kf) tt 7 IN
      ring_carrier (x1_function_field_c kf M)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`x1_function_field_c (kf:C ring) M`;
          `(bs:num->((1->num)->C)#((1->num)->C)->bool) i`; `12`] RING_POW);
        MP_TAC(ISPECL
         [`x1_function_field_c (kf:C ring) M`;
          `tt:((1->num)->C)#((1->num)->C)->bool`; `7`] RING_POW)] THEN
      ASM_REWRITE_TAC[X1_FIELD_OPS];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`;
      `v:(((1->num)->C)#((1->num)->C)->bool)->bool`;
      `ring_pow (laurent_field (kf:C ring))
         ((bs:num->((1->num)->C)#((1->num)->C)->bool) i) 12`;
      `ring_pow (laurent_field (kf:C ring))
         (tt:((1->num)->C)#((1->num)->C)->bool) 7`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_POW_EQ_0]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`;
      `v:(((1->num)->C)#((1->num)->C)->bool)->bool`;
      `(bs:num->((1->num)->C)#((1->num)->C)->bool) i`; `12`]
     CURVE_ORD_POW) THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`;
      `v:(((1->num)->C)#((1->num)->C)->bool)->bool`;
      `tt:((1->num)->C)#((1->num)->C)->bool`; `7`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`; `modular_jq (kf:C ring)`;
    `tt:((1->num)->C)#((1->num)->C)->bool`; `7`; `12`; `r:num`;
    `bs:num->((1->num)->C)#((1->num)->C)->bool`]
   CURVE_FLOOR_EXACT_OF_INDEPENDENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[X1_FIELD_OPS; ARITH] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `v:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN
      DISCH_TAC THEN
      AT "t3" [`v:(((1->num)->C)#((1->num)->C)->bool)->bool`] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN AT "bf" [`i:num`] THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`i:num`; `v:(((1->num)->C)#((1->num)->C)->bool)->bool`] THEN
      STRIP_TAC THEN
      AT "bord"
       [`i:num`; `v:(((1->num)->C)#((1->num)->C)->bool)->bool`] THEN
      AT "c37" [`i:num`] THEN
      DISCH_THEN(MP_TAC o
        SPEC `v:(((1->num)->C)#((1->num)->C)->bool)->bool` o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`&12:int`;
        `&7 * (curve_ord (x1_function_field_c (kf:C ring) M) v tt -
               min (&0) (curve_ord (x1_function_field_c kf M) v
                           (modular_jq kf)))`;
        `--(curve_ord (x1_function_field_c (kf:C ring) M) v
              ((bs:num->((1->num)->C)#((1->num)->C)->bool) i))`]
       INT_LE_DIV_EQ) THEN
      REWRITE_TAC[INT_OF_NUM_LT; ARITH] THEN INT_ARITH_TAC;
      X_GEN_TAC `c:num->C` THEN INTRO_TAC "cc sm" THEN
      MP_TAC(ISPECL
       [`kf:C ring`; `laurent_field (kf:C ring)`; `laurent_const (kf:C ring)`;
        `r:num`;
        `\i:num. int_series_c (kf:C ring) ((pg:num->(1->num)->int) i)`;
        `ring_pow (laurent_field (kf:C ring)) xs 7`]
       RING_INDEPENDENT_FAMILY_DIV) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; RING_POW; FIELD_POW_EQ_0];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `c:num->C`) THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`kf:C ring`; `M:num`; `{i:num | i < r}`;
        `\i:num. ring_mul (laurent_field (kf:C ring))
                   (laurent_const kf ((c:num->C) i))
                   ((bs:num->((1->num)->C)#((1->num)->C)->bool) i)`]
       X1_FIELD_RING_SUM) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`x1_function_field_c (kf:C ring) M`;
          `laurent_const (kf:C ring) ((c:num->C) i)`;
          `(bs:num->((1->num)->C)#((1->num)->C)->bool) i`] RING_MUL) THEN
        REWRITE_TAC[X1_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC X1_FIELD_CONST THEN ASM_SIMP_TAC[];
          AT "bf" [`i:num`] THEN SIMP_TAC[]];
        ALL_TAC] THEN
      USE_THEN "sm" (fun th -> REWRITE_TAC[th]) THEN
      EXPAND_TAC "bs" THEN REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "nv")) THEN
  AT "ex" [`w:(((1->num)->C)#((1->num)->C)->bool)->bool`] THEN DISCH_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "nv" MP_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o
    SPEC `w:(((1->num)->C)#((1->num)->C)->bool)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`(gf:num->complex->complex) i`; `(pg:num->(1->num)->int) i`] THEN
  ASM_SIMP_TAC[] THEN
  AT "bord" [`i:num`; `w:(((1->num)->C)#((1->num)->C)->bool)->bool`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`&7 * (curve_ord (x1_function_field_c (kf:C ring) M) w tt -
           min (&0) (curve_ord (x1_function_field_c kf M) w
                       (modular_jq kf)))`;
    `&12:int`] (CONJUNCT1 INT_MUL_DIV_EQ)) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The order of x^12 / Delta at a place where j is integral.                 *)
(* ------------------------------------------------------------------------- *)

let TWELVE_DVD_ORD_OF_ORD_NONNEG_X1 = prove
 (`!p (kf:C ring) M f pf (pd:(1->num)->int) w.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf) /\
     is_integral_qexp modular_discriminant pd /\
     modular_jq kf IN ring_carrier(x1_function_field_c kf M) /\
     ring_div (laurent_field kf)
       (ring_pow (laurent_field kf) (int_series_c kf pf) 12)
       (int_series_c kf pd) IN
     ring_carrier(x1_function_field_c kf M) /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) w /\
     &0 <= curve_ord (x1_function_field_c kf M) w (modular_jq kf)
     ==> &12 divides
         curve_ord (x1_function_field_c kf M) w
           (ring_div (laurent_field kf)
              (ring_pow (laurent_field kf) (int_series_c kf pf) 12)
              (int_series_c kf pd))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
    `pf:(1->num)->int`; `pd:(1->num)->int`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
   X1_WEIGHT_SEVEN_EXACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `min (&0) (curve_ord (x1_function_field_c (kf:C ring) M) w
                (modular_jq kf)) = &0`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `&0 <= curve_ord (x1_function_field_c (kf:C ring) M) w
              (modular_jq kf)` THEN
    INT_ARITH_TAC;
    REWRITE_TAC[INT_SUB_RZERO; INT_TWELVE_DIVIDES_SEVEN_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* At a place where j is integral some form of weight 7 does not vanish.     *)
(* ------------------------------------------------------------------------- *)

let X1_WEIGHT_SEVEN_FORM_ORD_ZERO = prove
 (`!p (kf:C ring) M (pd:(1->num)->int) w.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     is_integral_qexp modular_discriminant pd /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) w /\
     &0 <= curve_ord (x1_function_field_c kf M) w (modular_jq kf)
     ==> ?gf pg. modular_form 7 (congruence_subgroup_1 M) gf /\
         is_integral_qexp gf pg /\
                 ~(int_series_c kf pg = ring_0 (laurent_field kf)) /\
                 ring_div (laurent_field kf)
                   (ring_pow (laurent_field kf) (int_series_c kf pd) 7)
                   (ring_pow (laurent_field kf) (int_series_c kf pg) 12) IN
                 ring_carrier (x1_function_field_c kf M) /\
                 curve_ord (x1_function_field_c kf M) w
                   (ring_div (laurent_field kf)
                      (ring_pow (laurent_field kf) (int_series_c kf pd) 7)
                      (ring_pow (laurent_field kf) (int_series_c kf pg) 12)) =
                 &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp ak ch m0 m5 pm qd pl jn" THEN
  USE_THEN "ak" (LABEL_TAC "fk" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] NONEMPTY_INTEGRAL_WEIGHT_ONE_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "m5" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_TAC `pf:(1->num)->int`)) THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
    `pf:(1->num)->int`; `pd:(1->num)->int`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
   X1_WEIGHT_SEVEN_EXACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `min (&0) (curve_ord (x1_function_field_c (kf:C ring) M) w
                (modular_jq kf)) = &0`
  SUBST1_TAC THENL
   [USE_THEN "jn" MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_RZERO] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `gf:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `pg:(1->num)->int` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `int_series_c (kf:C ring) pg IN ring_carrier (laurent_field kf) /\
    int_series_c kf pd IN ring_carrier (laurent_field kf) /\
    ~(int_series_c kf pd = ring_0 (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; INT_SERIES_C_DELTA_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field (kf:C ring))
      (ring_pow (laurent_field kf) (int_series_c kf pd) 7)
      (ring_pow (laurent_field kf) (int_series_c kf pg) 12) IN
    ring_carrier (x1_function_field_c kf M) /\
    ring_div (laurent_field kf)
      (ring_pow (laurent_field kf) (int_series_c kf pg) 12)
      (ring_pow (laurent_field kf) (int_series_c kf pd) 7) IN
    ring_carrier (x1_function_field_c kf M) /\
    ~(ring_div (laurent_field kf)
        (ring_pow (laurent_field kf) (int_series_c kf pd) 7)
        (ring_pow (laurent_field kf) (int_series_c kf pg) 12) =
      ring_0 (laurent_field kf)) /\
    ~(ring_div (laurent_field kf)
        (ring_pow (laurent_field kf) (int_series_c kf pg) 12)
        (ring_pow (laurent_field kf) (int_series_c kf pd) 7) =
      ring_0 (laurent_field kf)) /\
    ring_mul (laurent_field kf)
      (ring_div (laurent_field kf)
         (ring_pow (laurent_field kf) (int_series_c kf pd) 7)
         (ring_pow (laurent_field kf) (int_series_c kf pg) 12))
      (ring_div (laurent_field kf)
         (ring_pow (laurent_field kf) (int_series_c kf pg) 12)
         (ring_pow (laurent_field kf) (int_series_c kf pd) 7)) =
    ring_1 (laurent_field kf)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`kf:C ring`; `M:num`; `12`; `7`; `modular_discriminant`;
        `gf:complex->complex`;
        `pd:(1->num)->int`; `pg:(1->num)->int`; `7`; `12`]
       X1_FIELD_POW_RATIO) THEN
      ASM_REWRITE_TAC[MF_DELTA_MODULAR_FORM_GAMMA1; ARITH];
      MP_TAC(ISPECL
       [`kf:C ring`; `M:num`; `7`; `12`; `gf:complex->complex`;
        `modular_discriminant`;
        `pg:(1->num)->int`; `pd:(1->num)->int`; `12`; `7`]
       X1_FIELD_POW_RATIO) THEN
      ASM_REWRITE_TAC[MF_DELTA_MODULAR_FORM_GAMMA1; ARITH];
      ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; FIELD_POW_EQ_0];
      ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; FIELD_POW_EQ_0];
      MATCH_MP_TAC FIELD_DIV_MUL_DIV_SWAP THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `ring_div (laurent_field (kf:C ring))
       (ring_pow (laurent_field kf) (int_series_c kf pd) 7)
       (ring_pow (laurent_field kf) (int_series_c kf pg) 12)`;
    `ring_div (laurent_field (kf:C ring))
       (ring_pow (laurent_field kf) (int_series_c kf pg) 12)
       (ring_pow (laurent_field kf) (int_series_c kf pd) 7)`]
   CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`] CURVE_ORD_1) THEN
  ASM_REWRITE_TAC[X1_FIELD_OPS] THEN DISCH_THEN SUBST1_TAC THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The orders of j and of j - 1728 at a place where j is integral are        *)
(* divisible by 3 and by 2.                                                  *)
(* ------------------------------------------------------------------------- *)

let X1_THREE_DVD_ORD_AND_TWO_DVD_ORD_SUB = prove
 (`!p (kf:C ring) M w.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) w /\
     &0 <= curve_ord (x1_function_field_c kf M) w (modular_jq kf)
     ==> &3 divides
         curve_ord (x1_function_field_c kf M) w (modular_jq kf) /\
         &2 divides
         curve_ord (x1_function_field_c kf M) w
           (ring_sub (laurent_field kf) (modular_jq kf)
                     (laurent_const kf (ring_of_num kf 1728)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp ak ch m0 m5 pm pl jn" THEN
  USE_THEN "ak" (LABEL_TAC "fk" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "jc" o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN `?pd:(1->num)->int. is_integral_qexp modular_discriminant pd`
  (X_CHOOSE_THEN `pd:(1->num)->int` (LABEL_TAC "qd")) THENL
   [MESON_TAC[IS_INTEGRAL_QEXP_MF_DELTA_ETAUNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`; `pd:(1->num)->int`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
   X1_WEIGHT_SEVEN_FORM_ORD_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:complex->complex`
   (X_CHOOSE_THEN `pg:(1->num)->int` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `M:num`; `7`; `gf:complex->complex`; `pg:(1->num)->int`;
    `pd:(1->num)->int`; `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
   THREE_DVD_MUL_ORD_AND_TWO_DVD_MUL_ORD_SUB_X1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[INT_TWELVE_DIVIDES_SEVEN_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The order of a zero of j - j0 at a place where j is integral.             *)
(* ------------------------------------------------------------------------- *)

let ORD_SUB_CONST_EQ_JWIDTH_X1 = prove
 (`!p (kf:C ring) M w j0.
     prime p /\ 5 <= p /\ algebraically_closed_field kf /\
     ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     modular_jq kf IN ring_carrier(x1_function_field_c kf M) /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) w /\
     &0 <= curve_ord (x1_function_field_c kf M) w (modular_jq kf) /\
     j0 IN ring_carrier kf /\
     &1 <= curve_ord (x1_function_field_c kf M) w
             (ring_sub (laurent_field kf) (modular_jq kf)
                       (laurent_const kf j0))
     ==> curve_ord (x1_function_field_c kf M) w
           (ring_sub (laurent_field kf) (modular_jq kf)
                     (laurent_const kf j0)) =
         &(ec_jwidth kf j0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MATCH_MP_TAC ORD_SUB_CONST_EQ_JWIDTH_X1_OF_DIVIDES THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN
  X_GEN_TAC `v:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`;
    `v:(((1->num)->C)#((1->num)->C)->bool)->bool`]
   X1_THREE_DVD_ORD_AND_TWO_DVD_ORD_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]]) THENL
   [POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`;
      `v:(((1->num)->C)#((1->num)->C)->bool)->bool`;
      `modular_jq (kf:C ring)`; `ring_of_num (kf:C ring) 1728`]
     CURVE_ORD_NONNEG_OF_SUB_CONST_POS) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS; RING_OF_NUM]]);;

the_interface := mg_ig_x1ends_saved_interface;;
type_invention_error := mg_ig_x1ends_saved_tie;;
