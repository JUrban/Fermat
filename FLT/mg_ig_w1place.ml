(* ========================================================================= *)
(* Places of the function field of a group G above Gamma_1(M) over the       *)
(* complex numbers, read in the field kn of modular functions of level M.    *)
(*                                                                           *)
(* The function field of G over C embeds in kn by a homomorphism Ph that     *)
(* sends j to j and whose q-expansion at width M is the series itself in     *)
(* the variable q^M (LEVEL_N_QEXP_FIELD_EMBEDDING_COMPLEX). The field kn is  *)
(* Galois over C(j) with group the image sg of SL2(Z), so by the theorem on  *)
(* Galois covers of the line (CURVE_GALOIS_COVER_PLACES) every place P of    *)
(* the function field over a point of the j-line is the restriction of one   *)
(* given place W0 of kn over that point along sg gm o Ph for some gm in      *)
(* SL2(Z); the orders at W0 are e times the orders at P, and e is the        *)
(* number of the elements of the decomposition group of W0 that fix the      *)
(* image of the function field (LEVEL_N_PLACE_RESTRICTION).                  *)
(*                                                                           *)
(* The place of the q-expansion at width M has the M images of the powers    *)
(* of T as its decomposition group, and the order of a q-expansion is the    *)
(* order at that place (LEVEL_N_INFINITY_DECOMPOSITION). So a place P at a   *)
(* pole of j, where j has order -h, is the place of the q-expansions of the  *)
(* translates by gm; these have period h: the image of T^h fixes them        *)
(* (LEVEL_N_POLE_PLACE).                                                     *)
(*                                                                           *)
(* An element y of kn whose q-expansion is a quotient of two series that     *)
(* represent functions f1, f2 on the upper half plane is a fraction of two   *)
(* modular functions p, q of level M with p f2 = q f1 on the upper half      *)
(* plane (LEVEL_N_FRACTION_OF_QSUMS), and sg gm y is the fraction of the     *)
(* translates (LEVEL_N_FRACTION_TRANSLATE).                                  *)
(* ========================================================================= *)

let mg_ig_w1place_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ram_qbar.ml";;

let mg_ig_w1place_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The function field over the complex numbers in the field of level M.      *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_SERIES_MAP_ID = prove
 (`!M u. u IN ring_carrier(laurent_field complex_ring)
         ==> qexp_field_series_map M complex_ring (\a. a) u =
             laurent_qexpand complex_ring M u`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[qexp_field_series_map; laurent_coeffmap] THEN
  ASM_SIMP_TAC[LAURENT_OF_COEFF; FIELD_COMPLEX_RING]);;

let QEXP_FIELD_COMPLEX_IN_LAURENT = prove
 (`!G u. u IN ring_carrier(qexp_function_field_c complex_ring G)
         ==> u IN ring_carrier(laurent_field complex_ring)`,
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

let LEVEL_N_QEXP_FIELD_EMBEDDING_COMPLEX = prove
 (`!M G (kn:B ring) (f:(complex->complex)->B).
     ~(M = 0) /\ G subgroup_of modular_group /\
         principal_congruence_subgroup M SUBSET G /\
     sl2_t IN G /\ field_of_fractions (level_n_ring M,kn) f
     ==> ?Ph. ring_homomorphism
               (qexp_function_field_c complex_ring G,kn) Ph /\
              (!u. u IN ring_carrier(qexp_function_field_c complex_ring G)
                   ==> level_n_group_fixed M G kn f (Ph u) /\
                       level_n_qemb M kn f (Ph u) =
                       laurent_qexpand complex_ring M u) /\
              (!c. Ph (laurent_const complex_ring c) =
                   f (level_n_const c)) /\
              Ph (modular_jq complex_ring) = f level_n_jgen`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `complex_ring`; `\a:complex. a`; `kn:B ring`;
    `f:(complex->complex)->B`] LEVEL_N_QEXP_FIELD_EMBEDDING) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_ID;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:((1->num)->complex)#((1->num)->complex)->bool` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC QEXP_FIELD_SERIES_MAP_ID THEN
  MATCH_MP_TAC QEXP_FIELD_COMPLEX_IN_LAURENT THEN
  EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An element of the field of level M whose q-expansion is a quotient of     *)
(* two series that represent functions on the upper half plane is a          *)
(* fraction of two modular functions of level M with the same quotient.      *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_FRACTION_OF_QSUMS = prove
 (`!M (kn:B ring) (f:(complex->complex)->B) y s1 s2 f1 f2.
     ~(M = 0) /\ field_of_fractions (level_n_ring M,kn) f /\
     y IN ring_carrier kn /\
     laurent_qsums (&M) s1 f1 /\ laurent_qsums (&M) s2 f2 /\
     ring_mul (laurent_field complex_ring) (level_n_qemb M kn f y) s2 = s1
     ==> ?p q. p IN ring_carrier(level_n_ring M) /\
               q IN ring_carrier(level_n_ring M) /\
               ~(q = ring_0(level_n_ring M)) /\
               ring_mul kn (f q) y = f p /\
               !z. z IN upper_halfplane ==> p z * f2 z = q z * f1 z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "fof"; "yk"; "q1"; "q2"; "rel"] (CONJUNCTS th))) THEN
  USE_THEN "fof" (MP_TAC o SPEC `y:B` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:complex->complex`
   (X_CHOOSE_THEN `q:complex->complex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`p:complex->complex`; `q:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mono") (LABEL_TAC "qf")) THEN
  USE_THEN "mono" (LABEL_TAC "hom" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `&0 < &M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qsums (&M) (level_n_qexp M p) p /\
    laurent_qsums (&M) (level_n_qexp M q) q`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LEVEL_N_QEXP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) q IN ring_carrier kn`
  ASSUME_TAC THENL
   [USE_THEN "fof" (MP_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `level_n_qexp M p IN ring_carrier(laurent_field complex_ring) /\
    level_n_qexp M q IN ring_carrier(laurent_field complex_ring) /\
    s1 IN ring_carrier(laurent_field complex_ring) /\
    s2 IN ring_carrier(laurent_field complex_ring) /\
    level_n_qemb M kn (f:(complex->complex)->B) y IN
    ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[laurent_qsums]; ASM_SMT_TAC[laurent_qsums];
      ASM_SMT_TAC[laurent_qsums]; ASM_SMT_TAC[laurent_qsums];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kn:B ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring) (level_n_qexp M q)
      (level_n_qemb M kn (f:(complex->complex)->B) y) = level_n_qexp M p`
  (LABEL_TAC "e1") THENL
   [MP_TAC(ISPECL [`kn:B ring`; `laurent_field complex_ring`;
                   `level_n_qemb M (kn:B ring) f`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(f:(complex->complex)->B) q`; `y:B`]) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring) (level_n_qexp M p) s2 =
    ring_mul (laurent_field complex_ring) (level_n_qexp M q) s1`
  (LABEL_TAC "key") THENL
   [USE_THEN "e1" (SUBST1_TAC o SYM) THEN
    USE_THEN "rel" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qsums (&M)
      (ring_mul (laurent_field complex_ring) (level_n_qexp M q) s1)
      (\z:complex. (p:complex->complex) z * f2 z) /\
    laurent_qsums (&M)
      (ring_mul (laurent_field complex_ring) (level_n_qexp M q) s1)
      (\z:complex. (q:complex->complex) z * f1 z)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "key" (SUBST1_TAC o SYM); ALL_TAC] THEN
    MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP LAURENT_QSUMS_FUN_UNIQUE) THEN
    REWRITE_TAC[]]);;

(* The image of such a fraction under the automorphism of an element gm of   *)
(* SL2(Z) is the fraction of the translates.                                 *)

let LEVEL_N_FRACTION_TRANSLATE = prove
 (`!M (kn:B ring) (f:(complex->complex)->B) sg gm y p q f1 f2.
     ~(M = 0) /\ field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg /\ gm IN group_carrier modular_group /\
         y IN ring_carrier kn /\
     p IN ring_carrier(level_n_ring M) /\
     q IN ring_carrier(level_n_ring M) /\
     ~(q = ring_0(level_n_ring M)) /\ ring_mul kn (f q) y = f p /\
     (!z. z IN upper_halfplane ==> p z * f2 z = q z * f1 z)
     ==> level_n_translate (mat2_adj gm) p IN
         ring_carrier(level_n_ring M) /\
         level_n_translate (mat2_adj gm) q IN
         ring_carrier(level_n_ring M) /\
         ~(level_n_translate (mat2_adj gm) q = ring_0(level_n_ring M)) /\
         ring_mul kn (f (level_n_translate (mat2_adj gm) q)) (sg gm y) =
         f (level_n_translate (mat2_adj gm) p) /\
         !z. z IN upper_halfplane
             ==> level_n_translate (mat2_adj gm) p z *
                 f2 (fractional_linear (mat2_adj gm) z) =
                 level_n_translate (mat2_adj gm) q z *
                 f1 (fractional_linear (mat2_adj gm) z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "fof"; "act"; "gm"; "yk"; "pr"; "qr"; "q0"; "rel"; "pt"]
        (CONJUNCTS th))) THEN
  SUBGOAL_THEN `mat2_adj gm IN
      group_carrier modular_group` (LABEL_TAC "adj") THENL
   [ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
  USE_THEN "act" (MP_TAC o SPEC `gm:mat2` o
    GEN_REWRITE_RULE I [level_n_action]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "aut") (LABEL_TAC "tr"))) THEN
  SUBGOAL_THEN
   `level_n_translate (mat2_adj gm) p IN ring_carrier(level_n_ring M) /\
    level_n_translate (mat2_adj gm) q IN ring_carrier(level_n_ring M)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LEVEL_N_TRANSLATE_IN_RING]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_monomorphism (kn,kn) ((sg:mat2->B->B) gm)` MP_TAC THENL
   [USE_THEN "aut" MP_TAC THEN REWRITE_TAC[ring_automorphism] THEN
    REWRITE_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "shom") (LABEL_TAC "sinj")) THEN
  USE_THEN "fof" (MP_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fhom") (LABEL_TAC "finj")) THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) q IN ring_carrier kn`
  (LABEL_TAC "fq") THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:mat2->B->B) gm (f p) = f (level_n_translate (mat2_adj gm) p) /\
    sg gm (f q) = f (level_n_translate (mat2_adj gm) q)`
  (CONJUNCTS_THEN2 (LABEL_TAC "tp") (LABEL_TAC "tq")) THENL
   [CONJ_TAC THEN USE_THEN "tr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN(LABEL_TAC "z") THEN
    USE_THEN "q0" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "qr" (fun qr -> USE_THEN "finj" (fun th ->
      MP_TAC(MATCH_MP th qr))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "fq" (fun fq -> USE_THEN "sinj" (fun th ->
      MP_TAC(MATCH_MP th fq))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "tq" SUBST1_TAC THEN USE_THEN "z" SUBST1_TAC THEN
    USE_THEN "fhom" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
    USE_THEN "tp" (SUBST1_TAC o SYM) THEN
    USE_THEN "tq" (SUBST1_TAC o SYM) THEN
    USE_THEN "rel" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "shom" (fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    USE_THEN "fq" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "yk" ACCEPT_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP LEVEL_N_TRANSLATE_APPLY th]) THEN
    USE_THEN "pt" MATCH_MP_TAC THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Counting: an order that is a number of embeddings, against the           *)
(* ramification and the decomposition group.                                 *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_COUNT_ARITH = prove
 (`!(o1:int) o2 a b s e.
        o2 = &s /\ o1 = &a /\ o2 = &e * o1 /\ a * b = s /\ &0 < o1
        ==> b = e`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `o2:int = &s` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `o1:int = &a` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ; INT_OF_NUM_LT] THEN
  ASM_CASES_TAC `s = e * a` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [MULT_SYM] THEN
  REWRITE_TAC[EQ_MULT_LCANCEL] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A place P of the function field of G over a point c of the x-line (x an   *)
(* element whose image generates the same field as j over the constants) is  *)
(* the restriction of a given place W0 of kn over that point along sg gm o   *)
(* Ph; the orders at W0 are e times the orders at P, and e counts the        *)
(* elements of the decomposition group of W0 that fix the image.             *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_PLACE_RESTRICTION = prove
 (`!M G (kn:B ring) (f:(complex->complex)->B) sg Ph x c W0 P.
     ~(M = 0) /\ G subgroup_of modular_group /\
         congruence_subgroup_1 M SUBSET G /\
     field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg /\
     ring_homomorphism (qexp_function_field_c complex_ring G,kn) Ph /\
     (!a. Ph (laurent_const complex_ring a) = f (level_n_const a)) /\
     x IN ring_carrier(qexp_function_field_c complex_ring G) /\
     subfield_generated kn
       (Ph x INSERT IMAGE (f o level_n_const) (:complex)) =
     subfield_generated kn
       (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)) /\
     curve_place (complex_ring,kn) (f o level_n_const) W0 /\
     &0 < curve_ord kn W0 (ring_sub kn (Ph x) (f (level_n_const c))) /\
     curve_place (complex_ring,qexp_function_field_c complex_ring G)
                 (laurent_const complex_ring) P /\
     &0 < curve_ord (qexp_function_field_c complex_ring G) P
            (ring_sub (qexp_function_field_c complex_ring G) x
                      (laurent_const complex_ring c))
     ==> ?gm e.
           gm IN group_carrier modular_group /\ 0 < e /\
           P = {y | y IN ring_carrier(qexp_function_field_c complex_ring G) /\
                    sg gm (Ph y) IN W0} /\
           (!y. y IN ring_carrier(qexp_function_field_c complex_ring G)
                ==> curve_ord kn W0 (sg gm (Ph y)) =
                    &e * curve_ord (qexp_function_field_c complex_ring G)
                                   P y) /\
           CARD {s | s IN group_carrier
                           (galois_group
                             (subfield_generated kn
                               (f level_n_jgen INSERT
                                IMAGE (f o level_n_const) (:complex)),kn)
                             I) /\
                     IMAGE s W0 = W0 /\
                     !y. y IN ring_carrier
                               (qexp_function_field_c complex_ring G)
                         ==> s (sg gm (Ph y)) = sg gm (Ph y)} = e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "sub"; "g1"; "fof"; "act"; "hom"; "pc"; "xin"; "seq";
         "pw"; "ow"; "pp"; "op"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `field_extension (complex_ring,qexp_function_field_c complex_ring G)
                    (laurent_const complex_ring)`
  (LABEL_TAC "fe") THENL
   [MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `G:mat2->bool`]
      QEXP_FIELD_CURVE_FACTS) THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                  COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                  CX_MUL];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `fb = qexp_function_field_c complex_ring G` THEN
  USE_THEN "fof"
   (LABEL_TAC "ext" o MATCH_MP LEVEL_N_CONST_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `kt = subfield_generated kn
          ((f:(complex->complex)->B) level_n_jgen INSERT
           IMAGE (f o level_n_const) (:complex))` THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fin" (el 0 cs) THEN LABEL_TAC "gal" (el 1 cs) THEN
    LABEL_TAC "gi" (el 2 cs)) THEN
  SUBGOAL_THEN
   `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) x IN
    ring_carrier kn`
  (LABEL_TAC "tin") THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. ring_homomorphism (fb,kn) g /\
        (!a. g (laurent_const complex_ring a) =
             (f:(complex->complex)->B) (level_n_const a)) /\
        g (x:((1->num)->complex)#((1->num)->complex)->bool) = Ph x
        ==> field_extension (fb,kn) g /\ finite_extension (fb,kn) g /\
            (!s. s IN group_carrier(galois_group (fb,kn) g)
                 ==> s IN group_carrier(galois_group (kt,kn) I))`
  (LABEL_TAC "emb") THENL
   [X_GEN_TAC `g:(((1->num)->complex)#((1->num)->complex)->bool)->B` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
      `kn:B ring`; `laurent_const complex_ring`;
      `(f:(complex->complex)->B) o level_n_const`;
      `x:((1->num)->complex)#((1->num)->complex)->bool`;
      `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) x`;
      `g:(((1->num)->complex)#((1->num)->complex)->bool)->B`]
     CURVE_GALOIS_EMBEDDING_FACTS) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
    `kn:B ring`; `laurent_const complex_ring`;
    `(f:(complex->complex)->B) o level_n_const`;
    `x:((1->num)->complex)#((1->num)->complex)->bool`;
    `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) x`;
    `c:complex`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `W0:B->bool`] CURVE_GALOIS_COVER_PLACES) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM;
              ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  USE_THEN "seq" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:(((1->num)->complex)#((1->num)->complex)->bool)->B` THEN
    STRIP_TAC THEN MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    USE_THEN "emb" (MP_TAC o SPEC
     `g:(((1->num)->complex)#((1->num)->complex)->bool)->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "c1" (el 0 cs) THEN LABEL_TAC "c3" (el 2 cs) THEN
    LABEL_TAC "c5" (el 4 cs)) THEN
  USE_THEN "c3" (MP_TAC o SPEC
   `P:(((1->num)->complex)#((1->num)->complex)->bool)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g:(((1->num)->complex)#((1->num)->complex)->bool)->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "gh") (CONJUNCTS_THEN2 (LABEL_TAC "gc")
     (CONJUNCTS_THEN2 (LABEL_TAC "gx") (LABEL_TAC "gP"))))) THEN
  USE_THEN "emb" (MP_TAC o SPEC
   `g:(((1->num)->complex)#((1->num)->complex)->bool)->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gfe")
   (CONJUNCTS_THEN2 (LABEL_TAC "gfin") (LABEL_TAC "ggal"))) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
    `kn:B ring`; `laurent_const complex_ring`;
    `(f:(complex->complex)->B) o level_n_const`;
    `x:((1->num)->complex)#((1->num)->complex)->bool`;
    `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) x`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `g:(((1->num)->complex)#((1->num)->complex)->bool)->B`]
   CURVE_GALOIS_EMBEDDING_CONJUGATE) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM] THEN
  USE_THEN "seq" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:B->B` (CONJUNCTS_THEN2
   (fun th -> USE_THEN "gi" (fun gi ->
      MP_TAC(REWRITE_RULE[gi; IN_IMAGE] th)))
   (LABEL_TAC "gr"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "gm"))) THEN
  SUBGOAL_THEN
   `curve_place (complex_ring,kn)
      ((g:(((1->num)->complex)#((1->num)->complex)->bool)->B) o
       laurent_const complex_ring) W0`
  (LABEL_TAC "pw2") THENL
   [USE_THEN "pw" MP_TAC THEN REWRITE_TAC[curve_place; o_THM] THEN
    USE_THEN "gc" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier fb
        ==> ((g:(((1->num)->complex)#((1->num)->complex)->bool)->B) y IN
             W0 <=> y IN P)`
  (LABEL_TAC "gw") THENL
   [USE_THEN "gP" (SUBST1_TAC o SYM) THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = ramification_index
         (subring_generated fb
           (P:(((1->num)->complex)#((1->num)->complex)->bool)->bool),
          subring_generated (kn:B ring) W0)
         (g:(((1->num)->complex)#((1->num)->complex)->bool)->B)
         {y | y IN W0 /\ (y = ring_0 kn \/ ~(ring_inv kn y IN W0))}` THEN
  SUBGOAL_THEN
   `0 < e /\
    !y. y IN ring_carrier fb
        ==> curve_ord kn W0
             ((g:(((1->num)->complex)#((1->num)->complex)->bool)->B) y) =
            &e * curve_ord fb P y`
  (CONJUNCTS_THEN2 (LABEL_TAC "epos") (LABEL_TAC "eord")) THENL
   [EXPAND_TAC "e" THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`complex_ring`;
        `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
        `kn:B ring`; `laurent_const complex_ring`;
        `g:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
        `P:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
        `W0:B->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL
       [`complex_ring`;
        `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
        `kn:B ring`; `laurent_const complex_ring`;
        `g:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
        `P:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
        `W0:B->bool`] CURVE_ORD_RESTRICT) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "c5" (MP_TAC o SPEC
   `g:(((1->num)->complex)#((1->num)->complex)->bool)->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "gP" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "nA") THEN
  MP_TAC(ISPECL
   [`complex_ring`; `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
    `kn:B ring`; `laurent_const complex_ring`;
    `(f:(complex->complex)->B) o level_n_const`;
    `x:((1->num)->complex)#((1->num)->complex)->bool`;
    `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) x`;
    `g:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `W0:B->bool`] CURVE_GALOIS_EMBEDDING_COUNT) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM] THEN
  USE_THEN "seq" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "gP" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "cnt") THEN
  SUBGOAL_THEN `laurent_const complex_ring c IN ring_carrier fb`
  (LABEL_TAC "cin") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `complex_ring` THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    USE_THEN "fe" (ACCEPT_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord kn W0
      (ring_sub kn
        ((Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) x)
        ((f:(complex->complex)->B) (level_n_const c))) =
    &e * curve_ord fb P (ring_sub fb x (laurent_const complex_ring c))`
  (LABEL_TAC "e0") THENL
   [USE_THEN "eord" (MP_TAC o SPEC
     `ring_sub fb (x:((1->num)->complex)#((1->num)->complex)->bool)
                  (laurent_const complex_ring c)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    USE_THEN "gh" (fun th -> MP_TAC(SPECL
     [`x:((1->num)->complex)#((1->num)->complex)->bool`;
      `laurent_const complex_ring c`]
     (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "gx" SUBST1_TAC THEN
    USE_THEN "gc" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {s | s IN group_carrier
                    (galois_group (fb,kn)
                      (g:(((1->num)->complex)#((1->num)->complex)->bool)
                         ->B)) /\
              IMAGE s W0 = W0} = e`
  (LABEL_TAC "be") THENL
   [USE_THEN "c1" (fun c1 -> USE_THEN "nA" (fun na ->
      USE_THEN "e0" (fun e0 -> USE_THEN "cnt" (fun cnt ->
        USE_THEN "op" (fun op ->
          ACCEPT_TAC(MATCH_MP LEVEL_N_COUNT_ARITH
            (CONJ c1 (CONJ na (CONJ e0 (CONJ cnt op)))))))))) ;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`gm:mat2`; `e:num`] THEN
  USE_THEN "gm" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "epos" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gP" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
    ASM_CASES_TAC
     `(y:((1->num)->complex)#((1->num)->complex)->bool) IN
      ring_carrier fb` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "gr" (fun th -> FIRST_ASSUM(fun yin ->
      REWRITE_TAC[MATCH_MP th yin]));
    X_GEN_TAC `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
    DISCH_TAC THEN
    USE_THEN "gr" (fun th -> FIRST_ASSUM(fun yin ->
      REWRITE_TAC[GSYM(MATCH_MP th yin)])) THEN
    USE_THEN "eord" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "be" (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `s:B->B` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `IMAGE (s:B->B) W0 = W0` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "fx")) THEN
      REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_TAC THEN
      USE_THEN "gr" (fun th -> FIRST_ASSUM(fun yin ->
        REWRITE_TAC[MATCH_MP th yin])) THEN
      USE_THEN "fx" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC "sg") THEN CONJ_TAC THENL
       [USE_THEN "ggal" MATCH_MP_TAC THEN USE_THEN "sg" ACCEPT_TAC;
        USE_THEN "sg" (MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
        DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
        MATCH_MP_TAC MONO_FORALL THEN
        X_GEN_TAC `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
        ASM_CASES_TAC
         `(y:((1->num)->complex)#((1->num)->complex)->bool) IN
          ring_carrier fb` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "gr" (fun th -> FIRST_ASSUM(fun yin ->
          REWRITE_TAC[MATCH_MP th yin]))]]]);;

(* ------------------------------------------------------------------------- *)
(* The images of the powers T^i, i < M, are distinct automorphisms.          *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_ACTION_TPOW_INJ = prove
 (`!M (kn:B ring) (f:(complex->complex)->B) sg i j.
     ~(M = 0) /\ field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg /\ i < M /\ j < M /\
     sg (ring_mat2 (&1) (&i) (&0) (&1)) = sg (ring_mat2 (&1) (&j) (&0) (&1))
     ==> i = j`,
  let lemma = prove
   (`!M (kn:B ring) (f:(complex->complex)->B) sg i j.
       ~(M = 0) /\ field_of_fractions (level_n_ring M,kn) f /\
       level_n_action M kn f sg /\ i <= j /\ j < M /\
       sg (ring_mat2 (&1) (&i) (&0) (&1):mat2) =
           sg (ring_mat2 (&1) (&j) (&0) (&1):mat2)
       ==> i = j`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(sg:mat2->B->B) (ring_mat2 (&1) (&(j - i)) (&0) (&1):mat2) =
        I` ASSUME_TAC
    THENL
     [MP_TAC(ISPECL
       [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
        `(ring_mat2 (&1) (&(j - i)) (&0) (&1):mat2)`;
        `(ring_mat2 (&1) (&i) (&0) (&1):mat2)`] LEVEL_N_ACTION_MUL) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION; GSYM MAT2_TPOW_ADD;
                      INT_OF_NUM_ADD] THEN
      ASM_SIMP_TAC[SUB_ADD] THEN
      MP_TAC(ISPECL
       [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`]
       LEVEL_N_ACTION_INVERSES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `(ring_mat2 (&1) (&j) (&0) (&1):mat2)` o
                 CONJUNCT2) THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION; FUN_EQ_THM; o_THM; I_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
      `(ring_mat2 (&1) (&(j - i)) (&0) (&1):mat2)`] LEVEL_N_ACTION_EQ_I) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP GAMMAN_PLUS_MINUS_DIVIDES) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; GSYM num_divides] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MAP_EVERY UNDISCH_TAC [`i <= j`; `j < M`] THEN ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(SPECL [`i:num`; `j:num`] LE_CASES) THENL
   [ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The place of the q-expansion at width M: every power of T keeps it, its   *)
(* decomposition group over C(j) consists of the images of the M powers      *)
(* T^i, i < M, and the order of a q-expansion is the order at the place      *)
(* (the place is unramified in the variable q_M: e = 1, since 1/j has order  *)
(* M in q_M and the decomposition group has M elements).                     *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_INFINITY_TPOW_STABLE = prove
 (`!M (kn:B ring) (f:(complex->complex)->B) sg i.
     ~(M = 0) /\ field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg
     ==> IMAGE (sg (ring_mat2 (&1) (&i) (&0) (&1)))
               (laurent_valuation_set kn (level_n_qemb M kn f)) =
         laurent_valuation_set kn (level_n_qemb M kn f)`,
  REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "fof"; "act"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `IMAGE ((sg:mat2->B->B) sl2_t)
          (laurent_valuation_set kn (level_n_qemb M kn f)) =
    laurent_valuation_set kn (level_n_qemb M kn f)`
  (LABEL_TAC "sT") THENL
   [MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`; `sl2_t`]
      LEVEL_N_ACTION_IN_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[MAT2_T_IN_SL2Z] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP])
     (CONJUNCTS_THEN2 (LABEL_TAC "tin") (LABEL_TAC "tr"))) THEN
    MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
      LEVEL_N_QEMB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mono") (LABEL_TAC "qf")) THEN
    MATCH_MP_TAC LAURENT_VALUATION_SET_IMAGE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`level_n_ring M`; `kn:B ring`; `f:(complex->complex)->B`;
      `level_n_qemb M (kn:B ring) f`; `(sg:mat2->B->B) sl2_t`]
     LAURENT_ORD_FRACTION_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:complex->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `level_n_translate (mat2_adj sl2_t) a IN ring_carrier(level_n_ring M)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `level_n_qemb M kn (f:(complex->complex)->B)
        ((sg:mat2->B->B) sl2_t (f a)) =
      level_n_qexp M (level_n_translate (mat2_adj sl2_t) a) /\
      level_n_qemb M kn f (f a) = level_n_qexp M a`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC LEVEL_N_QEXP_TRANSLATE_T_ORD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [MP_TAC(ISPECL
     [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`]
     LEVEL_N_ACTION_INVERSES) THEN
    ASM_REWRITE_TAC[MAT2_TPOW_0] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[IMAGE_I];
    REWRITE_TAC[GSYM INT_OF_NUM_SUC; MAT2_TPOW_ADD; MAT2_TPOW_1] THEN
    MP_TAC(ISPECL
     [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
      `(ring_mat2 (&1) (&i) (&0) (&1):mat2)`; `sl2_t`] LEVEL_N_ACTION_MUL) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION; MAT2_T_IN_SL2Z] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[IMAGE_o]]);;

let LEVEL_N_INFINITY_DECOMPOSITION = prove
 (`!M (kn:B ring) (f:(complex->complex)->B) sg.
     ~(M = 0) /\ field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg
     ==> curve_place (complex_ring,kn) (f o level_n_const)
           (laurent_valuation_set kn (level_n_qemb M kn f)) /\
         curve_ord kn (laurent_valuation_set kn (level_n_qemb M kn f))
           (ring_inv kn (f level_n_jgen)) = &M /\
         (!y. y IN ring_carrier kn /\ ~(y = ring_0 kn)
              ==> laurent_ord complex_ring (level_n_qemb M kn f y) =
                  curve_ord kn
                   (laurent_valuation_set kn (level_n_qemb M kn f)) y) /\
         (!s. s IN group_carrier
                    (galois_group
                      (subfield_generated kn
                        (f level_n_jgen INSERT
                         IMAGE (f o level_n_const) (:complex)),kn) I) /\
              IMAGE s (laurent_valuation_set kn (level_n_qemb M kn f)) =
              laurent_valuation_set kn (level_n_qemb M kn f)
              ==> ?i. i < M /\ s = sg (ring_mat2 (&1) (&i) (&0) (&1)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "fof"; "act"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `kt = subfield_generated kn
          ((f:(complex->complex)->B) level_n_jgen INSERT
           IMAGE (f o level_n_const) (:complex))` THEN
  POP_ASSUM(LABEL_TAC "dkt") THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fin" (el 0 cs) THEN LABEL_TAC "gal" (el 1 cs) THEN
    LABEL_TAC "gi" (el 2 cs) THEN LABEL_TAC "ghom" (el 3 cs)) THEN
  USE_THEN "fof"
   (LABEL_TAC "ext" o MATCH_MP LEVEL_N_CONST_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_JGEN_SUB_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0")
   (LABEL_TAC "tin" o CONJUNCT1)) THEN
  SUBGOAL_THEN `field (kn:B ring)` (LABEL_TAC "fk") THENL
   [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv kn ((f:(complex->complex)->B) level_n_jgen) IN ring_carrier kn`
  (LABEL_TAC "iin") THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub kn (ring_inv kn ((f:(complex->complex)->B) level_n_jgen))
                (ring_0 kn) =
    ring_inv kn (f level_n_jgen)`
  (LABEL_TAC "e0") THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_INFINITY_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 (LABEL_TAC "e1")
   (CONJUNCTS_THEN2 (LABEL_TAC "pW") (LABEL_TAC "oW")))) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB_JGEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "jnz") (LABEL_TAC "jord"))) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mono" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `1`] LEVEL_N_INFINITY_TPOW_STABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MAT2_TPOW_1] THEN DISCH_THEN(LABEL_TAC "sx") THEN
  SUBGOAL_THEN
   `!i. IMAGE ((sg:mat2->B->B) (ring_mat2 (&1) (&i) (&0) (&1):mat2))
              (laurent_valuation_set kn (level_n_qemb M kn f)) =
        laurent_valuation_set kn (level_n_qemb M kn f)`
  (LABEL_TAC "si") THENL
   [GEN_TAC THEN MATCH_MP_TAC LEVEL_N_INFINITY_TPOW_STABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `W0 = laurent_valuation_set kn
          (level_n_qemb M kn (f:(complex->complex)->B))` THEN
  SUBGOAL_THEN
   `~(ring_inv kn ((f:(complex->complex)->B) level_n_jgen) = ring_0 kn)`
  (LABEL_TAC "inz") THENL [ASM_SIMP_TAC[FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&e * curve_ord kn W0
          (ring_inv kn ((f:(complex->complex)->B) level_n_jgen)) = &M`
  (LABEL_TAC "eX") THENL
   [USE_THEN "oW" (MP_TAC o SPEC
     `ring_inv kn ((f:(complex->complex)->B) level_n_jgen)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`complex_ring`; `kn:B ring`; `level_n_qemb M (kn:B ring) f`;
      `(f:(complex->complex)->B) level_n_jgen`]
     LAURENT_ORD_MONOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < M` (LABEL_TAC "mpos") THENL
   [ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < curve_ord kn W0
          (ring_inv kn ((f:(complex->complex)->B) level_n_jgen)) /\
    curve_ord kn W0 (ring_inv kn (f level_n_jgen)) <= &M`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC INT_DIVISOR_BOUNDS THEN EXISTS_TAC `e:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kn:B ring`; `(f:(complex->complex)->B) level_n_jgen`;
    `IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex)`]
   SUBFIELD_GENERATED_INSERT_RING_INV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "ext" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  USE_THEN "dkt" (fun dk ->
    DISCH_THEN(LABEL_TAC "kinv" o REWRITE_RULE[dk])) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `ring_inv kn ((f:(complex->complex)->B) level_n_jgen)`; `Cx(&0)`;
    `modular_group`; `sg:mat2->B->B`; `sl2_t`; `M:num`; `W0:B->bool`]
   CURVE_GALOIS_COVER_STABILIZER_POWERS) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM; SL2Z_GROUP;
              MODULAR_GROUP_POW_T;
              ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  USE_THEN "kinv" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MAT2_T_IN_SL2Z] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`; `(ring_mat2 (&1) (&i) (&0) (&1):mat2)`]
      LEVEL_N_ACTION_EQ_I) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP GAMMAN_PLUS_MINUS_DIVIDES) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; GSYM num_divides] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MAP_EVERY UNDISCH_TAC [`0 < i`; `i < M`] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "stab") THEN
  SUBGOAL_THEN
   `{s | s IN group_carrier(galois_group (kt,kn) I) /\ IMAGE s W0 = W0} =
    IMAGE (\i. (sg:mat2->B->B) (ring_mat2 (&1) (&i) (&0) (&1):mat2))
        {i | i < M}`
  (LABEL_TAC "seteq") THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `s:B->B` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(fun th -> USE_THEN "stab" (fun st ->
        MP_TAC(MATCH_MP st th))) THEN
      MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [USE_THEN "gi" SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `(ring_mat2 (&1) (&i) (&0) (&1):mat2)` THEN
        REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
        USE_THEN "si" (fun th -> REWRITE_TAC[th])]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {s | s IN group_carrier(galois_group (kt,(kn:B ring)) I) /\
              IMAGE s W0 = W0} = M`
  (LABEL_TAC "cM") THENL
   [USE_THEN "seteq" SUBST1_TAC THEN
    MP_TAC(ISPECL
           [`\i. (sg:mat2->B->B) (ring_mat2 (&1) (&i) (&0) (&1):mat2)`;
            `{i:num | i < M}`]
      CARD_IMAGE_INJ) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LEVEL_N_ACTION_TPOW_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `ring_inv kn ((f:(complex->complex)->B) level_n_jgen)`; `Cx(&0)`;
    `W0:B->bool`] CURVE_GALOIS_COVER_STABILIZER_CARD) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM;
              ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  USE_THEN "kinv" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "e0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "cM" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "XM") THEN
  SUBGOAL_THEN `e = 1` SUBST_ALL_TAC THENL
   [USE_THEN "eX" MP_TAC THEN USE_THEN "XM" SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`e:num`; `1`; `M:num`] EQ_MULT_RCANCEL) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pW" ACCEPT_TAC;
    USE_THEN "XM" ACCEPT_TAC;
    USE_THEN "oW" MP_TAC THEN REWRITE_TAC[INT_MUL_LID];
    USE_THEN "stab" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A set of natural numbers that is closed under sums and differences and    *)
(* contains M > 0 is the set of the multiples of a divisor d of M; below M   *)
(* it has M / d elements.                                                    *)
(* ------------------------------------------------------------------------- *)

let NUM_PERIOD_SET_CARD = prove
 (`!(Q:num->bool) M.
        ~(M = 0) /\ Q 0 /\ Q M /\
        (!a b. Q a /\ Q b ==> Q (a + b)) /\
        (!a b. Q a /\ Q (a + b) ==> Q b)
        ==> ?d. 0 < d /\ Q d /\ CARD {i | i < M /\ Q i} * d = M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "q0"; "qM"; "add"; "sub"] (CONJUNCTS th))) THEN
  MP_TAC(SPEC `\d. 0 < d /\ (Q:num->bool) d` num_WOP) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "dpos") (LABEL_TAC "qd"))
   (LABEL_TAC "min"))) THEN
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!k. (Q:num->bool) (k * d)` (LABEL_TAC "mul") THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (Q:num->bool) i <=> i MOD d = 0` (LABEL_TAC "iff") THENL
   [X_GEN_TAC `i:num` THEN EQ_TAC THENL
     [DISCH_THEN(LABEL_TAC "qi") THEN
      MP_TAC(SPECL [`i:num`; `d:num`] DIVISION) THEN
      ANTS_TAC THENL [USE_THEN "dpos" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dv" o SYM) (LABEL_TAC "md")) THEN
      SUBGOAL_THEN `(Q:num->bool) (i MOD d)` (LABEL_TAC "qr") THENL
       [USE_THEN "sub" MATCH_MP_TAC THEN EXISTS_TAC `i DIV d * d` THEN
        USE_THEN "mul" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "dv" SUBST1_TAC THEN USE_THEN "qi" ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "min" (MP_TAC o SPEC `i MOD d`) THEN
      USE_THEN "md" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "qr" (fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
      REWRITE_TAC[MOD_EQ_0] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
      USE_THEN "mul" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `M MOD d = 0` MP_TAC THENL
   [USE_THEN "iff" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "qM" ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MOD_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
  USE_THEN "iff" (fun th -> REWRITE_TAC[th; MOD_EQ_0]) THEN
  SUBGOAL_THEN
   `{i | i < e * d /\ ?q. i = q * d} = IMAGE (\k. k * d) {k | k < e}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `i:num` THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
       (X_CHOOSE_THEN `k:num` SUBST1_TAC)) THEN
      REWRITE_TAC[LT_MULT_RCANCEL] THEN STRIP_TAC THEN
      EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `k:num`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
        USE_THEN "dpos" MP_TAC THEN ARITH_TAC;
        SMT_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD (IMAGE (\k. k * d) {k | k < e}) = e` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\k:num. k * d`; `{k:num | k < e}`] CARD_IMAGE_INJ) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[EQ_MULT_RCANCEL] THEN
    USE_THEN "dpos" MP_TAC THEN ARITH_TAC;
    REFL_TAC]);;

let LEVEL_N_FIX_CANCEL = prove
 (`!(a:B->B) a' b x.
        (!z. a' (a z) = z) /\ a x = x /\ a (b x) = x ==> b x = x`,
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A place P of the function field of G at a pole of j, where j has order    *)
(* -h: it is the place of the q-expansions at width M of the translates by   *)
(* some gm in SL2(Z); the order of such a q-expansion is e times the order   *)
(* at P with e h = M, and the image of T^h fixes the translates (they have   *)
(* period h).                                                                *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_POLE_PLACE = prove
 (`!M G (kn:B ring) (f:(complex->complex)->B) sg Ph P.
     ~(M = 0) /\ G subgroup_of modular_group /\
         congruence_subgroup_1 M SUBSET G /\
     field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg /\
     ring_homomorphism (qexp_function_field_c complex_ring G,kn) Ph /\
     (!a. Ph (laurent_const complex_ring a) = f (level_n_const a)) /\
     Ph (modular_jq complex_ring) = f level_n_jgen /\
     curve_place (complex_ring,qexp_function_field_c complex_ring G)
                 (laurent_const complex_ring) P /\
     curve_ord (qexp_function_field_c complex_ring G) P
               (modular_jq complex_ring) < &0
     ==> ?gm e h.
           gm IN group_carrier modular_group /\ e * h = M /\
           curve_ord (qexp_function_field_c complex_ring G) P
                     (modular_jq complex_ring) = -- &h /\
           (!y. y IN ring_carrier(qexp_function_field_c complex_ring G) /\
                ~(y = ring_0(qexp_function_field_c complex_ring G))
                ==> laurent_ord complex_ring
                      (level_n_qemb M kn f (sg gm (Ph y))) =
                    &e * curve_ord (qexp_function_field_c complex_ring G)
                                   P y) /\
           (!y. y IN ring_carrier(qexp_function_field_c complex_ring G)
                ==> sg (ring_mat2 (&1) (&h) (&0) (&1)) (sg gm (Ph y)) =
                    sg gm (Ph y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "sub"; "g1"; "fof"; "act"; "hom"; "pc"; "pj"; "pp"; "op"]
        (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `G:mat2->bool`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fe" (el 4 cs) THEN LABEL_TAC "jin" (el 5 cs)) THEN
  ABBREV_TAC `fb = qexp_function_field_c complex_ring G` THEN
  POP_ASSUM(LABEL_TAC "dfb") THEN
  SUBGOAL_THEN
   `field (fb:(((1->num)->complex)#((1->num)->complex)->bool)ring) /\
    field (kn:B ring)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ffb") (LABEL_TAC "fk")) THENL
   [ASM_SMT_TAC[field_extension; field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN `~(modular_jq complex_ring = ring_0 fb)` (LABEL_TAC "jnz")
  THENL
   [DISCH_TAC THEN REMOVE_THEN "op" MP_TAC THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv fb (modular_jq complex_ring) IN ring_carrier fb`
  (LABEL_TAC "xin") THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B)
      (ring_inv fb (modular_jq complex_ring)) =
    ring_inv kn ((f:(complex->complex)->B) level_n_jgen)`
  (LABEL_TAC "pinv") THENL
   [USE_THEN "pj" (SUBST1_TAC o SYM) THEN
    USE_THEN "hom" (fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_INV th)) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_JGEN_SUB_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0")
   (LABEL_TAC "tin" o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `ring_inv kn ((f:(complex->complex)->B) level_n_jgen) IN ring_carrier kn`
  (LABEL_TAC "iin") THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  USE_THEN "fof"
   (LABEL_TAC "ext" o MATCH_MP LEVEL_N_CONST_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gi" o el 2 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_INFINITY_DECOMPOSITION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "pW" (el 0 cs) THEN LABEL_TAC "XM" (el 1 cs) THEN
    LABEL_TAC "oW" (el 2 cs) THEN LABEL_TAC "stab" (el 3 cs)) THEN
  SUBGOAL_THEN
   `!i. IMAGE ((sg:mat2->B->B) (ring_mat2 (&1) (&i) (&0) (&1):mat2))
              (laurent_valuation_set kn (level_n_qemb M kn f)) =
        laurent_valuation_set kn (level_n_qemb M kn f)`
  (LABEL_TAC "si") THENL
   [GEN_TAC THEN MATCH_MP_TAC LEVEL_N_INFINITY_TPOW_STABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kn:B ring`; `(f:(complex->complex)->B) level_n_jgen`;
    `IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex)`]
   SUBFIELD_GENERATED_INSERT_RING_INV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "ext" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "kinv") THEN
  ABBREV_TAC
   `W0 = laurent_valuation_set kn
          (level_n_qemb M kn (f:(complex->complex)->B))` THEN
  POP_ASSUM(LABEL_TAC "dW0") THEN
  ABBREV_TAC
   `kt = subfield_generated kn
          ((f:(complex->complex)->B) level_n_jgen INSERT
           IMAGE (f o level_n_const) (:complex))` THEN
  POP_ASSUM(LABEL_TAC "dkt") THEN
  SUBGOAL_THEN `0 < M` (LABEL_TAC "mpos") THENL
   [ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `laurent_const complex_ring (Cx(&0)) = ring_0 fb`
  (LABEL_TAC "l0") THENL
   [USE_THEN "fe" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
      MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
    `laurent_const complex_ring`;
    `P:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
    `modular_jq complex_ring`] CURVE_ORD_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "oinv") THEN
  SUBGOAL_THEN
   `&0 < curve_ord fb P
          (ring_sub fb (ring_inv fb (modular_jq complex_ring))
                       (laurent_const complex_ring (Cx(&0))))`
  (LABEL_TAC "xpos") THENL
   [USE_THEN "l0" SUBST1_TAC THEN
    USE_THEN "xin" (fun th -> REWRITE_TAC[MATCH_MP RING_SUB_RZERO th]) THEN
    USE_THEN "oinv" SUBST1_TAC THEN USE_THEN "op" MP_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < curve_ord kn W0
          (ring_sub kn
            ((Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B)
               (ring_inv fb (modular_jq complex_ring)))
            ((f:(complex->complex)->B) (level_n_const (Cx(&0)))))`
  (LABEL_TAC "wpos") THENL
   [USE_THEN "pinv" SUBST1_TAC THEN USE_THEN "c0" SUBST1_TAC THEN
    USE_THEN "iin" (fun th -> REWRITE_TAC[MATCH_MP RING_SUB_RZERO th]) THEN
    USE_THEN "XM" SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated kn
     ((Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B)
        (ring_inv fb (modular_jq complex_ring)) INSERT
      IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex)) = kt`
  (LABEL_TAC "seq") THENL
   [USE_THEN "pinv" SUBST1_TAC THEN USE_THEN "kinv" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `ring_inv fb (modular_jq complex_ring)`; `Cx(&0)`; `W0:B->bool`;
    `P:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
   LEVEL_N_PLACE_RESTRICTION) THEN
  USE_THEN "dfb" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dkt" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` (X_CHOOSE_THEN `e:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "gm") (CONJUNCTS_THEN2 (LABEL_TAC "epos")
     (CONJUNCTS_THEN2 (LABEL_TAC "Peq") (CONJUNCTS_THEN2 (LABEL_TAC "eord")
       (LABEL_TAC "card"))))))) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `gm:mat2`]
    LEVEL_N_ACTION_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gperm")
   (CONJUNCTS_THEN2 (LABEL_TAC "gaut") (K ALL_TAC))) THEN
  SUBGOAL_THEN `ring_monomorphism (kn,kn) ((sg:mat2->B->B) gm)` MP_TAC THENL
   [USE_THEN "gaut" MP_TAC THEN REWRITE_TAC[ring_automorphism] THEN
    REWRITE_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ghom") (LABEL_TAC "ginj")) THEN
  SUBGOAL_THEN
   `(sg:mat2->B->B) gm (ring_inv kn ((f:(complex->complex)->B) level_n_jgen)) =
    ring_inv kn (f level_n_jgen)`
  (LABEL_TAC "gfix") THENL
   [SUBGOAL_THEN
     `(sg:mat2->B->B) gm IN group_carrier(galois_group (kt,kn) I)`
    MP_TAC THENL
     [USE_THEN "gi" SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `gm:mat2` THEN USE_THEN "gm" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "kinv" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    USE_THEN "iin" (fun th -> REWRITE_TAC[th; IN_INSERT]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&M:int = &e * --(curve_ord fb P (modular_jq complex_ring))`
  (LABEL_TAC "eM") THENL
   [USE_THEN "eord" (MP_TAC o SPEC
     `ring_inv fb (modular_jq complex_ring)`) THEN
    ANTS_TAC THENL [USE_THEN "xin" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "pinv" SUBST1_TAC THEN USE_THEN "gfix" SUBST1_TAC THEN
    USE_THEN "XM" SUBST1_TAC THEN USE_THEN "oinv" SUBST1_TAC THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:mat2->B->B) (ring_mat2 (&1) (&0) (&0) (&1):mat2) = I /\
       sg (ring_mat2 (&1) (&M) (&0) (&1):mat2) = I /\
    (!a b. sg (ring_mat2 (&1) (&(a + b)) (&0) (&1):mat2) =
           sg (ring_mat2 (&1) (&a) (&0) (&1):mat2) o
               sg (ring_mat2 (&1) (&b) (&0) (&1):mat2)) /\
    (!a z. sg (mat2_adj (ring_mat2 (&1) (&a) (&0) (&1):mat2))
     (sg (ring_mat2 (&1) (&a) (&0) (&1):mat2) z) = z)`
  (CONJUNCTS_THEN2 (LABEL_TAC "t0") (CONJUNCTS_THEN2 (LABEL_TAC "tM")
    (CONJUNCTS_THEN2 (LABEL_TAC "tadd") (LABEL_TAC "tinv")))) THENL
   [MP_TAC(ISPECL
     [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`]
     LEVEL_N_ACTION_INVERSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "id") (LABEL_TAC "inv")) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[MAT2_TPOW_0] THEN USE_THEN "id" ACCEPT_TAC;
      MP_TAC(ISPECL
       [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
        `(ring_mat2 (&1) (&M) (&0) (&1):mat2)`] LEVEL_N_ACTION_EQ_I) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN DISJ1_TAC THEN
      REWRITE_TAC[IN_GAMMAN] THEN
      REPEAT CONJ_TAC THEN TRY INT_ARITH_TAC THEN CONV_TAC INTEGER_RULE;
      REPEAT GEN_TAC THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD; MAT2_TPOW_ADD] THEN
      MATCH_MP_TAC LEVEL_N_ACTION_MUL THEN
      MAP_EVERY EXISTS_TAC
       [`M:num`; `kn:B ring`; `f:(complex->complex)->B`] THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
      REPEAT GEN_TAC THEN
      USE_THEN "inv" (MP_TAC o SPEC `(ring_mat2 (&1) (&a) (&0) (&1):mat2)`)
      THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION; FUN_EQ_THM; o_THM; I_THM] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\i. !y. y IN ring_carrier
                  (fb:(((1->num)->complex)#((1->num)->complex)->bool)ring)
            ==> (sg:mat2->B->B) (ring_mat2 (&1) (&i) (&0) (&1):mat2)
                (sg gm (Ph y))
                =
                sg gm (Ph y)` NUM_PERIOD_SET_CARD) THEN
  DISCH_THEN(MP_TAC o SPEC `M:num`) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [USE_THEN "m0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "t0" (fun th -> REWRITE_TAC[th; I_THM]) THEN
    USE_THEN "tM" (fun th -> REWRITE_TAC[th; I_THM]) THEN
    USE_THEN "tadd" (fun th -> REWRITE_TAC[th; o_THM]) THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      X_GEN_TAC `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_TAC THEN MATCH_MP_TAC LEVEL_N_FIX_CANCEL THEN
      MAP_EVERY EXISTS_TAC
       [`(sg:mat2->B->B) (ring_mat2 (&1) (&a) (&0) (&1):mat2)`;
        `(sg:mat2->B->B) (mat2_adj (ring_mat2 (&1) (&a) (&0) (&1):mat2))`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num` (CONJUNCTS_THEN2 (LABEL_TAC "hpos")
   (CONJUNCTS_THEN2 (LABEL_TAC "qh") (LABEL_TAC "ch")))) THEN
  SUBGOAL_THEN
   `CARD {i | i < M /\
              !y. y IN ring_carrier
                        (fb:(((1->num)->complex)#((1->num)->complex)->bool)
                            ring)
                  ==> (sg:mat2->B->B) (ring_mat2 (&1) (&i) (&0) (&1):mat2)
                      (sg gm (Ph y)) =
                      sg gm (Ph y)} = e`
  (LABEL_TAC "ce") THENL
   [USE_THEN "card" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`\i. (sg:mat2->B->B) (ring_mat2 (&1) (&i) (&0) (&1):mat2)`;
      `{i | i < M /\
            !y. y IN ring_carrier
                      (fb:(((1->num)->complex)#((1->num)->complex)->bool)
                          ring)
                ==> (sg:mat2->B->B) (ring_mat2 (&1) (&i) (&0) (&1):mat2)
                    (sg gm (Ph y)) =
                    sg gm (Ph y)}`] CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC LEVEL_N_ACTION_TPOW_INJ THEN
        MAP_EVERY EXISTS_TAC
         [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
          `sg:mat2->B->B`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < M}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `s:B->B` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 SUBST1_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fx")))) THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "gi" SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `(ring_mat2 (&1) (&i) (&0) (&1):mat2)` THEN
        REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
        USE_THEN "si" (fun th -> REWRITE_TAC[th]);
        USE_THEN "fx" ACCEPT_TAC];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1")
       (CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "fx"))) THEN
      USE_THEN "s1" (fun s1 -> USE_THEN "s2" (fun s2 ->
        USE_THEN "stab" (fun st -> MP_TAC(MATCH_MP st (CONJ s1 s2))))) THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "fx" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `e * h = M` (LABEL_TAC "ehM") THENL
   [USE_THEN "ch" MP_TAC THEN USE_THEN "ce" SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(e = 0)` (LABEL_TAC "enz") THENL
   [USE_THEN "epos" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`gm:mat2`; `e:num`; `h:num`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gm" ACCEPT_TAC;
    USE_THEN "ehM" ACCEPT_TAC;
    USE_THEN "eM" MP_TAC THEN USE_THEN "ehM" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN
    USE_THEN "enz" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC;
    X_GEN_TAC `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) y IN
      ring_carrier kn /\ ~(Ph y = ring_0 kn)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC
         `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring` THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
          `kn:B ring`;
          `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`]
         FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
        REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
        DISCH_THEN(MP_TAC o SPEC
         `y:((1->num)->complex)#((1->num)->complex)->bool` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:mat2->B->B) gm (Ph (y:((1->num)->complex)#((1->num)->complex)->bool))
      IN ring_carrier kn /\
      ~(sg gm (Ph y) = ring_0 kn)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "gperm" (fun th ->
          REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ginj" (fun th -> ASM_SIMP_TAC[th])];
      ALL_TAC] THEN
    USE_THEN "oW" (MP_TAC o SPEC
     `(sg:mat2->B->B) gm
        (Ph (y:((1->num)->complex)#((1->num)->complex)->bool))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "eord" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "qh" ACCEPT_TAC]);;

the_interface := mg_ig_w1place_saved_interface;;
type_invention_error := mg_ig_w1place_saved_tie;;
