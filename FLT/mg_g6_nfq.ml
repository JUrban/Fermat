(* ========================================================================= *)
(* The statement (NFq) of the geometry of the theorem ML_G6: over an         *)
(* algebraically closed field kf of characteristic q in which every element  *)
(* is fixed by a power of the Frobenius map, the image of the p^e-torsion of *)
(* Pic0 of the Igusa field (level M, q dividing M once) under the norm-free  *)
(* endomorphism over the field of level M DIV q has at least                 *)
(* p^(2 gi e) / (cb p^(2 gn e)) elements, cb free of e (G6_NFQ).             *)
(*                                                                           *)
(* The proof is CURVE_GALOIS_NORM_FREE_TORSION_GROWTH of                     *)
(* FLT/mg_pic0_normcon.ml for the Igusa field over the field of level        *)
(* M DIV q, which is Galois by IGUSA_GALOIS_EXTENSION of                     *)
(* FLT/mg_g6_nfq_base.ml, with the bounds for the p^e-torsion of Pic0        *)
(* of a curve over kf of FLT/mg_pic0_growth.ml: G6_TORQ_U (finite, at        *)
(* most c2 p^(2 g e) elements; read for both fields) and G6_TORQ_L (at least *)
(* p^(2 g e) / c1 elements; read for the Igusa field). The degree and the    *)
(* Kummer generator of the Igusa field are G6_IG_DEG of                      *)
(* FLT/mg_g6_gauss_igdeg.ml.                                                 *)
(*                                                                           *)
(* Loading. The prioritize calls before the needs line of                    *)
(* FLT/mg_pic0_growth.ml are such that in a fresh load the files that        *)
(* it brings are read under the numeral priorities of its own fresh load.    *)
(* ========================================================================= *)

let mg_g6_nfq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_igdeg.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_nfq_base.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_pic0_growth.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;

let mg_g6_nfq_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

let G6_NFQ = prove
 (`!(kf:C ring) M q p.
     algebraically_closed_field kf /\ prime q /\ ring_char kf = q /\
     (!a. a IN ring_carrier kf
          ==> ?e. 0 < e /\ ring_pow kf a (q EXP e) = a) /\
     ~(M = 0) /\ q divides M /\ ~(q EXP 2 divides M) /\ 5 <= M DIV q /\
     prime p /\ ~(p = q)
     ==> let ig = x1_function_field_c kf M
         and fl = x1_function_field_c kf (M DIV q) in
         let pic = curve_pic0 (kf,ig) (laurent_const kf)
         and gi = curve_genus (kf,ig) (laurent_const kf)
         and gn = curve_genus (kf,fl) (laurent_const kf) in
         ?cb. ~(cb = 0) /\
              !e. p EXP (2 * gi * e) <=
                  cb * CARD (IMAGE
                              (galois_norm_free_end (kf,ig)
                                (laurent_const kf) fl)
                              {x | x IN group_carrier pic /\
                                   group_pow pic x (p EXP e) =
                                   group_id pic}) *
                  p EXP (2 * gn * e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT) THEN
  SUBGOAL_THEN `~(M DIV q = 0)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (x1_function_field_c (kf:C ring) (M DIV q),x1_function_field_c kf M) I /\
    galois_extension
     (x1_function_field_c kf (M DIV q),x1_function_field_c kf M) I`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kf:C ring`; `M:num`; `q:num`] G6_IG_DEG) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    STRIP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IGUSA_GALOIS_EXTENSION THEN
    EXISTS_TAC `a:((1->num)->C)#((1->num)->C)->bool` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `M:num`] X1_FIELD_C_CURVE_CHAR) THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `M DIV q`] X1_FIELD_C_CURVE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_has_principal_divisors
     (kf:C ring,x1_function_field_c kf M) (laurent_const kf)`
  ASSUME_TAC THENL [ASM_MESON_TAC[CURVE_OVER_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (kf:C ring) p = ring_0 kf)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`; `q:num`; `p:num`] G6_TORQ_U) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`; `q:num`; `p:num`] G6_TORQ_L) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) (M DIV q)`;
    `laurent_const (kf:C ring)`; `q:num`; `p:num`] G6_TORQ_U) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c2:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_TAC `c3:num`) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) (M DIV q)`;
    `x1_function_field_c (kf:C ring) M`; `laurent_const (kf:C ring)`;
    `p:num`;
    `2 * curve_genus (kf:C ring,x1_function_field_c kf M) (laurent_const kf)`;
    `2 * curve_genus (kf:C ring,x1_function_field_c kf (M DIV q))
                     (laurent_const kf)`;
    `c1:num`; `c2:num`] CURVE_GALOIS_NORM_FREE_TORSION_GROWTH) THEN
  ASM_REWRITE_TAC[GSYM MULT_ASSOC]);;

the_interface := mg_g6_nfq_saved_interface;;
type_invention_error := mg_g6_nfq_saved_tie;;
