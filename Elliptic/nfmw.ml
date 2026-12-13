(* ========================================================================= *)
(* The Mordell-Weil theorem over number fields (MORDELL_WEIL_NUMBER_FIELD):  *)
(* for every number field k and every Weierstrass curve with coefficients in *)
(* k and Delta <> 0, the group E(k) is finitely generated.                   *)
(*                                                                           *)
(* The naive height h(P) = nf_height k (x(P)), h(O) = 0 (nf_echeight),       *)
(* satisfies |h(2P) - 4 h(P)| <= c and                                       *)
(* h(P+Q) + h(P-Q) <= 2 h(P) + 2 h(Q) + d on an integral model               *)
(* (NF_ECHEIGHT_DOUBLE, NF_ECHEIGHT_PARALLELOGRAM, from the duplication and  *)
(* Kummer forms of echeight.ml written as binary forms and NF_BINFORM_UPPER, *)
(* NF_BINFORM_LOWER, NF_KUMMER_GAUSS), and has the Northcott property        *)
(* (NF_ECHEIGHT_FINITE). With the Tate normalization of canheight.ml any     *)
(* abelian group with such a height and G = S + mG for a finite S is         *)
(* finitely generated (GROUP_HEIGHT_MORDELL_WEIL).                           *)
(*                                                                           *)
(* Weak Mordell-Weil for y^2 = x (x^2 + a x + b) with a, b in O_k            *)
(* (NF_ISOG2_WEAK_MORDELL_WEIL): the 2-isogeny descent of mordell.ml         *)
(* (EC_ISOG2_WEAK_MORDELL_WEIL) with the Kummer values in K(S,2) for S the   *)
(* primes containing b (a^2 - 4 b), which is finite by                       *)
(* NUMBER_FIELD_KSM_FINITE.                                                  *)
(*                                                                           *)
(* Reductions: complete the square (EC_FIELD_SQUARE_FORM); if the cubic has  *)
(* no root in k, pass to the number field k[t]/(f) (NF_CUBIC_NUMBER_FIELD,   *)
(* CUBIC_RING_ROOT), E(k) being a subgroup of the group over the extension   *)
(* (EC_BASE_CHANGE_FINITELY_GENERATED); move the root to 0                   *)
(* (EC_FIELD_TRANSLATE_ROOT) and scale to integral coefficients              *)
(* (NF_EC_INTEGRAL_SCALE).                                                   *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfheight.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ectorsion.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfmw_iface = !the_interface;;
let ellport_nfmw_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The naive height on E(k).                                                 *)
(* ------------------------------------------------------------------------- *)

(* The naive height on a Weierstrass curve over k: h(O) = 0 and              *)
(* h((x,y)) = h(x).                                                          *)

let nf_echeight = define
 `(nf_echeight (k:A ring) NONE = &0) /\
  (nf_echeight k (SOME(x:A,y:A)) = nf_height k x)`;;

(* ------------------------------------------------------------------------- *)
(* Expanding binary forms of small degree.                                   *)
(* ------------------------------------------------------------------------- *)

let NFEH_NUMSEG_SUC_CONV tm =
  match tm with
    Comb(Comb(Const("..",_),_),n)
      when is_numeral n && dest_small_numeral n > 0 ->
        RAND_CONV(TOP_DEPTH_CONV num_CONV) tm
  | _ -> failwith "NFEH_NUMSEG_SUC_CONV";;

let NFEH_RING_SUM_NUMSEG = prove
 (`(!r f:num->A.
      (!i. f i IN ring_carrier r)
      ==> ring_sum r (0..2) f = ring_add r (ring_add r (f 0) (f 1)) (f 2)) /\
   (!r f:num->A.
      (!i. f i IN ring_carrier r)
      ==> ring_sum r (0..3) f =
          ring_add r (ring_add r (ring_add r (f 0) (f 1)) (f 2)) (f 3)) /\
   (!r f:num->A.
      (!i. f i IN ring_carrier r)
      ==> ring_sum r (0..4) f =
          ring_add r (ring_add r (ring_add r (ring_add r (f 0) (f 1)) (f 2))
                                 (f 3)) (f 4))`,
  REPEAT STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV NFEH_NUMSEG_SUC_CONV) THEN
  ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let NFEH_RING_BINFORM_EXPAND = prove
 (`(!r c x z:A.
      (!i. c i IN ring_carrier r) /\ x IN ring_carrier r /\ z IN ring_carrier r
      ==> ring_binform r 3 c (x,z) =
          ring_add r
           (ring_add r
             (ring_add r (ring_mul r (c 0) (ring_pow r z 3))
                         (ring_mul r (c 1) (ring_mul r x (ring_pow r z 2))))
             (ring_mul r (c 2) (ring_mul r (ring_pow r x 2) z)))
           (ring_mul r (c 3) (ring_pow r x 3))) /\
   (!r c x z:A.
      (!i. c i IN ring_carrier r) /\ x IN ring_carrier r /\ z IN ring_carrier r
      ==> ring_binform r 4 c (x,z) =
          ring_add r
           (ring_add r
             (ring_add r
               (ring_add r (ring_mul r (c 0) (ring_pow r z 4))
                           (ring_mul r (c 1) (ring_mul r x (ring_pow r z 3))))
               (ring_mul r (c 2)
                 (ring_mul r (ring_pow r x 2) (ring_pow r z 2))))
             (ring_mul r (c 3) (ring_mul r (ring_pow r x 3) z)))
           (ring_mul r (c 4) (ring_pow r x 4)))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ring_binform] THEN
  (SUBGOAL_THEN
    `!d i. ring_mul r (c i)
            (ring_mul r (ring_pow r x i) (ring_pow r z (d - i)))
           IN ring_carrier (r:A ring)`
   ASSUME_TAC THENL
    [REPEAT GEN_TAC THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
     ASM_SIMP_TAC[NFEH_RING_SUM_NUMSEG]]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN RING_TAC);;

let NFEH_RING_BIBINFORM_EXPAND = prove
 (`!r c x1 z1 x2 z2:A.
      (!i j. c i j IN ring_carrier r) /\
      x1 IN ring_carrier r /\ z1 IN ring_carrier r /\
      x2 IN ring_carrier r /\ z2 IN ring_carrier r
      ==> ring_bibinform r 2 c (x1,z1,x2,z2) =
          ring_add r
           (ring_add r
             (ring_add r
               (ring_add r
                 (ring_mul r (c 0 0)
                   (ring_mul r (ring_pow r z1 2) (ring_pow r z2 2)))
                 (ring_mul r (c 0 1)
                   (ring_mul r (ring_pow r z1 2) (ring_mul r x2 z2))))
               (ring_mul r (c 0 2)
                 (ring_mul r (ring_pow r z1 2) (ring_pow r x2 2))))
             (ring_add r
               (ring_add r
                 (ring_mul r (c 1 0)
                   (ring_mul r (ring_mul r x1 z1) (ring_pow r z2 2)))
                 (ring_mul r (c 1 1)
                   (ring_mul r (ring_mul r x1 z1) (ring_mul r x2 z2))))
               (ring_mul r (c 1 2)
                 (ring_mul r (ring_mul r x1 z1) (ring_pow r x2 2)))))
           (ring_add r
             (ring_add r
               (ring_mul r (c 2 0)
                 (ring_mul r (ring_pow r x1 2) (ring_pow r z2 2)))
               (ring_mul r (c 2 1)
                 (ring_mul r (ring_pow r x1 2) (ring_mul r x2 z2))))
             (ring_mul r (c 2 2)
               (ring_mul r (ring_pow r x1 2) (ring_pow r x2 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_bibinform] THEN
  SUBGOAL_THEN
   `!i j. ring_mul r (c i j)
           (ring_mul r (ring_mul r (ring_pow r x1 i) (ring_pow r z1 (2 - i)))
                       (ring_mul r (ring_pow r x2 j) (ring_pow r z2 (2 - j))))
          IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NFEH_RING_SUM_NUMSEG; RING_SUM; RING_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Membership in a subring, and expansion of all binary forms in a goal      *)
(* whose coefficient functions are explicit conditionals.                    *)
(* ------------------------------------------------------------------------- *)

let NFEH_SUBRING_TAC =
  let ths = [IN_SUBRING_ADD; IN_SUBRING_SUB; IN_SUBRING_MUL; IN_SUBRING_NEG;
             IN_SUBRING_POW; IN_SUBRING_NUM; IN_SUBRING_0; IN_SUBRING_1] in
  REPEAT(FIRST(map MATCH_MP_TAC ths) THEN ASM_REWRITE_TAC[] THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[];;

let NFEH_FORM_EXPAND_TAC =
  let exps = CONJUNCTS NFEH_RING_BINFORM_EXPAND @
             [NFEH_RING_BIBINFORM_EXPAND] in
  let tac th =
    W(fun (asl,w) ->
       let t = find_term (can (PART_MATCH (lhand o rand) th)) w in
       MP_TAC(PART_MATCH (lhand o rand) th t) THEN
       ANTS_TAC THENL
        [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
         REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
         REPEAT COND_CASES_TAC THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
         DISCH_THEN SUBST1_TAC]) in
  REPEAT(FIRST(map tac exps)) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The resultant certificates of EC_RESULTANT_CERT_B and EC_RESULTANT_CERT_X *)
(* with the cofactors written as binary cubic forms (coefficients extracted  *)
(* with sympy), for b's in a subring s.                                      *)
(* ------------------------------------------------------------------------- *)

let NFEH_RESULTANT_BINFORMS = prove
 (`!r s b2 b4 b6 b8:A.
        s subring_of r /\ b2 IN s /\ b4 IN s /\ b6 IN s /\ b8 IN s /\
        ring_mul r (ring_of_num r 4) b8 =
        ring_sub r (ring_mul r b2 b6) (ring_pow r b4 2)
        ==> ?g1 g2 g3 g4.
              (!i. g1 i IN s /\ g2 i IN s /\ g3 i IN s /\ g4 i IN s) /\
              !x z.
                x IN ring_carrier r /\ z IN ring_carrier r
                ==> ring_add r
                     (ring_mul r (ring_binform r 3 g1 (x,z))
                       (ring_sub r (ring_sub r (ring_sub r (ring_pow r x 4)
                         (ring_mul r b4
                           (ring_mul r (ring_pow r x 2) (ring_pow r z 2))))
                         (ring_mul r (ring_of_num r 2)
                           (ring_mul r b6 (ring_mul r x (ring_pow r z 3)))))
                         (ring_mul r b8 (ring_pow r z 4))))
                     (ring_mul r (ring_binform r 3 g2 (x,z))
                       (ring_add r (ring_add r (ring_add r
                         (ring_mul r (ring_of_num r 4)
                           (ring_mul r (ring_pow r x 3) z))
                         (ring_mul r b2
                           (ring_mul r (ring_pow r x 2) (ring_pow r z 2))))
                         (ring_mul r (ring_of_num r 2)
                           (ring_mul r b4 (ring_mul r x (ring_pow r z 3)))))
                         (ring_mul r b6 (ring_pow r z 4)))) =
                    ring_mul r
                     (ring_pow r
                       (ring_sub r
                         (ring_mul r (ring_of_num r 9)
                           (ring_mul r b2 (ring_mul r b4 b6)))
                         (ring_add r (ring_mul r (ring_pow r b2 2) b8)
                           (ring_add r
                             (ring_mul r (ring_of_num r 8) (ring_pow r b4 3))
                             (ring_mul r (ring_of_num r 27)
                                         (ring_pow r b6 2))))) 2)
                     (ring_pow r z 7) /\
                    ring_add r
                     (ring_mul r (ring_binform r 3 g3 (x,z))
                       (ring_sub r (ring_sub r (ring_sub r (ring_pow r x 4)
                         (ring_mul r b4
                           (ring_mul r (ring_pow r x 2) (ring_pow r z 2))))
                         (ring_mul r (ring_of_num r 2)
                           (ring_mul r b6 (ring_mul r x (ring_pow r z 3)))))
                         (ring_mul r b8 (ring_pow r z 4))))
                     (ring_mul r (ring_binform r 3 g4 (x,z))
                       (ring_add r (ring_add r (ring_add r
                         (ring_mul r (ring_of_num r 4)
                           (ring_mul r (ring_pow r x 3) z))
                         (ring_mul r b2
                           (ring_mul r (ring_pow r x 2) (ring_pow r z 2))))
                         (ring_mul r (ring_of_num r 2)
                           (ring_mul r b4 (ring_mul r x (ring_pow r z 3)))))
                         (ring_mul r b6 (ring_pow r z 4)))) =
                    ring_mul r
                     (ring_pow r
                       (ring_sub r
                         (ring_mul r (ring_of_num r 9)
                           (ring_mul r b2 (ring_mul r b4 b6)))
                         (ring_add r (ring_mul r (ring_pow r b2 2) b8)
                           (ring_add r
                             (ring_mul r (ring_of_num r 8) (ring_pow r b4 3))
                             (ring_mul r (ring_of_num r 27)
                                         (ring_pow r b6 2))))) 2)
                     (ring_pow r x 7)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `b2 IN ring_carrier r /\ b4 IN ring_carrier r /\
    b6 IN ring_carrier r /\ b8 IN ring_carrier (r:A ring)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(\i. if i = 0 then (ring_add r (ring_add r (ring_sub r (ring_add r
     (ring_sub r (ring_sub r (ring_add r (ring_add r (ring_sub r (ring_add r
     (ring_neg r (ring_mul r (ring_pow r b2 4) b8)) (ring_mul r (ring_of_num r
     5) (ring_mul r (ring_pow r b2 3) (ring_mul r b4 b6)))) (ring_mul r
     (ring_of_num r 4) (ring_mul r (ring_pow r b2 2) (ring_pow r b4 3))))
     (ring_mul r (ring_of_num r 48) (ring_mul r (ring_pow r b2 2) (ring_mul r
     b4 b8)))) (ring_mul r (ring_pow r b2 2) (ring_pow r b6 2))) (ring_mul r
     (ring_of_num r 204) (ring_mul r b2 (ring_mul r (ring_pow r b4 2) b6))))
     (ring_mul r (ring_of_num r 176) (ring_mul r b2 (ring_mul r b6 b8))))
     (ring_mul r (ring_of_num r 144) (ring_pow r b4 4))) (ring_mul r
     (ring_of_num r 384) (ring_mul r (ring_pow r b4 2) b8))) (ring_mul r
     (ring_of_num r 864) (ring_mul r b4 (ring_pow r b6 2)))) (ring_mul r
     (ring_of_num r 256) (ring_pow r b8 2))) else if i = 1 then (ring_sub r
     (ring_sub r (ring_add r (ring_add r (ring_add r (ring_sub r (ring_sub r
     (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r b2 4) b6)) (ring_mul
     r (ring_of_num r 2) (ring_mul r (ring_pow r b2 3) (ring_pow r b4 2))))
     (ring_mul r (ring_of_num r 80) (ring_mul r (ring_pow r b2 2) (ring_mul r
     b4 b6)))) (ring_mul r (ring_of_num r 72) (ring_mul r b2 (ring_pow r b4
     3)))) (ring_mul r (ring_of_num r 32) (ring_mul r b2 (ring_mul r b4 b8))))
     (ring_mul r (ring_of_num r 360) (ring_mul r b2 (ring_pow r b6 2))))
     (ring_mul r (ring_of_num r 144) (ring_mul r (ring_pow r b4 2) b6)))
     (ring_mul r (ring_of_num r 576) (ring_mul r b6 b8))) else if i = 2 then
     (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_sub r
     (ring_mul r (ring_of_num r 8) (ring_mul r (ring_pow r b2 3) b6)) (ring_mul
     r (ring_of_num r 8) (ring_mul r (ring_pow r b2 2) (ring_pow r b4 2))))
     (ring_mul r (ring_of_num r 16) (ring_mul r (ring_pow r b2 2) b8)))
     (ring_mul r (ring_of_num r 336) (ring_mul r b2 (ring_mul r b4 b6))))
     (ring_mul r (ring_of_num r 288) (ring_pow r b4 3))) (ring_mul r
     (ring_of_num r 384) (ring_mul r b4 b8))) (ring_mul r (ring_of_num r 1296)
     (ring_pow r b6 2))) else (ring_0 r)):num->A`;
    `(\i. if i = 0 then (ring_add r (ring_sub r (ring_add r (ring_add r
     (ring_sub r (ring_add r (ring_add r (ring_sub r (ring_add r (ring_neg r
     (ring_mul r (ring_pow r b2 3) (ring_mul r b4 b8))) (ring_mul r
     (ring_of_num r 4) (ring_mul r (ring_pow r b2 3) (ring_pow r b6 2))))
     (ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r b2 2) (ring_mul r
     (ring_pow r b4 2) b6)))) (ring_mul r (ring_of_num r 7) (ring_mul r
     (ring_pow r b2 2) (ring_mul r b6 b8)))) (ring_mul r (ring_of_num r 36)
     (ring_mul r b2 (ring_mul r (ring_pow r b4 2) b8)))) (ring_mul r
     (ring_of_num r 162) (ring_mul r b2 (ring_mul r b4 (ring_pow r b6 2)))))
     (ring_mul r (ring_of_num r 16) (ring_mul r b2 (ring_pow r b8 2))))
     (ring_mul r (ring_of_num r 108) (ring_mul r (ring_pow r b4 3) b6)))
     (ring_mul r (ring_of_num r 432) (ring_mul r b4 (ring_mul r b6 b8))))
     (ring_mul r (ring_of_num r 729) (ring_pow r b6 3))) else if i = 1 then
     (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_add r (ring_sub r
     (ring_add r (ring_add r (ring_sub r (ring_mul r (ring_of_num r 2)
     (ring_mul r (ring_pow r b2 3) (ring_mul r b4 b6))) (ring_mul r
     (ring_of_num r 2) (ring_mul r (ring_pow r b2 2) (ring_pow r b4 3))))
     (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r b2 2) (ring_mul r b4
     b8)))) (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r b2 2)
     (ring_pow r b6 2)))) (ring_mul r (ring_of_num r 84) (ring_mul r b2
     (ring_mul r (ring_pow r b4 2) b6)))) (ring_mul r (ring_of_num r 8)
     (ring_mul r b2 (ring_mul r b6 b8)))) (ring_mul r (ring_of_num r 72)
     (ring_pow r b4 4))) (ring_mul r (ring_of_num r 48) (ring_mul r (ring_pow r
     b4 2) b8))) (ring_mul r (ring_of_num r 270) (ring_mul r b4 (ring_pow r b6
     2)))) (ring_mul r (ring_of_num r 64) (ring_pow r b8 2))) else if i = 2
     then (ring_add r (ring_add r (ring_sub r (ring_sub r (ring_sub r (ring_mul
     r (ring_pow r b2 3) b8) (ring_mul r (ring_pow r b2 2) (ring_mul r b4 b6)))
     (ring_mul r (ring_of_num r 32) (ring_mul r b2 (ring_mul r b4 b8))))
     (ring_mul r (ring_of_num r 9) (ring_mul r b2 (ring_pow r b6 2))))
     (ring_mul r (ring_of_num r 36) (ring_mul r (ring_pow r b4 2) b6)))
     (ring_mul r (ring_of_num r 144) (ring_mul r b6 b8))) else (ring_sub r
     (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_neg r
     (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r b2 3) b6)))
     (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r b2 2) (ring_pow r b4
     2)))) (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow r b2 2) b8)))
     (ring_mul r (ring_of_num r 84) (ring_mul r b2 (ring_mul r b4 b6))))
     (ring_mul r (ring_of_num r 72) (ring_pow r b4 3))) (ring_mul r
     (ring_of_num r 96) (ring_mul r b4 b8))) (ring_mul r (ring_of_num r 324)
     (ring_pow r b6 2)))):num->A`;
    `(\i. if i = 0 then (ring_sub r (ring_add r (ring_sub r (ring_add r
     (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_neg r
     (ring_mul r (ring_of_num r 6) (ring_mul r (ring_pow r b2 2) (ring_mul r b4
     (ring_mul r b6 (ring_pow r b8 2)))))) (ring_mul r (ring_of_num r 36)
     (ring_mul r b2 (ring_mul r (ring_pow r b4 2) (ring_mul r (ring_pow r b6 2)
     b8))))) (ring_mul r (ring_of_num r 24) (ring_mul r b2 (ring_mul r b4
     (ring_pow r b6 4))))) (ring_mul r (ring_of_num r 40) (ring_mul r b2
     (ring_mul r (ring_pow r b6 2) (ring_pow r b8 2))))) (ring_mul r
     (ring_of_num r 24) (ring_mul r (ring_pow r b4 4) (ring_mul r b6 b8))))
     (ring_mul r (ring_of_num r 18) (ring_mul r (ring_pow r b4 3) (ring_pow r
     b6 3)))) (ring_mul r (ring_of_num r 80) (ring_mul r (ring_pow r b4 2)
     (ring_mul r b6 (ring_pow r b8 2))))) (ring_mul r (ring_of_num r 282)
     (ring_mul r b4 (ring_mul r (ring_pow r b6 3) b8)))) (ring_mul r
     (ring_of_num r 162) (ring_pow r b6 5))) (ring_mul r (ring_of_num r 64)
     (ring_mul r b6 (ring_pow r b8 3)))) else if i = 1 then (ring_add r
     (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_add r (ring_sub r
     (ring_add r (ring_add r (ring_sub r (ring_add r (ring_add r (ring_sub r
     (ring_sub r (ring_mul r (ring_pow r b2 3) (ring_mul r b6 (ring_pow r b8
     2))) (ring_mul r (ring_of_num r 12) (ring_mul r (ring_pow r b2 2)
     (ring_mul r (ring_pow r b4 2) (ring_pow r b8 2))))) (ring_mul r
     (ring_of_num r 6) (ring_mul r (ring_pow r b2 2) (ring_mul r b4 (ring_mul r
     (ring_pow r b6 2) b8))))) (ring_mul r (ring_of_num r 4) (ring_mul r
     (ring_pow r b2 2) (ring_pow r b6 4)))) (ring_mul r (ring_of_num r 76)
     (ring_mul r b2 (ring_mul r (ring_pow r b4 3) (ring_mul r b6 b8)))))
     (ring_mul r (ring_of_num r 51) (ring_mul r b2 (ring_mul r (ring_pow r b4
     2) (ring_pow r b6 3))))) (ring_mul r (ring_of_num r 64) (ring_mul r b2
     (ring_mul r b4 (ring_mul r b6 (ring_pow r b8 2)))))) (ring_mul r
     (ring_of_num r 7) (ring_mul r b2 (ring_mul r (ring_pow r b6 3) b8))))
     (ring_mul r (ring_of_num r 48) (ring_mul r (ring_pow r b4 5) b8)))
     (ring_mul r (ring_of_num r 36) (ring_mul r (ring_pow r b4 4) (ring_pow r
     b6 2)))) (ring_mul r (ring_of_num r 160) (ring_mul r (ring_pow r b4 3)
     (ring_pow r b8 2)))) (ring_mul r (ring_of_num r 528) (ring_mul r (ring_pow
     r b4 2) (ring_mul r (ring_pow r b6 2) b8)))) (ring_mul r (ring_of_num r
     297) (ring_mul r b4 (ring_pow r b6 4)))) (ring_mul r (ring_of_num r 128)
     (ring_mul r b4 (ring_pow r b8 3)))) (ring_mul r (ring_of_num r 16)
     (ring_mul r (ring_pow r b6 2) (ring_pow r b8 2)))) else if i = 2 then
     (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_add r
     (ring_sub r (ring_add r (ring_add r (ring_sub r (ring_add r (ring_sub r
     (ring_add r (ring_neg r (ring_mul r (ring_of_num r 4) (ring_mul r
     (ring_pow r b2 3) (ring_mul r b4 (ring_pow r b8 2))))) (ring_mul r
     (ring_of_num r 24) (ring_mul r (ring_pow r b2 2) (ring_mul r (ring_pow r
     b4 2) (ring_mul r b6 b8))))) (ring_mul r (ring_of_num r 16) (ring_mul r
     (ring_pow r b2 2) (ring_mul r b4 (ring_pow r b6 3))))) (ring_mul r
     (ring_of_num r 36) (ring_mul r (ring_pow r b2 2) (ring_mul r b6 (ring_pow
     r b8 2))))) (ring_mul r (ring_of_num r 16) (ring_mul r b2 (ring_mul r
     (ring_pow r b4 4) b8)))) (ring_mul r (ring_of_num r 12) (ring_mul r b2
     (ring_mul r (ring_pow r b4 3) (ring_pow r b6 2))))) (ring_mul r
     (ring_of_num r 48) (ring_mul r b2 (ring_mul r (ring_pow r b4 2) (ring_pow
     r b8 2))))) (ring_mul r (ring_of_num r 240) (ring_mul r b2 (ring_mul r b4
     (ring_mul r (ring_pow r b6 2) b8))))) (ring_mul r (ring_of_num r 144)
     (ring_mul r b2 (ring_pow r b6 4)))) (ring_mul r (ring_of_num r 64)
     (ring_mul r b2 (ring_pow r b8 3)))) (ring_mul r (ring_of_num r 48)
     (ring_mul r (ring_pow r b4 3) (ring_mul r b6 b8)))) (ring_mul r
     (ring_of_num r 36) (ring_mul r (ring_pow r b4 2) (ring_pow r b6 3))))
     (ring_mul r (ring_of_num r 64) (ring_mul r b4 (ring_mul r b6 (ring_pow r
     b8 2))))) (ring_mul r (ring_of_num r 36) (ring_mul r (ring_pow r b6 3)
     b8))) else (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_add r
     (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_add r (ring_sub r
     (ring_sub r (ring_add r (ring_add r (ring_sub r (ring_mul r (ring_pow r b2
     4) (ring_pow r b8 2)) (ring_mul r (ring_of_num r 6) (ring_mul r (ring_pow
     r b2 3) (ring_mul r b4 (ring_mul r b6 b8))))) (ring_mul r (ring_of_num r
     4) (ring_mul r (ring_pow r b2 3) (ring_pow r b6 3)))) (ring_mul r
     (ring_of_num r 4) (ring_mul r (ring_pow r b2 2) (ring_mul r (ring_pow r b4
     3) b8)))) (ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r b2 2)
     (ring_mul r (ring_pow r b4 2) (ring_pow r b6 2))))) (ring_mul r
     (ring_of_num r 48) (ring_mul r (ring_pow r b2 2) (ring_mul r b4 (ring_pow
     r b8 2))))) (ring_mul r (ring_of_num r 6) (ring_mul r (ring_pow r b2 2)
     (ring_mul r (ring_pow r b6 2) b8)))) (ring_mul r (ring_of_num r 240)
     (ring_mul r b2 (ring_mul r (ring_pow r b4 2) (ring_mul r b6 b8)))))
     (ring_mul r (ring_of_num r 162) (ring_mul r b2 (ring_mul r b4 (ring_pow r
     b6 3))))) (ring_mul r (ring_of_num r 192) (ring_mul r b2 (ring_mul r b6
     (ring_pow r b8 2))))) (ring_mul r (ring_of_num r 144) (ring_mul r
     (ring_pow r b4 4) b8))) (ring_mul r (ring_of_num r 108) (ring_mul r
     (ring_pow r b4 3) (ring_pow r b6 2)))) (ring_mul r (ring_of_num r 384)
     (ring_mul r (ring_pow r b4 2) (ring_pow r b8 2)))) (ring_mul r
     (ring_of_num r 1296) (ring_mul r b4 (ring_mul r (ring_pow r b6 2) b8))))
     (ring_mul r (ring_of_num r 729) (ring_pow r b6 4))) (ring_mul r
     (ring_of_num r 256) (ring_pow r b8 3)))):num->A`;
    `(\i. if i = 0 then (ring_sub r (ring_add r (ring_sub r (ring_add r
     (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_neg r
     (ring_mul r (ring_of_num r 6) (ring_mul r (ring_pow r b2 2) (ring_mul r b4
     (ring_pow r b8 3))))) (ring_mul r (ring_of_num r 36) (ring_mul r b2
     (ring_mul r (ring_pow r b4 2) (ring_mul r b6 (ring_pow r b8 2))))))
     (ring_mul r (ring_of_num r 24) (ring_mul r b2 (ring_mul r b4 (ring_mul r
     (ring_pow r b6 3) b8))))) (ring_mul r (ring_of_num r 40) (ring_mul r b2
     (ring_mul r b6 (ring_pow r b8 3))))) (ring_mul r (ring_of_num r 24)
     (ring_mul r (ring_pow r b4 4) (ring_pow r b8 2)))) (ring_mul r
     (ring_of_num r 18) (ring_mul r (ring_pow r b4 3) (ring_mul r (ring_pow r
     b6 2) b8)))) (ring_mul r (ring_of_num r 80) (ring_mul r (ring_pow r b4 2)
     (ring_pow r b8 3)))) (ring_mul r (ring_of_num r 282) (ring_mul r b4
     (ring_mul r (ring_pow r b6 2) (ring_pow r b8 2))))) (ring_mul r
     (ring_of_num r 162) (ring_mul r (ring_pow r b6 4) b8))) (ring_mul r
     (ring_of_num r 64) (ring_pow r b8 4))) else if i = 1 then (ring_sub r
     (ring_add r (ring_sub r (ring_add r (ring_add r (ring_sub r (ring_add r
     (ring_sub r (ring_sub r (ring_add r (ring_add r (ring_add r (ring_sub r
     (ring_mul r (ring_pow r b2 3) (ring_pow r b8 3)) (ring_mul r (ring_of_num
     r 18) (ring_mul r (ring_pow r b2 2) (ring_mul r b4 (ring_mul r b6
     (ring_pow r b8 2)))))) (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow
     r b2 2) (ring_mul r (ring_pow r b6 3) b8)))) (ring_mul r (ring_of_num r 4)
     (ring_mul r b2 (ring_mul r (ring_pow r b4 3) (ring_pow r b8 2)))))
     (ring_mul r (ring_of_num r 69) (ring_mul r b2 (ring_mul r (ring_pow r b4
     2) (ring_mul r (ring_pow r b6 2) b8))))) (ring_mul r (ring_of_num r 48)
     (ring_mul r b2 (ring_mul r b4 (ring_pow r b6 4))))) (ring_mul r
     (ring_of_num r 16) (ring_mul r b2 (ring_mul r b4 (ring_pow r b8 3)))))
     (ring_mul r (ring_of_num r 87) (ring_mul r b2 (ring_mul r (ring_pow r b6
     2) (ring_pow r b8 2))))) (ring_mul r (ring_of_num r 48) (ring_mul r
     (ring_pow r b4 4) (ring_mul r b6 b8)))) (ring_mul r (ring_of_num r 36)
     (ring_mul r (ring_pow r b4 3) (ring_pow r b6 3)))) (ring_mul r
     (ring_of_num r 196) (ring_mul r (ring_pow r b4 2) (ring_mul r b6 (ring_pow
     r b8 2))))) (ring_mul r (ring_of_num r 591) (ring_mul r b4 (ring_mul r
     (ring_pow r b6 3) b8)))) (ring_mul r (ring_of_num r 324) (ring_pow r b6
     5))) (ring_mul r (ring_of_num r 112) (ring_mul r b6 (ring_pow r b8 3))))
     else if i = 2 then (ring_sub r (ring_sub r (ring_add r (ring_sub r
     (ring_add r (ring_add r (ring_sub r (ring_sub r (ring_add r (ring_sub r
     (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_sub r (ring_mul r
     (ring_of_num r 2) (ring_mul r (ring_pow r b2 3) (ring_mul r b6 (ring_pow r
     b8 2)))) (ring_mul r (ring_of_num r 6) (ring_mul r (ring_pow r b2 2)
     (ring_mul r (ring_pow r b4 2) (ring_pow r b8 2))))) (ring_mul r
     (ring_of_num r 12) (ring_mul r (ring_pow r b2 2) (ring_mul r b4 (ring_mul
     r (ring_pow r b6 2) b8))))) (ring_mul r (ring_of_num r 8) (ring_mul r
     (ring_pow r b2 2) (ring_pow r b6 4)))) (ring_mul r (ring_of_num r 4)
     (ring_mul r (ring_pow r b2 2) (ring_pow r b8 3)))) (ring_mul r
     (ring_of_num r 44) (ring_mul r b2 (ring_mul r (ring_pow r b4 3) (ring_mul
     r b6 b8))))) (ring_mul r (ring_of_num r 30) (ring_mul r b2 (ring_mul r
     (ring_pow r b4 2) (ring_pow r b6 3))))) (ring_mul r (ring_of_num r 36)
     (ring_mul r b2 (ring_mul r b4 (ring_mul r b6 (ring_pow r b8 2))))))
     (ring_mul r (ring_of_num r 4) (ring_mul r b2 (ring_mul r (ring_pow r b6 3)
     b8)))) (ring_mul r (ring_of_num r 24) (ring_mul r (ring_pow r b4 5) b8)))
     (ring_mul r (ring_of_num r 18) (ring_mul r (ring_pow r b4 4) (ring_pow r
     b6 2)))) (ring_mul r (ring_of_num r 56) (ring_mul r (ring_pow r b4 3)
     (ring_pow r b8 2)))) (ring_mul r (ring_of_num r 192) (ring_mul r (ring_pow
     r b4 2) (ring_mul r (ring_pow r b6 2) b8)))) (ring_mul r (ring_of_num r
     108) (ring_mul r b4 (ring_pow r b6 4)))) (ring_mul r (ring_of_num r 32)
     (ring_mul r b4 (ring_pow r b8 3)))) (ring_mul r (ring_of_num r 4)
     (ring_mul r (ring_pow r b6 2) (ring_pow r b8 2)))) else (ring_add r
     (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_add r
     (ring_sub r (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_sub r
     (ring_mul r (ring_pow r b2 3) (ring_mul r b4 (ring_pow r b8 2))) (ring_mul
     r (ring_of_num r 6) (ring_mul r (ring_pow r b2 2) (ring_mul r (ring_pow r
     b4 2) (ring_mul r b6 b8))))) (ring_mul r (ring_of_num r 4) (ring_mul r
     (ring_pow r b2 2) (ring_mul r b4 (ring_pow r b6 3))))) (ring_mul r
     (ring_of_num r 9) (ring_mul r (ring_pow r b2 2) (ring_mul r b6 (ring_pow r
     b8 2))))) (ring_mul r (ring_of_num r 4) (ring_mul r b2 (ring_mul r
     (ring_pow r b4 4) b8)))) (ring_mul r (ring_of_num r 3) (ring_mul r b2
     (ring_mul r (ring_pow r b4 3) (ring_pow r b6 2))))) (ring_mul r
     (ring_of_num r 12) (ring_mul r b2 (ring_mul r (ring_pow r b4 2) (ring_pow
     r b8 2))))) (ring_mul r (ring_of_num r 60) (ring_mul r b2 (ring_mul r b4
     (ring_mul r (ring_pow r b6 2) b8))))) (ring_mul r (ring_of_num r 36)
     (ring_mul r b2 (ring_pow r b6 4)))) (ring_mul r (ring_of_num r 16)
     (ring_mul r b2 (ring_pow r b8 3)))) (ring_mul r (ring_of_num r 12)
     (ring_mul r (ring_pow r b4 3) (ring_mul r b6 b8)))) (ring_mul r
     (ring_of_num r 9) (ring_mul r (ring_pow r b4 2) (ring_pow r b6 3))))
     (ring_mul r (ring_of_num r 16) (ring_mul r b4 (ring_mul r b6 (ring_pow r
     b8 2))))) (ring_mul r (ring_of_num r 9) (ring_mul r (ring_pow r b6 3)
     b8)))):num->A`] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT COND_CASES_TAC THEN NFEH_SUBRING_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN NFEH_FORM_EXPAND_TAC THEN
    CONJ_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The duplication forms and the Kummer forms as binary forms.               *)
(* ------------------------------------------------------------------------- *)

let NFEH_PHI2_PSI2_BINFORM = prove
 (`!r a1 a2 a3 a4 a6 x z:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ z IN ring_carrier r
        ==> ec_phi2(r,a1,a2,a3,a4,a6) (x,z) =
            ring_binform r 4
             (\i. if i = 0 then ring_neg r (ec_b8(r,a1,a2,a3,a4,a6))
                  else if i = 1
                  then ring_neg r (ring_mul r (ring_of_num r 2)
                                              (ec_b6(r,a1,a2,a3,a4,a6)))
                  else if i = 2 then ring_neg r (ec_b4(r,a1,a2,a3,a4,a6))
                  else if i = 3 then ring_0 r else ring_1 r) (x,z) /\
            ec_psi2(r,a1,a2,a3,a4,a6) (x,z) =
            ring_binform r 4
             (\i. if i = 0 then ec_b6(r,a1,a2,a3,a4,a6)
                  else if i = 1
                  then ring_mul r (ring_of_num r 2) (ec_b4(r,a1,a2,a3,a4,a6))
                  else if i = 2 then ec_b2(r,a1,a2,a3,a4,a6)
                  else if i = 3 then ring_of_num r 4 else ring_0 r) (x,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  NFEH_FORM_EXPAND_TAC THEN REWRITE_TAC[ec_phi2; ec_psi2] THEN
  CONJ_TAC THEN RING_TAC);;

let NFEH_EC_DOUBLING_FORMS = prove
 (`!r s a1 a2 a3 a4 a6:A.
        s subring_of r /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s
        ==> ?c c' g1 g2 g3 g4.
              (!i. c i IN s /\ c' i IN s /\
                   g1 i IN s /\ g2 i IN s /\ g3 i IN s /\ g4 i IN s) /\
              !x z.
                x IN ring_carrier r /\ z IN ring_carrier r
                ==> ec_phi2(r,a1,a2,a3,a4,a6) (x,z) =
                    ring_binform r 4 c (x,z) /\
                    ec_psi2(r,a1,a2,a3,a4,a6) (x,z) =
                    ring_binform r 4 c' (x,z) /\
                    ring_add r
                     (ring_mul r (ring_binform r 3 g1 (x,z))
                                 (ring_binform r 4 c (x,z)))
                     (ring_mul r (ring_binform r 3 g2 (x,z))
                                 (ring_binform r 4 c' (x,z))) =
                    ring_mul r (ring_pow r (ec_disc(r,a1,a2,a3,a4,a6)) 2)
                               (ring_pow r z 7) /\
                    ring_add r
                     (ring_mul r (ring_binform r 3 g3 (x,z))
                                 (ring_binform r 4 c (x,z)))
                     (ring_mul r (ring_binform r 3 g4 (x,z))
                                 (ring_binform r 4 c' (x,z))) =
                    ring_mul r (ring_pow r (ec_disc(r,a1,a2,a3,a4,a6)) 2)
                               (ring_pow r x 7)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier (r:A ring)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_b2(r,a1,a2,a3,a4,a6) IN s /\ ec_b4(r,a1,a2,a3,a4,a6) IN s /\
    ec_b6(r,a1,a2,a3,a4,a6) IN s /\ ec_b8(r:A ring,a1,a2,a3,a4,a6) IN s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN REPEAT CONJ_TAC THEN
    NFEH_SUBRING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `ec_b2(r:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b4(r:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b6(r:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b8(r:A ring,a1,a2,a3,a4,a6)`]
    NFEH_RESULTANT_BINFORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_B_RELATION THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC
   [`g1:num->A`; `g2:num->A`; `g3:num->A`; `g4:num->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eqs")) THEN
  MAP_EVERY EXISTS_TAC
   [`(\i. if i = 0 then ring_neg r (ec_b8(r,a1,a2,a3,a4,a6))
          else if i = 1
          then ring_neg r (ring_mul r (ring_of_num r 2)
                                      (ec_b6(r,a1,a2,a3,a4,a6)))
          else if i = 2 then ring_neg r (ec_b4(r,a1,a2,a3,a4,a6))
          else if i = 3 then ring_0 r else ring_1 r):num->A`;
    `(\i. if i = 0 then ec_b6(r,a1,a2,a3,a4,a6)
          else if i = 1
          then ring_mul r (ring_of_num r 2) (ec_b4(r,a1,a2,a3,a4,a6))
          else if i = 2 then ec_b2(r,a1,a2,a3,a4,a6)
          else if i = 3 then ring_of_num r 4 else ring_0 r):num->A`;
    `g1:num->A`; `g2:num->A`; `g3:num->A`; `g4:num->A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONJ_TAC THEN
    REPEAT COND_CASES_TAC THEN NFEH_SUBRING_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `z:A`] NFEH_PHI2_PSI2_BINFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[ec_phi2; ec_psi2; ec_disc] THEN
  USE_THEN "eqs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NFEH_KUMMER_BIBINFORMS = prove
 (`!r s a1 a2 a3 a4 a6:A.
        s subring_of r /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s
        ==> ?c0 c1 c2.
              (!i j. c0 i j IN s /\ c1 i j IN s /\ c2 i j IN s) /\
              !x1 z1 x2 z2.
                x1 IN ring_carrier r /\ z1 IN ring_carrier r /\
                x2 IN ring_carrier r /\ z2 IN ring_carrier r
                ==> ec_kummer0 r (x1,z1,x2,z2) =
                    ring_bibinform r 2 c0 (x1,z1,x2,z2) /\
                    ec_kummer1(r,a1,a2,a3,a4,a6) (x1,z1,x2,z2) =
                    ring_bibinform r 2 c1 (x1,z1,x2,z2) /\
                    ec_kummer2(r,a1,a2,a3,a4,a6) (x1,z1,x2,z2) =
                    ring_bibinform r 2 c2 (x1,z1,x2,z2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier (r:A ring)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_b2(r,a1,a2,a3,a4,a6) IN s /\ ec_b4(r,a1,a2,a3,a4,a6) IN s /\
    ec_b6(r,a1,a2,a3,a4,a6) IN s /\ ec_b8(r:A ring,a1,a2,a3,a4,a6) IN s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN REPEAT CONJ_TAC THEN
    NFEH_SUBRING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(\i j. if i = 2 /\ j = 0 then ring_1 r
            else if i = 1 /\ j = 1 then ring_neg r (ring_of_num r 2)
            else if i = 0 /\ j = 2 then ring_1 r else ring_0 r):num->num->A`;
    `(\i j. if i = 2 /\ j = 1 then ring_neg r (ring_of_num r 2)
            else if i = 1 /\ j = 2 then ring_neg r (ring_of_num r 2)
            else if i = 1 /\ j = 1 then ring_neg r (ec_b2(r,a1,a2,a3,a4,a6))
            else if i = 1 /\ j = 0 then ring_neg r (ec_b4(r,a1,a2,a3,a4,a6))
            else if i = 0 /\ j = 1 then ring_neg r (ec_b4(r,a1,a2,a3,a4,a6))
            else if i = 0 /\ j = 0 then ring_neg r (ec_b6(r,a1,a2,a3,a4,a6))
            else ring_0 r):num->num->A`;
    `(\i j. if i = 2 /\ j = 2 then ring_1 r
            else if i = 1 /\ j = 1 then ring_neg r (ec_b4(r,a1,a2,a3,a4,a6))
            else if i = 1 /\ j = 0 then ring_neg r (ec_b6(r,a1,a2,a3,a4,a6))
            else if i = 0 /\ j = 1 then ring_neg r (ec_b6(r,a1,a2,a3,a4,a6))
            else if i = 0 /\ j = 0 then ring_neg r (ec_b8(r,a1,a2,a3,a4,a6))
            else ring_0 r):num->num->A`] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN REPEAT COND_CASES_TAC THEN NFEH_SUBRING_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC] THEN
  NFEH_FORM_EXPAND_TAC THEN
  REWRITE_TAC[ec_kummer0; ec_kummer1; ec_kummer2] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Heights: the duplication forms change the height by a factor 4 up to a    *)
(* bounded error, and so does doubling; the Kummer bound for P + Q, P - Q.   *)
(* ------------------------------------------------------------------------- *)

let NFEH_DOUBLING_HEIGHT = prove
 (`!k a1 a2 a3 a4 a6:A.
        number_field k /\
        a1 IN ring_carrier(ring_of_integers k) /\
        a2 IN ring_carrier(ring_of_integers k) /\
        a3 IN ring_carrier(ring_of_integers k) /\
        a4 IN ring_carrier(ring_of_integers k) /\
        a6 IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?C. &0 <= C /\
                !x. x IN ring_carrier k
                    ==> abs(nf_pheight k
                             (ec_phi2(k,a1,a2,a3,a4,a6) (x,ring_1 k),
                              ec_psi2(k,a1,a2,a3,a4,a6) (x,ring_1 k)) -
                            &4 * nf_height k x) <= C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  ASSUME_TAC(ISPEC `k:A ring` (CONJUNCT1 RING_OF_INTEGERS_SUBRING)) THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NFEH_EC_DOUBLING_FORMS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`c:num->A`; `c':num->A`;
    `g1:num->A`; `g2:num->A`; `g3:num->A`; `g4:num->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eqs")) THEN
  MP_TAC(ISPECL [`k:A ring`; `4:num`; `c:num->A`; `c':num->A`]
    NF_BINFORM_UPPER) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  MP_TAC(ISPECL [`k:A ring`; `4:num`; `3:num`; `c:num->A`; `c':num->A`;
                 `g1:num->A`; `g2:num->A`; `g3:num->A`; `g4:num->A`;
                 `ring_pow k (ec_disc(k:A ring,a1,a2,a3,a4,a6)) 2`]
    NF_BINFORM_LOWER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN NFEH_SUBRING_TAC;
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0;
                   EC_INVARIANTS_IN_CARRIER];
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      USE_THEN "eqs" (MP_TAC o SPECL [`x:A`; `z:A`]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `C2:real`)] THEN
  EXISTS_TAC `abs(C1:real) + abs(C2:real)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  USE_THEN "eqs" (MP_TAC o SPECL [`x:A`; `ring_1 k:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `ring_1 k:A`] EC_DUPLICATION_NONDEGENERATE) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `ring_1 k:A`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `ring_1 k:A`]) THEN
  ASM_REWRITE_TAC[RING_1; GSYM nf_height] THEN REAL_ARITH_TAC);;

let NFEH_ECHEIGHT_DOUBLE_EQ = prove
 (`!k a1 a2 a3 a4 a6 x y:A.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> nf_echeight k
             (ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y))) =
            nf_pheight k (ec_phi2(k,a1,a2,a3,a4,a6) (x,ring_1 k),
                          ec_psi2(k,a1,a2,a3,a4,a6) (x,ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `x IN ring_carrier k /\ y IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x:A,y:A))`) THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `ring_1 k:A`; `x:A`; `ring_1 k:A`]
    EC_FORMS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[RING_1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `ring_1 k:A`] EC_DUPLICATION_NONDEGENERATE) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI2_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = ring_add k (ring_mul k (ring_of_num k 2) y)
                             (ring_add k (ring_mul k a1 x) (a3:A))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `t IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = NONE <=>
    t = ring_0 (k:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EC_ADD_EQ_NONE] THEN EXPAND_TAC "t" THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `t = ring_0 (k:A ring)` THENL
   [SUBGOAL_THEN
     `ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = NONE:(A#A)option`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[nf_echeight]] THEN
    UNDISCH_TAC
     `~(ec_phi2(k,a1,a2,a3,a4,a6) (x,ring_1 k) = ring_0 k /\
        ec_psi2(k,a1,a2,a3,a4,a6) (x,ring_1 k) = ring_0 (k:A ring))` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NF_PHEIGHT_INFINITY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x3 y3:A. ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = SOME(x3,y3)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x:A,y))`
     (cases "option")) THEN
    ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `x3:A`; `y3:A`] EC_DUPLICATION_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x:A,y:A)`; `SOME(x:A,y:A)`] EC_CURVE_ADD) THEN
  ASM_REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_pow k t 2 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[nf_echeight] THEN
  MP_TAC(ISPECL [`k:A ring`; `ec_phi2(k:A ring,a1,a2,a3,a4,a6) (x,ring_1 k)`;
                 `ring_pow k t 2:A`] NF_PHEIGHT_DIV) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(K ALL_TAC) THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_RMUL; RING_POW]);;

let NFEH_KUMMER_HEIGHT = prove
 (`!k a1 a2 a3 a4 a6:A.
        number_field k /\
        a1 IN ring_carrier(ring_of_integers k) /\
        a2 IN ring_carrier(ring_of_integers k) /\
        a3 IN ring_carrier(ring_of_integers k) /\
        a4 IN ring_carrier(ring_of_integers k) /\
        a6 IN ring_carrier(ring_of_integers k)
        ==> ?C. !x1 y1 x2 y2 x3 y3 x4 y4.
                  ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
                  ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\ ~(x1 = x2) /\
                  ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
                  SOME(x3,y3) /\
                  ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1))
                    (ec_neg(k,a1,a2,a3,a4,a6) (SOME(x2,y2))) = SOME(x4,y4)
                  ==> nf_height k x3 + nf_height k x4 <=
                      &2 * nf_height k x1 + &2 * nf_height k x2 + C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ASSUME_TAC(ISPEC `k:A ring` (CONJUNCT1 RING_OF_INTEGERS_SUBRING)) THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NFEH_KUMMER_BIBINFORMS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`c0:num->num->A`; `c1:num->num->A`; `c2:num->num->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eqs")) THEN
  MP_TAC(ISPECL [`k:A ring`; `2:num`; `c0:num->num->A`; `c1:num->num->A`;
                 `c2:num->num->A`] NF_KUMMER_GAUSS) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  DISCH_THEN(LABEL_TAC "gauss") THEN
  MAP_EVERY X_GEN_TAC
   [`x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`; `x4:A`; `y4:A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`] EC_CURVE_ADD) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x1:A,y1:A)`;
                 `ec_neg(k,a1,a2,a3,a4,a6) (SOME(x2:A,y2:A))`]
    EC_CURVE_ADD) THEN
  ASM_SIMP_TAC[EC_CURVE_NEG] THEN
  REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`;
                 `x4:A`; `y4:A`] EC_KUMMER_IDENTITY) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "k2") (LABEL_TAC "k1")) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `ring_1 k:A`; `x2:A`; `ring_1 k:A`]
    EC_FORMS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[RING_1] THEN STRIP_TAC THEN
  USE_THEN "eqs" (MP_TAC o SPECL
   [`x1:A`; `ring_1 k:A`; `x2:A`; `ring_1 k:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN
   `~(ec_kummer0 k (x1,ring_1 k,x2,ring_1 k) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_kummer0] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB; RING_MUL; RING_1;
                 RING_MUL_RID; RING_MUL_LID; RING_SUB_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  USE_THEN "gauss" (MP_TAC o SPECL
   [`x1:A`; `ring_1 k:A`; `x2:A`; `ring_1 k:A`; `x3:A`; `ring_1 k:A`;
    `x4:A`; `ring_1 k:A`; `ec_kummer0 k (x1,ring_1 k,x2,ring_1 k):A`]) THEN
  REWRITE_TAC[GSYM nf_height] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_1] THEN
  USE_THEN "k1" MP_TAC THEN USE_THEN "k2" MP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main results.                                                         *)
(* ------------------------------------------------------------------------- *)

let NF_ECHEIGHT_POS = prove
 (`!k:A ring a1 a2 a3 a4 a6 P.
        number_field k /\ ec_curve(k,a1,a2,a3,a4,a6) P
        ==> &0 <= nf_echeight k P`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; nf_echeight;
              REAL_LE_REFL] THEN
  MESON_TAC[NF_HEIGHT_POS]);;

let NF_ECHEIGHT_NEG = prove
 (`!k:A ring a1 a2 a3 a4 a6 P.
        nf_echeight k (ec_neg(k,a1,a2,a3,a4,a6) P) = nf_echeight k P`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; nf_echeight]);;

let NF_ECHEIGHT_FINITE = prove
 (`!k:A ring a1 a2 a3 a4 a6 B.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> FINITE {P | ec_curve(k,a1,a2,a3,a4,a6) P /\
                        nf_echeight k P <= B}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `NONE INSERT
    IMAGE SOME
     {(x,y) | ec_curve(k:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
              x IN {x | x IN ring_carrier k /\ nf_height k x <= B}}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_INSERT] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC EC_CURVE_XSET_FINITE THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; NF_HEIGHT_NORTHCOTT];
    REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_ELIM_THM;
                IN_INSERT; IN_IMAGE; nf_echeight; option_DISTINCT;
                option_INJ; EXISTS_PAIR_THM; PAIR_EQ] THEN
    MESON_TAC[ec_curve]]);;

let NF_ECHEIGHT_DOUBLE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier(ring_of_integers k) /\
        a2 IN ring_carrier(ring_of_integers k) /\
        a3 IN ring_carrier(ring_of_integers k) /\
        a4 IN ring_carrier(ring_of_integers k) /\
        a6 IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?c. !P. ec_curve(k,a1,a2,a3,a4,a6) P
                    ==> abs(nf_echeight k (ec_add(k,a1,a2,a3,a4,a6) P P) -
                            &4 * nf_echeight k P) <= c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NFEH_DOUBLING_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_add; nf_echeight] THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] NFEH_ECHEIGHT_DOUBLE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[nf_echeight] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x:A,y:A))` THEN
  SIMP_TAC[ec_curve]);;

let NF_ECHEIGHT_PARALLELOGRAM = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier(ring_of_integers k) /\
        a2 IN ring_carrier(ring_of_integers k) /\
        a3 IN ring_carrier(ring_of_integers k) /\
        a4 IN ring_carrier(ring_of_integers k) /\
        a6 IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?d. !P Q. ec_curve(k,a1,a2,a3,a4,a6) P /\
                      ec_curve(k,a1,a2,a3,a4,a6) Q
                      ==> nf_echeight k (ec_add(k,a1,a2,a3,a4,a6) P Q) +
                          nf_echeight k (ec_add(k,a1,a2,a3,a4,a6) P
                                          (ec_neg(k,a1,a2,a3,a4,a6) Q)) <=
                          &2 * nf_echeight k P + &2 * nf_echeight k Q + d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_ECHEIGHT_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (LABEL_TAC "dbl")) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NFEH_KUMMER_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (LABEL_TAC "kum")) THEN
  EXISTS_TAC `abs(c:real) + abs(C:real)` THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ec_add; ec_neg; nf_echeight] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ec_add; ec_neg; nf_echeight] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ec_add; ec_neg; nf_echeight] THEN REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `x1 IN ring_carrier k /\ y1 IN ring_carrier k /\
    x2 IN ring_carrier k /\ y2 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1:A,y1:A))`) THEN
    MP_TAC(ASSUME `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2:A,y2:A))`) THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  ASM_CASES_TAC `x1:A = x2` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `y2:A`] EC_CURVE_SAME_X) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `SOME(x1:A,y1:A)`] EC_ADD_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REMOVE_THEN "dbl" (MP_TAC o SPEC `SOME(x1:A,y1:A)`) THEN
      ASM_REWRITE_TAC[nf_echeight] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN
       `ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x1,y2)) =
        NONE:(A#A)option`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ec_neg(k,a1,a2,a3,a4,a6) (SOME(x1,y2)) = SOME(x1:A,y1)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN RING_TAC;
        ALL_TAC] THEN
      REMOVE_THEN "dbl" (MP_TAC o SPEC `SOME(x1:A,y1:A)`) THEN
      ASM_REWRITE_TAC[nf_echeight] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x3 y3:A. ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
              SOME(x3,y3)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2:A,y2:A))`
     (cases "option")) THEN
    ASM_REWRITE_TAC[EC_ADD_EQ_NONE; EXISTS_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x4 y4:A. ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1))
                (ec_neg(k,a1,a2,a3,a4,a6) (SOME(x2,y2))) = SOME(x4,y4)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1))
                    (ec_neg(k,a1,a2,a3,a4,a6) (SOME(x2:A,y2:A)))`
     (cases "option")) THEN
    ASM_REWRITE_TAC[ec_neg; EC_ADD_EQ_NONE; EXISTS_PAIR_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "kum" (MP_TAC o SPECL
   [`x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`; `x4:A`; `y4:A`]) THEN
  ASM_REWRITE_TAC[nf_echeight] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Weak Mordell-Weil for y^2 = x (x^2 + a x + b) over a number field         *)
(* (NF_ISOG2_WEAK_MORDELL_WEIL).                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Parity of v_P(x) for a point (x,y) with x <> 0 when v_P(b) = 0.           *)
(* ------------------------------------------------------------------------- *)

let NFWM_CURVE_FORMS = prove
 (`!r a b x y:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r (ring_0 r) (ring_mul r x y))
                      (ring_mul r (ring_0 r) y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r a (ring_pow r x 2))
                      (ring_add r (ring_mul r b x) (ring_0 r)))
        ==> ring_pow r y 2 =
            ring_mul r x (ring_add r (ring_pow r x 2)
                                     (ring_add r (ring_mul r a x) b)) /\
            ring_add r b (ring_add r (ring_pow r x 2) (ring_mul r a x)) =
            ring_add r (ring_pow r x 2) (ring_add r (ring_mul r a x) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC);;

let NFWM_EVEN_STEP = prove
 (`!k:A ring P x y q.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN ring_carrier k /\
        q IN ring_carrier k /\ ~(q = ring_0 k) /\
        ring_pow k y 2 = ring_mul k x q /\
        &2 divides dedekind_valuation (ring_of_integers k,k) I P q
        ==> &2 divides dedekind_valuation (ring_of_integers k,k) I P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(y = ring_0(k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k (ring_0 k) 2 = ring_mul k x (q:A)` THEN
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
                `dedekind_valuation (ring_of_integers k,k) I P:A->int` o
    check (is_eq o concl)) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW; NUMBER_FIELD_VALUATION_MUL] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`dedekind_valuation (ring_of_integers k,k) I P (y:A)`;
                `dedekind_valuation (ring_of_integers k,k) I P (x:A)`;
                `dedekind_valuation (ring_of_integers k,k) I P
                 (q:A)`; `&2:int`]
   (INTEGER_RULE
     `!w e q n:int. n * w = e + q /\ n divides q ==> n divides e`)) THEN
  ASM_REWRITE_TAC[]);;

let NFWM_PARITY = prove
 (`!k:A ring P a b x y.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P b = &0 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) (SOME(x,y)) /\
        ~(x = ring_0 k)
        ==> &2 divides dedekind_valuation (ring_of_integers k,k) I P x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `x:A`; `y:A`]
    NFWM_CURVE_FORMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `a = ring_0 k \/ &0 <=
                dedekind_valuation (ring_of_integers k,k) I P (a:A)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `a = ring_0(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] NUMBER_FIELD_VALUATION_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k a x = ring_0 k \/
    &0 + dedekind_valuation (ring_of_integers k,k) I P x <=
    dedekind_valuation (ring_of_integers k,k) I P (ring_mul k a (x:A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NF_VALUATION_MUL_LB THEN ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (INT_ARITH `dedekind_valuation (ring_of_integers k,k) I P (x:A) < &0 \/
               dedekind_valuation (ring_of_integers k,k) I P (x:A) = &0 \/
               &0 < dedekind_valuation (ring_of_integers k,k) I P (x:A)`)
  THENL
   [SUBGOAL_THEN
     `ring_add k (ring_mul k a x) b = ring_0 k \/
      min (&0 + dedekind_valuation (ring_of_integers k,k) I P x) (&0) <=
      dedekind_valuation (ring_of_integers k,k) I P
        (ring_add k (ring_mul k a x) (b:A))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NF_VALUATION_ADD_LB THEN
      ASM_SIMP_TAC[RING_MUL; INT_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_pow k x 2:A`;
                   `ring_add k (ring_mul k a x) b:A`;
                   `min (&0 + dedekind_valuation (ring_of_integers k,k) I P
                         (x:A)) (&0)`]
      NF_VALUATION_ADD_STRICT_LB) THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_ADD; FIELD_POW_EQ_0; ARITH_EQ;
                 NUMBER_FIELD_VALUATION_POW] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
      `dedekind_valuation (ring_of_integers k,k) I P (x:A) < &0` THEN
      INT_ARITH_TAC;
      STRIP_TAC] THEN
    MATCH_MP_TAC NFWM_EVEN_STEP THEN
    MAP_EVERY EXISTS_TAC
     [`y:A`;
      `ring_add k (ring_pow k x 2) (ring_add k (ring_mul k a x) b):A`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_POW; RING_MUL] THEN
    MESON_TAC[INT_DIVIDES_RMUL; INT_DIVIDES_REFL];
    ASM_REWRITE_TAC[INT_DIVIDES_0];
    SUBGOAL_THEN
     `ring_add k (ring_pow k x 2) (ring_mul k a x) = ring_0 k \/
      min (&2 * dedekind_valuation (ring_of_integers k,k) I P x)
          (&0 + dedekind_valuation (ring_of_integers k,k) I P x) <=
      dedekind_valuation (ring_of_integers k,k) I P
       (ring_add k (ring_pow k x 2) (ring_mul k a (x:A)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NF_VALUATION_ADD_LB THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; INT_LE_REFL;
                   NUMBER_FIELD_VALUATION_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b:A`;
                   `ring_add k (ring_pow k x 2) (ring_mul k a x):A`;
                   `min (&2 * dedekind_valuation
                         (ring_of_integers k,k) I P (x:A))
                        (&0 + dedekind_valuation
                         (ring_of_integers k,k) I P x)`]
      NF_VALUATION_ADD_STRICT_LB) THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_ADD] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
      `&0 < dedekind_valuation (ring_of_integers k,k) I P (x:A)` THEN
      INT_ARITH_TAC;
      STRIP_TAC] THEN
    MATCH_MP_TAC NFWM_EVEN_STEP THEN
    MAP_EVERY EXISTS_TAC
     [`y:A`;
      `ring_add k (ring_pow k x 2) (ring_add k (ring_mul k a x) b):A`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_POW; RING_MUL; INT_DIVIDES_0]]);;

(* ------------------------------------------------------------------------- *)
(* The values of ec_isog2_alpha lie in finitely many square classes.         *)
(* ------------------------------------------------------------------------- *)

let NFWM_ALPHA_EVEN = prove
 (`!k:A ring P a b p.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P b = &0 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) p
        ==> &2 divides dedekind_valuation (ring_of_integers k,k) I P
              (ec_isog2_alpha k (a,b) p)`,
  REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha] THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_1; NUMBER_FIELD_IMP_FIELD;
                 INT_DIVIDES_0];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_DIVIDES_0] THEN
    MATCH_MP_TAC NFWM_PARITY THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `y:A`] THEN ASM_REWRITE_TAC[]]);;

let NFWM_ALPHA_CLASSES = prove
 (`!k:A ring a b PS D.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN PS)
             ==> dedekind_valuation (ring_of_integers k,k) I P b = &0) /\
        D SUBSET ring_carrier k /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k) /\
             (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN PS)
                  ==> &2 divides
                        dedekind_valuation (ring_of_integers k,k) I P x)
             ==> ?c y. c IN D /\ y IN ring_carrier k /\ ~(y = ring_0 k) /\
                       x = ring_mul k c (ring_pow k y 2))
        ==> !p. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) p
                ==> ?s w. s IN D /\ w IN ring_carrier k /\
                          ring_mul k (ec_isog2_alpha k (a,b) p) s =
                          ring_pow k w 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "b")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x"))))))) THEN
  X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `p:(A#A)option`]
    EC_ISOG2_ALPHA_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "x" (MP_TAC o SPEC `ec_isog2_alpha k (a:A,b) p`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC NFWM_ALPHA_EVEN THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "b" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `y:A`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:A`; `ring_mul k c y:A`] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(D:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MATCH_MP_TAC(RING_RULE
   `!r c y:A.
       c IN ring_carrier r /\ y IN ring_carrier r
       ==> ring_mul r (ring_mul r c (ring_pow r y 2)) c =
           ring_pow r (ring_mul r c y) 2`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Weak Mordell-Weil.                                                        *)
(* ------------------------------------------------------------------------- *)

let NF_ISOG2_WEAK_MORDELL_WEIL = prove
 (`!k:A ring a b.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\ ~(b = ring_0 k) /\
        ~(ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) =
          ring_0 k)
        ==> ?r. FINITE r /\
                r SUBSET
                group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,ring_0 k)) /\
                !p. p IN
                    group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,ring_0 k))
                    ==> ?u v. u IN r /\
                              v IN group_carrier
                                (ec_group(k,ring_0 k,a,ring_0 k,b,ring_0 k)) /\
                              p = group_mul
                                   (ec_group(k,ring_0 k,a,ring_0 k,b,ring_0 k))
                                   u
                                   (group_mul
                                     (ec_group(k,ring_0 k,a,ring_0 k,b,
                                               ring_0 k)) v v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0(k:A ring))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[number_field]) THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(MP_TAC o SPEC `2`) THEN
    REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg k (ring_mul k (ring_of_num k 2) a) IN
    ring_carrier(ring_of_integers k) /\
    ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) IN
    ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; RING_CARRIER_TAC] THEN
    SUBGOAL_THEN
     `ring_neg (ring_of_integers k)
       (ring_mul (ring_of_integers k) (ring_of_num (ring_of_integers k) 2)
                 a) IN
      ring_carrier(ring_of_integers (k:A ring))`
    MP_TAC THENL [RING_CARRIER_TAC; REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  ABBREV_TAC
   `PS = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              (~(dedekind_valuation (ring_of_integers k,k) I P (b:A) = &0) \/
               ~(dedekind_valuation (ring_of_integers k,k) I P
                  (ring_sub k (ring_pow k a 2)
                              (ring_mul k (ring_of_num k 4) b)) = &0))}` THEN
  SUBGOAL_THEN
   `FINITE(PS:(A->bool)->bool) /\
    !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN PS)
        ==> dedekind_valuation (ring_of_integers k,k) I P (b:A) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
             (ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b)) =
            &0`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ps")) THENL
   [EXPAND_TAC "PS" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(dedekind_valuation (ring_of_integers k,k) I P (b:A) = &0)} UNION
      {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k (ring_pow k a 2)
                          (ring_mul k (ring_of_num k 4) b)) = &0)}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
      MATCH_MP_TAC NUMBER_FIELD_VALUATION_FINITE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `PS:(A->bool)->bool`; `2:num`]
    NUMBER_FIELD_KSM_FINITE) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "x")))) THEN
  SUBGOAL_THEN
   `(D:A->bool) SUBSET ring_carrier k /\
    (!s:A. s IN D ==> s IN ring_carrier k /\ ~(s = ring_0 k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; AND_FORALL_THM] THEN X_GEN_TAC `s:A` THEN
    REMOVE_THEN "c" (MP_TAC o SPEC `s:A`) THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_ISOG2_WEAK_MORDELL_WEIL THEN
  MAP_EVERY EXISTS_TAC [`D:A->bool`; `D:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC NFWM_ALPHA_CLASSES THEN
  EXISTS_TAC `PS:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ps" (fun th -> MESON_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Reductions: number fields k[t]/(f), completing the square, translating a  *)
(* root, integral scaling, base change.                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The cubic algebra over a number field.                                    *)
(* ------------------------------------------------------------------------- *)

(* The basis 1, theta, theta^2 of k[t]/(f) over k.                           *)

let NFRD_CUBIC_RING_FINITE_EXTENSION = prove
 (`!k a b c:A.
        field k /\ field(cubic_ring k (a,b,c)) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> finite_extension (k,cubic_ring k (a,b,c))
                             (\u. u,ring_0 k,ring_0 k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_EXTENSION; field_extension; CUBIC_RING_EMBEDDING] THEN
  EXISTS_TAC
   `{(ring_1 k,ring_0 k,ring_0 k),(ring_0 k,ring_1 k,ring_0 k),
     (ring_0 k,ring_0 k,ring_1 k)}:A#A#A->bool` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET;
               CUBIC_RING_CLAUSES; RING_0; RING_1] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:A`; `u1:A`; `u2:A`] THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u0,u1,u2) =
    ring_add (cubic_ring k (a,b,c))
     (ring_mul (cubic_ring k (a,b,c)) ((\u. u,ring_0 k,ring_0 k) u0)
               (ring_1 k,ring_0 k,ring_0 k))
     (ring_add (cubic_ring k (a,b,c))
       (ring_mul (cubic_ring k (a,b,c)) ((\u. u,ring_0 k,ring_0 k) u1)
                 (ring_0 k,ring_1 k,ring_0 k))
       (ring_mul (cubic_ring k (a,b,c)) ((\u. u,ring_0 k,ring_0 k) u2)
                 (ring_0 k,ring_0 k,ring_1 k))):A#A#A`
  SUBST1_TAC THENL
   [REWRITE_TAC[] THEN ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC RING_SPAN_ADD THEN CONJ_TAC) THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN TRY(MATCH_MP_TAC RING_SPAN_INC) THEN
  ASM_SIMP_TAC[IN_INSERT; CUBIC_RING_CLAUSES; RING_0; RING_1]);;

let NF_CUBIC_NUMBER_FIELD = prove
 (`!k:A ring a b c.
        number_field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        (!x. x IN ring_carrier k
             ==> ~(ring_add k (ring_pow k x 3)
                    (ring_add k (ring_mul k a (ring_pow k x 2))
                                (ring_add k (ring_mul k b x) c)) = ring_0 k))
        ==> number_field(cubic_ring k (a,b,c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `cubic_ring k (a,b,c:A)`;
                       `\u:A. u,ring_0 (k:A ring),ring_0 k`]
    NUMBER_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NFRD_CUBIC_RING_FINITE_EXTENSION THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CUBIC_RING_FIELD THEN ASM_REWRITE_TAC[]);;

let CUBIC_RING_ROOT = prove
 (`!r a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_add (cubic_ring r (a,b,c))
             (ring_pow (cubic_ring r (a,b,c)) (ring_0 r,ring_1 r,ring_0 r) 3)
             (ring_add (cubic_ring r (a,b,c))
               (ring_mul (cubic_ring r (a,b,c)) (a,ring_0 r,ring_0 r)
                 (ring_pow (cubic_ring r (a,b,c))
                           (ring_0 r,ring_1 r,ring_0 r) 2))
               (ring_add (cubic_ring r (a,b,c))
                 (ring_mul (cubic_ring r (a,b,c)) (b,ring_0 r,ring_0 r)
                           (ring_0 r,ring_1 r,ring_0 r))
                 (c,ring_0 r,ring_0 r))) =
            ring_0(cubic_ring r (a,b,c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_0 r,ring_1 r,ring_0 r) IN ring_carrier(cubic_ring r (a,b,c:A))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUBIC_RING_CLAUSES; RING_0; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_2;
               RING_RULE `!r x:A. x IN ring_carrier r
                                  ==> ring_pow r x 3 =
                                      ring_mul r x (ring_mul r x x)`] THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables.                                                     *)
(* ------------------------------------------------------------------------- *)

let EC_FIELD_SQUARE_FORM = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ?a b c. a IN ring_carrier f /\ b IN ring_carrier f /\
                    c IN ring_carrier f /\
                    ec_cov(f,a1,a2,a3,a4,a6)
                     (ring_1 f,ring_0 f,
                      ring_neg f (ring_div f a1 (ring_of_num f 2)),
                      ring_neg f (ring_div f a3 (ring_of_num f 2))) =
                    (f,ring_0 f,a,ring_0 f,b,c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv f (ring_of_num f 2) IN ring_carrier f /\
    ring_mul f (ring_of_num f 2) (ring_inv f (ring_of_num f 2)) =
    ring_1 (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_OF_NUM; RING_INV]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  ABBREV_TAC `h = ring_inv f (ring_of_num f 2):A` THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `ring_inv f (ring_of_num f 2) = h:A`)) THEN
  ABBREV_TAC `s = ring_neg f (ring_mul f a1 h):A` THEN
  ABBREV_TAC `t = ring_neg f (ring_mul f a3 h):A` THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier f /\ (t:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_COV_SHEAR] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub f (ring_sub f a2 (ring_mul f s a1)) (ring_pow f s 2):A`;
    `ring_sub f (ring_sub f (ring_sub f a4 (ring_mul f s a3))
                            (ring_mul f t a1))
                (ring_mul f (ring_of_num f 2) (ring_mul f s t)):A`;
    `ring_sub f (ring_sub f a6 (ring_mul f t a3)) (ring_pow f t 2):A`] THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th))))) THEN
  RING_TAC);;

let EC_FIELD_TRANSLATE_ROOT = prove
 (`!f a b c e:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        e IN ring_carrier f /\
        ring_add f (ring_pow f e 3)
         (ring_add f (ring_mul f a (ring_pow f e 2))
                     (ring_add f (ring_mul f b e) c)) = ring_0 f
        ==> ec_cov(f,ring_0 f,a,ring_0 f,b,c) (ring_1 f,e,ring_0 f,ring_0 f) =
            (f,ring_0 f,ring_add f a (ring_mul f (ring_of_num f 3) e),
             ring_0 f,
             ring_add f b
              (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a e))
                          (ring_mul f (ring_of_num f 3) (ring_pow f e 2))),
             ring_0 f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ring_div; RING_POW_ONE; RING_INV_1; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* With d1 a and d2 b in O_k (RING_OF_INTEGERS_DENOMINATOR) and n = d1 d2,   *)
(* the scaling u = 1 / n gives the coefficients n^2 a and n^4 b.             *)

let NF_EC_INTEGRAL_SCALE = prove
 (`!k:A ring a b.
        number_field k /\ a IN ring_carrier k /\ b IN ring_carrier k
        ==> ?u a' b'. u IN ring_carrier k /\ ~(u = ring_0 k) /\
                      a' IN ring_carrier(ring_of_integers k) /\
                      b' IN ring_carrier(ring_of_integers k) /\
                      ec_cov(k,ring_0 k,a,ring_0 k,b,ring_0 k)
                            (u,ring_0 k,ring_0 k,ring_0 k) =
                      (k,ring_0 k,a',ring_0 k,b',ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] RING_OF_INTEGERS_DENOMINATOR) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RING_OF_INTEGERS_DENOMINATOR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d1:A` THEN STRIP_TAC THEN X_GEN_TAC `d2:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d1:A) IN ring_carrier k /\ (d2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th -> CONJ_TAC THEN
      MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k d1 a IN ring_carrier k /\ ring_mul k d2 b IN ring_carrier k /\
    ring_mul k d1 d2 IN ring_carrier k /\
    ~(ring_mul k d1 d2 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC `x1 = ring_mul k d1 a:A` THEN
  ABBREV_TAC `x2 = ring_mul k d2 b:A` THEN
  EXISTS_TAC `ring_inv k (ring_mul k d1 d2):A` THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul (ring_of_integers k) x1
      (ring_mul (ring_of_integers k) d1
        (ring_pow (ring_of_integers k) d2 2)):A`;
    `ring_mul (ring_of_integers k) x2
      (ring_mul (ring_of_integers k) (ring_pow (ring_of_integers k) d1 4)
        (ring_pow (ring_of_integers k) d2 3)):A`] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EC_COV_SCALE; RING_INV; FIELD_INV_EQ_0; RING_0] THEN
  REWRITE_TAC[ring_div; RING_OF_INTEGERS] THEN
  ASM_SIMP_TAC[RING_INV_POW; RING_INV; RING_INV_INV; FIELD_UNIT] THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Base change: E(k) embeds in E(l) by ec_map h.                             *)
(* ------------------------------------------------------------------------- *)

let EC_BASE_CHANGE_FINITELY_GENERATED = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6.
        field k /\ field l /\ ring_monomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        finitely_generated_group(ec_group(l,h a1,h a2,h a3,h a4,h a6))
        ==> finitely_generated_group(ec_group(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
    h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
    h a6 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_monomorphism(ec_group(k,a1,a2,a3,a4,a6),
                       ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
                      (ec_map h)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[EC_GROUP; IN] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map;
                option_DISTINCT; option_INJ; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE)
     (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE)
                      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_group(k,a1,a2,a3,a4,a6) isomorphic_group
    subgroup_generated (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
     (group_image (ec_group(k,a1,a2,a3,a4,a6),
                   ec_group(l,h a1,h a2,h a3,h a4,h a6)) (ec_map h))`
  ASSUME_TAC THENL
   [REWRITE_TAC[isomorphic_group] THEN EXISTS_TAC `ec_map (h:A->B)` THEN
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM_ONTO_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITE_GENERATION) THEN
  MATCH_MP_TAC FINITELY_GENERATED_ABELIAN_SUBGROUP THEN
  ASM_SIMP_TAC[ABELIAN_EC_GROUP] THEN
  FIRST_ASSUM(ACCEPT_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_monomorphism]));;

(* ------------------------------------------------------------------------- *)
(* Mordell-Weil from weak Mordell-Weil and a naive height, and the final     *)
(* assembly.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_QUADRATIC_MORDELL_WEIL = prove
 (`!G (q:A->real) m s.
        abelian_group G /\
        (!x. x IN group_carrier G ==> &0 <= q x) /\
        (!x n. x IN group_carrier G
               ==> q(group_pow G x n) = &n pow 2 * q x) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> q(group_mul G x (group_inv G y)) <= &2 * q x + &2 * q y) /\
        (!B. FINITE {x | x IN group_carrier G /\ q x <= B}) /\
        2 <= m /\ FINITE s /\ s SUBSET group_carrier G /\
        (!x. x IN group_carrier G
             ==> ?t y. t IN s /\ y IN group_carrier G /\
                       x = group_mul G t (group_pow G y m))
        ==> finitely_generated_group G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:A->real`; `s:A->bool`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  REWRITE_TAC[FINITELY_GENERATED_GROUP] THEN
  EXISTS_TAC `s UNION {x | x IN group_carrier G /\ (q:A->real) x <= C}` THEN
  ASM_SIMP_TAC[FINITE_UNION] THEN
  SUBGOAL_THEN
   `s UNION {x | x IN group_carrier G /\ (q:A->real) x <= C} SUBSET
    group_carrier G`
  (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [ASM_REWRITE_TAC[UNION_SUBSET] THEN SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `S = s UNION {x | x IN group_carrier G /\ (q:A->real) x <= C}` THEN
  REWRITE_TAC[SUBGROUP_GENERATED_EQ; GSYM SUBSET_ANTISYM_EQ;
              GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN
  SUBGOAL_THEN
   `WF(\x y. x IN group_carrier G /\ (q:A->real) x < q y)`
  MP_TAC THENL
   [MATCH_MP_TAC WF_FINITE THEN REWRITE_TAC[REAL_LT_REFL] THEN
    CONJ_TAC THENL [MESON_TAC[REAL_LT_TRANS]; ALL_TAC] THEN
    X_GEN_TAC `y:A` THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x | x IN group_carrier G /\ (q:A->real) x <= q y}` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LT_IMP_LE];
    REWRITE_TAC[WF_IND] THEN DISCH_THEN MATCH_MP_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_THEN(LABEL_TAC "ind") THEN DISCH_TAC THEN
  ASM_CASES_TAC `(q:A->real) x <= C` THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "group_pow"
                             with Failure _ -> false)) (concl th) &&
    not(can (find_term (fun t -> try fst(dest_const t) = "real_pow"
                                 with Failure _ -> false)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `y:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (y:A) m IN group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_POW THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G x (group_inv G t) = group_pow G (y:A) m`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
      [SYM(check (fun th -> is_eq(concl th) && rhs(concl th) = `x:A`)
                 th)]) THEN
    MATCH_MP_TAC ABELIAN_GROUP_MUL_INV_CANCEL THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:A->real) y < q x` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(q:A->real)(group_mul G x (group_inv G t)) <= &2 * q x + &2 * q t /\
      (q:A->real)(group_pow G y m) = &m pow 2 * q y /\
      (q:A->real) t <= C /\ &0 <= q y`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&4 <= &m pow 2` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&2 pow 2 <= x ==> &4 <= x`) THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `~((q:A->real) x <= C)` THEN
    SPEC_TAC(`(q:A->real) y`,`hy:real`) THEN
    SPEC_TAC(`&m pow 2`,`mm:real`) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&4 * hy <= mm * hy` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ind" (MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C MP (ASSUME `(y:A) IN group_carrier G`)) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `x:A`)) THEN
  MATCH_MP_TAC(REWRITE_RULE[CONJUNCT2(CONJUNCT2(CONJUNCT2
    SUBGROUP_GENERATED))] (ISPECL
    [`subgroup_generated G (S:A->bool)`] GROUP_MUL)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`subgroup_generated G (S:A->bool)`; `y:A`; `m:num`]
      GROUP_POW) THEN
    REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let GROUP_HEIGHT_MORDELL_WEIL = prove
 (`!G (h:A->real) c d m s.
        abelian_group G /\
        (!x. x IN group_carrier G ==> &0 <= h x) /\
        (!x. x IN group_carrier G
             ==> abs(h(group_mul G x x) - &4 * h x) <= c) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> h(group_mul G x y) + h(group_mul G x (group_inv G y)) <=
                   &2 * h x + &2 * h y + d) /\
        (!B. FINITE {x | x IN group_carrier G /\ h x <= B}) /\
        2 <= m /\ FINITE s /\ s SUBSET group_carrier G /\
        (!x. x IN group_carrier G
             ==> ?t y. t IN s /\ y IN group_carrier G /\
                       x = group_mul G t (group_pow G y m))
        ==> finitely_generated_group G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_QUADRATIC_MORDELL_WEIL THEN
  MAP_EVERY EXISTS_TAC [`tate_height G (h:A->real)`; `m:num`; `s:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->real`; `c:real`; `d:real`]
    TATE_HEIGHT_QUADRATIC) THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->real`; `c:real`; `d:real`]
    TATE_HEIGHT_PARALLELOGRAM) THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->real`; `c:real`]
    TATE_HEIGHT_POS) THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->real`; `c:real`]
    TATE_HEIGHT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`] o check (fun th ->
    length(fst(strip_forall(concl th))) = 2 &&
    can (find_term (fun t -> try fst(dest_const t) = "group_inv"
                             with Failure _ -> false)) (concl th) &&
    not(can (find_term (fun t -> try fst(dest_const t) = "real_le"
                                 with Failure _ -> false)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`] GROUP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G x y:A` o check (fun th ->
    length(fst(strip_forall(concl th))) = 1 &&
    can (find_term (fun t -> try fst(dest_const t) = "real_le"
                             with Failure _ -> false)) (concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "tate_height"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;
let EC_DISC_ISOG2_RING = prove
 (`!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ec_disc(r,ring_0 r,a,ring_0 r,b,ring_0 r) =
            ring_mul r (ring_of_num r 16)
             (ring_mul r (ring_pow r b 2)
               (ring_sub r (ring_pow r a 2)
                           (ring_mul r (ring_of_num r 4) b)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_TAC);;

let NF_ISOG2_DISC_NONZERO = prove
 (`!k:A ring a b.
        number_field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(b = ring_0 k) /\
        ~(ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) =
          ring_0 k)
        ==> ~(ec_disc(k,ring_0 k,a,ring_0 k,b,ring_0 k) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[EC_DISC_ISOG2_RING] THEN
  SUBGOAL_THEN
   `ring_pow k (b:A) 2 IN ring_carrier k /\
    ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_SUB; RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL; RING_OF_NUM; FIELD_POW_EQ_0;
               RING_OF_NUM_EQ_0] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
  REWRITE_TAC[DIVIDES_ZERO] THEN CONV_TAC NUM_REDUCE_CONV);;

let NF_MW_ISOG2 = prove
 (`!k:A ring a b.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\ ~(b = ring_0 k) /\
        ~(ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) =
          ring_0 k)
        ==> finitely_generated_group
             (ec_group(k,ring_0 k,a,ring_0 k,b,ring_0 k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ b IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 k:A IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `ring_of_integers k:A ring` RING_0) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_0 k,a,ring_0 k,b,ring_0 k) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NF_ISOG2_DISC_NONZERO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `ring_0 k:A`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `ring_0 k:A`] NF_ECHEIGHT_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `ring_0 k:A`] NF_ECHEIGHT_PARALLELOGRAM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] NF_ISOG2_WEAK_MORDELL_WEIL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(A#A)option->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC GROUP_HEIGHT_MORDELL_WEIL THEN
  MAP_EVERY EXISTS_TAC
   [`nf_echeight (k:A ring)`; `c:real`; `d:real`; `2`;
    `r:(A#A)option->bool`] THEN
  ASM_REWRITE_TAC[ARITH_LE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[RING_0];
    REWRITE_TAC[IN] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NF_ECHEIGHT_POS THEN ASM_SMT_TAC[];
    REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN] THEN GEN_TAC THEN
    MATCH_MP_TAC NF_ECHEIGHT_FINITE THEN ASM_REWRITE_TAC[RING_0];
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(A#A)option` o check (fun th ->
      try is_exists(rand(snd(dest_forall(concl th))))
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(A#A)option` (X_CHOOSE_THEN
      `v:(A#A)option` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`u:(A#A)option`; `v:(A#A)option`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(k,ring_0 k,a,ring_0 k,b,ring_0 (k:A ring))`;
                   `v:(A#A)option`] GROUP_POW_2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);;
let EC_COV_FINITELY_GENERATED = prove
 (`!f a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6)
        ==> (finitely_generated_group(ec_group(f,b1,b2,b3,b4,b6)) <=>
             finitely_generated_group(ec_group(f,a1,a2,a3,a4,a6))) /\
            (ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f <=>
             ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_ISOMORPHIC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC
     [MATCH_MP ISOMORPHIC_GROUP_FINITE_GENERATION
                                       th]);
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_INVARIANTS_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; FIELD_POW_EQ_0; ARITH_EQ]]);;
let NF_MW_ROOT = prove
 (`!k:A ring a b c e.
        number_field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        e IN ring_carrier k /\
        ring_add k (ring_pow k e 3)
         (ring_add k (ring_mul k a (ring_pow k e 2))
                     (ring_add k (ring_mul k b e) c)) = ring_0 k /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k)
        ==> finitely_generated_group(ec_group(k,ring_0 k,a,ring_0 k,b,c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `e:A`]
    EC_FIELD_TRANSLATE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_add k a (ring_mul k (ring_of_num k 3) (e:A)) IN ring_carrier k /\
    ring_add k b
     (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a (e:A)))
                 (ring_mul k (ring_of_num k 3) (ring_pow k e 2))) IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC `a1 = ring_add k a (ring_mul k (ring_of_num k 3) (e:A))` THEN
  ABBREV_TAC
   `b1 = ring_add k b
          (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a (e:A)))
                      (ring_mul k (ring_of_num k 3) (ring_pow k e 2)))` THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`; `ring_1 k:A`; `e:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `ring_0 k:A`; `a1:A`; `ring_0 k:A`; `b1:A`; `ring_0 k:A`]
    EC_COV_FINITELY_GENERATED) THEN
  ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    can (find_term ((=) `finitely_generated_group:((A#A)option)group->bool`))
        (concl th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `b1:A`] NF_EC_INTEGRAL_SCALE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `a2:A`; `b2:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a2:A) IN ring_carrier k /\ b2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a1:A`; `ring_0 k:A`; `b1:A`;
                 `ring_0 k:A`; `u:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `ring_0 k:A`; `ring_0 k:A`; `a2:A`; `ring_0 k:A`; `b2:A`;
                 `ring_0 k:A`] EC_COV_FINITELY_GENERATED) THEN
  ASM_SIMP_TAC[RING_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_pow k (b2:A) 2 IN ring_carrier k /\
    ring_sub k (ring_pow k a2 2) (ring_mul k (ring_of_num k 4) b2) IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(b2 = ring_0 k) /\
    ~(ring_sub k (ring_pow k a2 2) (ring_mul k (ring_of_num k 4) b2) =
      ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(ec_disc(k,ring_0 k,a2,ring_0 k,b2,ring_0 k) =
                   ring_0 (k:A ring))` THEN
    ASM_SIMP_TAC[EC_DISC_ISOG2_RING; FIELD_MUL_EQ_0; RING_OF_NUM; RING_MUL;
                 FIELD_POW_EQ_0; ARITH_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NF_MW_ISOG2 THEN ASM_REWRITE_TAC[]);;
let MORDELL_WEIL_NUMBER_FIELD = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> finitely_generated_group(ec_group(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN
    REWRITE_TAC[DIVIDES_ZERO] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FIELD_SQUARE_FORM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_1 k:A`; `ring_0 k:A`;
                 `ring_neg k (ring_div k a1 (ring_of_num k 2)):A`;
                 `ring_neg k (ring_div k a3 (ring_of_num k 2)):A`;
                 `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`]
    EC_COV_FINITELY_GENERATED) THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_DIV; RING_OF_NUM;
               FIELD_NONTRIVIAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  ASM_CASES_TAC
   `?e. e IN ring_carrier k /\
        ring_add k (ring_pow k e 3)
         (ring_add k (ring_mul k a (ring_pow k e 2))
                     (ring_add k (ring_mul k b e) c)) = ring_0 (k:A ring)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NF_MW_ROOT THEN EXISTS_TAC `e:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM;
    TAUT `~p \/ ~q <=> p ==> ~q`]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] NF_CUBIC_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `cubic_ring k (a,b,c):(A#A#A)ring`;
                 `\u:A. (u,ring_0 (k:A ring),ring_0 k)`;
                 `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`]
    EC_BASE_CHANGE_FINITELY_GENERATED) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] CUBIC_RING_EMBEDDING) THEN
  ASM_SIMP_TAC[RING_0; NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  DISCH_THEN MATCH_MP_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `cubic_ring k (a,b,c):(A#A#A)ring`;
                 `\u:A. (u,ring_0 (k:A ring),ring_0 k)`;
                 `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`]
    EC_DISC_MONOMORPHISM) THEN
  ASM_SIMP_TAC[RING_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(ring_0 k,ring_0 k,ring_0 k) = ring_0(cubic_ring (k:A ring) (a,b,c))`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] CUBIC_RING) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:A#A#A`,`:A`] NF_MW_ROOT) THEN
  EXISTS_TAC `(ring_0 k,ring_1 k,ring_0 k):A#A#A` THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES; RING_0; RING_1; CUBIC_RING_ROOT]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfmw_iface;;
type_invention_error := ellport_nfmw_tie;;
