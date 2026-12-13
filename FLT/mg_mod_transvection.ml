(* ========================================================================= *)
(* Subgroups of the automorphism group of (Z/M)^2 with a transvection.       *)
(*                                                                           *)
(* Let hs be a group of automorphisms of the additive group (Z/M)^2, M not   *)
(* 0, such that (1) for any two vectors v, w of order M some element of hs   *)
(* carries v to a multiple of w, and (2) hs contains t with t(1,0) =         *)
(* eps (1,0) and t(0,1) = eps (1,1), eps = 1 or -1. Then hs is transitive    *)
(* on the vectors of order M.                                                *)
(*                                                                           *)
(* The proof: an endomorphism of (Z/M)^2 is given by an integer matrix       *)
(* modulo M. The orbit of (1,0) is stable under the matrices of hs. By (1)   *)
(* some h in hs sends (1,0) to a multiple of (0,1), and h t h^-1 acts as     *)
(* eps (x, z x + y) with z a unit. With k z = -1 the element t^k (h t h^-1)  *)
(* t^k sends (x,y) to eps (k y, z x), and its square is -1. So the orbit is  *)
(* stable under (x,y) -> (x + n y, y) and (x,y) -> (x, n x + y) for all n,   *)
(* hence contains (u,0) for every unit u, and then by (1) every vector of    *)
(* order M.                                                                  *)
(*                                                                           *)
(* Numeral priorities: int, num, real from the top, pinned after the needs   *)
(* line; the interface is restored at the end.                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "Library/symmetric_group.ml";;

let mg_mod_transvection_saved_interface = !the_interface;;
let mg_mod_transvection_saved_tie = !type_invention_error;;
prioritize_real();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two tactics for the orbit argument: congruences modulo m from labelled    *)
(* assumptions, and a chain of closure steps ended by the congruence rule    *)
(* of the orbit (the assumption labelled "cong").                            *)
(* ------------------------------------------------------------------------- *)

let MGTV_CONG_TAC labs =
  REPEAT CONJ_TAC THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC) labs THEN
  CONV_TAC INTEGER_RULE;;

let MGTV_CHAIN_TAC steps =
  EVERY(map (fun (l,tms) ->
          DISCH_THEN(fun th ->
            USE_THEN l (fun a -> MP_TAC(MATCH_MP (SPECL tms a) th))))
        steps) THEN
  USE_THEN "cong" MATCH_MP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The orbit argument on integer vectors and matrices modulo m: hm is a set  *)
(* of matrices (a b; c d), r a set of vectors stable under hm and under      *)
(* congruence; hm has inverses, a matrix e (1 1; 0 1) with e = 1 or -1 and   *)
(* a matrix with first column (0,n). Then a vector lies in r as soon as a    *)
(* multiple of it is the first column of a matrix of hm.                     *)
(* ------------------------------------------------------------------------- *)

let MGTV_ORBIT_LEMMA = prove
 (`!m (hm:int->int->int->int->bool) (r:int->int->bool).
        ~(m = &0) /\
        r (&1) (&0) /\
        (!x y x' y'. (x == x') (mod m) /\ (y == y') (mod m)
                     ==> r x y ==> r x' y') /\
        (!a b c d. hm a b c d
                   ==> !x y. r x y ==> r (a * x + b * y) (c * x + d * y)) /\
        (!a b c d. hm a b c d
                   ==> ?a' b' c' d'.
                         hm a' b' c' d' /\
                         (a * a' + b * c' == &1) (mod m) /\
                         (a * b' + b * d' == &0) (mod m) /\
                         (c * a' + d * c' == &0) (mod m) /\
                         (c * b' + d * d' == &1) (mod m) /\
                         (a' * a + b' * c == &1) (mod m)) /\
        (?e. (e = &1 \/ e = -- &1) /\ hm e e (&0) e) /\
        (?n b d. hm (&0) b n d)
        ==> !a b c d n x y.
                hm a b c d /\ (a == n * x) (mod m) /\ (c == n * y) (mod m)
                ==> r x y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m0") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r10") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cong") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "act") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:int` (X_CHOOSE_THEN `b0:int`
   (X_CHOOSE_THEN `d0:int` (LABEL_TAC "h")))) THEN
  USE_THEN "h" (fun th ->
    USE_THEN "inv" (fun i -> MP_TAC(MATCH_MP i th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:int` (X_CHOOSE_THEN `x1:int`
   (X_CHOOSE_THEN `y0:int` (X_CHOOSE_THEN `y1:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "hi")
       (CONJUNCTS_THEN2 (LABEL_TAC "c1")
         (CONJUNCTS_THEN2 (LABEL_TAC "c2")
           (CONJUNCTS_THEN2 (LABEL_TAC "c3")
             (CONJUNCTS_THEN2 (LABEL_TAC "c4")
               (K ALL_TAC)))))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "esign") (LABEL_TAC "t"))) THEN
  SUBGOAL_THEN `(e * e == &1) (mod m)` (LABEL_TAC "ee") THENL
   [USE_THEN "esign" (DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  USE_THEN "t" (fun th ->
    USE_THEN "act" (fun a -> LABEL_TAC "ta" (MATCH_MP a th))) THEN
  USE_THEN "h" (fun th ->
    USE_THEN "act" (fun a -> LABEL_TAC "ha" (MATCH_MP a th))) THEN
  USE_THEN "hi" (fun th ->
    USE_THEN "act" (fun a -> LABEL_TAC "hia" (MATCH_MP a th))) THEN
  (* The conjugate of the transvection: (x,y) -> e (x, z x + y), z a unit *)
  SUBGOAL_THEN
   `?z zi. (z * zi == &1) (mod m) /\
           !x y. (r:int->int->bool) x y ==> r (e * x) (e * (z * x + y))`
   (X_CHOOSE_THEN `z:int` (X_CHOOSE_THEN `zi:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "zzi") (LABEL_TAC "la")))) THENL
   [MAP_EVERY EXISTS_TAC [`y0 * a0:int`; `b0 * x1:int`] THEN CONJ_TAC THENL
     [MGTV_CONG_TAC ["c1"; "c2"; "c4"];
      REPEAT GEN_TAC THEN
      MGTV_CHAIN_TAC [("hia",[]); ("ta",[]); ("ha",[])] THEN
      MGTV_CONG_TAC ["c1"; "c2"; "c3"; "c4"]];
    ALL_TAC] THEN
  (* Powers of the transvection, up to a sign ee with ee^2 = 1 *)
  SUBGOAL_THEN
   `!k. ?ee. (ee * ee == &1) (mod m) /\
             !x y. (r:int->int->bool) x y
                   ==> r (ee * (x + &k * y)) (ee * y)`
   (LABEL_TAC "tk") THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `&1:int` THEN CONJ_TAC THENL
       [CONV_TAC INTEGER_RULE;
        REPEAT GEN_TAC THEN USE_THEN "cong" MATCH_MP_TAC THEN
        CONV_TAC INTEGER_RULE];
      FIRST_X_ASSUM(X_CHOOSE_THEN `ee:int`
       (CONJUNCTS_THEN2 (LABEL_TAC "ee2") (LABEL_TAC "ih"))) THEN
      EXISTS_TAC `e * ee:int` THEN CONJ_TAC THENL
       [MGTV_CONG_TAC ["ee"; "ee2"];
        REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN REPEAT GEN_TAC THEN
        MGTV_CHAIN_TAC [("ih",[]); ("ta",[])] THEN
        CONV_TAC INTEGER_RULE]];
    ALL_TAC] THEN
  (* The element of square -1: (x,y) -> e (k y, z x) with k z = -1 *)
  SUBGOAL_THEN `?k. (&k * z == -- &1) (mod m)`
   (X_CHOOSE_THEN `k:num` (LABEL_TAC "kz")) THENL
   [MP_TAC(SPECL [`--zi:int`; `m:int`] INT_CONG_NUM_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    USE_THEN "zzi" MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  USE_THEN "tk" (MP_TAC o SPEC `k:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "ee2") (LABEL_TAC "tka"))) THEN
  SUBGOAL_THEN
   `!x y. (r:int->int->bool) x y ==> r (e * &k * y) (e * z * x)`
   (LABEL_TAC "sa") THENL
   [REPEAT GEN_TAC THEN
    MGTV_CHAIN_TAC [("tka",[]); ("la",[]); ("tka",[])] THEN
    MGTV_CONG_TAC ["ee2"; "kz"];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. (r:int->int->bool) x y ==> r (--x) (--y)`
   (LABEL_TAC "na") THENL
   [REPEAT GEN_TAC THEN MGTV_CHAIN_TAC [("sa",[]); ("sa",[])] THEN
    MGTV_CONG_TAC ["ee"; "kz"];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. (r:int->int->bool) x y ==> r (e * x) (e * y)`
   (LABEL_TAC "ea") THENL
   [USE_THEN "esign" (DISJ_CASES_THEN SUBST1_TAC) THEN REPEAT GEN_TAC THENL
     [USE_THEN "cong" MATCH_MP_TAC THEN CONV_TAC INTEGER_RULE;
      MGTV_CHAIN_TAC [("na",[])] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  (* The two elementary steps without sign, and their multiples *)
  SUBGOAL_THEN `!x y. (r:int->int->bool) x y ==> r (x + y) y`
   (LABEL_TAC "ua") THENL
   [REPEAT GEN_TAC THEN MGTV_CHAIN_TAC [("ta",[]); ("ea",[])] THEN
    MGTV_CONG_TAC ["ee"];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. (r:int->int->bool) x y ==> r x (z * x + y)`
   (LABEL_TAC "va") THENL
   [REPEAT GEN_TAC THEN MGTV_CHAIN_TAC [("la",[]); ("ea",[])] THEN
    MGTV_CONG_TAC ["ee"];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n x y. (r:int->int->bool) x y ==> r (x + &n * y) y`
   (LABEL_TAC "uk") THENL
   [INDUCT_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    REPEAT GEN_TAC THENL
     [USE_THEN "cong" MATCH_MP_TAC THEN CONV_TAC INTEGER_RULE;
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      MGTV_CHAIN_TAC [("ua",[])] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n x y. (r:int->int->bool) x y ==> r x (&n * z * x + y)`
   (LABEL_TAC "vk") THENL
   [INDUCT_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    REPEAT GEN_TAC THENL
     [USE_THEN "cong" MATCH_MP_TAC THEN CONV_TAC INTEGER_RULE;
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      MGTV_CHAIN_TAC [("va",[])] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n x y. (r:int->int->bool) x y ==> r (x + n * y) y`
   (LABEL_TAC "ui") THENL
   [X_GEN_TAC `n:int` THEN
    MP_TAC(SPECL [`n:int`; `m:int`] INT_CONG_NUM_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (LABEL_TAC "jn")) THEN
    REPEAT GEN_TAC THEN MGTV_CHAIN_TAC [("uk",[`j:num`])] THEN
    MGTV_CONG_TAC ["jn"];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n x y. (r:int->int->bool) x y ==> r x (n * x + y)`
   (LABEL_TAC "vi") THENL
   [X_GEN_TAC `n:int` THEN
    MP_TAC(SPECL [`n * zi:int`; `m:int`] INT_CONG_NUM_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (LABEL_TAC "jn")) THEN
    REPEAT GEN_TAC THEN MGTV_CHAIN_TAC [("vk",[`j:num`])] THEN
    MGTV_CONG_TAC ["jn"; "zzi"];
    ALL_TAC] THEN
  (* The vectors (u,0), u a unit, and the end *)
  SUBGOAL_THEN `!u ui. (u * ui == &1) (mod m) ==> (r:int->int->bool) u (&0)`
   (LABEL_TAC "da") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "uui") THEN
    USE_THEN "r10" MP_TAC THEN
    MGTV_CHAIN_TAC
     [("vi",[`u - &1:int`]); ("ui",[`&1:int`]);
      ("vi",[`(&1 - u) * ui:int`])] THEN
    MGTV_CONG_TAC ["uui"];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `n:int`; `x:int`; `y:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hg")
   (CONJUNCTS_THEN2 (LABEL_TAC "anx") (LABEL_TAC "cny"))) THEN
  USE_THEN "hg" (fun th ->
    USE_THEN "inv" (fun i -> MP_TAC(MATCH_MP i th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `b':int`
   (X_CHOOSE_THEN `c':int` (X_CHOOSE_THEN `d':int`
     (LABEL_TAC "li" o last o CONJUNCTS))))) THEN
  USE_THEN "hg" (fun th ->
    USE_THEN "act" (fun a -> LABEL_TAC "ga" (MATCH_MP a th))) THEN
  USE_THEN "da" (MP_TAC o SPECL [`a' * x + b' * y:int`; `n:int`]) THEN
  ANTS_TAC THENL [MGTV_CONG_TAC ["li"; "anx"; "cny"]; ALL_TAC] THEN
  MGTV_CHAIN_TAC [("ga",[])] THEN MGTV_CONG_TAC ["li"; "anx"; "cny"]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_mod_transvection_saved_interface;;
type_invention_error := mg_mod_transvection_saved_tie;;
