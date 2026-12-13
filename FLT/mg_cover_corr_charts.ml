(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: COMPATIBLE CHARTS GIVE A    *)
(* MORPHISM OF COVERINGS.                                                    *)
(*                                                                           *)
(* Two function fields l and l' of one variable over an algebraically closed *)
(* valued field k, each with a covering by two component charts and annuli   *)
(* (curve_two_component_covering of FLT/mg_cover_defs.ml), and a finite      *)
(* embedding al of l into l'. FLT/mg_cover_corr.ml derives the laws of       *)
(* pull back and push forward from the predicate curve_cover_morphism, which *)
(* asks, beside the compatibility of the integers of the charts with their   *)
(* residues, that the restriction of places along al respects the chart      *)
(* domains with their place maps and the annuli. Here these two clauses are  *)
(* PROVED from the rest (CURVE_COVER_MORPHISM_OF_CHARTS): if                 *)
(*  - al maps the integers of each chart into the integers of the upper      *)
(*    chart, and the upper residue of al f is the image of the residue of f  *)
(*    under a finite embedding ph1 (ph2) of the residue curves;              *)
(*  - a place of the upper residue curve over a node is a node, and the      *)
(*    two nodes of an upper crossing e lie over the two nodes of a lower     *)
(*    crossing pe e;                                                         *)
(*  - al, ph1 and ph2 satisfy the fundamental identity (sum of e f = n) and  *)
(*    have the same degree;                                                  *)
(*  - the group of divisor classes of degree 0 of l is divisible (so it is   *)
(*    when k has characteristic 0: CURVE_COVER_PIC0_DIVISIBLE of FLT/        *)
(*    mg_cover_lift.ml);                                                     *)
(* then al is a morphism of the coverings: a place of an upper chart domain  *)
(* restricts into the lower chart domain of the same number, its lower       *)
(* reduction is the restriction of its upper reduction, and a place of an    *)
(* upper annulus e restricts into the lower annulus pe e. So an instance     *)
(* has to compare functions (the charts) and the finitely many nodes, not    *)
(* places.                                                                   *)
(*                                                                           *)
(* How the proof goes. For a set S of places, curve_divisor_part S d is the  *)
(* sum of the multiplicities of the divisor d at the places of S. Take a     *)
(* region S of the lower covering: the places of a chart domain with a given *)
(* reduction x off the nodes, or an annulus; and the set S' of the upper     *)
(* places over it as the residue curves see them (the places of the upper    *)
(* chart domain whose reduction restricts to x; the upper annuli e with pe e *)
(* the lower annulus). The functional                                        *)
(*     d |-> part S' (pull back of d) - degree * part S d                    *)
(* is additive and vanishes on principal divisors: for the divisor of f the  *)
(* part in S is the order at x of the residue of f (COMPONENT_CHART_         *)
(* REDUCTION_ORD_RESIDUE) or the sum of the orders of the two residues at    *)
(* the two nodes of the annulus (CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS); *)
(* the same laws for al f above, with CURVE_ORD_RESTRICT on the residue      *)
(* curves and their fundamental identities, give the degree times that       *)
(* number (COMPONENT_CHART_PULLBACK_DISC, CURVE_COVER_PULLBACK_ANNULUS). A   *)
(* functional on divisors that vanishes on principal divisors vanishes on    *)
(* all divisors of degree 0 when the class group of degree 0 is divisible    *)
(* (CURVE_PIC0_DIVISIBLE_FUNCTIONAL_ZERO: its value at d is divisible by     *)
(* every n). At d = P1 - P2 with P1 in S and P2 outside, the places over P1  *)
(* in S', counted with ramification, are the degree more than those over P2, *)
(* and both counts lie between 0 and the degree: all places over P1 are in   *)
(* S' and none over P2 (CURVE_PULLBACK_REGION). Both coverings are full      *)
(* (every place lies in a chart domain or an annulus), and a covering has    *)
(* places in every disc and in every annulus, so P1 and P2 exist.            *)
(*                                                                           *)
(* GENERAL LEMMAS (the first sections): INT_ABS_SUCC_MUL_EQ_0,               *)
(* ISUM_PART_BOUNDS; FREE_ABELIAN_GROUP_FRAG_CLOSED_OPS;                     *)
(* SET_RESTRICT_ALONG_EQ_IMP; CURVE_PIC0_POW_FUNCTIONAL,                     *)
(* CURVE_PIC0_DIVISIBLE_FUNCTIONAL_ZERO; curve_divisor_part with its lemmas; *)
(* CURVE_DIVISOR_PULLBACK_PLACE, CURVE_PULLBACK_REGION.                      *)
(*                                                                           *)
(* The file needs FLT/mg_cover_corr.ml; its text is read with num on         *)
(* top, then real, then int, and the interface and type_invention_error are  *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_cover_corr_charts_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr.ml";;
type_invention_error := true;;

let mg_cover_corr_charts_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An integer that is a multiple of its absolute value plus one is zero.     *)
(* ------------------------------------------------------------------------- *)

let INT_ABS_SUCC_MUL_EQ_0 = prove
 (`!t u:int. t = (abs t + &1) * u ==> t = &0`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `u:int = &0` THEN
  ASM_SIMP_TAC[INT_MUL_RZERO] THEN
  DISCH_THEN(MP_TAC o AP_TERM `abs:int->int`) THEN
  REWRITE_TAC[INT_ABS_MUL] THEN
  MP_TAC(ISPECL [`abs(t:int) + &1`; `&1:int`; `abs(u:int)`] INT_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(abs(t:int) + &1) = abs t + &1` SUBST1_TAC THENL
   [INT_ARITH_TAC; INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The part of a sum of terms >= 1 over a subset: it lies between 0 and the  *)
(* whole sum, equals the whole sum only if the subset is everything, and is  *)
(* 0 only if the subset is empty.                                            *)
(* ------------------------------------------------------------------------- *)

let ISUM_PART_BOUNDS = prove
 (`!(s:A->bool) t f n.
        FINITE s /\ (!x. x IN s ==> &1 <= f x) /\ isum s f = n
        ==> &0 <= isum {x | x IN s /\ x IN t} f /\
            isum {x | x IN s /\ x IN t} f <= n /\
            (isum {x | x IN s /\ x IN t} f = n ==> !x. x IN s ==> x IN t) /\
            (isum {x | x IN s /\ x IN t} f = &0
             ==> !x. x IN s ==> ~(x IN t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ISUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `isum s (\x:A. if x IN t then f x else &0) +
    isum s (\x. if x IN t then &0 else f x) = n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM ISUM_ADD] THEN
    UNDISCH_THEN `isum s (f:A->int) = n` (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[INT_ADD_LID; INT_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN s ==> &0 <= (if x IN t then (f:A->int) x else &0)) /\
    (!x:A. x IN s ==> &0 <= (if x IN t then &0 else (f:A->int) x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[INT_LE_REFL] THEN
    UNDISCH_TAC `!x:A. x IN s ==> &1 <= (f:A->int) x` THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= isum s (\x:A. if x IN t then f x else &0) /\
    &0 <= isum s (\x:A. if x IN t then &0 else f x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ISUM_POS_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_INT_ARITH_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:A. if x IN t then &0 else (f:A->int) x`; `s:A->bool`]
      ISUM_POS_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN s` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `!x:A. x IN s ==> &1 <= (f:A->int) x` THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:A. if x IN t then (f:A->int) x else &0`; `s:A->bool`]
      ISUM_POS_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN s` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `!x:A. x IN s ==> &1 <= (f:A->int) x` THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The divisors on a set are closed under the operations of frag.            *)
(* ------------------------------------------------------------------------- *)

let FREE_ABELIAN_GROUP_FRAG_CLOSED_OPS = prove
 (`(!(s:A->bool) x c.
        x IN group_carrier(free_abelian_group s)
        ==> frag_cmul c x IN group_carrier(free_abelian_group s)) /\
   (!(s:A->bool) x y.
        x IN group_carrier(free_abelian_group s) /\
        y IN group_carrier(free_abelian_group s)
        ==> frag_sub x y IN group_carrier(free_abelian_group s)) /\
   (!(s:A->bool) x y.
        x IN group_carrier(free_abelian_group s) /\
        y IN group_carrier(free_abelian_group s)
        ==> frag_add x y IN group_carrier(free_abelian_group s))`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`c:int`; `x:A frag`] FRAG_SUPPORT_CMUL) THEN
    ASM SET_TAC[];
    MP_TAC(ISPECL [`x:A frag`; `y:A frag`] FRAG_SUPPORT_SUB) THEN
    ASM SET_TAC[];
    MP_TAC(ISPECL [`x:A frag`; `y:A frag`] FRAG_SUPPORT_ADD) THEN
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A set that is the preimage of y along ph inside t: membership.            *)
(* ------------------------------------------------------------------------- *)

let SET_RESTRICT_ALONG_EQ_IMP = prove
 (`!(x:A->bool) t (ph:A->B) y.
        x = {c | c IN t /\ ph c IN y}
        ==> !c. c IN t ==> (ph c IN y <=> c IN x)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* A functional on divisors that vanishes on principal divisors vanishes on  *)
(* the divisors of degree 0 when the class group of degree 0 is divisible:   *)
(* if the class of d is n times the class of e, the functional at d is n     *)
(* times its value at e; with n = |value at d| + 1 the value is 0.           *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_POW_FUNCTIONAL = prove
 (`!k l (h:A->B) (th:(B->bool)frag->int) n d e.
        field l /\
        (!d e. th(frag_add d e) = th d + th e) /\
        (!c d. th(frag_cmul c d) = c * th d) /\
        (!d. d IN curve_principal_divisors (k,l) h ==> th d = &0) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        curve_divisor_degree (k,l) h e = &0 /\
        group_pow (curve_pic0 (k,l) h)
          (right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) e) n =
        right_coset (free_abelian_group {w | curve_place (k,l) h w})
          (curve_principal_divisors (k,l) h INTER
           {c | curve_divisor_degree (k,l) h c = &0}) d
        ==> th d = &n * th e`,
  REPEAT GEN_TAC THEN INTRO_TAC "fl ad cm pr dc ec dd de pw" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:(B->bool)frag`;
                 `&n:int`] CURVE_PIC0_ZPOW) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `frag_add d (frag_neg (frag_cmul (&n) e)) IN
    curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {c | curve_divisor_degree (k,l) h c = &0}`;
      `d:(B->bool)frag`; `frag_cmul (&n) (e:(B->bool)frag)`]
     RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP; FREE_ABELIAN_GROUP_FRAG_CLOSED_OPS]
    THEN
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ad" (MP_TAC o SPECL
   [`frag_add d (frag_neg (frag_cmul (&n) (e:(B->bool)frag)))`;
    `frag_cmul (&n) (e:(B->bool)frag)`]) THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_add (frag_add d (frag_neg c)) c = (d:(B->bool)frag)`] THEN
  USE_THEN "pr" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  USE_THEN "cm" (fun th -> REWRITE_TAC[th; INT_ADD_LID]));;

let CURVE_PIC0_DIVISIBLE_FUNCTIONAL_ZERO = prove
 (`!k l (h:A->B) (th:(B->bool)frag->int).
        field l /\
        (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
               ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                       group_pow (curve_pic0 (k,l) h) y n = x) /\
        (!d e. th(frag_add d e) = th d + th e) /\
        (!c d. th(frag_cmul c d) = c * th d) /\
        (!d. d IN curve_principal_divisors (k,l) h ==> th d = &0)
        ==> !d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                curve_divisor_degree (k,l) h d = &0
                ==> th d = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "fl dv ad cm pr" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
  REMOVE_THEN "dv" (MP_TAC o SPECL
   [`num_of_int(abs((th:(B->bool)frag->int) d)) + 1`;
    `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
       (curve_principal_divisors (k,l) h INTER
        {c | curve_divisor_degree (k,l) h c = &0}) (d:(B->bool)frag)`]) THEN
  ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM; ADD_EQ_0; ARITH_EQ] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(B->bool)frag->bool`
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:(B->bool)frag` STRIP_ASSUME_TAC)
                    MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `th:(B->bool)frag->int`;
    `num_of_int(abs((th:(B->bool)frag->int) d)) + 1`;
    `d:(B->bool)frag`; `e:(B->bool)frag`] CURVE_PIC0_POW_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  MATCH_ACCEPT_TAC INT_ABS_SUCC_MUL_EQ_0);;

(* ------------------------------------------------------------------------- *)
(* The part of a divisor in a set of places: the sum of its multiplicities   *)
(* at the places of the set. It is additive, it is the multiplicity at one   *)
(* point of a reduction (curve_chart_reduction of FLT/mg_cover_defs.ml       *)
(* with a constant place map), and the multiplicity of the reduction of a    *)
(* chart at a place y is the part in the fibre of y.                         *)
(* ------------------------------------------------------------------------- *)

let curve_divisor_part = new_definition
 `curve_divisor_part (S:(B->bool)->bool) (d:(B->bool)frag) =
        isum {P | P IN frag_support d /\ P IN S} (dest_frag d)`;;

let CURVE_DIVISOR_PART_REDUCTION = prove
 (`!(S:(B->bool)->bool) d.
        curve_divisor_part S d =
        dest_frag (curve_chart_reduction (S,(\P:B->bool. (:1))) d) (:1)`,
  REWRITE_TAC[curve_divisor_part; DEST_FRAG_CURVE_CHART_REDUCTION]);;

let CURVE_DIVISOR_PART_ADD = prove
 (`!(S:(B->bool)->bool) d e.
        curve_divisor_part S (frag_add d e) =
        curve_divisor_part S d + curve_divisor_part S e`,
  REWRITE_TAC[CURVE_DIVISOR_PART_REDUCTION; CURVE_CHART_REDUCTION_ADD;
              DEST_FRAG_ADD]);;

let CURVE_DIVISOR_PART_SUB = prove
 (`!(S:(B->bool)->bool) d e.
        curve_divisor_part S (frag_sub d e) =
        curve_divisor_part S d - curve_divisor_part S e`,
  REWRITE_TAC[CURVE_DIVISOR_PART_REDUCTION; CURVE_CHART_REDUCTION_SUB;
              DEST_FRAG_SUB]);;

let CURVE_DIVISOR_PART_CMUL = prove
 (`!(S:(B->bool)->bool) c d.
        curve_divisor_part S (frag_cmul c d) = c * curve_divisor_part S d`,
  REWRITE_TAC[CURVE_DIVISOR_PART_REDUCTION; CURVE_CHART_REDUCTION_CMUL;
              DEST_FRAG_CMUL]);;

let CURVE_DIVISOR_PART_OF = prove
 (`!(S:(B->bool)->bool) P.
        curve_divisor_part S (frag_of P) = if P IN S then &1 else &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CURVE_DIVISOR_PART_REDUCTION; CURVE_CHART_REDUCTION_OF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[DEST_FRAG_OF; DEST_FRAG_0]);;

let CURVE_DIVISOR_PART_CHART = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d y.
        dest_frag (curve_chart_reduction (dom,pm) d) y =
        curve_divisor_part {P | P IN dom /\ pm P = y} d`,
  REWRITE_TAC[curve_divisor_part; DEST_FRAG_CURVE_CHART_REDUCTION;
              IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The pull back of one place v of degree 1 along a finite extension with    *)
(* the fundamental identity, all upper places of degree 1: its support is    *)
(* the set of the places over v, its multiplicities are the ramification     *)
(* indices (at least 1), and they add up to the degree of the extension.     *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_PULLBACK_PLACE = prove
 (`!k l l' (h:A->B) (j:B->C) v.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_fundamental_identity (k,l,l') h j /\
        curve_place (k,l) h v /\ curve_place_degree (k,l) h v = 1 /\
        (!w. curve_place (k,l') (j o h) w
             ==> curve_place_degree (k,l') (j o h) w = 1)
        ==> (!w. w IN frag_support
                       (curve_divisor_pullback (k,l,l') h j (frag_of v)) <=>
                 curve_place (k,l') (j o h) w /\
                 {x | x IN ring_carrier l /\ j x IN w} = v) /\
            (!w. w IN frag_support
                       (curve_divisor_pullback (k,l,l') h j (frag_of v))
                 ==> dest_frag
                       (curve_divisor_pullback (k,l,l') h j (frag_of v)) w =
                     &(ramification_index
                        (subring_generated l v,subring_generated l' w) j
                        {y | y IN w /\
                             (y = ring_0 l' \/ ~(ring_inv l' y IN w))})) /\
            (!w. w IN frag_support
                       (curve_divisor_pullback (k,l,l') h j (frag_of v))
                 ==> &1 <= dest_frag
                            (curve_divisor_pullback (k,l,l') h j (frag_of v))
                            w) /\
            isum (frag_support
                   (curve_divisor_pullback (k,l,l') h j (frag_of v)))
                 (dest_frag
                   (curve_divisor_pullback (k,l,l') h j (frag_of v))) =
            &(extension_degree (l,l') j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe fj fi pv dv dw" THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` (LABEL_TAC "fej") THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `frag_of (v:B->bool)`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[DEST_FRAG_OF] THEN
  ABBREV_TAC
   `E = curve_divisor_pullback (k,l,l') (h:A->B) (j:B->C) (frag_of v)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Ec") (LABEL_TAC "Ef")) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
        {x | x IN ring_carrier l /\ j x IN w} = v
        ==> 0 < ramification_index
                 (subring_generated l v,subring_generated l' w) j
                 {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  (LABEL_TAC "rp") THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_RAMIFICATION_INDEX_POS THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    UNDISCH_THEN `{x | x IN ring_carrier l /\ (j:B->C) x IN w} = v`
      (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (E:(C->bool)frag) <=>
        curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
        {x | x IN ring_carrier l /\ j x IN w} = v`
  (LABEL_TAC "sup") THENL
   [X_GEN_TAC `w:C->bool` THEN REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    USE_THEN "Ef" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `curve_place (k,l') ((j:B->C) o (h:A->B)) w` THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_MUL_RID; INT_OF_NUM_EQ] THEN
    ASM_INSTANCES_TAC ["rp",SPEC `w:C->bool`] [] THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sup" ACCEPT_TAC;
    X_GEN_TAC `w:C->bool` THEN
    USE_THEN "sup" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    USE_THEN "Ef" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    X_GEN_TAC `w:C->bool` THEN
    USE_THEN "sup" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    USE_THEN "Ef" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_LE] THEN
    ASM_INSTANCES_TAC ["rp",SPEC `w:C->bool`] [] THEN ARITH_TAC;
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `frag_of (v:B->bool)`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
    USE_THEN "fi" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_OF;
                    SING_SUBSET; CURVE_DIVISOR_DEGREE_OF; INT_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[curve_divisor_degree] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:C->bool` THEN
    USE_THEN "sup" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INT_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* THE REGION LEMMA. A finite extension l' of l with the fundamental         *)
(* identity, all places of degree 1; a set S of places of l and a set S' of  *)
(* places of l' such that, on the divisors d of degree 0, the part in S' of  *)
(* the pull back of d is the degree times the part of d in S. If S has a     *)
(* place and misses a place, then a place of l' is in S' exactly when its    *)
(* restriction is in S. (At d = v1 - v2 with v1 in S and v2 outside: the     *)
(* places over v1 in S', counted with ramification, are the degree more than *)
(* those over v2, and both counts lie between 0 and the degree.)             *)
(* ------------------------------------------------------------------------- *)

let CURVE_PULLBACK_REGION = prove
 (`!k l (l':C ring) (h:A->B) (j:B->C) S S'.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_fundamental_identity (k,l,l') h j /\
        (!v. curve_place (k,l) h v ==> curve_place_degree (k,l) h v = 1) /\
        (!w. curve_place (k,l') (j o h) w
             ==> curve_place_degree (k,l') (j o h) w = 1) /\
        (!d. d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             curve_divisor_degree (k,l) h d = &0
             ==> curve_divisor_part S'
                   (curve_divisor_pullback (k,l,l') h j d) =
                 &(extension_degree (l,l') j) * curve_divisor_part S d) /\
        (?v1. curve_place (k,l) h v1 /\ v1 IN S) /\
        (?v2. curve_place (k,l) h v2 /\ ~(v2 IN S))
        ==> !w. curve_place (k,l') (j o h) w
                ==> (w IN S' <=> {x | x IN ring_carrier l /\ j x IN w} IN S)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe fj fi d1 d2 hyp (@v1. p1 s1) (@v2. p2 s2)" THEN
  SUBGOAL_THEN
   `!va vb. curve_place (k,l) (h:A->B) va /\ va IN S /\
            curve_place (k,l) h vb /\ ~(vb IN S)
            ==> (!w. w IN frag_support
                       (curve_divisor_pullback (k,l,l') h (j:B->C)
                          (frag_of va))
                     ==> w IN S') /\
                (!w. w IN frag_support
                       (curve_divisor_pullback (k,l,l') h j (frag_of vb))
                     ==> ~(w IN S'))`
  (LABEL_TAC "key") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `va:B->bool`] CURVE_DIVISOR_PULLBACK_PLACE) THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `vb:B->bool`] CURVE_DIVISOR_PULLBACK_PLACE) THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    ABBREV_TAC
     `Ea = curve_divisor_pullback (k,l,l') (h:A->B) (j:B->C) (frag_of va)`
    THEN
    ABBREV_TAC
     `Eb = curve_divisor_pullback (k,l,l') (h:A->B) (j:B->C) (frag_of vb)`
    THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "gb" (el 2 (CONJUNCTS th)) THEN
      LABEL_TAC "sb" (el 3 (CONJUNCTS th))) THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "ga" (el 2 (CONJUNCTS th)) THEN
      LABEL_TAC "sa" (el 3 (CONJUNCTS th))) THEN
    MP_TAC(ISPECL
     [`frag_support(Ea:(C->bool)frag)`; `S':(C->bool)->bool`;
      `dest_frag (Ea:(C->bool)frag)`;
      `&(extension_degree (l,l') (j:B->C)):int`] ISUM_PART_BOUNDS) THEN
    MP_TAC(ISPECL
     [`frag_support(Eb:(C->bool)frag)`; `S':(C->bool)->bool`;
      `dest_frag (Eb:(C->bool)frag)`;
      `&(extension_degree (l,l') (j:B->C)):int`] ISUM_PART_BOUNDS) THEN
    ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT; GSYM curve_divisor_part] THEN
    DISCH_THEN(fun th ->
      MAP_EVERY ASSUME_TAC [el 0 (CONJUNCTS th); el 1 (CONJUNCTS th)] THEN
      LABEL_TAC "bzero" (el 3 (CONJUNCTS th))) THEN
    DISCH_THEN(fun th ->
      MAP_EVERY ASSUME_TAC [el 0 (CONJUNCTS th); el 1 (CONJUNCTS th)] THEN
      LABEL_TAC "afull" (el 2 (CONJUNCTS th))) THEN
    USE_THEN "hyp" (MP_TAC o SPEC
      `frag_sub (frag_of (va:B->bool)) (frag_of vb)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF] THEN
      ASM_SIMP_TAC[INT_SUB_REFL] THEN
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 FREE_ABELIAN_GROUP_FRAG_CLOSED_OPS))
      THEN
      ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_OF;
                      SING_SUBSET];
      ALL_TAC] THEN
    USE_THEN "fe" (fun fe -> USE_THEN "fj" (fun fj ->
      REWRITE_TAC[MATCH_MP CURVE_DIVISOR_PULLBACK_LINEAR (CONJ fe fj)])) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_PART_SUB; CURVE_DIVISOR_PART_OF;
                    INT_SUB_RZERO; INT_MUL_RID] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_divisor_part S' (Ea:(C->bool)frag) =
      &(extension_degree (l,l') (j:B->C)) /\
      curve_divisor_part S' (Eb:(C->bool)frag) = &0`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(INT_ARITH
       `pa - pb:int = d /\ &0 <= pa /\ pa <= d /\ &0 <= pb /\ pb <= d
        ==> pa = d /\ pb = &0`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REMOVE_THEN "afull" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "bzero" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  ABBREV_TAC `v = {x | x IN ring_carrier l /\ (j:B->C) x IN w}` THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `l':C ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `w IN frag_support
          (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->C) (frag_of v))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`] CURVE_DIVISOR_PULLBACK_PLACE) THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(v:B->bool) IN S` THEN ASM_REWRITE_TAC[] THENL
   [ASM_INSTANCES_TAC ["key",SPECL [`v:B->bool`; `v2:B->bool`]] [] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ASM_INSTANCES_TAC ["key",SPECL [`v1:B->bool`; `v:B->bool`]] [] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* ONE CHART: THE DISCS.                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two charts with compatible integers and residues (al f is integral above  *)
(* with residue ph (residue of f)), the upper nodes over nodes. For a place  *)
(* x of the lower residue curve off the nodes and a principal divisor d: the *)
(* part of the pull back of d at the upper places whose reduction restricts  *)
(* to x is the degree of ph times the part of d at the places with           *)
(* reduction x. Both are computed by the degree law of a chart: the lower    *)
(* part is the order at x of the residue of the function, the upper part is  *)
(* the sum over the places y over x of the orders at y, each the             *)
(* ramification index times the order at x.                                  *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_PULLBACK_DISC = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm
    (l':D ring) h' (fb':E ring) s' w' r' dom' nodes' pm' al ph x d.
        field_extension (k,l) h /\
        curve_has_principal_divisors (k,l) h /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> curve_place_degree
                  (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
        finite_extension (l,l') al /\ finite_extension (fb,fb') ph /\
        curve_place (k,l') (al o h) = curve_place (k,l') h' /\
        curve_place (subfield_generated fb (IMAGE s v),fb') (ph o I) =
        curve_place (subfield_generated fb' (IMAGE s' v),fb') I /\
        curve_place_degree
         (subfield_generated fb (IMAGE s v),fb') (ph o I) =
        curve_place_degree (subfield_generated fb' (IMAGE s' v),fb') I /\
        (!y. curve_place (subfield_generated fb' (IMAGE s' v),fb') I y
             ==> curve_place_degree
                  (subfield_generated fb' (IMAGE s' v),fb') I y = 1) /\
        curve_has_principal_divisors (k,l') h' /\
        component_chart (k,l') h' v (fb',s') (w',r') (dom',nodes',pm') /\
        (!f. f IN w ==> al f IN w' /\ r'(al f) = ph(r f)) /\
        (!y. y IN nodes'
             ==> {c | c IN ring_carrier fb /\ ph c IN y} IN nodes) /\
        curve_fundamental_identity
          (subfield_generated fb (IMAGE s v),fb,fb') I ph /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I x /\
        ~(x IN nodes) /\
        d IN curve_principal_divisors (k,l) h
        ==> curve_divisor_part
              {Q | Q IN dom' /\
                   {c | c IN ring_carrier fb /\ ph c IN pm' Q} = x}
              (curve_divisor_pullback (k,l,l') h al d) =
            &(extension_degree (fb,fb') ph) *
            curve_divisor_part {P | P IN dom /\ pm P = x} d`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe pd ch feb d1 fal fph pl plb dgb d1p pdp chp mint nod fi \
             px xn dp" THEN
  SUBGOAL_THEN
   `field_extension (l,l') (al:B->D) /\ field_extension (fb,fb') (ph:C->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  USE_THEN "ch" (fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "rp" (el 0 ths) THEN LABEL_TAC "dpl" (el 1 ths)) THEN
  USE_THEN "chp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "dplp" (el 1 ths) THEN LABEL_TAC "pmplp" (el 4 ths)) THEN
  USE_THEN "rp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS th) in
    LABEL_TAC "wl" (el 0 ths) THEN LABEL_TAC "rfb" (el 3 ths)) THEN
  (* the function of d, scaled into the integers of the lower chart *)
  USE_THEN "dp" (MP_TAC o REWRITE_RULE[IN_CURVE_PRINCIPAL_DIVISORS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dc") (X_CHOOSE_THEN `f:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "df"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fe" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
    REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ring_homomorphism (k,l) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `g = ring_mul l ((h:A->B) c) f` THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P ==> dest_frag d P = curve_ord l P (g:B)`
  (LABEL_TAC "dg") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "df" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `(h:A->B) c`; `f:B`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c:A`]
      CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_ADD_LID];
    ALL_TAC] THEN
  (* the lower part is the order of the residue at x *)
  SUBGOAL_THEN
   `curve_divisor_part {P | P IN dom /\ (pm:(B->bool)->(C->bool)) P = x} d =
    curve_ord fb x ((r:B->C) g)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CURVE_DIVISOR_PART_CHART] THEN
    MATCH_MP_TAC COMPONENT_CHART_REDUCTION_ORD_RESIDUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `s:A->C`; `w:B->bool`;
      `nodes:(C->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "dg" MATCH_MP_TAC THEN USE_THEN "dpl" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the pull back of d is the divisor of al g; its residue above *)
  ABBREV_TAC `E = curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d` THEN
  SUBGOAL_THEN
   `!Q. curve_place (k,l') (h':A->D) Q
        ==> dest_frag (E:(D->bool)frag) Q = curve_ord l' Q ((al:B->D) g)`
  (LABEL_TAC "Eg") THENL
   [X_GEN_TAC `Q:D->bool` THEN DISCH_TAC THEN EXPAND_TAC "E" THEN
    MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_ORD THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "wl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(al:B->D) g IN w' /\ (r':D->E)(al g) = (ph:C->E)((r:B->C) g)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "mint" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) g IN ring_carrier fb` ASSUME_TAC THENL
   [USE_THEN "rfb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((ph:C->E)((r:B->C) g) = ring_0 fb')` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (fb,fb') (ph:C->E)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
    REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
    DISCH_THEN(MP_TAC o SPEC `(r:B->C) g` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the places of the upper residue curve over x, with their indices *)
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
    `I:C->C`; `ph:C->E`; `x:C->bool`] CURVE_DIVISOR_PULLBACK_PLACE) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `Ex = curve_divisor_pullback
          (subfield_generated fb (IMAGE (s:A->C) v),fb,fb') I (ph:C->E)
          (frag_of x)` THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "sx" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "vx" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "tx" (el 3 (CONJUNCTS th))) THEN
  (* at a place y over x the upper reduction of the pull back has the      *)
  (* ramification index times the lower order                                *)
  SUBGOAL_THEN
   `!y. y IN frag_support (Ex:(E->bool)frag)
        ==> dest_frag
              (curve_chart_reduction (dom',(pm':(D->bool)->(E->bool)))
                 (E:(D->bool)frag)) y =
            dest_frag Ex y * curve_ord fb x ((r:B->C) g)`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `y:E->bool` THEN DISCH_TAC THEN
    USE_THEN "vx" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "sx" (fun th ->
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [th])) THEN
    SUBGOAL_THEN `~((y:E->bool) IN nodes')` ASSUME_TAC THENL
     [DISCH_TAC THEN ASM_INSTANCES_TAC ["nod",SPEC `y:E->bool`] [];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`; `fb':E ring`;
      `s':A->E`; `w':D->bool`; `r':D->E`; `dom':(D->bool)->bool`;
      `nodes':(E->bool)->bool`; `pm':(D->bool)->(E->bool)`;
      `E:(D->bool)frag`; `(al:B->D) g`; `y:E->bool`]
     COMPONENT_CHART_REDUCTION_ORD_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `Q:D->bool` THEN DISCH_TAC THEN
      USE_THEN "Eg" MATCH_MP_TAC THEN USE_THEN "dplp" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
      `I:C->C`; `ph:C->E`; `x:C->bool`; `y:E->bool`; `(r:B->C) g`]
     CURVE_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `c':C` THEN DISCH_TAC THEN
    UNDISCH_THEN `{c | c IN ring_carrier fb /\ (ph:C->E) c IN y} = x`
      (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  (* the upper part: group the places by their reduction *)
  REWRITE_TAC[curve_divisor_part] THEN
  MP_TAC(ISPECL
   [`pm':(D->bool)->(E->bool)`; `dest_frag (E:(D->bool)frag)`;
    `{Q | Q IN frag_support (E:(D->bool)frag) /\
          Q IN {Q | Q IN dom' /\
                    {c | c IN ring_carrier fb /\
                         (ph:C->E) c IN (pm':(D->bool)->(E->bool)) Q} = x}}`;
    `frag_support (Ex:(E->bool)frag)`] ISUM_GROUP) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_RESTRICT; FINITE_FRAG_SUPPORT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:D->bool` THEN STRIP_TAC THEN
    USE_THEN "sx" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pmplp" MATCH_MP_TAC THEN USE_THEN "dplp" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "tx" (SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM ISUM_RMUL] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `y:E->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "fib" (fun th ->
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
  REWRITE_TAC[DEST_FRAG_CURVE_CHART_REDUCTION] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `Q:D->bool` THEN
  USE_THEN "sx" (fun th ->
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [th])) THEN
  ASM_CASES_TAC `(pm':(D->bool)->(E->bool)) Q = y` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A function f of the lower field is scaled by a constant h c into the      *)
(* integers of a chart with a nonzero residue; for compatible charts the     *)
(* function al f, scaled by the image constant h' (tg c), is integral above  *)
(* with the image residue, which is not zero.                                *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SCALING_ALONG = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (l':D ring) h' (fb':E ring) w' r'
    al ph tg f.
        field_extension (k,l) h /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        field_extension (l,l') al /\ field_extension (fb,fb') ph /\
        (!c. c IN ring_carrier k ==> al(h c) = h'(tg c)) /\
        (!c. c IN ring_carrier k ==> tg c IN ring_carrier k) /\
        (!f. f IN w ==> al f IN w' /\ r'(al f) = ph(r f)) /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> ?c. c IN ring_carrier k /\ tg c IN ring_carrier k /\
                ring_mul l (h c) f IN w /\
                r(ring_mul l (h c) f) IN ring_carrier fb /\
                ~(r(ring_mul l (h c) f) = ring_0 fb) /\
                ring_mul l' (h'(tg c)) (al f) IN w' /\
                r'(ring_mul l' (h'(tg c)) (al f)) =
                ph(r(ring_mul l (h c) f)) /\
                ~(ph(r(ring_mul l (h c) f)) = ring_0 fb')`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe rp fal fph sl tgk mint fl fz" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:A` THEN
  USE_THEN "rp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS th) in
    LABEL_TAC "rfb" (el 3 ths)) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (al:B->D)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(al:B->D)(ring_mul l ((h:A->B) c) f) =
    ring_mul l' ((h':A->D)((tg:A->A) c)) (al f)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `al:B->D`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "mint" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  USE_THEN "fph" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(MP_TAC o SPEC `(r:B->C)(ring_mul l ((h:A->B) c) f)` o
    CONJUNCT2) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* THE ANNULI.                                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The places over a place x of degree 1 enumerated: if the places of the    *)
(* upper curve over x are the xs' e' with e' < m' and pe e' = e, without     *)
(* repetition, their ramification indices add up to the degree.              *)
(* ------------------------------------------------------------------------- *)

let CURVE_FIBRE_ENUMERATED_RAMIFICATION_SUM = prove
 (`!(K:C ring) fb (fb':E ring) (ph:C->E) x (xs':num->E->bool) m' pe (e:num).
        field_extension (K,fb) I /\ finite_extension (fb,fb') ph /\
        curve_fundamental_identity (K,fb,fb') I ph /\
        curve_place (K,fb) I x /\ curve_place_degree (K,fb) I x = 1 /\
        (!w. curve_place (K,fb') (ph o I) w
             ==> curve_place_degree (K,fb') (ph o I) w = 1) /\
        (!e'. e' < m' ==> curve_place (K,fb') (ph o I) (xs' e')) /\
        (!e' e''. e' < m' /\ e'' < m' /\ xs' e' = xs' e'' ==> e' = e'') /\
        (!y. curve_place (K,fb') (ph o I) y /\
             {c | c IN ring_carrier fb /\ ph c IN y} = x
             ==> ?e'. e' < m' /\ pe e' = e /\ xs' e' = y) /\
        (!e'. e' < m' /\ pe e' = e
              ==> {c | c IN ring_carrier fb /\ ph c IN xs' e'} = x)
        ==> isum {e' | e' < m' /\ pe e' = e}
                 (\e'. &(ramification_index
                          (subring_generated fb x,
                           subring_generated fb' (xs' e')) ph
                          {y | y IN xs' e' /\
                               (y = ring_0 fb' \/
                                ~(ring_inv fb' y IN xs' e'))})) =
            &(extension_degree (fb,fb') ph)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "feb fph fi px dx dw pp inj onto over" THEN
  MP_TAC(ISPECL
   [`K:C ring`; `fb:C ring`; `fb':E ring`; `I:C->C`; `ph:C->E`;
    `x:C->bool`] CURVE_DIVISOR_PULLBACK_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Ex = curve_divisor_pullback (K:C ring,fb,fb') I (ph:C->E) (frag_of x)`
  THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "sx" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "vx" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "tx" (el 3 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `frag_support (Ex:(E->bool)frag) =
    IMAGE (xs':num->E->bool) {e' | e' < m' /\ (pe:num->num) e' = e}`
  (LABEL_TAC "im") THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:E->bool` THEN
    USE_THEN "sx" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_INSTANCES_TAC ["onto",SPEC `y:E->bool`] [] THEN
      MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `e':num` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "tx" (SUBST1_TAC o SYM) THEN
  USE_THEN "im" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`xs':num->E->bool`; `dest_frag (Ex:(E->bool)frag)`;
    `{e' | e' < m' /\ (pe:num->num) e' = e}`] ISUM_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e':num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN USE_THEN "vx" MATCH_MP_TAC THEN
  USE_THEN "im" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `e':num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two coverings with compatible charts, nodes over nodes and a map pe of    *)
(* the crossings. For a principal divisor d and a lower annulus e: the part  *)
(* of d in the annulus is a + b, and the part of the pull back of d in the   *)
(* upper annuli e' with pe e' = e is degree (ph1) * a + degree (ph2) * b,    *)
(* where a and b are the orders of the two residues of the function at the   *)
(* two nodes of e (the two end sums of an annulus below and above, the       *)
(* orders along the residue maps, and the enumeration of the nodes over the  *)
(* two nodes of e by the upper crossings).                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PULLBACK_ANNULUS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg e d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     finite_extension (l,l') al /\
     (!c. c IN ring_carrier k ==> al(h c) = h'(tg c)) /\
     (!c. c IN ring_carrier k ==> tg c IN ring_carrier k) /\
     finite_extension (fb,fb') ph1 /\ finite_extension (fb,fb') ph2 /\
     curve_place (k,l') (al o h) = curve_place (k,l') h' /\
     curve_place (subfield_generated fb (IMAGE s v),fb') (ph1 o I) =
     curve_place (subfield_generated fb' (IMAGE s' v),fb') I /\
     curve_place_degree (subfield_generated fb (IMAGE s v),fb') (ph1 o I) =
     curve_place_degree (subfield_generated fb' (IMAGE s' v),fb') I /\
     curve_place (subfield_generated fb (IMAGE s v),fb') (ph2 o I) =
     curve_place (subfield_generated fb' (IMAGE s' v),fb') I /\
     curve_place_degree (subfield_generated fb (IMAGE s v),fb') (ph2 o I) =
     curve_place_degree (subfield_generated fb' (IMAGE s' v),fb') I /\
     (!f. f IN w1 ==> al f IN w1' /\ r1'(al f) = ph1(r1 f)) /\
     (!f. f IN w2 ==> al f IN w2' /\ r2'(al f) = ph2(r2 f)) /\
     (!y. curve_place (subfield_generated fb' (IMAGE s' v),fb') I y /\
          {c | c IN ring_carrier fb /\ ph1 c IN y} IN nodes1
          ==> y IN nodes1') /\
     (!y. curve_place (subfield_generated fb' (IMAGE s' v),fb') I y /\
          {c | c IN ring_carrier fb /\ ph2 c IN y} IN nodes2
          ==> y IN nodes2') /\
     (!e. e < m'
          ==> pe e < m /\
              xs(pe e) = {c | c IN ring_carrier fb /\ ph1 c IN xs' e} /\
              xt(pe e) = {c | c IN ring_carrier fb /\ ph2 c IN xt' e}) /\
     curve_fundamental_identity
       (subfield_generated fb (IMAGE s v),fb,fb') I ph1 /\
     curve_fundamental_identity
       (subfield_generated fb (IMAGE s v),fb,fb') I ph2 /\
     e < m /\ d IN curve_principal_divisors (k,l) h
     ==> ?a b. curve_divisor_part (adom e) d = a + b /\
               curve_divisor_part
                 {Q | ?e'. e' < m' /\ pe e' = e /\ Q IN adom' e'}
                 (curve_divisor_pullback (k,l,l') h al d) =
               &(extension_degree (fb,fb') ph1) * a +
               &(extension_degree (fb,fb') ph2) * b`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov covp fal sl tgk fp1 fp2 pl pb1 db1 pb2 db2 m1 m2 n1 n2 cr \
             f1 f2 em dp" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "xsi" (el 3 ths) THEN LABEL_TAC "xti" (el 4 ths) THEN
    LABEL_TAC "nin" (el 5 ths)) THEN
  USE_THEN "covp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "n1p" (el 1 ths) THEN LABEL_TAC "n2p" (el 2 ths) THEN
    LABEL_TAC "xsip" (el 3 ths) THEN LABEL_TAC "xtip" (el 4 ths) THEN
    LABEL_TAC "ninp" (el 5 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "np1" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "np2" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "covp" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "np1p" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "np2p" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2))))
  THEN
  SUBGOAL_THEN
   `field_extension (l,l') (al:B->D) /\ ring_homomorphism (l,l') al /\
    field_extension (fb,fb') (ph1:C->E) /\
    field_extension (fb,fb') (ph2:C->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  (* the function of d and its two scalings *)
  USE_THEN "dp" (MP_TAC o REWRITE_RULE[IN_CURVE_PRINCIPAL_DIVISORS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dc") (X_CHOOSE_THEN `f:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "df"))))) THEN
  SUBGOAL_THEN `(al:B->D) f IN ring_carrier l'` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `w1':D->bool`; `r1':D->E`; `al:B->D`; `ph1:C->E`; `tg:A->A`; `f:B`]
   REGULAR_PROLONGATION_SCALING_ALONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ca:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `w2':D->bool`; `r2':D->E`; `al:B->D`; `ph2:C->E`; `tg:A->A`; `f:B`]
   REGULAR_PROLONGATION_SCALING_ALONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cb:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `ga = (r1:B->C)(ring_mul l ((h:A->B) ca) f)` THEN
  ABBREV_TAC `gb = (r2:B->C)(ring_mul l ((h:A->B) cb) f)` THEN
  MAP_EVERY EXISTS_TAC
   [`curve_ord fb ((xs:num->C->bool) e) (ga:C)`;
    `curve_ord fb ((xt:num->C->bool) e) (gb:C)`] THEN
  (* the lower annulus: the two end sums *)
  CONJ_TAC THENL
   [USE_THEN "cov" (MP_TAC o SPECL
     [`e:num`; `f:B`; `ca:A`; `cb:A`;
      `{P | P IN frag_support (d:(B->bool)frag) /\
            P IN (adom:num->(B->bool)->bool) e}`] o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_RESTRICT; FINITE_FRAG_SUPPORT] THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
       [USE_THEN "cov" (fun th -> MP_TAC(SPECL [`e:num`; `P:B->bool`]
         (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th))) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "df" (fun th ->
        FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
      UNDISCH_TAC
       `~(P IN frag_support (d:(B->bool)frag) /\
          P IN (adom:num->(B->bool)->bool) e)` THEN
      ASM_REWRITE_TAC[frag_support; IN_ELIM_THM];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
    REWRITE_TAC[curve_divisor_part] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "df" MATCH_MP_TAC THEN
    USE_THEN "cov" (fun th -> MP_TAC(SPECL [`e:num`; `P:B->bool`]
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the pull back of d is the divisor of al f *)
  ABBREV_TAC `E = curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d` THEN
  SUBGOAL_THEN
   `!Q. curve_place (k,l') (h':A->D) Q
        ==> dest_frag (E:(D->bool)frag) Q = curve_ord l' Q ((al:B->D) f)`
  (LABEL_TAC "Ef") THENL
   [X_GEN_TAC `Q:D->bool` THEN DISCH_TAC THEN EXPAND_TAC "E" THEN
    MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_ORD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* one upper crossing over e: the two end sums above *)
  SUBGOAL_THEN
   `!e'. e' < m' /\ (pe:num->num) e' = e
         ==> curve_divisor_part ((adom':num->(D->bool)->bool) e')
               (E:(D->bool)frag) =
             &(ramification_index
                (subring_generated fb ((xs:num->C->bool) e),
                 subring_generated fb' ((xs':num->E->bool) e')) (ph1:C->E)
                {y | y IN xs' e' /\
                     (y = ring_0 fb' \/ ~(ring_inv fb' y IN xs' e'))}) *
             curve_ord fb (xs e) (ga:C) +
             &(ramification_index
                (subring_generated fb ((xt:num->C->bool) e),
                 subring_generated fb' ((xt':num->E->bool) e')) (ph2:C->E)
                {y | y IN xt' e' /\
                     (y = ring_0 fb' \/ ~(ring_inv fb' y IN xt' e'))}) *
             curve_ord fb (xt e) (gb:C)`
  (LABEL_TAC "U") THENL
   [X_GEN_TAC `e':num` THEN STRIP_TAC THEN
    USE_THEN "cr" (MP_TAC o SPEC `e':num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "r1" (MATCH_MP SET_RESTRICT_ALONG_EQ_IMP (CONJUNCT1 th)) THEN
      LABEL_TAC "r2" (MATCH_MP SET_RESTRICT_ALONG_EQ_IMP (CONJUNCT2 th)))
    THEN
    USE_THEN "covp" (MP_TAC o SPECL
     [`e':num`; `(al:B->D) f`; `(tg:A->A) ca`; `(tg:A->A) cb`;
      `{Q | Q IN frag_support (E:(D->bool)frag) /\
            Q IN (adom':num->(D->bool)->bool) e'}`] o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_RESTRICT; FINITE_FRAG_SUPPORT] THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `Q:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `curve_place (k,l') (h':A->D) Q` ASSUME_TAC THENL
       [USE_THEN "covp" (fun th -> MP_TAC(SPECL [`e':num`; `Q:D->bool`]
         (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th))) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "Ef" (fun th ->
        FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
      UNDISCH_TAC
       `~(Q IN frag_support (E:(D->bool)frag) /\
          Q IN (adom':num->(D->bool)->bool) e')` THEN
      ASM_REWRITE_TAC[frag_support; IN_ELIM_THM];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
      `I:C->C`; `ph1:C->E`; `(xs:num->C->bool) e`;
      `(xs':num->E->bool) e'`; `ga:C`] CURVE_ORD_RESTRICT) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
      `I:C->C`; `ph2:C->E`; `(xt:num->C->bool) e`;
      `(xt':num->E->bool) e'`; `gb:C`] CURVE_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "np2" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        USE_THEN "np2p" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "np1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        USE_THEN "np1p" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[curve_divisor_part] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `Q:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "Ef" MATCH_MP_TAC THEN
    USE_THEN "covp" (fun th -> MP_TAC(SPECL [`e':num`; `Q:D->bool`]
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* a place of an upper annulus lies in one annulus only *)
  SUBGOAL_THEN
   `!e' Q. e' < m' /\ Q IN (adom':num->(D->bool)->bool) e'
           ==> (@e''. e'' < m' /\ Q IN adom' e'') = e'`
  (LABEL_TAC "uq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `y:num` THEN REWRITE_TAC[] THEN
    USE_THEN "covp" (MP_TAC o SPEC `Q:D->bool` o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
    USE_THEN "covp" (fun th -> MP_TAC(SPECL [`e':num`; `Q:D->bool`]
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`e' < m'`; `(Q:D->bool) IN (adom':num->(D->bool)->bool) e'`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {e' | e' < m' /\ (pe:num->num) e' = e}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{e':num | e' < m'}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    ALL_TAC] THEN
  (* the upper nodes over the two nodes of e, enumerated by the crossings *)
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      ((xs:num->C->bool) e) /\
    curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      ((xt:num->C->bool) e)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "np1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "np2" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!e'. e' < m'
          ==> curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
                ((xs':num->E->bool) e')) /\
    (!e'. e' < m'
          ==> curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
                ((xt':num->E->bool) e'))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `e':num` THEN DISCH_TAC THENL
     [USE_THEN "np1p" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "np2p" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!e'. e' < m' /\ (pe:num->num) e' = e
          ==> {c | c IN ring_carrier fb /\
                   (ph1:C->E) c IN (xs':num->E->bool) e'} =
              (xs:num->C->bool) e) /\
    (!e'. e' < m' /\ (pe:num->num) e' = e
          ==> {c | c IN ring_carrier fb /\
                   (ph2:C->E) c IN (xt':num->E->bool) e'} =
              (xt:num->C->bool) e)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `e':num` THEN STRIP_TAC THEN
    USE_THEN "cr" (MP_TAC o SPEC `e':num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I y /\
         {c | c IN ring_carrier fb /\ (ph1:C->E) c IN y} =
         (xs:num->C->bool) e
         ==> ?e'. e' < m' /\ (pe:num->num) e' = e /\
                  (xs':num->E->bool) e' = y) /\
    (!y. curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I y /\
         {c | c IN ring_carrier fb /\ (ph2:C->E) c IN y} =
         (xt:num->C->bool) e
         ==> ?e'. e' < m' /\ (pe:num->num) e' = e /\
                  (xt':num->E->bool) e' = y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:E->bool` THEN STRIP_TAC THENL
     [SUBGOAL_THEN `(y:E->bool) IN nodes1'` ASSUME_TAC THENL
       [USE_THEN "n1" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "n1p" (MP_TAC o SPEC `y:E->bool`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e':num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "xsi" MATCH_MP_TAC THEN
      USE_THEN "cr" (MP_TAC o SPEC `e':num`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(y:E->bool) IN nodes2'` ASSUME_TAC THENL
       [USE_THEN "n2" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "n2p" (MP_TAC o SPEC `y:E->bool`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e':num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "xti" MATCH_MP_TAC THEN
      USE_THEN "cr" (MP_TAC o SPEC `e':num`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum {e' | e' < m' /\ (pe:num->num) e' = e}
      (\e'. &(ramification_index
               (subring_generated fb ((xs:num->C->bool) e),
                subring_generated fb' ((xs':num->E->bool) e')) (ph1:C->E)
               {y | y IN xs' e' /\
                    (y = ring_0 fb' \/ ~(ring_inv fb' y IN xs' e'))})) =
    &(extension_degree (fb,fb') ph1) /\
    isum {e' | e' < m' /\ (pe:num->num) e' = e}
      (\e'. &(ramification_index
               (subring_generated fb ((xt:num->C->bool) e),
                subring_generated fb' ((xt':num->E->bool) e')) (ph2:C->E)
               {y | y IN xt' e' /\
                    (y = ring_0 fb' \/ ~(ring_inv fb' y IN xt' e'))})) =
    &(extension_degree (fb,fb') ph2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_FIBRE_ENUMERATED_RAMIFICATION_SUM THEN
    EXISTS_TAC `subfield_generated fb (IMAGE (s:A->C) v)` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
     ["xsi"; "xti"; "xsip"; "xtip"] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the upper part: group the places by their annulus *)
  REWRITE_TAC[curve_divisor_part] THEN
  MP_TAC(ISPECL
   [`\Q:D->bool. @e''. e'' < m' /\ Q IN (adom':num->(D->bool)->bool) e''`;
    `dest_frag (E:(D->bool)frag)`;
    `{Q | Q IN frag_support (E:(D->bool)frag) /\
          Q IN {Q | ?e'. e' < m' /\ (pe:num->num) e' = e /\
                         Q IN (adom':num->(D->bool)->bool) e'}}`;
    `{e' | e' < m' /\ (pe:num->num) e' = e}`] ISUM_GROUP) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_RESTRICT; FINITE_FRAG_SUPPORT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:D->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `e':num` STRIP_ASSUME_TAC)) THEN
    USE_THEN "uq" (MP_TAC o SPECL [`e':num`; `Q:D->bool`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `isum {e' | e' < m' /\ (pe:num->num) e' = e}
      (\e'. &(ramification_index
               (subring_generated fb ((xs:num->C->bool) e),
                subring_generated fb' ((xs':num->E->bool) e')) (ph1:C->E)
               {y | y IN xs' e' /\
                    (y = ring_0 fb' \/ ~(ring_inv fb' y IN xs' e'))}) *
            curve_ord fb (xs e) (ga:C) +
            &(ramification_index
               (subring_generated fb ((xt:num->C->bool) e),
                subring_generated fb' ((xt':num->E->bool) e')) (ph2:C->E)
               {y | y IN xt' e' /\
                    (y = ring_0 fb' \/ ~(ring_inv fb' y IN xt' e'))}) *
            curve_ord fb (xt e) (gb:C))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e':num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "U" (MP_TAC o SPEC `e':num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    REWRITE_TAC[curve_divisor_part] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `Q:D->bool` THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `e'':num` STRIP_ASSUME_TAC)) MP_TAC) THEN
      USE_THEN "uq" (MP_TAC o SPECL [`e'':num`; `Q:D->bool`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXISTS_TAC `e':num` THEN ASM_REWRITE_TAC[];
        USE_THEN "uq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "s1" (SUBST1_TAC o SYM) THEN USE_THEN "s2" (SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
   ["xsi"; "xti"; "xsip"; "xtip"] THEN
  ASM_SIMP_TAC[GSYM ISUM_RMUL; GSYM ISUM_ADD]);;

(* ========================================================================= *)
(* THE TWO CLAUSES ON PLACES.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* One chart. Two charts with compatible integers and residues, nodes over   *)
(* nodes, the fundamental identities of al and ph with equal degrees, the    *)
(* class group of degree 0 of the lower field divisible, and for every place *)
(* x of the lower residue curve off the nodes a place of the lower field     *)
(* that does not reduce to x on the chart (a place outside the chart domain, *)
(* or a place with another reduction): then a place of the upper chart       *)
(* domain restricts into the lower chart domain, and the lower reduction of  *)
(* the restriction is the restriction of the upper reduction (the second     *)
(* clause of component_chart_morphism).                                      *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_RESTRICT_OF_INTEGERS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm
    (l':D ring) h' (fb':E ring) s' w' r' dom' nodes' pm' al ph.
        field_extension (k,l) h /\ valuation_subring k v /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
               ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                       group_pow (curve_pic0 (k,l) h) y n = x) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> curve_place_degree
                  (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
        finite_extension (l,l') al /\ finite_extension (fb,fb') ph /\
        curve_place (k,l') (al o h) = curve_place (k,l') h' /\
        curve_place_degree (k,l') (al o h) = curve_place_degree (k,l') h' /\
        (!P. curve_place (k,l') h' P ==> curve_place_degree (k,l') h' P = 1) /\
        curve_place (subfield_generated fb (IMAGE s v),fb') (ph o I) =
        curve_place (subfield_generated fb' (IMAGE s' v),fb') I /\
        curve_place_degree
         (subfield_generated fb (IMAGE s v),fb') (ph o I) =
        curve_place_degree (subfield_generated fb' (IMAGE s' v),fb') I /\
        (!y. curve_place (subfield_generated fb' (IMAGE s' v),fb') I y
             ==> curve_place_degree
                  (subfield_generated fb' (IMAGE s' v),fb') I y = 1) /\
        curve_has_principal_divisors (k,l') h' /\
        component_chart (k,l') h' v (fb',s') (w',r') (dom',nodes',pm') /\
        (!f. f IN w ==> al f IN w' /\ r'(al f) = ph(r f)) /\
        (!y. y IN nodes'
             ==> {c | c IN ring_carrier fb /\ ph c IN y} IN nodes) /\
        (!y. curve_place (subfield_generated fb' (IMAGE s' v),fb') I y /\
             {c | c IN ring_carrier fb /\ ph c IN y} IN nodes
             ==> y IN nodes') /\
        curve_fundamental_identity (k,l,l') h al /\
        curve_fundamental_identity
          (subfield_generated fb (IMAGE s v),fb,fb') I ph /\
        extension_degree (fb,fb') ph = extension_degree (l,l') al /\
        (!x. curve_place (subfield_generated fb (IMAGE s v),fb) I x /\
             ~(x IN nodes)
             ==> ?P2. curve_place (k,l) h P2 /\
                      ~(P2 IN dom /\ pm P2 = x))
        ==> !P. P IN dom'
                ==> {x | x IN ring_carrier l /\ al x IN P} IN dom /\
                    pm {x | x IN ring_carrier l /\ al x IN P} =
                    {c | c IN ring_carrier fb /\ ph c IN pm' P}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs pd d1 dv ch dis feb d1b fal fph pl dgl d1l plb dgb d1p \
             pdp chp mint nod nup fi fib deg out" THEN
  X_GEN_TAC `P:D->bool` THEN DISCH_TAC THEN
  USE_THEN "ch" (fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "dpl" (el 1 ths)) THEN
  USE_THEN "chp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "dplp" (el 1 ths) THEN LABEL_TAC "pmplp" (el 4 ths) THEN
    LABEL_TAC "pmnp" (el 5 ths)) THEN
  SUBGOAL_THEN `curve_place (k,l') (h':A->D) P` ASSUME_TAC THENL
   [USE_THEN "dplp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "fe" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[field_extension]) THEN
  ABBREV_TAC
   `xr = {c | c IN ring_carrier fb /\
              (ph:C->E) c IN (pm':(D->bool)->(E->bool)) P}` THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I (xr:C->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "xr" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `fb':E ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((xr:C->bool) IN nodes)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "pmnp" (MP_TAC o SPEC `P:D->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN REWRITE_TAC[] THEN
    USE_THEN "nup" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the region lemma for the disc of xr *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
    `{Q | Q IN dom /\ (pm:(B->bool)->(C->bool)) Q = xr}`;
    `{Q | Q IN dom' /\
          {c | c IN ring_carrier fb /\
               (ph:C->E) c IN (pm':(D->bool)->(E->bool)) Q} = xr}`]
   CURVE_PULLBACK_REGION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`;
        `\d. curve_divisor_part
               {Q | Q IN dom' /\
                    {c | c IN ring_carrier fb /\
                         (ph:C->E) c IN (pm':(D->bool)->(E->bool)) Q} = xr}
               (curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d) -
             &(extension_degree (l,l') al) *
             curve_divisor_part
               {Q | Q IN dom /\ (pm:(B->bool)->(C->bool)) Q = xr} d`]
       CURVE_PIC0_DIVISIBLE_FUNCTIONAL_ZERO) THEN
      REWRITE_TAC[INT_SUB_0] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "fe" (fun fe -> USE_THEN "fal" (fun fj ->
        REWRITE_TAC[MATCH_MP CURVE_DIVISOR_PULLBACK_LINEAR (CONJ fe fj)]))
      THEN
      REWRITE_TAC[CURVE_DIVISOR_PART_ADD; CURVE_DIVISOR_PART_CMUL] THEN
      REPEAT CONJ_TAC THENL
       [REPEAT GEN_TAC THEN CONV_TAC INT_RING;
        REPEAT GEN_TAC THEN CONV_TAC INT_RING;
        X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
          `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
          `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`;
          `l':D ring`; `h':A->D`; `fb':E ring`; `s':A->E`; `w':D->bool`;
          `r':D->E`; `dom':(D->bool)->bool`; `nodes':(E->bool)->bool`;
          `pm':(D->bool)->(E->bool)`; `al:B->D`; `ph:C->E`; `xr:C->bool`;
          `d:(B->bool)frag`] COMPONENT_CHART_PULLBACK_DISC) THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
        `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `xr:C->bool`]
       COMPONENT_CHART_DISCS_LIFT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `P1:B->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `P1:B->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "dpl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "out" (fun th -> MP_TAC(MATCH_MP th (CONJ
        (ASSUME `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                   (xr:C->bool)`)
        (ASSUME `~((xr:C->bool) IN nodes)`)))) THEN
      REWRITE_TAC[IN_ELIM_THM]];
    DISCH_THEN(MP_TAC o SPEC `P:D->bool`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* THE THEOREM. Two coverings over one valued field; al a finite embedding   *)
(* of the lower field into the upper field over an automorphism tg of the    *)
(* base that keeps the absolute value; ph1, ph2 finite embeddings of the     *)
(* residue curves; pe a map of the crossings. If the class group of degree   *)
(* 0 of the lower field is divisible, the integers of the charts and their   *)
(* residues are compatible, every place over a node is a node, the nodes of  *)
(* the crossing pe e lie under the nodes of the crossing e, and al, ph1,     *)
(* ph2 satisfy the fundamental identity with one common degree, then al is a *)
(* morphism of the coverings.                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_OF_CHARTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
            ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                    group_pow (curve_pic0 (k,l) h) y n = x) /\
     finite_extension (l,l') al /\ ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> al(h c) = h'(tg c)) /\
     (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
     finite_extension (fb,fb') ph1 /\ finite_extension (fb,fb') ph2 /\
     (!f. f IN w1 ==> al f IN w1' /\ r1'(al f) = ph1(r1 f)) /\
     (!f. f IN w2 ==> al f IN w2' /\ r2'(al f) = ph2(r2 f)) /\
     (!y. curve_place (subfield_generated fb' (IMAGE s' v),fb') I y /\
          {c | c IN ring_carrier fb /\ ph1 c IN y} IN nodes1
          ==> y IN nodes1') /\
     (!y. curve_place (subfield_generated fb' (IMAGE s' v),fb') I y /\
          {c | c IN ring_carrier fb /\ ph2 c IN y} IN nodes2
          ==> y IN nodes2') /\
     (!e. e < m'
          ==> pe e < m /\
              xs(pe e) = {c | c IN ring_carrier fb /\ ph1 c IN xs' e} /\
              xt(pe e) = {c | c IN ring_carrier fb /\ ph2 c IN xt' e}) /\
     curve_fundamental_identity (k,l,l') h al /\
     curve_fundamental_identity
       (subfield_generated fb (IMAGE s v),fb,fb') I ph1 /\
     curve_fundamental_identity
       (subfield_generated fb (IMAGE s v),fb,fb') I ph2 /\
     extension_degree (fb,fb') ph1 = extension_degree (l,l') al /\
     extension_degree (fb,fb') ph2 = extension_degree (l,l') al
     ==> curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
           (w2,r2) (dom2,pm2) m adom (xs,xt)
           l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
           m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov covp dv fal aut sl av fp1 fp2 m1 m2 n1 n2 cr fi f1 f2 \
             dg1 dg2" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  (* tg maps the unit ball onto itself and the base field onto itself *)
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `tg:A->A`]
    ABSOLUTE_VALUE_AUTOMORPHISM_UNIT_BALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (tg:A->A) (ring_carrier k) = ring_carrier k`
  (LABEL_TAC "tgk") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism]) THEN
    SIMP_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (tg:A->A) c IN ring_carrier k`
  (LABEL_TAC "tgc") THENL
   [USE_THEN "tgk" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((al:B->D) o (h:A->B)) (ring_carrier k) =
    IMAGE (h':A->D) (ring_carrier k)`
  ASSUME_TAC THENL
   [REMOVE_THEN "tgk" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> (f1:M->N) x = f2 x) ==> IMAGE f1 s = IMAGE f2 s`) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `l':D ring`;
                 `(al:B->D) o (h:A->B)`; `h':A->D`]
    CURVE_PLACE_CONG_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the constants and the places of the upper residue curve *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `{}:(B->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w1':D->bool`; `r1':D->E`; `{}:(D->bool)->bool`;
    `pm1':(D->bool)->(E->bool)`; `al:B->D`; `ph1:C->E`; `tg:A->A`]
   COMPONENT_CHART_MORPHISM_CONSTANTS) THEN
  ASM_REWRITE_TAC[component_chart_morphism; NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `{}:(B->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w2':D->bool`; `r2':D->E`; `{}:(D->bool)->bool`;
    `pm2':(D->bool)->(E->bool)`; `al:B->D`; `ph2:C->E`; `tg:A->A`]
   COMPONENT_CHART_MORPHISM_CONSTANTS) THEN
  ASM_REWRITE_TAC[component_chart_morphism; NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `s:A->C`; `s':A->E`;
                 `v:A->bool`; `ph1:C->E`; `tg:A->A`]
    COMPONENT_CHART_MORPHISM_RESIDUE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `s:A->C`; `s':A->E`;
                 `v:A->bool`; `ph2:C->E`; `tg:A->A`]
    COMPONENT_CHART_MORPHISM_RESIDUE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the charts, the discs, the nodes *)
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISCS) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "mpos" (el 0 ths) THEN LABEL_TAC "nin" (el 5 ths)) THEN
  USE_THEN "covp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "n1p" (el 1 ths) THEN LABEL_TAC "n2p" (el 2 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1 = CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1) in
    LABEL_TAC "dpl1" (el 1 ths) THEN LABEL_TAC "fin1" (el 2 ths) THEN
    LABEL_TAC "np1" (el 3 ths)) THEN
  SUBGOAL_THEN
   `!y. y IN nodes1'
        ==> {c | c IN ring_carrier fb /\ (ph1:C->E) c IN y} IN nodes1`
  (LABEL_TAC "nod1") THENL
   [X_GEN_TAC `y:E->bool` THEN DISCH_TAC THEN
    USE_THEN "n1p" (MP_TAC o SPEC `y:E->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    USE_THEN "cr" (MP_TAC o SPEC `e:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 th))] THEN
      ASSUME_TAC(CONJUNCT1 th)) THEN
    USE_THEN "nin" (MP_TAC o SPEC `(pe:num->num) e`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN nodes2'
        ==> {c | c IN ring_carrier fb /\ (ph2:C->E) c IN y} IN nodes2`
  (LABEL_TAC "nod2") THENL
   [X_GEN_TAC `y:E->bool` THEN DISCH_TAC THEN
    USE_THEN "n2p" (MP_TAC o SPEC `y:E->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    USE_THEN "cr" (MP_TAC o SPEC `e:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 th))] THEN
      ASSUME_TAC(CONJUNCT1 th)) THEN
    USE_THEN "nin" (MP_TAC o SPEC `(pe:num->num) e`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  (* every annulus has a place; it is in neither chart domain *)
  SUBGOAL_THEN
   `!e. e < m
        ==> ?Pa. curve_place (k,l) (h:A->B) Pa /\
                 Pa IN (adom:num->(B->bool)->bool) e /\
                 ~(Pa IN dom1) /\ ~(Pa IN dom2)`
  (LABEL_TAC "ann") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "cov" (MP_TAC o SPEC `e:num` o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`]
     CURVE_ANNULUS_TWO_DEPTHS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q1:B->bool` (X_CHOOSE_THEN `Q2:B->bool`
      (ASSUME_TAC o CONJUNCT1))) THEN
    EXISTS_TAC `Q1:B->bool` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cov" (fun th -> MP_TAC(SPECL [`e:num`; `Q1:B->bool`]
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the first chart domain has a place *)
  SUBGOAL_THEN `?Pd. curve_place (k,l) (h:A->B) Pd /\ Pd IN dom1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `?x0. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I x0 /\
           ~(x0 IN nodes1)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`]
       CURVE_OVER_PLACES_INFINITE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        CONJ_TAC THENL
         [USE_THEN "cov" (ACCEPT_TAC o CONJUNCT1 o
            MATCH_MP CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE);
          ALL_TAC] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE THEN
          ASM_REWRITE_TAC[];
          EXISTS_TAC `(xs:num->C->bool) 0` THEN
          USE_THEN "np1" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`{y | curve_place
               (subfield_generated fb (IMAGE (s:A->C) v),fb) I y}`;
        `nodes1:(C->bool)->bool`] INFINITE_DIFF_FINITE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DIFF; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `x0:C->bool`]
     COMPONENT_CHART_DISCS_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Pd:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `Pd:B->bool` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "dpl1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ann" (MP_TAC o SPEC `0`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Pz:B->bool` STRIP_ASSUME_TAC) THEN
  (* the clause on places of the two charts *)
  SUBGOAL_THEN
   `!P. P IN dom1'
        ==> {x | x IN ring_carrier l /\ (al:B->D) x IN P} IN dom1 /\
            (pm1:(B->bool)->(C->bool))
              {x | x IN ring_carrier l /\ al x IN P} =
            {c | c IN ring_carrier fb /\
                 (ph1:C->E) c IN (pm1':(D->bool)->(E->bool)) P}`
  (LABEL_TAC "c1") THENL
   [MATCH_MP_TAC COMPONENT_CHART_RESTRICT_OF_INTEGERS THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `v:A->bool`; `s:A->C`; `w1:B->bool`;
      `r1:B->C`; `nodes1:(C->bool)->bool`; `l':D ring`; `h':A->D`;
      `fb':E ring`; `s':A->E`; `w1':D->bool`; `r1':D->E`;
      `nodes1':(E->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `Pz:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN dom2'
        ==> {x | x IN ring_carrier l /\ (al:B->D) x IN P} IN dom2 /\
            (pm2:(B->bool)->(C->bool))
              {x | x IN ring_carrier l /\ al x IN P} =
            {c | c IN ring_carrier fb /\
                 (ph2:C->E) c IN (pm2':(D->bool)->(E->bool)) P}`
  (LABEL_TAC "c2") THENL
   [MATCH_MP_TAC COMPONENT_CHART_RESTRICT_OF_INTEGERS THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `v:A->bool`; `s:A->C`; `w2:B->bool`;
      `r2:B->C`; `nodes2:(C->bool)->bool`; `l':D ring`; `h':A->D`;
      `fb':E ring`; `s':A->E`; `w2':D->bool`; `r2':D->E`;
      `nodes2':(E->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `Pz:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the clause on the annuli *)
  SUBGOAL_THEN
   `!e P. e < m' /\ P IN (adom':num->(D->bool)->bool) e
          ==> {x | x IN ring_carrier l /\ (al:B->D) x IN P} IN
              (adom:num->(B->bool)->bool) ((pe:num->num) e)`
  (LABEL_TAC "c5") THENL
   [MAP_EVERY X_GEN_TAC [`e':num`; `P:D->bool`] THEN STRIP_TAC THEN
    USE_THEN "cr" (MP_TAC o SPEC `e':num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `curve_place (k,l') (h':A->D) P` ASSUME_TAC THENL
     [USE_THEN "covp" (fun th -> MP_TAC(SPECL [`e':num`; `P:D->bool`]
       (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `e = (pe:num->num) e'` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
      `(adom:num->(B->bool)->bool) e`;
      `{Q | ?e''. e'' < m' /\ (pe:num->num) e'' = e /\
                  Q IN (adom':num->(D->bool)->bool) e''}`]
     CURVE_PULLBACK_REGION) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`;
          `\d. curve_divisor_part
                 {Q | ?e''. e'' < m' /\ (pe:num->num) e'' = e /\
                            Q IN (adom':num->(D->bool)->bool) e''}
                 (curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d) -
               &(extension_degree (l,l') al) *
               curve_divisor_part ((adom:num->(B->bool)->bool) e) d`]
         CURVE_PIC0_DIVISIBLE_FUNCTIONAL_ZERO) THEN
        REWRITE_TAC[INT_SUB_0] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
        DISCH_THEN(fun fe -> USE_THEN "fal" (fun fj ->
          REWRITE_TAC[MATCH_MP CURVE_DIVISOR_PULLBACK_LINEAR (CONJ fe fj)]
          THEN ASSUME_TAC fe)) THEN
        REWRITE_TAC[CURVE_DIVISOR_PART_ADD; CURVE_DIVISOR_PART_CMUL] THEN
        REPEAT CONJ_TAC THENL
         [REPEAT GEN_TAC THEN CONV_TAC INT_RING;
          REPEAT GEN_TAC THEN CONV_TAC INT_RING;
          X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
          MP_TAC(SPEC_ALL CURVE_COVER_PULLBACK_ANNULUS) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
            (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))) THEN
          CONV_TAC INT_RING];
        USE_THEN "ann" (MP_TAC o SPEC `e:num`) THEN
        (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
        MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
        EXISTS_TAC `Pd:B->bool` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "cov" (MP_TAC o SPEC `Pd:B->bool` o
          MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `e:num` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `P:D->bool`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXISTS_TAC `e':num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the predicate *)
  REWRITE_TAC[curve_cover_morphism; component_chart_morphism] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;


the_interface := mg_cover_corr_charts_saved_interface;;
type_invention_error := mg_cover_corr_charts_saved_tie;;
