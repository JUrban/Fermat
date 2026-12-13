(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE LIFTING OF TORSION.     *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml: a function field l over an algebraically closed valued  *)
(* field k, two charts with one residue curve fb, m annuli adom e with       *)
(* parameters t1 e and moduli q e) write J for Pic0 of l, K for the group    *)
(* of the good classes (those with an admissible divisor), SP for the        *)
(* specialization of K into the glued Pic0 GJ of the residue curve, and      *)
(* J[n], K[n], GJ[n] for the elements killed by n.                           *)
(*                                                                           *)
(* 1. SLOPE DATA OF A DIVISOR (curve_cover_slopes). A divisor d has the      *)
(*    slope data (b,lam), b e integers and lam real, if for every e < m the  *)
(*    sum over the places P of adom e of d(P) * log abv (t1 e at P) is       *)
(*    lam + b e * log abv (q e), and the sum of the b e is minus the degree  *)
(*    of the reduction of d on the second chart: the two conditions of the   *)
(*    kernel theorem CURVE_COVER_KERNEL of FLT/mg_cover_ker.ml. Slope        *)
(*    data are additive in d (CURVE_COVER_SLOPES_0, _ADD, _SUB, _CMUL) and   *)
(*    UNIQUE (CURVE_COVER_SLOPES_UNIQUE: the logarithms of the moduli are    *)
(*    negative). A divisor of degree 0 has slope data exactly when its       *)
(*    class is good (CURVE_COVER_SLOPES_GOOD_CLASS); the divisor of a        *)
(*    function has the orders of its residue on the second chart at the      *)
(*    nodes xt e as slopes (CURVE_COVER_SLOPES_PRINCIPAL), an admissible     *)
(*    divisor has the slopes 0 (CURVE_COVER_SLOPES_ADMISSIBLE). If n d has   *)
(*    the slopes b, n not 0, then the class of d is good exactly when n      *)
(*    divides every b e (CURVE_COVER_SLOPES_DIVISIBLE).                      *)
(* 2. THE n-SLOPES OF A CLASS (curve_cover_class_slopes). A class x of J     *)
(*    has the n-slopes b if x is the class of a divisor d such that n d has  *)
(*    the slopes b. A class has n-slopes exactly when its n-th power is      *)
(*    good (CURVE_COVER_CLASS_SLOPES_EXISTS); their sum is divisible by n    *)
(*    (_SUM); they are additive in x (_ID, _MUL, _DIV) and unique modulo n   *)
(*    (_UNIQUE). THE MAIN STATEMENT: for classes x, x' with n-slopes b, b',  *)
(*    n not 0, the class x / x' is good exactly when b e = b' e modulo n     *)
(*    for all e < m (CURVE_COVER_CLASS_SLOPES_DIV_GOOD; no condition on the  *)
(*    residue characteristic); in particular x is good exactly when n        *)
(*    divides its n-slopes (CURVE_COVER_CLASS_SLOPES_GOOD). In terms of      *)
(*    functions: if n d - dz is the divisor of a function gf, dz             *)
(*    admissible, the orders at the nodes xt e of the residue of gf on the   *)
(*    second chart are n-slopes of the class of d (CURVE_COVER_KUMMER_       *)
(*    CLASS_SLOPES), and two such divisors whose functions have the same     *)
(*    node orders modulo n differ by a good class (CURVE_COVER_KUMMER_       *)
(*    SLOPES_GOOD_CLASS, CURVE_COVER_TORSION_SLOPES_GOOD_CLASS).             *)
(* 3. THE COUNT, for ring_char k = 0. J[n] has n^(2 genus l) elements        *)
(*    (CURVE_COVER_PIC0_TORSION_CARD) and J is divisible (CURVE_COVER_PIC0_  *)
(*    DIVISIBLE). The n-slopes modulo n of the classes of J[n] are vectors   *)
(*    of sum 0 modulo n, and classes with the same vector differ by a class  *)
(*    of K[n] (CURVE_COVER_TORSION_SLOPE_MAP); so K[n] has at least          *)
(*    n^(4 genus fb + m - 1) elements (CURVE_COVER_GOOD_TORSION_CARD_GE; no  *)
(*    condition on the residue characteristic), and if it has no more, every *)
(*    vector of sum 0 modulo n is the vector of n-slopes of a class of J[n]  *)
(*    (CURVE_COVER_TORSION_SLOPES_ONTO) and K is n-divisible (CURVE_COVER_   *)
(*    GOOD_CLASS_DIVISIBLE_OF_CARD). On the other side, when n is not 0 in   *)
(*    fb, the elements of GJ[n] whose pair of Pic0 classes lies in a finite  *)
(*    set bs are at most CARD bs * n^(m - 1) (CURVE_COVER_GLUED_TORSION_     *)
(*    CARD_LE), and SP is one to one on K[n].                                *)
(* 4. THE COUNT LEMMA (CURVE_COVER_COUNT_LEMMA): ring_char k = 0, n not 0    *)
(*    in fb, bs a finite set of at most n^(4 genus fb) pairs of classes of   *)
(*    Pic0 of fb that holds the pair of SP x for every x of K[n]. Then K[n]  *)
(*    and the elements of GJ[n] with pair in bs both number                  *)
(*    n^(4 genus fb + m - 1), SP maps the first onto the second, the         *)
(*    n-slopes of J[n] fill the vectors of sum 0 modulo n, and K is          *)
(*    n-divisible.                                                           *)
(* 5. THE LIFTING OF TORSION (CURVE_COVER_TORSION_OF_COUNT and its parts     *)
(*    CURVE_COVER_TORSION_LIFT, CURVE_COVER_GOOD_TORSION_CARD, CURVE_COVER_  *)
(*    GLUED_TORSION_CARD, CURVE_COVER_SP_TORSION_ISOMORPHISM, CURVE_COVER_   *)
(*    GOOD_CLASS_DIVISIBLE, CURVE_COVER_SP_KERNEL_UNIQUELY_DIVISIBLE,        *)
(*    CURVE_COVER_K0_UNIQUELY_DIVISIBLE): ring_char k = 0, n not 0 in fb,    *)
(*    and at most n^(2 genus fb) classes of Pic0 of fb killed by n (an       *)
(*    antecedent: it holds for the residue curve of a curve with good        *)
(*    reduction in characteristic 0). Then every element of GJ killed by n   *)
(*    is SP of a good class killed by n; K[n] and GJ[n] have                 *)
(*    n^(4 genus fb + m - 1) elements and SP is an isomorphism between       *)
(*    them; K is n-divisible; and the kernel of SP is uniquely n-divisible.  *)
(*    When fb has genus 0 the antecedent holds (CURVE_COVER_TORSION_GENUS_   *)
(*    ZERO).                                                                 *)
(*                                                                           *)
(* GENERAL LEMMAS (no covering in them): GROUP_FIBRES_CARD_LE (a subset of a *)
(* group whose fibres under a map into a finite set lie in translates of a   *)
(* finite set), INT_CONG_ISUM and INT_CONG_ISUM_LAST (congruences of finite  *)
(* sums of integers), GROUP_DIV_POW_ABELIAN,                                 *)
(* CURVE_GLUED_TO_PIC0_PAIR_HOMOMORPHISM, CURVE_GLUED_TO_PIC0_PAIR_TORSION   *)
(* and CURVE_GLUED_TORSION_CARD_LE (the map from the glued Pic0 to the pairs *)
(* of Pic0 classes is a homomorphism, and the count of the torsion of the    *)
(* glued Pic0 over a finite set of pairs).                                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines (num on top,   *)
(* then real, then int) and restores the interface and type_invention_error  *)
(* at its end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 51 theorems of this file are kept.  *)

let mg_cover_lift_saved_tie = !type_invention_error;;
(* The needs lines. Many files are read under the numeral priorities         *)
(* that a fresh load of their own leaves; each chain below is loaded         *)
(* under the priorities of its own fresh load.                               *)
type_invention_error := false;;
needs "FLT/mg_cover_keraut.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_k0.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/riemannsurface.ml";;
type_invention_error := false;;
needs "FLT/complexresidues.ml";;
type_invention_error := false;;
needs "FLT/laurentfield.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvecomplex.ml";;
needs "Multivariate/complex_field.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
type_invention_error := true;;

let mg_cover_lift_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A subset s of a group that a map f sends into a finite set t, such that   *)
(* two elements of s with the same image differ by an element of a finite    *)
(* set hs: s is finite with at most CARD t * CARD hs elements.               *)
(* ------------------------------------------------------------------------- *)

let GROUP_FIBRES_CARD_LE = prove
 (`!(G:A group) (f:A->B) s t hs.
        s SUBSET group_carrier G /\ FINITE t /\ FINITE hs /\
        (!x. x IN s ==> f x IN t) /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> group_div G x y IN hs)
        ==> FINITE s /\ CARD s <= CARD t * CARD hs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:B. y IN t
          ==> FINITE {x:A | x IN s /\ f x = y} /\
              CARD {x:A | x IN s /\ f x = y} <= CARD (hs:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_CASES_TAC `{x:A | x IN s /\ (f:A->B) x = y} = {}` THENL
     [ASM_REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES; LE_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(MESON[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
     `!s t:A->bool n. s SUBSET t /\ FINITE t /\ CARD t <= n
                      ==> FINITE s /\ CARD s <= n`) THEN
    EXISTS_TAC `IMAGE (\z:A. group_mul G z x0) hs` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    EXISTS_TAC `group_div G (x:A) x0` THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G /\ x0 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_RID];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s = UNIONS {{x:A | x IN s /\ (f:A->B) x = y} | y IN t}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE];
    MATCH_MP_TAC CARD_UNIONS_LE THEN ASM_SIMP_TAC[HAS_SIZE]]);;

(* ------------------------------------------------------------------------- *)
(* Two families of integers indexed by e < m whose sums are congruent modulo *)
(* n and whose members are congruent for e < m - 1 are congruent for every   *)
(* e < m: the last member is determined by the sum.                          *)
(* ------------------------------------------------------------------------- *)

let INT_CONG_ISUM_LAST = prove
 (`!m (n:int) (a:num->int) b.
        (isum {e | e < m} a == isum {e | e < m} b) (mod n) /\
        (!e. e < m - 1 ==> (a e == b e) (mod n))
        ==> !e. e < m ==> (a e == b e) (mod n)`,
  let lemma = prove
   (`!(s:num->bool) (a:num->int) b (n:int).
          FINITE s /\ (!x. x IN s ==> (a x == b x) (mod n))
          ==> (isum s a == isum s b) (mod n)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `j:num->int`) THEN
    EXISTS_TAC `isum s (j:num->int)` THEN
    ASM_SIMP_TAC[GSYM ISUM_SUB; GSYM ISUM_LMUL] THEN
    MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `m = 0` THENL [ASM_REWRITE_TAC[LT]; ALL_TAC] THEN
  SUBGOAL_THEN `m = SUC(m - 1)` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`m - 1`,`p:num`) THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`{e:num | e < p}`; `a:num->int`; `b:num->int`; `n:int`]
    lemma) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    ASSUME_TAC(MATCH_MP (INTEGER_RULE
     `!x y u v n:int.
          (u == v) (mod n) /\ (x + u == y + v) (mod n)
          ==> (x == y) (mod n)`) (CONJ th1 th2)))) THEN
  X_GEN_TAC `e:num` THEN REWRITE_TAC[LT] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The map from the glued Pic0 to the pairs of Pic0 classes is a group       *)
(* homomorphism (in FLT/curvegluedpic0.ml it is a local lemma of             *)
(* CURVE_GLUED_PIC0_DIVISIBLE and of                                         *)
(* CURVE_GLUED_TO_PIC0_PAIR_TORSION_SURJECTIVE; the proof is the one given   *)
(* there).                                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_TO_PIC0_PAIR_HOMOMORPHISM = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        FINITE gs /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> group_homomorphism
             (curve_glued_pic0 (k,l) h gs,
              prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h))
             (curve_glued_to_pic0_pair (k,l) h gs)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`]
                  CURVE_GLUED_TO_PIC0_PAIR_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`] cgp_pic0_carrier) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)` THEN
  DISCH_TAC THEN
  X_GEN_TAC `y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
                cgp_principal_admissible_subgroup) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
                cgp_admissible_subgroup) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (curve_gluing_group (k,l) (h:A->B) gs) x y IN
    curve_glued_admissible (k,l) h gs`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_glued_admissible (k,l) (h:A->B) gs subgroup_of
      curve_gluing_group (k,l) h gs` THEN
    REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (curve_glued_pic0 (k,l) (h:A->B) gs)
      (right_coset (curve_gluing_group (k,l) h gs)
        (curve_glued_principal (k,l) h gs INTER
         curve_glued_admissible (k,l) h gs) x)
      (right_coset (curve_gluing_group (k,l) h gs)
        (curve_glued_principal (k,l) h gs INTER
         curve_glued_admissible (k,l) h gs) y) =
    right_coset (curve_gluing_group (k,l) h gs)
        (curve_glued_principal (k,l) h gs INTER
         curve_glued_admissible (k,l) h gs)
        (group_mul (curve_gluing_group (k,l) h gs) x y)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (curve_gluing_group (k,l) (h:A->B) gs)
                          (curve_glued_admissible (k,l) h gs)`;
      `curve_glued_principal (k,l) (h:A->B) gs INTER
       curve_glued_admissible (k,l) h gs`;
      `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`;
      `y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`]
     QUOTIENT_GROUP_MUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 RIGHT_COSET_SUBGROUP_GENERATED; curve_glued_pic0] THEN
    REWRITE_TAC[SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN curve_glued_admissible (k,l) (h:A->B) gs
        ==> FST z IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
            FST(SND z) IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
            curve_divisor_degree (k,l) h (FST z) = &0 /\
            curve_divisor_degree (k,l) h (FST(SND z)) = &0`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; curve_glued_admissible; IN_ELIM_THM;
                curve_gluing_group; PROD_GROUP; IN_CROSS; FST; SND] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[cgp_to_pair_mk] THEN
  REWRITE_TAC[PROD_GROUP] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[cgp_gluing_ops; FST; SND; PAIR_EQ] THEN
  ASM_SIMP_TAC[CURVE_PIC0_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The glued Pic0 is an abelian group, and the map to the pairs of Pic0      *)
(* classes carries the elements killed by n to pairs of classes killed by n. *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_CURVE_GLUED_PIC0 = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> abelian_group (curve_glued_pic0 (k,l) h gs)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_glued_pic0] THEN
  MATCH_MP_TAC ABELIAN_QUOTIENT_GROUP THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
    SIMP_TAC[curve_gluing_group; ABELIAN_PROD_GROUP; ABELIAN_PRODUCT_GROUP;
             ABELIAN_FREE_ABELIAN_GROUP; ABELIAN_UNIT_GROUP];
    MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
    MATCH_MP_TAC cgp_principal_admissible_subgroup THEN
    ASM_REWRITE_TAC[]]);;

let CURVE_GLUED_TO_PIC0_PAIR_TORSION = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) n gx.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        FINITE gs /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
        gx IN group_carrier (curve_glued_pic0 (k,l) h gs) /\
        group_pow (curve_glued_pic0 (k,l) h gs) gx n =
        group_id (curve_glued_pic0 (k,l) h gs)
        ==> curve_glued_to_pic0_pair (k,l) h gs gx IN
            {x | x IN group_carrier (curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)} CROSS
            {x | x IN group_carrier (curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
    CURVE_GLUED_TO_PIC0_PAIR_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`gx:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)->bool`;
    `n:num`] o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC
     `gx:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)->bool`)
   (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`curve_glued_to_pic0_pair (k,l) (h:A->B) gs gx`,
           `p:((B->bool)frag->bool)#((B->bool)frag->bool)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(B->bool)frag->bool`; `b:(B->bool)frag->bool`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_PROD_GROUP; PAIR_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The count of the torsion of the glued Pic0 over a finite set of pairs:    *)
(* the elements killed by n whose pair of Pic0 classes lies in a finite set  *)
(* bs are at most CARD bs * n^(CARD gs - 1). Two of them with the same pair  *)
(* differ by an element of the kernel of the pair map killed by n, and       *)
(* these are counted by CURVE_GLUED_KERNEL_TORSION_CARD.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_TORSION_CARD_LE = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) n bs.
     algebraically_closed_field k /\ field_extension (k,l) h /\
     curve_has_principal_divisors (k,l) h /\
     curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
     FINITE gs /\
     (!s. s IN gs
          ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
     (!s. s IN gs
          ==> curve_place_degree (k,l) h (FST s) = 1 /\
              curve_place_degree (k,l) h (SND s) = 1) /\
     ~(ring_of_num k n = ring_0 k) /\
     FINITE bs
     ==> FINITE {gx | gx IN group_carrier (curve_glued_pic0 (k,l) h gs) /\
                     group_pow (curve_glued_pic0 (k,l) h gs) gx n =
                     group_id (curve_glued_pic0 (k,l) h gs) /\
                     curve_glued_to_pic0_pair (k,l) h gs gx IN bs} /\
         CARD {gx | gx IN group_carrier (curve_glued_pic0 (k,l) h gs) /\
                   group_pow (curve_glued_pic0 (k,l) h gs) gx n =
                   group_id (curve_glued_pic0 (k,l) h gs) /\
                   curve_glued_to_pic0_pair (k,l) h gs gx IN bs} <=
         CARD bs * n EXP (CARD gs - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`; `n:num`]
    CURVE_GLUED_KERNEL_TORSION_CARD) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC GROUP_FIBRES_CARD_LE THEN
  EXISTS_TAC `curve_glued_pic0 (k,l) (h:A->B) gs` THEN
  EXISTS_TAC `curve_glued_to_pic0_pair (k,l) (h:A->B) gs` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL [SIMP_TAC[]; SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)->bool`;
    `y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
    CURVE_GLUED_TO_PIC0_PAIR_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
    ABELIAN_CURVE_GLUED_PIC0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `n:num` o
    MATCH_MP SUBGROUP_OF_LOWER_ORDER_ALT) THEN
  SUBGOAL_THEN
   `group_div (curve_glued_pic0 (k,l) (h:A->B) gs) x y IN
    {x | x IN group_carrier (curve_glued_pic0 (k,l) h gs) /\
         group_pow (curve_glued_pic0 (k,l) h gs) x n =
         group_id (curve_glued_pic0 (k,l) h gs)}`
  MP_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; group_kernel] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
  MATCH_MP_TAC GROUP_DIV_REFL THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorems of the assumptions with the given labels, in that order.     *)
(* ------------------------------------------------------------------------- *)

let LABELS_THEN (labels:string list) (ttac:thm list -> tactic) : tactic =
  fun (asl,w as gl) -> ttac (map (fun s -> assoc s asl) labels) gl;;

(* ------------------------------------------------------------------------- *)
(* The residue of an integer modulo a number n other than 0, as a natural    *)
(* number: it is below n, and two integers have the same residue exactly     *)
(* when they are congruent.                                                  *)
(* ------------------------------------------------------------------------- *)

let NUM_OF_INT_REM_BOUND = prove
 (`!n z. ~(n = 0) ==> num_of_int(z rem &n) < n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`z:int`; `&n:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT]);;

let NUM_OF_INT_REM_CONG = prove
 (`!n u w. ~(n = 0)
           ==> (num_of_int(u rem &n) = num_of_int(w rem &n) <=>
                (u == w) (mod &n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
  SUBGOAL_THEN `!z:int. &(num_of_int(z rem &n)) = z rem &n`
  (LABEL_TAC "rm") THENL
   [GEN_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ========================================================================= *)
(* 1. SLOPE DATA OF A DIVISOR.                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The slope data (b,lam) of a divisor d: for every annulus the logarithmic  *)
(* sum of d is lam + b e * log abv(q e), and the sum of the b e is minus     *)
(* the degree of the reduction of d on the second chart. These are the two   *)
(* conditions of the kernel theorem (CURVE_COVER_KERNEL, CURVE_COVER_GOOD_   *)
(* CLASS_SLOPES of FLT/mg_cover_ker.ml). Only the values b e for e < m       *)
(* matter.                                                                   *)
(* ------------------------------------------------------------------------- *)

let curve_cover_slopes = new_definition
 `curve_cover_slopes (k:A ring,l:B ring) (h:A->B)
        (v:A->bool,abv:A->real) (fb:C ring,s:A->C)
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (m:num) (adom:num->(B->bool)->bool,t1:num->B,q:num->A)
        (d:(B->bool)frag) (b:num->int,lam:real) <=>
        (!e. e < m
             ==> sum {P | P IN frag_support d /\ P IN adom e}
                     (\P. real_of_int(dest_frag d P) *
                          log(abv(curve_eval (k,l) h P (t1 e)))) =
                 lam + real_of_int(b e) * log(abv(q e))) /\
        isum {e | e < m} b =
        --(curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
             (curve_chart_reduction (dom2,pm2) d))`;;

(* ------------------------------------------------------------------------- *)
(* Slope data are additive in the divisor.                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SLOPES_SUB = prove
 (`!k l (h:A->B) v abv (fb:C ring) s dom2 pm2 m adom t1 q
    d d' b lam b' lam'.
        curve_cover_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
         (adom,t1,q) d (b,lam) /\
        curve_cover_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
         (adom,t1,q) d' (b',lam')
        ==> curve_cover_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
             (adom,t1,q) (frag_sub d d') ((\e. b e - b' e),lam - lam')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_slopes; FRAG_WEIGHT_SUB; CURVE_CHART_REDUCTION_SUB;
              CURVE_DIVISOR_DEGREE_SUB] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[int_sub_th] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[ISUM_SUB; FINITE_NUMSEG_LT] THEN INT_ARITH_TAC]);;

let CURVE_COVER_SLOPES_CMUL = prove
 (`!k l (h:A->B) v abv (fb:C ring) s dom2 pm2 m adom t1 q d b lam c.
        curve_cover_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
         (adom,t1,q) d (b,lam)
        ==> curve_cover_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
             (adom,t1,q) (frag_cmul c d) ((\e. c * b e),real_of_int c * lam)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_slopes; FRAG_WEIGHT_CMUL;
              CURVE_CHART_REDUCTION_CMUL; CURVE_DIVISOR_DEGREE_CMUL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[int_mul_th] THEN
    REAL_ARITH_TAC;
    ASM_REWRITE_TAC[ISUM_LMUL] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* SLOPE DATA ARE UNIQUE. If (b,lam) and (b',lam') are slope data of one     *)
(* divisor, then (b e - b' e) * log abv(q e) = lam' - lam for every e < m,   *)
(* and the b e - b' e have the sum 0. The logarithms are negative: for       *)
(* lam < lam' every b e < b' e, for lam' < lam every b' e < b e, and both    *)
(* contradict the sum; so lam = lam' and b = b' on e < m.                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SLOPES_UNIQUE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d b lam b' lam'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
      (adom,t1,q) d (b,lam) /\
     curve_cover_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
      (adom,t1,q) d (b',lam')
     ==> (!e. e < m ==> b e = b' e) /\ lam = lam'`,
  let lemma = prove
   (`!x y c:real.
        c < &0 /\ x * c = y
        ==> (&0 < y <=> x < &0) /\ (y < &0 <=> &0 < x) /\
            (y = &0 <=> x = &0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC;
      ONCE_REWRITE_TAC[REAL_ARITH `x * c < &0 <=> &0 < --x * c`] THEN
      REWRITE_TAC[REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_slopes] THEN
  INTRO_TAC "cov (s1 d1) (s2 d2)" THEN
  USE_THEN "cov" (LABEL_TAC "mod" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_MODULUS) THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "m0"
    (el 0 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th)))) THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> log((abv:A->real)(q e)) < &0 /\
            (real_of_int((b:num->int) e) - real_of_int(b' e)) *
            log(abv(q e)) = lam' - lam`
  (LABEL_TAC "eq") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "mod" (fun th -> REWRITE_TAC
     [last(CONJUNCTS(MATCH_MP th (ASSUME `(e:num) < m`)))]) THEN
    USE_THEN "s1" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
    USE_THEN "s2" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
    REAL_ARITH_ALPHA_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~({e:num | e < m} = {})` (LABEL_TAC "ne") THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `lam:real = lam'` (LABEL_TAC "le") THENL
   [MATCH_MP_TAC(REAL_ARITH
     `~(lam < lam') /\ ~(lam' < lam) ==> lam:real = lam'`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `isum {e:num | e < m} (b:num->int) < isum {e | e < m} b'`
      MP_TAC THENL
       [MATCH_MP_TAC ISUM_LT_ALL;
        USE_THEN "d1" SUBST1_TAC THEN USE_THEN "d2" SUBST1_TAC THEN
        REWRITE_TAC[INT_LT_REFL]];
      SUBGOAL_THEN
       `isum {e:num | e < m} (b':num->int) < isum {e | e < m} b`
      MP_TAC THENL
       [MATCH_MP_TAC ISUM_LT_ALL;
        USE_THEN "d1" SUBST1_TAC THEN USE_THEN "d2" SUBST1_TAC THEN
        REWRITE_TAC[INT_LT_REFL]]] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN REWRITE_TAC[int_lt] THEN
    USE_THEN "eq" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
    MP_TAC(ISPECL
     [`real_of_int((b:num->int) e) - real_of_int(b' e)`; `lam' - lam:real`;
      `log((abv:A->real)(q (e:num)))`] lemma) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  REWRITE_TAC[int_eq] THEN
  USE_THEN "eq" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  MP_TAC(ISPECL
   [`real_of_int((b:num->int) e) - real_of_int(b' e)`; `lam' - lam:real`;
    `log((abv:A->real)(q (e:num)))`] lemma) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE KERNEL STATEMENT in terms of slope data (CURVE_COVER_GOOD_CLASS_      *)
(* SLOPES): the class of a divisor of degree 0 is good exactly when the      *)
(* divisor has slope data.                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SLOPES_GOOD_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0
     ==> (curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) d) <=>
          ?b lam. curve_cover_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
                   (adom,t1,q) d (b,lam))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SLOPES) THEN
  REWRITE_TAC[curve_cover_slopes]);;

(* ------------------------------------------------------------------------- *)
(* DIVISION BY n. Let n d have the slope data (b,lam), n not 0, d of degree  *)
(* 0. If n divides every b e, e < m, then d has the slope data (b / n,       *)
(* lam / n), so its class is good; conversely, if the class of d is good, d  *)
(* has slope data (j,mv), n d has (n j,n mv), and b = n j by uniqueness.     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SLOPES_DIVISIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d n b lam.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0 /\ ~(n = 0) /\
     curve_cover_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
      (adom,t1,q) (frag_cmul (&n) d) (b,lam)
     ==> (curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) d) <=>
          !e. e < m ==> (&n:int) divides b e)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dd dz nz sl" THEN
  USE_THEN "cov" (fun th -> USE_THEN "dd" (fun d -> USE_THEN "dz" (fun z ->
    SUBST1_TAC(MATCH_MP CURVE_COVER_SLOPES_GOOD_CLASS
     (CONJ th (CONJ d z)))))) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num->int` (X_CHOOSE_THEN `mv:real`
     (LABEL_TAC "sj"))) THEN
    USE_THEN "sj" (LABEL_TAC "sn" o SPEC `&n:int` o
      MATCH_MP CURVE_COVER_SLOPES_CMUL) THEN
    USE_THEN "cov" (fun th -> USE_THEN "sl" (fun s1 ->
      USE_THEN "sn" (fun s2 -> MP_TAC(CONJUNCT1
       (MATCH_MP CURVE_COVER_SLOPES_UNIQUE (CONJ th (CONJ s1 s2))))))) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      SUBST1_TAC(MATCH_MP th (ASSUME `(e:num) < m`))) THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(LABEL_TAC "dv") THEN
    SUBGOAL_THEN `?j:num->int. !e. e < m ==> b e = &n * j e`
    (X_CHOOSE_THEN `j:num->int` (LABEL_TAC "jj")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      USE_THEN "dv" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
      REWRITE_TAC[int_divides] THEN MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`j:num->int`; `(lam:real) / &n`] THEN
    USE_THEN "sl" MP_TAC THEN
    REWRITE_TAC[curve_cover_slopes; FRAG_WEIGHT_CMUL;
                CURVE_CHART_REDUCTION_CMUL; CURVE_DIVISOR_DEGREE_CMUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t1") (LABEL_TAC "t2")) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      USE_THEN "t1" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
      USE_THEN "jj" (SUBST1_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
      REWRITE_TAC[int_mul_th; int_of_num_th] THEN
      UNDISCH_TAC `~(n = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
      CONV_TAC(ALPHA_CANON_CONV 0) THEN CONV_TAC REAL_FIELD;
      USE_THEN "t2" MP_TAC THEN
      SUBGOAL_THEN
       `isum {e | e < m} (b:num->int) =
        &n * isum {e | e < m} (j:num->int)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
        REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
        USE_THEN "jj" (ACCEPT_TAC o C MATCH_MP (ASSUME `(e:num) < m`));
        ALL_TAC] THEN
      UNDISCH_TAC `~(n = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      CONV_TAC(ALPHA_CANON_CONV 0) THEN CONV_TAC INT_RING]]);;

(* ========================================================================= *)
(* 2. THE n-SLOPES OF A CLASS.                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A class x of Pic0 has the n-slopes b if it is the class of a divisor d    *)
(* of degree 0 such that n d has slope data (b,lam) for some lam. The        *)
(* vector b is determined by x modulo n (CURVE_COVER_CLASS_SLOPES_UNIQUE     *)
(* below); only the values b e for e < m matter.                             *)
(* ------------------------------------------------------------------------- *)

let curve_cover_class_slopes = new_definition
 `curve_cover_class_slopes (k:A ring,l:B ring) (h:A->B)
        (v:A->bool,abv:A->real) (fb:C ring,s:A->C)
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (m:num) (adom:num->(B->bool)->bool,t1:num->B,q:num->A)
        (n:num) (x:(B->bool)frag->bool) (b:num->int) <=>
        ?d lam.
          d IN group_carrier
                (free_abelian_group {P | curve_place (k,l) h P}) /\
          curve_divisor_degree (k,l) h d = &0 /\
          x = right_coset
               (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d /\
          curve_cover_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
            (adom,t1,q) (frag_cmul (&n) d) (b,lam)`;;

(* ------------------------------------------------------------------------- *)
(* A class has n-slopes exactly when it lies in Pic0 and its n-th power is   *)
(* good (the n-th power of the class of d is the class of n d, and the       *)
(* kernel statement for n d).                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CLASS_SLOPES_EXISTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> ((?b. curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
                (adom,t1,q) n x b) <=>
          x IN group_carrier (curve_pic0 (k,l) h) /\
          curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (group_pow (curve_pic0 (k,l) h) x n))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  USE_THEN "cov" (LABEL_TAC "gc" o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_SLOPES_GOOD_CLASS)) THEN
  REWRITE_TAC[curve_cover_class_slopes] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> frag_cmul (&n) d IN
            group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
            curve_divisor_degree (k,l) h (frag_cmul (&n) d) = &0 /\
            group_pow (curve_pic0 (k,l) h)
             (right_coset
               (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d) n =
            right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) (frag_cmul (&n) d)`
  (LABEL_TAC "pw") THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_CMUL;
                 INT_MUL_RZERO] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
    MATCH_MP_TAC CURVE_PIC0_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:num->int` (X_CHOOSE_THEN `d:(B->bool)frag`
     (X_CHOOSE_THEN `lam:real` (CONJUNCTS_THEN2 (LABEL_TAC "dd")
       (CONJUNCTS_THEN2 (LABEL_TAC "d0")
         (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "sl"))))))) THEN
    LABELS_THEN ["pw"; "dd"; "d0"] (fun ths -> MP_TAC
     (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nd")
     (CONJUNCTS_THEN2 (LABEL_TAC "n0") SUBST1_TAC)) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[];
      LABELS_THEN ["gc"; "nd"; "n0"] (fun ths -> SUBST1_TAC
       (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
      MAP_EVERY EXISTS_TAC [`b:num->int`; `lam:real`] THEN
      USE_THEN "sl" ACCEPT_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "gp")) THEN
    ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (LABEL_TAC "dd") (LABEL_TAC "d0"))
       (LABEL_TAC "xe"))) THEN
    LABELS_THEN ["pw"; "dd"; "d0"] (fun ths -> MP_TAC
     (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nd")
     (CONJUNCTS_THEN2 (LABEL_TAC "n0") (LABEL_TAC "pe"))) THEN
    USE_THEN "gp" MP_TAC THEN USE_THEN "xe" SUBST1_TAC THEN
    USE_THEN "pe" SUBST1_TAC THEN
    LABELS_THEN ["gc"; "nd"; "n0"] (fun ths -> SUBST1_TAC
     (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num->int` (X_CHOOSE_THEN `lam:real`
      ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`b:num->int`; `d:(B->bool)frag`; `lam:real`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the n-slopes of a class is divisible by n: it is minus n       *)
(* times the degree of the reduction on the second chart.                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CLASS_SLOPES_SUM = prove
 (`!k l (h:A->B) v abv (fb:C ring) s dom2 pm2 m adom t1 q n x b.
        curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
         (adom,t1,q) n x b
        ==> (&n:int) divides isum {e | e < m} b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_class_slopes; curve_cover_slopes;
              CURVE_CHART_REDUCTION_CMUL; CURVE_DIVISOR_DEGREE_CMUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` (X_CHOOSE_THEN `lam:real`
   (SUBST1_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2))) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* THE MAIN STATEMENT. Let the classes x, x' have the n-slopes b, b', n not  *)
(* 0. Then x / x' is good exactly when b e = b' e modulo n for all e < m.    *)
(* No condition on the residue characteristic. Proof: x, x' are the classes  *)
(* of d, d'; n (d - d') has the slopes b - b', and the division lemma        *)
(* CURVE_COVER_SLOPES_DIVISIBLE applies to d - d'.                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CLASS_SLOPES_DIV_GOOD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n x x' b b'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ~(n = 0) /\
     curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
      (adom,t1,q) n x b /\
     curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
      (adom,t1,q) n x' b'
     ==> (curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (group_div (curve_pic0 (k,l) h) x x') <=>
          !e. e < m ==> (b e == b' e) (mod &n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_class_slopes] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov")
   (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:(B->bool)frag` (X_CHOOSE_THEN `lam:real`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "sl"))))))
     (X_CHOOSE_THEN `d':(B->bool)frag` (X_CHOOSE_THEN `lam':real`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "sl'"))))))))) THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  ASM_SIMP_TAC[CURVE_PIC0_DIV] THEN
  USE_THEN "sl" (fun s1 -> USE_THEN "sl'" (fun s2 ->
    MP_TAC(MATCH_MP CURVE_COVER_SLOPES_SUB (CONJ s1 s2)))) THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_sub (frag_cmul c d) (frag_cmul c d') =
    frag_cmul c (frag_sub d (d':(B->bool)frag))`] THEN
  DISCH_THEN(LABEL_TAC "ss") THEN
  USE_THEN "cov" (fun th -> MP_TAC(SPECL
   [`frag_sub d (d':(B->bool)frag)`; `n:num`;
    `(\e. (b:num->int) e - b' e)`; `lam - lam':real`]
   (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_SLOPES_DIVISIBLE)
     th))) THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_SUB;
               INT_SUB_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTEGER_RULE
   `!a b n:int. n divides (a - b) <=> (a == b) (mod n)`]);;

(* ========================================================================= *)
(* 3. THE COUNT.                                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The covering has m node pairs.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NODES_CARD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> CARD (curve_cover_nodes m (xs,xt)) = m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  REWRITE_TAC[curve_cover_nodes] THEN ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) CARD_IMAGE_INJ o lhs o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM; PAIR_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In characteristic 0 the classes of Pic0 of l killed by n number           *)
(* n^(2 genus l), and Pic0 of l is divisible (CURVE_PIC0_TORSION_CARD and    *)
(* CURVE_PIC0_DIVISIBLE of FLT/curveabelthm.ml; their side conditions        *)
(* as in the proof of CURVE_PIC0_PRIME_POWER_TORSION_CARD there).            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PIC0_TORSION_CARD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\ ~(n = 0)
     ==> {x | x IN group_carrier (curve_pic0 (k,l) h) /\
              group_pow (curve_pic0 (k,l) h) x n =
              group_id (curve_pic0 (k,l) h)}
         HAS_SIZE n EXP (2 * curve_genus (k,l) h)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch nz" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_CHAR0_PERFECT THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `curve_has_canonical_divisor (k:A ring,l:B ring) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR_TRANSCENDENTAL THEN
    EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_PIC0_TORSION_CARD THEN
  EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[]);;

let CURVE_COVER_PIC0_DIVISIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\ ~(n = 0) /\
     x IN group_carrier (curve_pic0 (k,l) h)
     ==> ?y. y IN group_carrier (curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) y n = x`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch nz xc" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_CHAR0_PERFECT THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  MATCH_MP_TAC CURVE_PIC0_DIVISIBLE THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SLOPE MAP ON THE TORSION. Every class x killed by n has n-slopes      *)
(* (its n-th power, the identity, is good); choose n-slopes bx x for each,   *)
(* and let f x be the vector of the residues modulo n of bx x e for          *)
(* e < m - 1 (the last slope is determined modulo n by the others, the sum   *)
(* being divisible by n). Then f x is a vector of m - 1 numbers below n;     *)
(* two classes with the same vector have congruent n-slopes, so they differ  *)
(* by a good class; and a class whose vector is that of a family a of sum    *)
(* divisible by n has n-slopes congruent to a.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TORSION_SLOPE_MAP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ~(n = 0)
     ==> ?f:((B->bool)frag->bool)->(num->num).
          (!x. x IN group_carrier (curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h)
               ==> (!e. e < m - 1 ==> f x e < n) /\
                   (!e. ~(e < m - 1) ==> f x e = 0)) /\
          (!x y.
             x IN group_carrier (curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id (curve_pic0 (k,l) h) /\
             y IN group_carrier (curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) y n =
             group_id (curve_pic0 (k,l) h) /\
             f x = f y
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                  (group_div (curve_pic0 (k,l) h) x y)) /\
          (!x a.
             x IN group_carrier (curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id (curve_pic0 (k,l) h) /\
             (&n:int) divides isum {e | e < m} a /\
             (!e. e < m - 1 ==> f x e = num_of_int(a e rem &n))
             ==> ?b.
                   curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
                    (adom,t1,q) n x b /\
                   !e. e < m ==> (b e == a e) (mod &n))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov nz" THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (curve_pic0 (k,l) (h:A->B)) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id (curve_pic0 (k,l) h)
        ==> ?b. curve_cover_class_slopes (k,l) (h:A->B) (v,abv) (fb:C ring,s)
                 (dom2,pm2) m (adom,t1,q) n x b`
  MP_TAC THENL
   [X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    USE_THEN "cov" (fun th -> REWRITE_TAC
     [MATCH_MP CURVE_COVER_CLASS_SLOPES_EXISTS th]) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "cov" (ACCEPT_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_ID);
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `bx:((B->bool)frag->bool)->num->int`
   (LABEL_TAC "bx")) THEN
  EXISTS_TAC
   `\x:(B->bool)frag->bool. \e.
        if e < m - 1
        then num_of_int((bx:((B->bool)frag->bool)->num->int) x e rem &n)
        else 0` THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    CONJ_TAC THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NUM_OF_INT_REM_BOUND];
    ALL_TAC;
    ALL_TAC] THENL

   [MAP_EVERY X_GEN_TAC
     [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
    INTRO_TAC "xc xn yc yn fe" THEN
    LABELS_THEN ["bx"; "xc"; "xn"] (fun ths -> LABEL_TAC "sx"
     (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
    LABELS_THEN ["bx"; "yc"; "yn"] (fun ths -> LABEL_TAC "sy"
     (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
    LABELS_THEN ["cov"; "nz"; "sx"; "sy"] (fun ths -> SUBST1_TAC
     (MATCH_MP CURVE_COVER_CLASS_SLOPES_DIV_GOOD (end_itlist CONJ ths))) THEN
    MATCH_MP_TAC INT_CONG_ISUM_LAST THEN REWRITE_TAC[ETA_AX] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!a b n:int. n divides a /\ n divides b ==> (a == b) (mod n)`) THEN
      LABELS_THEN ["sx"; "sy"] (fun ths -> REWRITE_TAC
       (map (MATCH_MP CURVE_COVER_CLASS_SLOPES_SUM) ths));
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      USE_THEN "nz" (fun th -> REWRITE_TAC
       [GSYM(MATCH_MP NUM_OF_INT_REM_CONG th)]) THEN
      USE_THEN "fe" (MP_TAC o BETA_RULE o C AP_THM `e:num`) THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:(B->bool)frag->bool`; `a:num->int`] THEN
    INTRO_TAC "xc xn da fa" THEN
    LABELS_THEN ["bx"; "xc"; "xn"] (fun ths -> LABEL_TAC "sx"
     (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
    EXISTS_TAC `(bx:((B->bool)frag->bool)->num->int) x` THEN
    CONJ_TAC THENL [USE_THEN "sx" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC INT_CONG_ISUM_LAST THEN REWRITE_TAC[ETA_AX] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!a b n:int. n divides a /\ n divides b ==> (a == b) (mod n)`) THEN
      USE_THEN "sx" (fun th -> REWRITE_TAC
       [MATCH_MP CURVE_COVER_CLASS_SLOPES_SUM th]) THEN
      USE_THEN "da" ACCEPT_TAC;
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      USE_THEN "nz" (fun th -> REWRITE_TAC
       [GSYM(MATCH_MP NUM_OF_INT_REM_CONG th)]) THEN
      USE_THEN "fa" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m - 1`)) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* THE LOWER BOUND. In characteristic 0 the good classes killed by n are at  *)
(* least n^(4 genus fb + m - 1): the n^(2 genus l) classes killed by n are   *)
(* mapped by the slope map to at most n^(m - 1) vectors, with fibres that    *)
(* lie in cosets of the good classes killed by n, and 2 genus l =            *)
(* (4 genus fb + m - 1) + (m - 1). No condition on the residue               *)
(* characteristic. ADDENDUM: if the good classes killed by n are no more     *)
(* than that, the slope map takes all n^(m - 1) values: every family a of    *)
(* integers with sum divisible by n is, modulo n, the family of n-slopes of  *)
(* a class killed by n.                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_TORSION_CARD_GE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\ ~(n = 0)
     ==> FINITE
          {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h)} /\
         n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I +
                m - 1) <=
         CARD
          {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h)} /\
         (CARD
           {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                  (dom2,pm2) x /\
                group_pow (curve_pic0 (k,l) h) x n =
                group_id (curve_pic0 (k,l) h)} <=
          n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I +
                 m - 1)
          ==> !a. (&n:int) divides isum {e | e < m} a
                  ==> ?x b.
                   x IN group_carrier (curve_pic0 (k,l) h) /\
                   group_pow (curve_pic0 (k,l) h) x n =
                   group_id (curve_pic0 (k,l) h) /\
                   curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
                    (adom,t1,q) n x b /\
                   !e. e < m ==> (b e == a e) (mod &n))`,
  let ar1 = prove
   (`!n a b c k. ~(n = 0) /\ n EXP (a + b) <= c * k /\ c <= n EXP b
                 ==> n EXP a <= k`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `n EXP b * n EXP a <= n EXP b * k` MP_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `c * k:num` THEN CONJ_TAC THENL
       [UNDISCH_TAC `n EXP (a + b) <= c * k` THEN
        REWRITE_TAC[EXP_ADD; MULT_AC];
        ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
      ASM_REWRITE_TAC[LE_MULT_LCANCEL; EXP_EQ_0]])
  and ar2 = prove
   (`!n a b c k. ~(n = 0) /\ n EXP (a + b) <= c * k /\ k <= n EXP a
                 ==> n EXP b <= c`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `n EXP a * n EXP b <= n EXP a * c` MP_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `c * k:num` THEN CONJ_TAC THENL
       [UNDISCH_TAC `n EXP (a + b) <= c * k` THEN REWRITE_TAC[EXP_ADD];
        GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
        ASM_REWRITE_TAC[LE_MULT_LCANCEL]];
      ASM_REWRITE_TAC[LE_MULT_LCANCEL; EXP_EQ_0]]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch nz" THEN
  LABELS_THEN ["cov"; "nz"] (fun ths ->
    X_CHOOSE_THEN `f:((B->bool)frag->bool)->(num->num)`
     (CONJUNCTS_THEN2 (LABEL_TAC "f1")
       (CONJUNCTS_THEN2 (LABEL_TAC "f2") (LABEL_TAC "f3")))
     (MATCH_MP CURVE_COVER_TORSION_SLOPE_MAP (end_itlist CONJ ths))) THEN
  LABELS_THEN ["cov"; "ch"; "nz"] (fun ths -> MP_TAC
   (MATCH_MP CURVE_COVER_PIC0_TORSION_CARD (end_itlist CONJ ths))) THEN
  REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jf") (LABEL_TAC "jc")) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "ge" (MATCH_MP CURVE_TWO_COMPONENT_COVERING_GENUS th) THEN
    LABEL_TAC "m0" (el 0 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th))) THEN
    LABEL_TAC "gp" (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th) THEN
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  SUBGOAL_THEN
   `{x | curve_cover_good_class (k,l) (h:A->B) v (fb:C ring,s)
           (dom1,pm1) (dom2,pm2) x /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id (curve_pic0 (k,l) h)} SUBSET
    {x | x IN group_carrier (curve_pic0 (k,l) h) /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id (curve_pic0 (k,l) h)}`
  (LABEL_TAC "ks") THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "gp" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  LABELS_THEN ["jf"; "ks"] (fun ths -> LABEL_TAC "kf"
   (MATCH_MP FINITE_SUBSET (end_itlist CONJ ths))) THEN
  SUBGOAL_THEN
   `FINITE {gx:num->num | (!e. e IN {e | e < m - 1} ==> gx e IN {i | i < n}) /\
                         (!e. ~(e IN {e | e < m - 1}) ==> gx e = 0)} /\
    CARD {gx:num->num | (!e. e IN {e | e < m - 1} ==> gx e IN {i | i < n}) /\
                       (!e. ~(e IN {e | e < m - 1}) ==> gx e = 0)} =
    n EXP (m - 1)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ff") (LABEL_TAC "fc")) THENL
   [SIMP_TAC[FINITE_FUNSPACE; CARD_FUNSPACE; FINITE_NUMSEG_LT;
             CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:((B->bool)frag->bool)->(num->num))
     {x | x IN group_carrier (curve_pic0 (k,l) (h:A->B)) /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id (curve_pic0 (k,l) h)} SUBSET
    {gx:num->num | (!e. e IN {e | e < m - 1} ==> gx e IN {i | i < n}) /\
                  (!e. ~(e IN {e | e < m - 1}) ==> gx e = 0)}`
  (LABEL_TAC "im") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    USE_THEN "f1" ACCEPT_TAC;
    ALL_TAC] THEN

  MP_TAC(ISPECL
   [`curve_pic0 (k,l) (h:A->B)`;
    `f:((B->bool)frag->bool)->(num->num)`;
    `{x | x IN group_carrier (curve_pic0 (k,l) (h:A->B)) /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id (curve_pic0 (k,l) h)}`;
    `IMAGE (f:((B->bool)frag->bool)->(num->num))
      {x | x IN group_carrier (curve_pic0 (k,l) (h:A->B)) /\
           group_pow (curve_pic0 (k,l) h) x n =
           group_id (curve_pic0 (k,l) h)}`;
    `{x | curve_cover_good_class (k,l) (h:A->B) v (fb:C ring,s)
            (dom1,pm1) (dom2,pm2) x /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id (curve_pic0 (k,l) h)}`]
   GROUP_FIBRES_CARD_LE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SIMP_TAC[SUBSET; IN_ELIM_THM];
      MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "jf" ACCEPT_TAC;
      USE_THEN "kf" ACCEPT_TAC;
      SIMP_TAC[FUN_IN_IMAGE];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC
       [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "f2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
          CURVE_PIC0_TORSION_SUBGROUP) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL
         [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] o
         MATCH_MP (REWRITE_RULE[IMP_CONJ] IN_SUBGROUP_DIV)) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN USE_THEN "jc" SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "le") THEN
  LABELS_THEN ["im"; "ff"] (fun ths -> MP_TAC
   (MATCH_MP CARD_SUBSET (end_itlist CONJ ths))) THEN
  USE_THEN "fc" SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "ci") THEN
  SUBGOAL_THEN
   `2 * curve_genus (k,l) (h:A->B) =
    (4 * curve_genus (subfield_generated fb (IMAGE (s:A->C) v),fb) I +
     m - 1) + (m - 1)`
  (fun th -> USE_THEN "le" (LABEL_TAC "lf" o REWRITE_RULE[th])) THENL
   [USE_THEN "ge" MP_TAC THEN USE_THEN "m0" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "kf" ACCEPT_TAC;
    LABELS_THEN ["nz"; "lf"; "ci"] (fun ths ->
      ACCEPT_TAC(MATCH_MP ar1 (end_itlist CONJ ths)));
    DISCH_THEN(LABEL_TAC "ku") THEN
    LABELS_THEN ["nz"; "lf"; "ku"] (fun ths -> LABEL_TAC "cl"
     (MATCH_MP ar2 (end_itlist CONJ ths))) THEN
    LABELS_THEN ["ff"; "im"; "fc"; "cl"] (fun ths -> LABEL_TAC "eq"
     (MATCH_MP CARD_SUBSET_LE (CONJ (el 0 ths) (CONJ (el 1 ths)
        (REWRITE_RULE[SYM(el 2 ths)] (el 3 ths)))))) THEN
    X_GEN_TAC `a:num->int` THEN DISCH_THEN(LABEL_TAC "da") THEN
    USE_THEN "eq" (MP_TAC o SPEC
      `\e. if e < m - 1 then num_of_int((a:num->int) e rem &n) else 0` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[NUM_OF_INT_REM_BOUND];
      DISCH_THEN(X_CHOOSE_THEN `x:(B->bool)frag->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "fx") STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `?b. curve_cover_class_slopes (k,l) (h:A->B) (v,abv) (fb:C ring,s)
             (dom2,pm2) m (adom,t1,q) n x b /\
            !e. e < m ==> (b e == (a:num->int) e) (mod &n)`
      MP_TAC THENL
       [USE_THEN "f3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `e:num` THEN DISCH_TAC THEN
        USE_THEN "fx" (MP_TAC o BETA_RULE o C AP_THM `e:num`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
        DISCH_THEN(X_CHOOSE_THEN `b:num->int` STRIP_ASSUME_TAC) THEN
        MAP_EVERY EXISTS_TAC [`x:(B->bool)frag->bool`; `b:num->int`] THEN
        ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The addendum by name, and its consequence: if the good classes killed by  *)
(* n are no more than n^(4 genus fb + m - 1), the group of the good classes  *)
(* is n-divisible. For a good class y take a class w0 with n w0 = y (Pic0    *)
(* is divisible), n-slopes b0 of w0 (its n-th power is good) and a class x   *)
(* killed by n with n-slopes congruent to b0: then w0 / x is good and its    *)
(* n-th power is y.                                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TORSION_SLOPES_ONTO = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n a.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\ ~(n = 0) /\
     CARD
      {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
             (dom2,pm2) x /\
           group_pow (curve_pic0 (k,l) h) x n =
           group_id (curve_pic0 (k,l) h)} <=
     n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I +
            m - 1) /\
     (&n:int) divides isum {e | e < m} a
     ==> ?x b.
          x IN group_carrier (curve_pic0 (k,l) h) /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id (curve_pic0 (k,l) h) /\
          curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
           (adom,t1,q) n x b /\
          !e. e < m ==> (b e == a e) (mod &n)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch nz ku da" THEN
  LABELS_THEN ["cov"; "ch"; "nz"; "ku"; "da"] (fun ths -> ACCEPT_TAC
   (MATCH_MP (MATCH_MP (CONJUNCT2(CONJUNCT2
     (MATCH_MP CURVE_COVER_GOOD_TORSION_CARD_GE
       (CONJ (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))))) (el 3 ths))
     (el 4 ths))));;

let CURVE_COVER_GOOD_CLASS_DIVISIBLE_OF_CARD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n y.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\ ~(n = 0) /\
     CARD
      {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
             (dom2,pm2) x /\
           group_pow (curve_pic0 (k,l) h) x n =
           group_id (curve_pic0 (k,l) h)} <=
     n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I +
            m - 1) /\
     curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) y
     ==> ?w. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
               (dom2,pm2) w /\
             group_pow (curve_pic0 (k,l) h) w n = y`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch nz ku gy" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    USE_THEN "gy" (LABEL_TAC "yc" o
      MATCH_MP (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th))) THEN
  LABELS_THEN ["cov"; "ch"; "nz"; "yc"] (fun ths -> MP_TAC
   (MATCH_MP CURVE_COVER_PIC0_DIVISIBLE (end_itlist CONJ ths))) THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:(B->bool)frag->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "wc") (LABEL_TAC "wn"))) THEN
  USE_THEN "cov" (MP_TAC o SPECL [`n:num`; `w0:(B->bool)frag->bool`] o
    MATCH_MP CURVE_COVER_CLASS_SLOPES_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:num->int` (LABEL_TAC "s0")) THEN
  USE_THEN "s0" (LABEL_TAC "d0" o MATCH_MP CURVE_COVER_CLASS_SLOPES_SUM) THEN
  LABELS_THEN ["cov"; "ch"; "nz"; "ku"; "d0"] (fun ths -> MP_TAC
   (MATCH_MP CURVE_COVER_TORSION_SLOPES_ONTO (end_itlist CONJ ths))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(B->bool)frag->bool`
   (X_CHOOSE_THEN `b:num->int`
     (CONJUNCTS_THEN2 (LABEL_TAC "xc") (CONJUNCTS_THEN2 (LABEL_TAC "xn")
       (CONJUNCTS_THEN2 (LABEL_TAC "sx") (LABEL_TAC "cg")))))) THEN
  EXISTS_TAC `group_div (curve_pic0 (k,l) (h:A->B)) w0 x` THEN
  CONJ_TAC THENL
   [LABELS_THEN ["cov"; "nz"; "s0"; "sx"] (fun ths -> REWRITE_TAC
     [MATCH_MP CURVE_COVER_CLASS_SLOPES_DIV_GOOD (end_itlist CONJ ths)]) THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b n:int. (a == b) (mod n) ==> (b == a) (mod n)`) THEN
    USE_THEN "cg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `abelian_group (curve_pic0 (k,l) (h:A->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[group_div; ABELIAN_GROUP_MUL_POW; GROUP_INV;
                 GSYM GROUP_INV_POW; GROUP_INV_ID; GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* THE GLUED SIDE. When n is not 0 in fb, the elements of the glued Pic0     *)
(* killed by n whose pair of Pic0 classes lies in a finite set bs are at     *)
(* most CARD bs * n^(m - 1) (CURVE_GLUED_TORSION_CARD_LE for the residue     *)
(* curve with its m node pairs; the constants of the residue curve are the   *)
(* functions without poles). The specialization of a good class killed by n  *)
(* is killed by n, and the pair of an element killed by n is a pair of       *)
(* classes killed by n.                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GLUED_TORSION_CARD_LE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n bs.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ~(ring_of_num fb n = ring_0 fb) /\ FINITE bs
     ==> FINITE
          {gx | gx IN
               group_carrier
                (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))) /\
               group_pow
                (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))) gx n =
               group_id
                (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))) /\
               curve_glued_to_pic0_pair
                (subfield_generated fb (IMAGE s v),fb) I
                (curve_cover_nodes m (xs,xt)) gx IN bs} /\
         CARD
          {gx | gx IN
               group_carrier
                (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))) /\
               group_pow
                (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))) gx n =
               group_id
                (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))) /\
               curve_glued_to_pic0_pair
                (subfield_generated fb (IMAGE s v),fb) I
                (curve_cover_nodes m (xs,xt)) gx IN bs} <=
         CARD bs * n EXP (m - 1)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov nn bf" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 8 ths; el 9 ths; el 11 ths] THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_COVER_NODES_PLACES th) THEN
    STRIP_ASSUME_TAC
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE th)) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `curve_cover_nodes m ((xs:num->C->bool),(xt:num->C->bool))`; `n:num`;
    `bs:((C->bool)frag->bool)#((C->bool)frag->bool)->bool`]
   CURVE_GLUED_TORSION_CARD_LE) THEN
  USE_THEN "cov" (fun th -> REWRITE_TAC
   [MATCH_MP CURVE_COVER_NODES_CARD th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_CURVE_COVER_NODES; RING_OF_NUM_SUBFIELD_GENERATED;
                  el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`]
   CURVE_RR_GENUS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let CURVE_COVER_SP_TORSION_GLUED = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x /\
     group_pow (curve_pic0 (k,l) h) x n = group_id (curve_pic0 (k,l) h)
     ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
          (curve_cover_nodes m (xs,xt)) x IN
         group_carrier
          (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt))) /\
         group_pow
          (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt)))
          (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) x) n =
         group_id
          (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov gx xn" THEN
  USE_THEN "cov" (fun th -> USE_THEN "gx" (fun gx ->
    REWRITE_TAC
     [MATCH_MP (MATCH_MP CURVE_COVER_SP_IN_GLUED_PIC0 th) gx;
      GSYM(MATCH_MP (SPECL [`x:(B->bool)frag->bool`; `n:num`]
        (MATCH_MP CURVE_COVER_SP_POW th)) gx)])) THEN
  USE_THEN "xn" SUBST1_TAC THEN
  USE_THEN "cov" (ACCEPT_TAC o MATCH_MP CURVE_COVER_SP_ID));;

let CURVE_COVER_GLUED_PAIR_TORSION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n gx.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     gx IN group_carrier
           (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
             (curve_cover_nodes m (xs,xt))) /\
     group_pow
      (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
        (curve_cover_nodes m (xs,xt))) gx n =
     group_id
      (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
        (curve_cover_nodes m (xs,xt)))
     ==> curve_glued_to_pic0_pair (subfield_generated fb (IMAGE s v),fb) I
          (curve_cover_nodes m (xs,xt)) gx IN
         {x | x IN group_carrier
                    (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
              group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                        x n =
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)}
         CROSS
         {x | x IN group_carrier
                    (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
              group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                        x n =
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)}`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov gc gn" THEN
  MATCH_MP_TAC CURVE_GLUED_TO_PIC0_PAIR_TORSION THEN
  ASM_REWRITE_TAC[FINITE_CURVE_COVER_NODES] THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    REWRITE_TAC[el 8 ths; el 11 ths;
                CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)]));;

(* ========================================================================= *)
(* 4. THE COUNT LEMMA.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let ring_char k = 0, n not 0 in fb, and bs a finite set of at most        *)
(* n^(4 genus fb) pairs of classes of Pic0 of fb that holds the pair of the  *)
(* specialization of every good class killed by n. Then: the good classes    *)
(* killed by n, and the elements of the glued Pic0 killed by n with pair in  *)
(* bs, both number n^(4 genus fb + m - 1); the specialization maps the       *)
(* first onto the second; the n-slopes of the classes killed by n fill the   *)
(* families of sum divisible by n; and the group of the good classes is      *)
(* n-divisible. Proof: the specialization is one to one on the good classes  *)
(* killed by n (CURVE_COVER_SP_TORSION_INJECTIVE), into a set of at most     *)
(* CARD bs * n^(m - 1) elements, and there are at least n^(4 genus fb + m    *)
(* - 1) of them.                                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_COUNT_LEMMA = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n bs.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     ~(ring_of_num fb n = ring_0 fb) /\
     FINITE bs /\
     CARD bs <=
     n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I) /\
     (!x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id (curve_pic0 (k,l) h)
          ==> curve_glued_to_pic0_pair (subfield_generated fb (IMAGE s v),fb) I
               (curve_cover_nodes m (xs,xt))
               (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                 (curve_cover_nodes m (xs,xt)) x) IN bs)
     ==> {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) x /\
              group_pow (curve_pic0 (k,l) h) x n =
              group_id (curve_pic0 (k,l) h)} HAS_SIZE
         n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I +
                m - 1) /\
         {gx | gx IN
              group_carrier
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) /\
              group_pow
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) gx n =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) /\
              curve_glued_to_pic0_pair
               (subfield_generated fb (IMAGE s v),fb) I
               (curve_cover_nodes m (xs,xt)) gx IN bs} HAS_SIZE
         n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I +
                m - 1) /\
         (!gx. gx IN group_carrier
                    (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt))) /\
              group_pow
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) gx n =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) /\
              curve_glued_to_pic0_pair (subfield_generated fb (IMAGE s v),fb) I
               (curve_cover_nodes m (xs,xt)) gx IN bs
              ==> ?x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                        (dom2,pm2) x /\
                      group_pow (curve_pic0 (k,l) h) x n =
                      group_id (curve_pic0 (k,l) h) /\
                      curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) x = gx) /\
         (!a. (&n:int) divides isum {e | e < m} a
              ==> ?x b.
               x IN group_carrier (curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h) /\
               curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
                (adom,t1,q) n x b /\
               !e. e < m ==> (b e == a e) (mod &n)) /\
         (!y. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) y
              ==> ?w. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                        (dom2,pm2) w /\
                      group_pow (curve_pic0 (k,l) h) w n = y)`,
  let ar3 = prove
   (`!n a b c gx. gx <= c * n EXP b /\ c <= n EXP a ==> gx <= n EXP (a + b)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `c * n EXP b` THEN
    ASM_REWRITE_TAC[EXP_ADD; LE_MULT_RCANCEL]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch nn bf bc bp" THEN
  SUBGOAL_THEN `~(n = 0)` (LABEL_TAC "nz") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "nn" MP_TAC THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  LABELS_THEN ["cov"; "ch"; "nz"] (fun ths -> MP_TAC
   (MATCH_MP CURVE_COVER_GOOD_TORSION_CARD_GE (end_itlist CONJ ths))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kf")
   (CONJUNCTS_THEN2 (LABEL_TAC "kl") (LABEL_TAC "ad"))) THEN
  LABELS_THEN ["cov"; "nn"; "bf"] (fun ths -> MP_TAC
   (MATCH_MP CURVE_COVER_GLUED_TORSION_CARD_LE (end_itlist CONJ ths))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gf") (LABEL_TAC "gl")) THEN
  LABELS_THEN ["cov"; "nn"] (fun ths -> LABEL_TAC "inj"
   (MATCH_MP CURVE_COVER_SP_TORSION_INJECTIVE (end_itlist CONJ ths))) THEN

  SUBGOAL_THEN
   `IMAGE (curve_cover_sp (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)))
     {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
            (dom2,pm2) x /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id (curve_pic0 (k,l) h)} SUBSET
    {gx | gx IN
         group_carrier
          (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt))) /\
         group_pow
          (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt))) gx n =
         group_id
          (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt))) /\
         curve_glued_to_pic0_pair
          (subfield_generated fb (IMAGE s v),fb) I
          (curve_cover_nodes m (xs,xt)) gx IN bs}`
  (LABEL_TAC "is") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_THEN(fun th ->
      USE_THEN "cov" (fun c -> REWRITE_TAC
       [MATCH_MP CURVE_COVER_SP_TORSION_GLUED (CONJ c th)]) THEN
      USE_THEN "bp" (fun b -> ACCEPT_TAC(MATCH_MP b th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD
    (IMAGE (curve_cover_sp (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
             (curve_cover_nodes m (xs,xt)))
      {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
             (dom2,pm2) x /\
           group_pow (curve_pic0 (k,l) h) x n =
           group_id (curve_pic0 (k,l) h)}) =
    CARD
     {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
            (dom2,pm2) x /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id (curve_pic0 (k,l) h)}`
  (LABEL_TAC "ic") THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "kf" ACCEPT_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  LABELS_THEN ["is"; "gf"] (fun ths -> MP_TAC
   (MATCH_MP CARD_SUBSET (end_itlist CONJ ths))) THEN
  USE_THEN "ic" SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "kg") THEN
  LABELS_THEN ["gl"; "bc"] (fun ths -> LABEL_TAC "gu"
   (MATCH_MP ar3 (end_itlist CONJ ths))) THEN
  LABELS_THEN ["kl"; "kg"; "gu"] (fun ths ->
    LABEL_TAC "ke" (MATCH_MP (ARITH_RULE
     `e <= k /\ k <= gx /\ gx <= e ==> k = e`) (end_itlist CONJ ths)) THEN
    LABEL_TAC "gx" (MATCH_MP (ARITH_RULE
     `e <= k /\ k <= gx /\ gx <= e ==> gx = e`) (end_itlist CONJ ths))) THEN
  USE_THEN "ke" (LABEL_TAC "ku" o
    MATCH_MP (ARITH_RULE `k = e ==> k <= e`)) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
     [USE_THEN "kf" ACCEPT_TAC; USE_THEN "ke" ACCEPT_TAC];
    REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
     [USE_THEN "gf" ACCEPT_TAC; USE_THEN "gx" ACCEPT_TAC];
    LABELS_THEN ["gf"; "is"; "gx"; "ke"; "ic"] (fun ths -> LABEL_TAC "ie"
     (MATCH_MP CARD_SUBSET_LE (CONJ (el 0 ths) (CONJ (el 1 ths)
       (MATCH_MP (ARITH_RULE `gx = e /\ k = e /\ i = k ==> gx <= i`)
         (CONJ (el 2 ths) (CONJ (el 3 ths) (el 4 ths)))))))) THEN
    X_GEN_TAC
     `gx:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)->bool` THEN
    DISCH_THEN(fun hy ->
      USE_THEN "ie" (MP_TAC o SPEC
       `gx:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)->bool` o
       GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; hy]) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(B->bool)frag->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:(B->bool)frag->bool` THEN ASM_REWRITE_TAC[];
    USE_THEN "ad" MATCH_MP_TAC THEN USE_THEN "ku" ACCEPT_TAC;
    X_GEN_TAC `y:(B->bool)frag->bool` THEN DISCH_THEN(fun gy ->
      LABELS_THEN ["cov"; "ch"; "nz"; "ku"] (fun ths -> ACCEPT_TAC
       (MATCH_MP CURVE_COVER_GOOD_CLASS_DIVISIBLE_OF_CARD
         (itlist CONJ ths gy))))]);;

(* ========================================================================= *)
(* 5. THE LIFTING OF TORSION.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* THE HYPOTHESES of this section: a covering with ring_char k = 0, n not 0  *)
(* in the residue field fb, and at most n^(2 genus fb) classes of Pic0 of    *)
(* the residue curve killed by n. The count lemma applies to the set bs of   *)
(* the pairs of classes killed by n (at most n^(4 genus fb) pairs; the pair  *)
(* of an element of the glued Pic0 killed by n lies in it). So: every        *)
(* element of the glued Pic0 killed by n is the specialization of a good     *)
(* class killed by n; the good classes killed by n and the elements of the   *)
(* glued Pic0 killed by n both number n^(4 genus fb + m - 1); the n-slopes   *)
(* of the classes killed by n fill the families of sum divisible by n; the   *)
(* group of the good classes is n-divisible.                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TORSION_COUNT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     ~(ring_of_num fb n = ring_0 fb) /\
     FINITE
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} /\
     CARD
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} <=
     n EXP (2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I)
     ==> (!gx. gx IN group_carrier
                    (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt))) /\
              group_pow
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) gx n =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)))
              ==> ?x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                        (dom2,pm2) x /\
                      group_pow (curve_pic0 (k,l) h) x n =
                      group_id (curve_pic0 (k,l) h) /\
                      curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) x = gx) /\
         {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) x /\
              group_pow (curve_pic0 (k,l) h) x n =
              group_id (curve_pic0 (k,l) h)} HAS_SIZE
         n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I +
                m - 1) /\
         {gx | gx IN
              group_carrier
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) /\
              group_pow
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) gx n =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)))} HAS_SIZE
         n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I +
                m - 1) /\
         (!a. (&n:int) divides isum {e | e < m} a
              ==> ?x b.
               x IN group_carrier (curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h) /\
               curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
                (adom,t1,q) n x b /\
               !e. e < m ==> (b e == a e) (mod &n)) /\
         (!y. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) y
              ==> ?w. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                        (dom2,pm2) w /\
                      group_pow (curve_pic0 (k,l) h) w n = y)`,
  let ar4 = prove
   (`!c n gx. c <= n EXP (2 * gx) ==> c * c <= n EXP (4 * gx)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `4 * gx = 2 * gx + 2 * gx` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_ADD] THEN MATCH_MP_TAC LE_MULT2 THEN
    ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch nn jf jc" THEN
  USE_THEN "cov" (LABEL_TAC "pt" o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_GLUED_PAIR_TORSION)) THEN
  USE_THEN "cov" (fun th -> MP_TAC(SPECL
   [`n:num`;
    `{x | x IN group_carrier
                (curve_pic0
                  (subfield_generated fb (IMAGE (s:A->C) v),fb) I) /\
          group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                    x n =
          group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)}
     CROSS
     {x | x IN group_carrier
                (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
          group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                    x n =
          group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)}`]
   (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_COUNT_LEMMA) th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_CROSS THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[CARD_CROSS] THEN MATCH_MP_TAC ar4 THEN
      USE_THEN "jc" ACCEPT_TAC;
      X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_THEN(fun th ->
        USE_THEN "cov" (fun c -> ACCEPT_TAC
         (MATCH_MP CURVE_COVER_GLUED_PAIR_TORSION (CONJ c
           (MATCH_MP CURVE_COVER_SP_TORSION_GLUED (CONJ c th))))))];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
   (LABEL_TAC "c2") (CONJUNCTS_THEN2 (LABEL_TAC "c3")
     (CONJUNCTS_THEN2 (LABEL_TAC "c4") (LABEL_TAC "c5"))))) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC
     `gx:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)->bool` THEN
    DISCH_THEN(fun th -> USE_THEN "c3" MATCH_MP_TAC THEN
      REWRITE_TAC[th] THEN USE_THEN "pt" MATCH_MP_TAC THEN
      REWRITE_TAC[th]);
    USE_THEN "c1" ACCEPT_TAC;
    USE_THEN "pt" (fun p -> USE_THEN "c2" (fun c -> ACCEPT_TAC
     (REWRITE_RULE
       [GEN `gx:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)->bool`
         (MATCH_MP (TAUT `(a /\ b ==> c) ==> (a /\ b /\ c <=> a /\ b)`)
           (SPECL
             [`n:num`;
              `gx:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)->bool`]
             p))] c)));
    USE_THEN "c4" ACCEPT_TAC;
    USE_THEN "c5" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The specialization is an isomorphism of the group of the good classes     *)
(* killed by n onto the group of the elements of the glued Pic0 killed by    *)
(* n: a monomorphism by CURVE_COVER_SP_TORSION_MONOMORPHISM, onto by the     *)
(* lifting.                                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_TORSION_ISOMORPHISM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     ~(ring_of_num fb n = ring_0 fb) /\
     FINITE
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} /\
     CARD
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} <=
     n EXP (2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I)
     ==> group_isomorphism
          (subgroup_generated (curve_pic0 (k,l) h)
            {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2) x /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)},
           subgroup_generated
            (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)))
            {gx | gx IN
                 group_carrier
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt))) /\
                 group_pow
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt))) gx n =
                 group_id
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))})
          (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    LABEL_TAC "li" (CONJUNCT1(MATCH_MP CURVE_COVER_TORSION_COUNT th)) THEN
    MP_TAC th) THEN
  INTRO_TAC "cov ch nn jf jc" THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "ks" (SPEC `n:num`
     (MATCH_MP CURVE_COVER_GOOD_TORSION_SUBGROUP th)) THEN
    ASSUME_TAC(el 8 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th))) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `curve_cover_nodes m ((xs:num->C->bool),(xt:num->C->bool))`]
   ABELIAN_CURVE_GLUED_PIC0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "gs" o SPEC `n:num` o
    MATCH_MP SUBGROUP_OF_LOWER_ORDER_ALT) THEN
  LABELS_THEN ["cov"; "nn"] (fun ths -> MP_TAC
   (MATCH_MP CURVE_COVER_SP_TORSION_MONOMORPHISM (end_itlist CONJ ths))) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; group_monomorphism] THEN
  USE_THEN "ks" (fun th -> REWRITE_TAC
   [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  USE_THEN "gs" (fun th -> REWRITE_TAC
   [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "inj")) THEN
  SUBGOAL_THEN
   `IMAGE (curve_cover_sp (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)))
     {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
            (dom2,pm2) x /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id (curve_pic0 (k,l) h)} =
    {gx | gx IN
         group_carrier
          (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt))) /\
         group_pow
          (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt))) gx n =
         group_id
          (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt)))}`
  (LABEL_TAC "ie") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_THEN(fun th ->
        USE_THEN "cov" (fun c -> ACCEPT_TAC
         (MATCH_MP CURVE_COVER_SP_TORSION_GLUED (CONJ c th))));
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC
       `gx:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)->bool` THEN
      DISCH_THEN(fun th -> USE_THEN "li" (fun li ->
        MP_TAC(MATCH_MP li th))) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:(B->bool)frag->bool` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
  USE_THEN "ks" (fun th -> REWRITE_TAC
   [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* THE KERNEL OF THE SPECIALIZATION IS UNIQUELY n-DIVISIBLE. Let z be a      *)
(* good class with trivial specialization. Existence: z = n w with w good    *)
(* (the good classes are n-divisible); the specialization of w is killed by  *)
(* n, so it is the specialization of a good class x killed by n; y = w / x   *)
(* is good, has trivial specialization and n y = z. Uniqueness: for two      *)
(* such classes y, y' the class y / y' is good, killed by n and has trivial  *)
(* specialization, so it is trivial (CURVE_COVER_SP_TORSION).                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_KERNEL_UNIQUELY_DIVISIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     ~(ring_of_num fb n = ring_0 fb) /\
     FINITE
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} /\
     CARD
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} <=
     n EXP (2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I)
     ==> (!z. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) z /\
              curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               (curve_cover_nodes m (xs,xt)) z =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)))
              ==> ?!y.
                   curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) y /\
                   curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) y =
                   group_id
                    (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt))) /\
                   group_pow (curve_pic0 (k,l) h) y n = z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_TORSION_COUNT th) in
    LABEL_TAC "li" (el 0 c) THEN LABEL_TAC "dv" (el 4 c) THEN MP_TAC th) THEN
  INTRO_TAC "cov ch nn jf jc" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "gp" (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th) THEN
    LABEL_TAC "gd" (MATCH_MP CURVE_COVER_GOOD_CLASS_DIV th) THEN
    LABEL_TAC "sd" (MATCH_MP CURVE_COVER_SP_DIV th) THEN
    LABEL_TAC "sg" (MATCH_MP CURVE_COVER_SP_IN_GLUED_PIC0 th) THEN
    LABEL_TAC "sw" (MATCH_MP CURVE_COVER_SP_POW th)) THEN
  SUBGOAL_THEN `abelian_group (curve_pic0 (k,l) (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:(B->bool)frag->bool` THEN INTRO_TAC "gz sz" THEN
  USE_THEN "gp" (fun th -> USE_THEN "gz" (LABEL_TAC "zc" o MATCH_MP th)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [USE_THEN "dv" (fun th -> USE_THEN "gz" (MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(B->bool)frag->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "gw") (LABEL_TAC "wn"))) THEN
    USE_THEN "gp" (fun th -> USE_THEN "gw" (LABEL_TAC "wc" o MATCH_MP th)) THEN
    USE_THEN "sg" (fun th -> USE_THEN "gw" (LABEL_TAC "sc" o MATCH_MP th)) THEN
    USE_THEN "li" (MP_TAC o SPEC
     `curve_cover_sp (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt))
       (w:(B->bool)frag->bool)`) THEN
    ANTS_TAC THENL
     [USE_THEN "sc" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "sw" (fun th -> USE_THEN "gw" (fun gx -> REWRITE_TAC
       [GSYM(MATCH_MP (SPECL [`w:(B->bool)frag->bool`; `n:num`] th) gx)])) THEN
      USE_THEN "wn" SUBST1_TAC THEN USE_THEN "sz" ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(B->bool)frag->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "gx") (CONJUNCTS_THEN2 (LABEL_TAC "xn")
       (LABEL_TAC "sx")))) THEN
    USE_THEN "gp" (fun th -> USE_THEN "gx" (LABEL_TAC "xc" o MATCH_MP th)) THEN
    EXISTS_TAC `group_div (curve_pic0 (k,l) (h:A->B)) w x` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "gd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      LABELS_THEN ["sd"; "gw"; "gx"] (fun ths -> REWRITE_TAC
       [MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))]) THEN
      USE_THEN "sx" SUBST1_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
      USE_THEN "sc" ACCEPT_TAC;
      ASM_SIMP_TAC[group_div; ABELIAN_GROUP_MUL_POW; GROUP_INV;
                   GSYM GROUP_INV_POW; GROUP_INV_ID; GROUP_MUL_RID]];
    ALL_TAC] THEN

  MAP_EVERY X_GEN_TAC
   [`y:(B->bool)frag->bool`; `y':(B->bool)frag->bool`] THEN
  INTRO_TAC "(gy sy yn) (gy2 sy2 yn2)" THEN
  USE_THEN "gp" (fun th ->
    USE_THEN "gy" (LABEL_TAC "yc" o MATCH_MP th) THEN
    USE_THEN "gy2" (LABEL_TAC "yc2" o MATCH_MP th)) THEN
  SUBGOAL_THEN
   `group_div (curve_pic0 (k,l) (h:A->B)) y y' =
    group_id (curve_pic0 (k,l) h)`
  MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[GROUP_DIV_EQ_ID]] THEN
  USE_THEN "cov" (fun th -> MATCH_MP_TAC(SPECL
   [`group_div (curve_pic0 (k,l) (h:A->B)) y y'`; `n:num`]
   (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_SP_TORSION) th))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "nn" ACCEPT_TAC;
    ASM_SIMP_TAC[group_div; ABELIAN_GROUP_MUL_POW; GROUP_INV;
                 GSYM GROUP_INV_POW; GROUP_MUL_RINV];
    LABELS_THEN ["sd"; "gy"; "gy2"] (fun ths -> REWRITE_TAC
     [MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))]) THEN
    USE_THEN "sy" SUBST1_TAC THEN USE_THEN "sy2" SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN REWRITE_TAC[GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* THE LIFTING OF TORSION, all statements together: from the count of the    *)
(* classes of the residue curve killed by n alone.                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TORSION_OF_COUNT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     ~(ring_of_num fb n = ring_0 fb) /\
     FINITE
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} /\
     CARD
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} <=
     n EXP (2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I)
     ==> (!gx. gx IN group_carrier
                    (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt))) /\
              group_pow
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) gx n =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)))
              ==> ?x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                        (dom2,pm2) x /\
                      group_pow (curve_pic0 (k,l) h) x n =
                      group_id (curve_pic0 (k,l) h) /\
                      curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) x = gx) /\
         {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) x /\
              group_pow (curve_pic0 (k,l) h) x n =
              group_id (curve_pic0 (k,l) h)} HAS_SIZE
         n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I +
                m - 1) /\
         {gx | gx IN
              group_carrier
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) /\
              group_pow
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) gx n =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)))} HAS_SIZE
         n EXP (4 * curve_genus (subfield_generated fb (IMAGE s v),fb) I +
                m - 1) /\
         group_isomorphism
          (subgroup_generated (curve_pic0 (k,l) h)
            {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2) x /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)},
           subgroup_generated
            (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)))
            {gx | gx IN
                 group_carrier
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt))) /\
                 group_pow
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt))) gx n =
                 group_id
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))})
          (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))) /\
         (!a. (&n:int) divides isum {e | e < m} a
              ==> ?x b.
               x IN group_carrier (curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h) /\
               curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
                (adom,t1,q) n x b /\
               !e. e < m ==> (b e == a e) (mod &n)) /\
         (!y. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) y
              ==> ?w. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                        (dom2,pm2) w /\
                      group_pow (curve_pic0 (k,l) h) w n = y) /\
         (!z. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) z /\
              curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               (curve_cover_nodes m (xs,xt)) z =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)))
              ==> ?!y.
                   curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) y /\
                   curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) y =
                   group_id
                    (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt))) /\
                   group_pow (curve_pic0 (k,l) h) y n = z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_TORSION_COUNT th) in
    ACCEPT_TAC(end_itlist CONJ
     [el 0 c; el 1 c; el 2 c;
      MATCH_MP CURVE_COVER_SP_TORSION_ISOMORPHISM th;
      el 3 c; el 4 c;
      MATCH_MP CURVE_COVER_SP_KERNEL_UNIQUELY_DIVISIBLE th])));;

(* ------------------------------------------------------------------------- *)
(* RESIDUE GENUS 0. When the residue curve has genus 0 its Pic0 is trivial   *)
(* (CURVE_PIC0_TRIVIAL_GENUS_ZERO), so the count of this section holds, and  *)
(* with it all its consequences; the exponent is m - 1.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TORSION_GENUS_ZERO = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     ~(ring_of_num fb n = ring_0 fb) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0
     ==> (!gx. gx IN group_carrier
                    (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt))) /\
              group_pow
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) gx n =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)))
              ==> ?x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                        (dom2,pm2) x /\
                      group_pow (curve_pic0 (k,l) h) x n =
                      group_id (curve_pic0 (k,l) h) /\
                      curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) x = gx) /\
         {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) x /\
              group_pow (curve_pic0 (k,l) h) x n =
              group_id (curve_pic0 (k,l) h)} HAS_SIZE
         n EXP (m - 1) /\
         {gx | gx IN
              group_carrier
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) /\
              group_pow
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))) gx n =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)))} HAS_SIZE
         n EXP (m - 1) /\
         group_isomorphism
          (subgroup_generated (curve_pic0 (k,l) h)
            {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2) x /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)},
           subgroup_generated
            (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)))
            {gx | gx IN
                 group_carrier
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt))) /\
                 group_pow
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt))) gx n =
                 group_id
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))})
          (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))) /\
         (!a. (&n:int) divides isum {e | e < m} a
              ==> ?x b.
               x IN group_carrier (curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h) /\
               curve_cover_class_slopes (k,l) h (v,abv) (fb,s) (dom2,pm2) m
                (adom,t1,q) n x b /\
               !e. e < m ==> (b e == a e) (mod &n)) /\
         (!y. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) y
              ==> ?w. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                        (dom2,pm2) w /\
                      group_pow (curve_pic0 (k,l) h) w n = y) /\
         (!z. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) z /\
              curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               (curve_cover_nodes m (xs,xt)) z =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)))
              ==> ?!y.
                   curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) y /\
                   curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) y =
                   group_id
                    (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt))) /\
                   group_pow (curve_pic0 (k,l) h) y n = z)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch nn g0" THEN
  SUBGOAL_THEN
   `FINITE
     {x | x IN group_carrier
                (curve_pic0
                  (subfield_generated fb (IMAGE (s:A->C) v),fb) I) /\
          group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                    x n =
          group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} /\
    CARD
     {x | x IN group_carrier
                (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
          group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                    x n =
          group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} <=
    n EXP (2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I)`
  (fun jb -> LABELS_THEN ["cov"; "ch"; "nn"] (fun ths -> MP_TAC
    (MATCH_MP CURVE_COVER_TORSION_OF_COUNT (itlist CONJ ths jb)))) THENL
   [ALL_TAC; ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]] THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 8 ths; el 9 ths] THEN
    STRIP_ASSUME_TAC
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE th)) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`]
   CURVE_PIC0_TRIVIAL_GENUS_ZERO) THEN
  ASM_REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier
               (curve_pic0
                 (subfield_generated fb (IMAGE (s:A->C) v),fb) I) /\
         group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                   x n =
         group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} =
    {group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    GEN_TAC THEN EQ_TAC THENL
     [SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_POW_ID]];
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING; MULT_CLAUSES; EXP; LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_lift_saved_interface;;
type_invention_error := mg_cover_lift_saved_tie;;
