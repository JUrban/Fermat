(* ========================================================================= *)
(* The curve with transcendental j over K(j), K algebraically closed and M   *)
(* invertible in K: an embedding of the q-expansion function field of        *)
(* Gamma_1(M) over K into an algebraic closure of K(j) that sends j to the   *)
(* j-invariant of the curve and is fixed by every automorphism carrying a    *)
(* chosen point P0 of exact order M to P0 or to -P0.                         *)
(*                                                                           *)
(* The function field lies in the Laurent series over K, and an algebraic    *)
(* closure of the Laurent series field contains both the Tate curve and the  *)
(* given curve; they have the same j, so a change of variables carries the   *)
(* Tate point of order M to a point of the given curve whose x-coordinate    *)
(* is a rational expression in elements of the function field: that is P0.   *)
(* An automorphism that fixes the embedding fixes this x-coordinate, hence   *)
(* carries P0 to P0 or -P0. The converse is a count: the conjugates of the   *)
(* embedding are at most the degree of the function field over K(j), which   *)
(* is at most the index of Gamma_1(M).{+-1}, and the classes {P,-P} of the   *)
(* points of order M, on which the Galois group is transitive, are at least  *)
(* as many as the cosets of that group.                                      *)
(*                                                                           *)
(* Numeral priorities: complex, real, num, int from the top, pinned after    *)
(* the needs lines; the interface is restored at the end.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 12 theorems of this file are kept.   *)

type_invention_error := false;;
needs "FLT/mg_mod_transitive.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tateslots.ml";;
type_invention_error := false;;
needs "FLT/xhdrdiamondfrob.ml";;
type_invention_error := false;;
needs "FLT/mg_dia_field_x0.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_g0ptrace.ml";;
type_invention_error := false;;
needs "FLT/jonefinite_alg.ml";;
type_invention_error := false;;
needs "FLT/jonefinite.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_joins.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ffk_deg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_bc.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/powserspansat.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_alg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_red.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_finrank.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/curveintmodel.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/freebasischarpoly_state.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/dvrclosure.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationsuptop.ml";;
type_invention_error := false;;
needs "FLT/valuationroots_state.ml";;
type_invention_error := false;;
needs "FLT/dvrcharpolyslope.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jinvadjoin.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_index.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_zcyclo.ml";;
type_invention_error := false;;
needs "FLT/mf_ellcurve.ml";;
type_invention_error := false;;
needs "FLT/mf_ecgroup.ml";;
type_invention_error := false;;
needs "FLT/mf_ecclass.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_fricke.ml";;
type_invention_error := false;;
needs "FLT/mf_wpqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_levelnstruct.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorsqn.ml";;
type_invention_error := false;;
needs "FLT/mf_heckemodp.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgred.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgeigen.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeintegral.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorsmod.ml";;
type_invention_error := false;;
needs "FLT/mf_wpgamma1.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_tate_fourier.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_tate_weber.ml";;

let mg_mod_embed_saved_interface = !the_interface;;
let mg_mod_embed_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The image of a set under a map f that factors through a map into a finite *)
(* set t is finite with at most CARD t elements; and for two maps p, q on a  *)
(* set, q constant on the fibres of p and onto a finite set t with at least  *)
(* as many elements as the image of p, the map p is constant on the fibres   *)
(* of q.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CARD_IMAGE_FACTOR_LE = prove
 (`!(f:A->B) (h:A->C) s t.
        FINITE t /\ IMAGE h s SUBSET t /\
        (!x y. x IN s /\ y IN s /\ h x = h y ==> f x = f y)
        ==> FINITE(IMAGE f s) /\ CARD(IMAGE f s) <= CARD t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fac"))) THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) s =
    IMAGE (\c. f(@x. x IN s /\ (h:A->C) x = c)) (IMAGE h s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = f' x) ==> IMAGE f s = IMAGE f' s`) THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(@x. x IN s /\ (h:A->C) x = h z) IN s /\
      h (@x. x IN s /\ (h:A->C) x = h z) = h (z:A)`
    STRIP_ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
      USE_THEN "fac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (h:A->C) s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  TRANS_TAC LE_TRANS `CARD(IMAGE (h:A->C) s)` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE; CARD_SUBSET]);;

let CARD_LE_FIBRES_CONSTANT = prove
 (`!(p:A->B) (q:A->C) s t.
        FINITE(IMAGE p s) /\ FINITE t /\ CARD(IMAGE p s) <= CARD t /\
        (!y. y IN t ==> ?x. x IN s /\ q x = y) /\
        (!x x'. x IN s /\ x' IN s /\ p x = p x' ==> q x = q x')
        ==> !x x'. x IN s /\ x' IN s /\ q x = q x' ==> p x = p x'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "onto")
     (LABEL_TAC "fac"))))) THEN
  ABBREV_TAC `r = \z:B. (q:A->C)(@x. x IN s /\ (p:A->B) x = z)` THEN
  SUBGOAL_THEN `!x:A. x IN s ==> (r:B->C)((p:A->B) x) = (q:A->C) x`
   (LABEL_TAC "rp") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN EXPAND_TAC "r" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(@x. x IN s /\ (p:A->B) x = p z) IN s /\
      p (@x. x IN s /\ (p:A->B) x = p z) = p (z:A)`
    STRIP_ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
      USE_THEN "fac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN IMAGE (p:A->B) s /\ v IN IMAGE p s /\ (r:B->C) u = r v
          ==> u = v`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM CARD_IMAGE_EQ_INJ] THEN
    MATCH_MP_TAC(ARITH_RULE `a <= b /\ b <= a ==> a:num = b`) THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE] THEN
    TRANS_TAC LE_TRANS `CARD(t:C->bool)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    USE_THEN "onto" (MP_TAC o SPEC `y:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(p:A->B) z` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    DISCH_THEN(LABEL_TAC "inj") THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `x':A`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* The group Gamma_1(M).{+-1}, and a bound for the number of its cosets in   *)
(* SL2(Z): in an abelian group whose M-torsion has a basis p, q, the bottom  *)
(* row (c,d) of a matrix gives the element c p + d q of order M, and two     *)
(* matrices whose elements agree up to sign have the same coset. So the      *)
(* cosets are at most as many as the classes {x,-x} of elements of order M.  *)
(* ------------------------------------------------------------------------- *)

let MGEM_GAMMA1_SIGN_SUBGROUP = prove
 (`!M.
  {m | m IN congruence_subgroup_1 M \/ mat2_neg m IN congruence_subgroup_1 M}
      subgroup_of modular_group`,
  GEN_TAC THEN MP_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_1) THEN
  REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET; IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MAT2_NEG_IN_SL2Z];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:mat2` THEN DISCH_THEN DISJ_CASES_TAC THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[];
      DISJ2_TAC THEN
      SUBGOAL_THEN `mat2_neg(mat2_adj x) = mat2_adj(mat2_neg x)`
      SUBST1_TAC THENL
       [SPEC_TAC(`x:mat2`,`x:mat2`) THEN
        REWRITE_TAC[FORALL_MAT2; mat2_adj; mat2_neg];
        ASM_SIMP_TAC[]]];
    MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC DISJ_CASES_TAC) THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[GSYM MAT2_NEG_MUL_RIGHT] THEN
      ASM_SIMP_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[GSYM MAT2_NEG_MUL_LEFT] THEN
      ASM_SIMP_TAC[];
      DISJ1_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul integer_ring x y =
           ring_matrix_mul integer_ring (mat2_neg x) (mat2_neg y)`
      SUBST1_TAC THENL
       [REWRITE_TAC[MAT2_NEG_MUL_LEFT; MAT2_NEG_MUL_RIGHT; MAT2_NEG_NEG];
        ASM_SIMP_TAC[]]]]);;

let MGEM_COSETS_LE = prove
 (`!(G:A group) p q M.
      abelian_group G /\ p IN group_carrier G /\ q IN group_carrier G /\
      ~(M = 0) /\
      group_pow G p M = group_id G /\ group_pow G q M = group_id G /\
      (!a b. group_mul G (group_zpow G p a) (group_zpow G q b) = group_id G
             ==> (&M:int) divides a /\ (&M:int) divides b) /\
      FINITE {x | x IN group_carrier G /\ group_pow G x M = group_id G} /\
      CARD {x | x IN group_carrier G /\ group_pow G x M = group_id G} =
      M EXP 2
      ==> FINITE
           (IMAGE (\x. {x,group_inv G x})
                  {x | x IN group_carrier G /\
                       group_element_order G x = M}) /\
          CARD
              (group_cosets modular_group
               {m | m IN congruence_subgroup_1 M \/
                mat2_neg m IN congruence_subgroup_1 M}) <=
          CARD (IMAGE (\x. {x,group_inv G x})
                      {x | x IN group_carrier G /\
                           group_element_order G x = M})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `p:A`; `q:A`; `M:num`]
    ABELIAN_GROUP_TORSION_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ceq") (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`G:A group`; `p:A`; `q:A`]
    ABELIAN_GROUP_ZPOW_COMBINATIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cpow"))) THEN
  ABBREV_TAC
   `t = IMAGE (\x:A. {x,group_inv G x})
              {x | x IN group_carrier G /\ group_element_order G x = M}` THEN
  SUBGOAL_THEN `FINITE(t:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
     `{x:A | x IN group_carrier G /\ group_pow G x M = group_id G}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the element of a matrix has order M *)
  SUBGOAL_THEN
   `!a b c d:int.
        a * d - b * c = &1
        ==> group_element_order G
             (group_mul G (group_zpow G (p:A) c) (group_zpow G q d)) = M`
   (LABEL_TAC "ptord") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "cin" (fun th -> SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE; th]) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[GSYM GROUP_NPOW] THEN
    USE_THEN "cpow" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `group_id G:A =
      group_mul G (group_zpow G p (&0)) (group_zpow G q (&0))`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
    USE_THEN "ceq" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[num_divides] THEN
    UNDISCH_TAC `a * d - b * c:int = &1` THEN
    SPEC_TAC(`&n:int`,`n:int`) THEN SPEC_TAC(`&M:int`,`k:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[group_cosets; SIMPLE_IMAGE] THEN
  MP_TAC(ISPECL
   [`\m:mat2. right_coset modular_group
               {m | m IN congruence_subgroup_1 M \/
                mat2_neg m IN congruence_subgroup_1 M} m`;
    `\m:mat2. {group_mul G (group_zpow G (p:A) (m$2$1))
                           (group_zpow G q (m$2$2)),
               group_inv G
                (group_mul G (group_zpow G p (m$2$1))
                             (group_zpow G q (m$2$2)))}`;
    `group_carrier modular_group`; `t:(A->bool)->bool`] CARD_IMAGE_FACTOR_LE)
    THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_MAT2; IN_MODULAR_GROUP_MAT2;
                RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC
     `group_mul G (group_zpow G (p:A) c) (group_zpow G q d)` THEN
    USE_THEN "cin" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ptord" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `a':int`; `b':int`; `c':int`;
    `d':int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o MATCH_MP (SET_RULE
     `{x:A,y} = {z,w} ==> z = x \/ z = y`)))) THEN
  SUBGOAL_THEN
   `group_inv G
     (group_mul G (group_zpow G (p:A) c) (group_zpow G q d)) =
    group_mul G (group_zpow G p (c * -- &1)) (group_zpow G q (d * -- &1))`
  SUBST1_TAC THENL
   [USE_THEN "cpow" (fun th -> REWRITE_TAC[GSYM th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ZPOW_MINUS1 THEN
    USE_THEN "cin" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "ceq" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPEC `M:num` MGEM_GAMMA1_SIGN_SUBGROUP) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SL2Z_COSET_EQ; IN_MODULAR_GROUP_MAT2; IN_ELIM_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC THEN
    MP_TAC(SPECL
     [`M:num`; `a:int`; `b:int`; `c:int`; `d:int`; `a':int`; `b':int`;
      `c':int`; `d':int`] GAMMA1_COSET_BOTTOM_ROW) THEN
    ASM_SIMP_TAC[SL2Z_COSET_EQ; IN_MODULAR_GROUP_MAT2;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(c':int == c) (mod &M)` THEN
    UNDISCH_TAC `(d':int == d) (mod &M)` THEN CONV_TAC INTEGER_RULE;
    DISJ2_TAC THEN
    MP_TAC(SPECL
     [`M:num`; `--a:int`; `--b:int`; `--c:int`; `--d:int`; `a':int`;
      `b':int`; `c':int`; `d':int`] GAMMA1_COSET_BOTTOM_ROW) THEN
    SUBGOAL_THEN `--a * --d - --b * --c:int = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[SL2Z_COSET_EQ; IN_MODULAR_GROUP_MAT2;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    REWRITE_TAC[GSYM mat2_neg; MAT2_NEG_MUL_LEFT] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(c':int == c * -- &1) (mod &M)` THEN
    UNDISCH_TAC `(d':int == d * -- &1) (mod &M)` THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The embedding. kf = k0(jv) with jv transcendental, om an algebraic        *)
(* closure of kf, ob an algebraically closed field receiving the Laurent     *)
(* series over k0 by jf. The function field of G is algebraic over k0(j),    *)
(* so the map j |-> jv of k0(j) into om extends to a homomorphism em of the  *)
(* function field into om; its image contains the image of kf (ee is the     *)
(* map j |-> j of kf into the function field), so om is algebraic over it    *)
(* and the inclusion of the function field into ob extends to ka on om.      *)
(* ------------------------------------------------------------------------- *)

let MGEM_EMBED = prove
 (`!(k0:A ring) G (kf:B ring) (om:C ring) (ob:D ring) (i1:A->B) (i2:B->C)
    (jf:(((1->num)->A)#((1->num)->A)->bool)->D) jv.
       algebraically_closed_field k0 /\
       G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
           sl2_t IN G /\
       field kf /\ ring_homomorphism (k0,kf) i1 /\
       algebraic_extension (kf,om) i2 /\ algebraically_closed_field om /\
       algebraically_closed_field ob /\
       ring_homomorphism (laurent_field k0,ob) jf /\
       transcendental_over (k0,kf) i1 jv /\
       subfield_generated kf (jv INSERT IMAGE i1 (ring_carrier k0)) = kf
       ==> ?em ee ka.
             ring_homomorphism (qexp_function_field_c k0 G,om) em /\
             (!c. c IN ring_carrier k0
                  ==> em (laurent_const k0 c) = i2 (i1 c)) /\
             em (modular_jq k0) = i2 jv /\
             ring_homomorphism (kf,qexp_function_field_c k0 G) ee /\
             (!v. v IN ring_carrier kf ==> em (ee v) = i2 v) /\
             ring_homomorphism (om,ob) ka /\
             (!y. y IN ring_carrier (qexp_function_field_c k0 G)
                  ==> ka (em y) = jf y) /\
             (!c. c IN ring_carrier k0
                  ==> ee (i1 c) = laurent_const k0 c) /\
             ee jv = modular_jq k0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k0:A ring) /\ field (om:C ring) /\ field (ob:D ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (kf:B ring,om:C ring) i2 /\
    ring_homomorphism (kf,om) i2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `ffd = qexp_function_field_c (k0:A ring) G` THEN
  MP_TAC(ISPECL [`k0:A ring`; `G:mat2->bool`]
    EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k0:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k0:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `field (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ffd" THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k0:A ring,ffd) (laurent_const k0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ffd" THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k0:A ring,kf:B ring) i1 /\
    field_extension (k0,ffd) (laurent_const k0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[field_extension] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  (* ee: kf into the function field; px: k0(j) into om *)
  MP_TAC(ISPECL
   [`k0:A ring`; `kf:B ring`;
    `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `i1:A->B`;
    `laurent_const (k0:A ring)`; `jv:B`; `modular_jq (k0:A ring)`]
   CURVE_SUBFIELD_TRANSCENDENTAL_MAP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `ee:B->((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `om:C ring`; `laurent_const (k0:A ring)`; `(i2:B->C) o (i1:A->B)`;
    `modular_jq (k0:A ring)`; `(i2:B->C) jv`]
   CURVE_SUBFIELD_TRANSCENDENTAL_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `kf:B ring`; `om:C ring`; `i1:A->B`; `i2:B->C`; `jv:B`]
     TRANSCENDENTAL_OVER_FIELD_EXTENSION_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `kf:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `px:(((1->num)->A)#((1->num)->A)->bool)->C`
    STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `kx = subfield_generated ffd
          (modular_jq (k0:A ring) INSERT
           IMAGE (laurent_const k0) (ring_carrier k0))` THEN
  (* em: the function field into om, extending px *)
  MP_TAC(ISPECL
   [`kx:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`;
    `I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `px:(((1->num)->A)#((1->num)->A)->bool)->C`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `em:(((1->num)->A)#((1->num)->A)->bool)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "empx" o REWRITE_RULE[I_THM]))) THEN
  SUBGOAL_THEN
   `modular_jq (k0:A ring) IN ring_carrier kx /\
    (!c. c IN ring_carrier k0 ==> laurent_const k0 c IN ring_carrier kx)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kx" THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN REWRITE_TAC[IN_INSERT] THENL
     [ASM_REWRITE_TAC[];
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k0
         ==> (em:(((1->num)->A)#((1->num)->A)->bool)->C)
               (laurent_const (k0:A ring) c) = (i2:B->C) ((i1:A->B) c)) /\
    em (modular_jq k0) = i2 (jv:B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "empx" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!v. v IN ring_carrier kf
        ==> (em:(((1->num)->A)#((1->num)->A)->bool)->C)
              ((ee:B->((1->num)->A)#((1->num)->A)->bool) v) = (i2:B->C) v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kf:B ring`; `om:C ring`;
      `(em:(((1->num)->A)#((1->num)->A)->bool)->C) o
       (ee:B->((1->num)->A)#((1->num)->A)->bool)`;
      `i2:B->C`; `(jv:B) INSERT IMAGE (i1:A->B) (ring_carrier k0)`]
     RING_HOMOMORPHISMS_EQ_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN X_GEN_TAC `z:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THENL
     [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* om is algebraic over the image of the function field; ka *)
  SUBGOAL_THEN
   `algebraic_extension (ffd,om:C ring)
     (em:(((1->num)->A)#((1->num)->A)->bool)->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ee:B->((1->num)->A)#((1->num)->A)->bool`;
      `em:(((1->num)->A)#((1->num)->A)->bool)->C`; `kf:B ring`;
      `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`]
     ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[field_extension] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
    MATCH_MP_TAC ALGEBRAIC_EXTENSION_EQ THEN EXISTS_TAC `i2:B->C` THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (ffd,ob:D ring)
     (jf:(((1->num)->A)#((1->num)->A)->bool)->D)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ffd" THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`;
    `ob:D ring`; `em:(((1->num)->A)#((1->num)->A)->bool)->C`;
    `jf:(((1->num)->A)#((1->num)->A)->bool)->D`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ka:C->D` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`em:(((1->num)->A)#((1->num)->A)->bool)->C`;
    `ee:B->((1->num)->A)#((1->num)->A)->bool`; `ka:C->D`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A field computation. W is a curve with a1 = 1, a2 = a3 = 0 (so b2 = 1,    *)
(* b4 = 2 a4) and invariants c4w, c6w; V is its image under a change of      *)
(* variables (u,r,s,t), with invariants b2v, b4v, c4v, c6v; xl is the        *)
(* x-coordinate of a point of W and xe that of its image. With               *)
(* g1 = c4w (1 + 12 xl) / c6w and g2 = (xl + 6 xl^2 + 2 a4) / c4w the        *)
(* coordinate xe is a rational expression in g1, g2 and the invariants of    *)
(* V: by g1 when 6 is invertible, by g2 when 6 = 0.                          *)
(* ------------------------------------------------------------------------- *)

let mgem_inv_tac (x:term) (v:term) : tactic =
  let ix = mk_comb(`ring_inv (f:A ring)`,x) in
  SUBGOAL_THEN
   (subst [x,`x:A`; ix,`y:A`] `ring_mul f x y = ring_1 (f:A ring)`)
  MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN (subst [ix,`y:A`] `y IN ring_carrier (f:A ring)`)
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
  SPEC_TAC(ix,v) THEN GEN_TAC;;

let MGEM_XCOORD_SOLVE = prove
 (`!f u r xl a4 c4w c6w xe b2v b4v c4v c6v g1 g2:A.
      field f /\
      u IN ring_carrier f /\ r IN ring_carrier f /\ xl IN ring_carrier f /\
      a4 IN ring_carrier f /\ c4w IN ring_carrier f /\
      c6w IN ring_carrier f /\
      ~(u = ring_0 f) /\ ~(c4w = ring_0 f) /\ ~(c6w = ring_0 f) /\
      xe = ring_div f (ring_sub f xl r) (ring_pow f u 2) /\
      b2v = ring_div f
             (ring_add f (ring_1 f) (ring_mul f (ring_of_num f 12) r))
             (ring_pow f u 2) /\
      b4v = ring_div f
             (ring_add f (ring_mul f (ring_of_num f 2) a4)
               (ring_add f (ring_mul f r (ring_1 f))
                           (ring_mul f (ring_of_num f 6) (ring_pow f r 2))))
             (ring_pow f u 4) /\
      c4v = ring_div f c4w (ring_pow f u 4) /\
      c6v = ring_div f c6w (ring_pow f u 6) /\
      c4v = ring_sub f (ring_pow f b2v 2)
                       (ring_mul f (ring_of_num f 24) b4v) /\
      ~(c4v = ring_0 f) /\
      g1 = ring_div f
            (ring_mul f c4w
              (ring_add f (ring_1 f) (ring_mul f (ring_of_num f 12) xl)))
            c6w /\
      g2 = ring_div f
            (ring_add f
              (ring_add f xl
                (ring_mul f (ring_of_num f 6) (ring_pow f xl 2)))
              (ring_mul f (ring_of_num f 2) a4))
            c4w
      ==> (~(ring_of_num f 6 = ring_0 f)
           ==> ring_div f
                (ring_sub f (ring_div f (ring_mul f g1 c6v) c4v) b2v)
                (ring_of_num f 12) = xe) /\
          (ring_of_num f 6 = ring_0 f
           ==> ring_div f (ring_sub f (ring_mul f c4v g2) b4v) b2v = xe)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5;6;7;8;9;16]) THEN
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
     ["exe",10; "eb2",11; "eb4",12; "ec4",13; "ec6",14; "ec4b",15;
      "eg1",17; "eg2",18]) THEN
  SUBGOAL_THEN
   `xe IN ring_carrier f /\ b2v IN ring_carrier f /\
    b4v IN ring_carrier f /\ c4v IN ring_carrier f /\
    c6v IN ring_carrier f /\ g1 IN ring_carrier f /\
    (g2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun n -> USE_THEN n SUBST1_TAC)
     ["exe"; "eb2"; "eb4"; "ec4"; "ec6"; "eg1"; "eg2"] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f c4v
      (ring_add f (ring_mul f (ring_of_num f 12) xe) b2v) =
    ring_mul f g1 (c6v:A) /\
    ring_add f
     (ring_add f (ring_mul f (ring_of_num f 6) (ring_pow f xe 2))
                 (ring_mul f b2v xe)) b4v =
    ring_mul f c4v (g2:A)`
   (CONJUNCTS_THEN2 (LABEL_TAC "eqA") (LABEL_TAC "eqB")) THENL
   [MAP_EVERY (fun n -> USE_THEN n SUBST1_TAC)
     ["exe"; "eb2"; "eb4"; "ec4"; "ec6"; "eg1"; "eg2"] THEN
    REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_INV_POW] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    mgem_inv_tac `u:A` `v:A` THEN mgem_inv_tac `c4w:A` `i4:A` THEN
    mgem_inv_tac `c6w:A` `i6:A` THEN REPEAT DISCH_TAC THEN
    CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun n -> REMOVE_THEN n (K ALL_TAC))
   ["exe"; "eb2"; "eb4"; "ec4"; "ec6"; "eg1"; "eg2"] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 (f:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_of_num f 6 = ring_0 (f:A ring))` THEN
      REWRITE_TAC[] THEN SUBST1_TAC(ARITH_RULE `6 = 3 * 2`) THEN
      ASM_SIMP_TAC[RING_OF_NUM_MUL; RING_MUL_RZERO; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num f 12 = ring_0 (f:A ring))` ASSUME_TAC THENL
     [SUBST1_TAC(ARITH_RULE `12 = 2 * 6`) THEN
      ASM_SIMP_TAC[RING_OF_NUM_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN REMOVE_THEN "eqA" MP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    mgem_inv_tac `c4v:A` `ic:A` THEN
    mgem_inv_tac `ring_of_num (f:A ring) 12` `iw:A` THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    SUBGOAL_THEN `ring_of_num f 24 = ring_0 (f:A ring)` ASSUME_TAC THENL
     [SUBST1_TAC(ARITH_RULE `24 = 4 * 6`) THEN
      ASM_SIMP_TAC[RING_OF_NUM_MUL; RING_MUL_RZERO; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(b2v = ring_0 (f:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(c4v = ring_0 (f:A ring))` THEN
      REWRITE_TAC[] THEN USE_THEN "ec4b" SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO; RING_SUB_REFL;
                   RING_0];
      ALL_TAC] THEN
    REMOVE_THEN "ec4b" (K ALL_TAC) THEN REMOVE_THEN "eqA" (K ALL_TAC) THEN
    REWRITE_TAC[ring_div] THEN REMOVE_THEN "eqB" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_ADD_LZERO; RING_MUL] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    mgem_inv_tac `b2v:A` `ib:A` THEN REPEAT DISCH_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* b2, b4, c4, c6 of the image of a curve under a ring homomorphism; b2      *)
(* and b4 of a curve with a1 = 1 and a2 = a3 = 0.                            *)
(* ------------------------------------------------------------------------- *)

let EC_INVARIANTS_HOMOMORPHIC_IMAGE = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> h(ec_b2(k,a1,a2,a3,a4,a6)) =
            ec_b2(k',h a1,h a2,h a3,h a4,h a6) /\
            h(ec_b4(k,a1,a2,a3,a4,a6)) =
            ec_b4(k',h a1,h a2,h a3,h a4,h a6) /\
            h(ec_c4(k,a1,a2,a3,a4,a6)) =
            ec_c4(k',h a1,h a2,h a3,h a4,h a6) /\
            h(ec_c6(k,a1,a2,a3,a4,a6)) =
            ec_c6(k',h a1,h a2,h a3,h a4,h a6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let EC_B2_B4_A1_ONE = prove
 (`!(f:A ring) a4 a6.
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_b2(f,ring_1 f,ring_0 f,ring_0 f,a4,a6) = ring_1 f /\
            ec_b4(f,ring_1 f,ring_0 f,ring_0 f,a4,a6) =
            ring_mul f (ring_of_num f 2) a4`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_b2; ec_b4] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_mod_embed_saved_interface;;
type_invention_error := mg_mod_embed_saved_tie;;
