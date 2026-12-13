(* ========================================================================= *)
(* THE COVERING OF X_0(p) AT A PLACE OVER p AND THE CLASSES OF J_0(p) THAT   *)
(* ARE DIVISIBLE BY EVERY POWER OF q AMONG THE CLASSES FIXED BY INERTIA.     *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, (vp,mp) a valuation ring  *)
(* of k with its maximal ideal over the prime p, q a prime other than p, and *)
(* D = jzero_inertia_divisible k h p (vp,mp) q (FLT/                         *)
(* mg_eisenstein_part.ml). The function field of X_0(p) over k is a covering *)
(* by two charts at (vp,mp) whose residue curve is the curve of level 1, of  *)
(* genus 0 (X0NQ_JOIN_SETTING_EXISTS of FLT/mg_x0inst_setting.ml at the      *)
(* level 1). The file proves:                                                *)
(*  - X0GOOD_COVER: such a covering exists with what the theorems on the     *)
(*    good classes of a covering ask (residue genus 0, the inertia group     *)
(*    acting by inertial maps, a power of every fixed class of finite order  *)
(*    prime to p that is good, the powers of q not 0 in the residue curve),  *)
(*    and for a class killed by a power of q: it lies in D exactly when it   *)
(*    is a good class of the covering;                                       *)
(*  - X0GOOD_INDEX: there is a finite set of classes such that every class   *)
(*    fixed by all automorphisms of k is, modulo D, one of them (the group   *)
(*    of components of the covering is finite).                              *)
(* Section 1: in a finite group an element of q-power order that is a q^i-th *)
(* power for every i is the identity. Section 2: for a covering by two       *)
(* charts with a set of                                                      *)
(* inertial maps, a good class fixed by them has good fixed n-th roots at    *)
(* residue genus 0; a class of q-power order that is a q^i-th power of a     *)
(* fixed class for every i is good; a subgroup of fixed classes has          *)
(* finitely many representatives modulo the good classes.                    *)
(* Numeral priority: num, pinned after the needs lines; the interface is     *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_x0good_cover_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_setting.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_torsion.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_one.ml";;
type_invention_error := false;;
needs "FLT/mg_ribet_jzero.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_orbits.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_descent.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_lift_comp.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_x0good_group.ml";;

let mg_x0good_cover_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. In a finite group an element z of q-power order, q prime, that is a    *)
(* q^i-th power for every i is the identity: with n the order of the group   *)
(* and w^(q^n) = z, the order of w is a power q^r of q that divides n, so r  *)
(* <= n (as n < 2^n) and w^(q^n) = 1.                                        *)
(* ========================================================================= *)

let GROUP_FINITE_PRIME_POWER_DIVISIBLE_EQ_ID = prove
 (`!(G:A group) q z.
        FINITE (group_carrier G) /\ prime q /\ z IN group_carrier G /\
        (?j. group_pow G z (q EXP j) = group_id G) /\
        (!i. ?w. w IN group_carrier G /\ group_pow G w (q EXP i) = z)
        ==> z = group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2
   (LABEL_TAC "pq") (CONJUNCTS_THEN2 (LABEL_TAC "zc") (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `j:num` (LABEL_TAC "tor")) (LABEL_TAC "dv"))))) THEN
  REMOVE_THEN "dv" (X_CHOOSE_THEN `w:A`
    (CONJUNCTS_THEN2 (LABEL_TAC "wc") (LABEL_TAC "wz")) o
    SPEC `CARD(group_carrier(G:A group))`) THEN
  MP_TAC(ISPECL [`G:A group`; `w:A`]
    GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "odv") THEN
  SUBGOAL_THEN `~(CARD(group_carrier(G:A group)) = 0)` (LABEL_TAC "n0") THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order G (w:A) divides
    q EXP (CARD(group_carrier G) + j)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID; EXP_ADD; GROUP_POW_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ord"))) THEN
  ASM_CASES_TAC `r <= CARD(group_carrier(G:A group))` THENL
   [REMOVE_THEN "wz" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_PRIMEPOW] THEN
    EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "odv" (MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN REWRITE_TAC[NOT_LE] THEN
  MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `2 EXP CARD(group_carrier(G:A group))` THEN
  REWRITE_TAC[LT_POW2_REFL] THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `q EXP CARD(group_carrier(G:A group))` THEN
  ASM_SIMP_TAC[EXP_MONO_LE; PRIME_GE_2; LE_EXP; PRIME_IMP_NZ] THEN
  UNDISCH_TAC `~(r <= CARD(group_carrier(G:A group)))` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The elements of a group fixed by a family of endomorphisms form a         *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_FIXED_SUBGROUP = prove
 (`!(G:A group) (f:K->A->A) s.
     (!a. a IN s ==> group_homomorphism (G,G) (f a))
     ==> {x | x IN group_carrier G /\ !a. a IN s ==> f a x = x}
         subgroup_of G`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; GROUP_ID] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  SIMP_TAC[GROUP_INV; GROUP_MUL] THEN
  ASM_SMT_TAC[group_homomorphism]);;

(* ========================================================================= *)
(* 2. A covering by two charts with a set ig of inertial maps.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The component map on the classes fixed by ig, clause by clause (from      *)
(* CURVE_COVER_COMPONENT_HOMOMORPHISM of FLT/mg_cover_comp.ml): its          *)
(* group is finite (the widths are positive), the fixed classes are a        *)
(* subgroup, the map respects powers and quotients, and a fixed class has    *)
(* the trivial component exactly when it is good.                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIXED_COMPONENT_FINITE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s)
                    (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN ig
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
          ==> ?d. d IN group_carrier
                        (free_abelian_group {P | curve_place (k,l) h P}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  (!sg tg. (sg,tg) IN ig
                           ==> frag_extend (frag_of o IMAGE sg) d = d) /\
                  x = right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {c | curve_divisor_degree (k,l) h c = &0}) d) /\
     (!e d. e < m /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!sg tg. (sg,tg) IN ig
                     ==> frag_extend (frag_of o IMAGE sg) d = d)
            ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                        (\P. real_of_int(dest_frag d P) *
                             log(abv(curve_eval (k,l) h P (t1 e)))) =
                    real_of_int j * log(abv pv))
     ==> FINITE(group_carrier
                 (FST(character_component_group {e | e < m} wd))) /\
         {x | x IN group_carrier(curve_pic0 (k,l) h) /\
              !sg tg. (sg,tg) IN ig
                      ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x}
         subgroup_of curve_pic0 (k,l) h /\
         (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
              (!sg tg. (sg,tg) IN ig
                       ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
              ==> curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                    (adom,t1,wd) x IN
                  group_carrier
                   (FST(character_component_group {e | e < m} wd)) /\
                  (!n. curve_cover_component (k,l) h (v,abv,pv) (fb,s)
                         (dom2,pm2) m (adom,t1,wd)
                         (group_pow (curve_pic0 (k,l) h) x n) =
                       group_pow
                        (FST(character_component_group {e | e < m} wd))
                        (curve_cover_component (k,l) h (v,abv,pv) (fb,s)
                           (dom2,pm2) m (adom,t1,wd) x) n) /\
                  (curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2)
                     m (adom,t1,wd) x =
                   group_id(FST(character_component_group {e | e < m} wd)) <=>
                   curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) x)) /\
         (!x y. x IN group_carrier(curve_pic0 (k,l) h) /\
                (!sg tg. (sg,tg) IN ig
                         ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x) /\
                y IN group_carrier(curve_pic0 (k,l) h) /\
                (!sg tg. (sg,tg) IN ig
                         ==> IMAGE (frag_extend (frag_of o IMAGE sg)) y = y)
                ==> curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2)
                      m (adom,t1,wd) (group_div (curve_pic0 (k,l) h) x y) =
                    group_div (FST(character_component_group {e | e < m} wd))
                     (curve_cover_component (k,l) h (v,abv,pv) (fb,s)
                        (dom2,pm2) m (adom,t1,wd) x)
                     (curve_cover_component (k,l) h (v,abv,pv) (fb,s)
                        (dom2,pm2) m (adom,t1,wd) y))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov inert desc orb" THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) ==> a /\ b /\ c`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_CHARACTER_COMPONENT_GROUP THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    USE_THEN "cov" (fun th ->
      SIMP_TAC[MATCH_MP CURVE_COVER_WIDTH_LOG th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_FIXED_SUBGROUP THEN CONJ_TAC THENL
     [USE_THEN "cov" (ACCEPT_TAC o el 0 o CONJUNCTS o
        MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE);
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "inert" (MP_TAC o C MATCH_MP
      (ASSUME `(sg:B->B,tg:A->A) IN ig`)) THEN
    REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_INERTIAL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sub") THEN
  MP_TAC(SPEC_ALL CURVE_COVER_COMPONENT_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "ker")) THEN
  USE_THEN "hom" (fun th -> MP_TAC(CONJ
    (CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] th))
    (CONJ (MATCH_MP GROUP_HOMOMORPHISM_POW th)
          (MATCH_MP GROUP_HOMOMORPHISM_DIV th)))) THEN
  USE_THEN "sub" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; GROUP_DIV_SUBGROUP_GENERATED;
              SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin")
   (CONJUNCTS_THEN2 (LABEL_TAC "cpow") (LABEL_TAC "cdiv"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "cin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN USE_THEN "cpow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "ker" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "cdiv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At residue genus 0 and over a base of characteristic 0 a good class fixed *)
(* by ig has, for n not 0 in the residue curve, a good n-th root fixed by    *)
(* ig (CURVE_COVER_TORSION_GENUS_ZERO of FLT/mg_cover_lift.ml gives a        *)
(* good root, CURVE_COVER_INERT_ROOT_FIXED of FLT/mg_cover_lift_comp.ml      *)
(* that an inertial map fixes it).                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_FIXED_ROOT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool)
    n y.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s)
                    (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) y /\
     (!sg tg. (sg,tg) IN ig
              ==> IMAGE (frag_extend (frag_of o IMAGE sg)) y = y)
     ==> ?w. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               w /\
             w IN group_carrier(curve_pic0 (k,l) h) /\
             (!sg tg. (sg,tg) IN ig
                      ==> IMAGE (frag_extend (frag_of o IMAGE sg)) w = w) /\
             group_pow (curve_pic0 (k,l) h) w n = y`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch g0 inert nn gy fy" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_TORSION_GENUS_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:(B->bool)frag->bool` o el 5 o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(B->bool)frag->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "gw") (LABEL_TAC "wy"))) THEN
  EXISTS_TAC `w:(B->bool)frag->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [USE_THEN "cov" (fun th -> USE_THEN "gw" (fun gw ->
      ACCEPT_TAC(MATCH_MP (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th) gw)));
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`sg:B->B`; `tg:A->A`] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_INERT_ROOT_FIXED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "inert" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o SPEC `w:(B->bool)frag->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "fy" (MATCH_MP_TAC o SPECL [`sg:B->B`; `tg:A->A`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A class of c-power order, c prime, that is a c^i-th power of a class      *)
(* fixed by ig for every i, is good: its component has c-power order and is  *)
(* a c^i-th power for every i in the finite group of components.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIXED_DIVISIBLE_GOOD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool)
    c x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s)
                    (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN ig
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
          ==> ?d. d IN group_carrier
                        (free_abelian_group {P | curve_place (k,l) h P}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  (!sg tg. (sg,tg) IN ig
                           ==> frag_extend (frag_of o IMAGE sg) d = d) /\
                  x = right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {c | curve_divisor_degree (k,l) h c = &0}) d) /\
     (!e d. e < m /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!sg tg. (sg,tg) IN ig
                     ==> frag_extend (frag_of o IMAGE sg) d = d)
            ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                        (\P. real_of_int(dest_frag d P) *
                             log(abv(curve_eval (k,l) h P (t1 e)))) =
                    real_of_int j * log(abv pv)) /\
     prime c /\
     x IN group_carrier(curve_pic0 (k,l) h) /\
     (?j. group_pow (curve_pic0 (k,l) h) x (c EXP j) =
          group_id(curve_pic0 (k,l) h)) /\
     (!i. ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
              (!sg tg. (sg,tg) IN ig
                       ==> IMAGE (frag_extend (frag_of o IMAGE sg)) y = y) /\
              group_pow (curve_pic0 (k,l) h) y (c EXP i) = x)
     ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov inert desc orb pc xc tor dv" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_FIXED_COMPONENT_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin")
   (LABEL_TAC "cm" o CONJUNCT1 o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `!sg tg. (sg,tg) IN (ig:(B->B)#(A->A)->bool)
            ==> IMAGE (frag_extend (frag_of o IMAGE sg))
                      (x:(B->bool)frag->bool) = x`
  (LABEL_TAC "xf") THENL
   [USE_THEN "dv" (X_CHOOSE_THEN `y:(B->bool)frag->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) o
     SPEC `0`) THEN
    ASM_SIMP_TAC[EXP; GROUP_POW_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "cm" (MP_TAC o SPEC `x:(B->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (CONJUNCTS_THEN2
   (LABEL_TAC "xpow") (SUBST1_TAC o SYM))) THEN
  MATCH_MP_TAC GROUP_FINITE_PRIME_POWER_DIVISIBLE_EQ_ID THEN
  EXISTS_TAC `c:num` THEN
  USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "pc" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "xin" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [USE_THEN "tor" (X_CHOOSE_THEN `j:num` (LABEL_TAC "torj")) THEN
    EXISTS_TAC `j:num` THEN
    USE_THEN "xpow" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "torj" SUBST1_TAC THEN
    USE_THEN "xpow" (MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[CONJUNCT1 group_pow];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN
  USE_THEN "dv" (X_CHOOSE_THEN `y:(B->bool)frag->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "yc") (CONJUNCTS_THEN2
     (LABEL_TAC "yf") (LABEL_TAC "yx"))) o SPEC `i:num`) THEN
  USE_THEN "cm" (MP_TAC o SPEC `y:(B->bool)frag->bool`) THEN
  ANTS_TAC THENL
   [USE_THEN "yc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "yf" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin")
   (MP_TAC o SPEC `c EXP i` o CONJUNCT1)) THEN
  USE_THEN "yx" SUBST1_TAC THEN DISCH_TAC THEN
  EXISTS_TAC
   `curve_cover_component (k,l) (h:A->B) (v,abv,pv) (fb:C ring,s)
      (dom2,pm2) m (adom,t1,wd) (y:(B->bool)frag->bool)` THEN
  USE_THEN "yin" (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A subgroup t of classes fixed by ig has a finite set of representatives   *)
(* modulo the good classes: one class of t for every value of the component  *)
(* map on t.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIXED_REPRESENTATIVES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool)
    t.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s)
                    (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN ig
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
          ==> ?d. d IN group_carrier
                        (free_abelian_group {P | curve_place (k,l) h P}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  (!sg tg. (sg,tg) IN ig
                           ==> frag_extend (frag_of o IMAGE sg) d = d) /\
                  x = right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {c | curve_divisor_degree (k,l) h c = &0}) d) /\
     (!e d. e < m /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!sg tg. (sg,tg) IN ig
                     ==> frag_extend (frag_of o IMAGE sg) d = d)
            ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                        (\P. real_of_int(dest_frag d P) *
                             log(abv(curve_eval (k,l) h P (t1 e)))) =
                    real_of_int j * log(abv pv)) /\
     t subgroup_of curve_pic0 (k,l) h /\
     (!x. x IN t
          ==> !sg tg. (sg,tg) IN ig
                      ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
     ==> ?r. FINITE r /\ r SUBSET t /\
             !x. x IN t
                 ==> ?y. y IN r /\
                         curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                           (dom2,pm2) (group_div (curve_pic0 (k,l) h) x y)`,
  let rep = prove
   (`!(f:A->B) s.
        FINITE(IMAGE f s)
        ==> ?s'. FINITE s' /\ s' SUBSET s /\ IMAGE f s = IMAGE f s'`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A->B`; `s:A->bool`; `IMAGE (f:A->B) s`]
      FINITE_SUBSET_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET_REFL]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov inert desc orb ts tf" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_FIXED_COMPONENT_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cm") (LABEL_TAC "cdiv")))) THEN
  SUBGOAL_THEN
   `!x:(B->bool)frag->bool.
        x IN t
        ==> x IN group_carrier(curve_pic0 (k,l) (h:A->B)) /\
            (!sg tg. (sg,tg) IN (ig:(B->B)#(A->A)->bool)
                     ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)`
  (LABEL_TAC "tfx") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "ts" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "tf" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE
     (curve_cover_component (k,l) (h:A->B) (v,abv,pv) (fb:C ring,s)
        (dom2,pm2) m (adom,t1,wd)) t)`
  (MP_TAC o MATCH_MP rep) THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `group_carrier(FST(character_component_group {e:num | e < m} wd))` THEN
    USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_TAC THEN
    USE_THEN "tfx" (fun th -> USE_THEN "cm" (fun cm ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP cm
        (MATCH_MP th (ASSUME `(x:(B->bool)frag->bool) IN t`))))));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((B->bool)frag->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "rf") (CONJUNCTS_THEN2
     (LABEL_TAC "rt") (LABEL_TAC "im")))) THEN
  EXISTS_TAC `r:((B->bool)frag->bool)->bool` THEN
  USE_THEN "rf" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rt" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_cover_component (k,l) (h:A->B) (v,abv,pv) (fb:C ring,s)
      (dom2,pm2) m (adom,t1,wd) (x:(B->bool)frag->bool) IN
    IMAGE (curve_cover_component (k,l) h (v,abv,pv) (fb,s)
             (dom2,pm2) m (adom,t1,wd)) r`
  MP_TAC THENL
   [USE_THEN "im" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(B->bool)frag->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "yr"))) THEN
  EXISTS_TAC `y:(B->bool)frag->bool` THEN
  USE_THEN "yr" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(y:(B->bool)frag->bool) IN t` (LABEL_TAC "yt") THENL
   [USE_THEN "rt" (MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "yr" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (curve_pic0 (k,l) (h:A->B)) x (y:(B->bool)frag->bool) IN t`
  (LABEL_TAC "dt") THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "tfx" (fun th -> USE_THEN "dt" (fun dt ->
    USE_THEN "cm" (fun cm -> REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2
      (MATCH_MP cm (MATCH_MP th dt))))]))) THEN
  USE_THEN "tfx" (fun th -> USE_THEN "yt" (fun yt ->
    let tx = MATCH_MP th (ASSUME `(x:(B->bool)frag->bool) IN t`) in
    USE_THEN "cdiv" (fun cd -> REWRITE_TAC[MATCH_MP cd
      (CONJ (CONJUNCT1 tx) (CONJ (CONJUNCT2 tx) (MATCH_MP th yt)))]))) THEN
  USE_THEN "eq" SUBST1_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
  USE_THEN "tfx" (fun th -> USE_THEN "yt" (fun yt ->
    USE_THEN "cm" (fun cm ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP cm (MATCH_MP th yt)))))));;

(* ========================================================================= *)
(* 3. THE COVERING OF X_0(p) AT A PLACE OVER p.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two helpers for instantiations by the names of the variables of a goal    *)
(* (the witnesses of X0NQ_JOIN_SETTING_EXISTS have long types): the          *)
(* variables with the given names ("1" stands for the numeral), and the      *)
(* arguments of the covering among the assumptions, pairs split.             *)
(* ------------------------------------------------------------------------- *)

let cv1_args ((asl,w):goal) (l:string list) : term list =
  let fvs = freesl (w::map (concl o snd) asl) in
  map (fun s -> if s = "1" then `1` else
         try find (fun x -> fst(dest_var x) = s) fvs
         with Failure _ -> failwith("cv1_args: no variable " ^ s)) l;;

let cv1_cover_args ((asl,w):goal) : term list =
  let th = snd(find (fun (_,th) ->
    let c,_ = strip_comb(concl th) in
    is_const c && fst(dest_const c) = "curve_two_component_covering") asl) in
  flat(map (striplist dest_pair) (snd(strip_comb(concl th))));;

(* ------------------------------------------------------------------------- *)
(* The data. For a place (vp,mp) of k over p the function field of X_0(p)    *)
(* over k is a covering by two charts (X0NQ_JOIN_SETTING_EXISTS at the level *)
(* 1) whose residue curve, the curve of level 1 over the residue field, has  *)
(* genus 0 (X0_FUNCTION_FIELD_ONE_GENUS_ZERO of FLT/mf_genusdim.ml,          *)
(* moved to the image of the constants as in CURVE_GENUS_CONSTANT_FIELD_     *)
(* IMAGE of FLT/mg_x0two_genus.ml); with ig the pairs (coefficient map       *)
(* of a, a), a in the inertia group: the pairs are inertial maps             *)
(* (X0NQ_INERTIA_PAIRS_INERT), a class fixed by ig has a divisor fixed by ig *)
(* (X0NQ_INERTIA_DESCENT), the logarithmic sums of such a divisor on the     *)
(* annuli are integral multiples of log |p| (X0NQ_INERTIA_ORBITS), a number  *)
(* prime to p is not 0 in the residue curve (X0_FUNCTION_FIELD_OF_NUM_       *)
(* NONZERO), and a class is fixed by ig exactly when the inertia group       *)
(* fixes it under mg_jzero_act.                                              *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_COVER_DATA = prove
 (`!(k:A ring) (h:real->A) p vp mp.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ valuation_lies_over k (vp,mp) p
    ==> ?v abv pv
         (fb:(((1->num)->A->bool)#((1->num)->A->bool)->bool) ring) s
         w1 r1 dom1 nodes1 pm1 w2 r2 dom2 nodes2 pm2 m adom t1 t2 qe wd
         xs xt ig.
          curve_two_component_covering
            (k,modular_function_field_bar k h p) (laurent_const k)
            (v,abv,pv) (fb,s)
            (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
            (adom,t1,t2,qe,wd) (xs,xt) /\
          curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
          (!sg tg. (sg,tg) IN ig
                   ==> curve_cover_automorphism
                         (k,modular_function_field_bar k h p)
                         (laurent_const k) (v,abv) (fb,s) (w1,r1)
                         (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                         F (I,I,I) (sg,tg)) /\
          (!x. x IN group_carrier
                     (curve_pic0 (k,modular_function_field_bar k h p)
                                 (laurent_const k)) /\
               (!sg tg. (sg,tg) IN ig
                        ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
               ==> ?d. d IN group_carrier
                             (free_abelian_group
                               {P | curve_place
                                      (k,modular_function_field_bar k h p)
                                      (laurent_const k) P}) /\
                       curve_divisor_degree
                         (k,modular_function_field_bar k h p)
                         (laurent_const k) d = &0 /\
                       (!sg tg. (sg,tg) IN ig
                                ==> frag_extend (frag_of o IMAGE sg) d = d) /\
                       x = right_coset
                             (free_abelian_group
                               {w | curve_place
                                      (k,modular_function_field_bar k h p)
                                      (laurent_const k) w})
                             (curve_principal_divisors
                                (k,modular_function_field_bar k h p)
                                (laurent_const k) INTER
                              {c | curve_divisor_degree
                                     (k,modular_function_field_bar k h p)
                                     (laurent_const k) c = &0}) d) /\
          (!e d. e < m /\
                 d IN group_carrier
                       (free_abelian_group
                         {P | curve_place
                                (k,modular_function_field_bar k h p)
                                (laurent_const k) P}) /\
                 (!sg tg. (sg,tg) IN ig
                          ==> frag_extend (frag_of o IMAGE sg) d = d)
                 ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                             (\P. real_of_int(dest_frag d P) *
                                  log(abv(curve_eval
                                           (k,modular_function_field_bar k h p)
                                           (laurent_const k) P (t1 e)))) =
                         real_of_int j * log(abv pv)) /\
          (!n. coprime(n,p) ==> ~(ring_of_num fb n = ring_0 fb)) /\
          (!x. (!sg tg. (sg,tg) IN ig
                        ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x) <=>
               (!a. a IN group_carrier
                          (inertia_group (subfield_generated k {},k) I
                                         (subring_generated k vp) mp)
                    ==> mg_jzero_act k a x = x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[qbar_setting]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `1`; `p:num`; `vp:A->bool`;
                `mp:A->bool`] X0NQ_JOIN_SETTING_EXISTS_UNFOLDED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN STRIP_TAC THEN
  W(fun gl -> MAP_EVERY EXISTS_TAC (tl(tl(tl(cv1_cover_args gl))))) THEN
  EXISTS_TAC
   `{(laurent_coeffmap (k:A ring,k) sg,sg) | sg |
     sg IN group_carrier(inertia_group (rational_field,k) (h:real->A)
                           (subring_generated k vp) mp)}` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_o] THEN
    MP_TAC(ISPECL [`k':(A->bool)ring`; `1`] X0_FUNCTION_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL
     [`laurent_const (k':(A->bool)ring)`; `k':(A->bool)ring`;
      `x0_function_field (k':(A->bool)ring) 1`]
     RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`k':(A->bool)ring`;
      `subfield_generated (x0_function_field (k':(A->bool)ring) 1)
         (IMAGE (laurent_const k') (ring_carrier k'))`;
      `x0_function_field (k':(A->bool)ring) 1`;
      `laurent_const (k':(A->bool)ring)`;
      `I:(((1->num)->A->bool)#((1->num)->A->bool)->bool)->
         (((1->num)->A->bool)#((1->num)->A->bool)->bool)`;
      `laurent_const (k':(A->bool)ring)`]
     CURVE_GENUS_PIC0_CONSTANT_FIELD_TRANSPORT) THEN
    ASM_REWRITE_TAC[I_THM; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_ONE_GENUS_ZERO THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [W(fun gl ->
      MP_TAC(REWRITE_RULE[MULT_CLAUSES]
       (ISPECL (cv1_args gl
         ["k'"; "k"; "h"; "1"; "p"; "vp"; "mp"; "red"; "abv"; "sp"; "sppic";
          "k'"; "red"; "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "mm";
          "adom"; "xs"] @ [last(cv1_cover_args gl)])
         X0NQ_INERTIA_PAIRS_INERT))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:mg_jzero_class` THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[MULT_CLAUSES]
     (ISPECL [`k:A ring`; `h:real->A`; `1`; `p:num`; `vp:A->bool`;
              `mp:A->bool`; `x:mg_jzero_class`] X0NQ_INERTIA_DESCENT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [W(fun gl ->
      MP_TAC(REWRITE_RULE[MULT_CLAUSES]
       (ISPECL (cv1_args gl
         ["k'"; "k"; "h"; "1"; "p"; "vp"; "mp"; "red"; "abv"; "sp"; "sppic";
          "k'"; "red"; "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "mm";
          "adom"; "t1"; "t2"; "qe"; "wd"; "xs"])
         X0NQ_INERTIA_ORBITS))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_OF_NUM_NONZERO THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    W(fun gl ->
      MP_TAC(ISPECL (cv1_args gl ["k'"; "k"; "h"; "p"; "vp"; "mp"; "red"])
        X0NQ_COVER_RESIDUE_FIELD)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_TAC THEN
  PURE_REWRITE_TAC
   [X0NQ_INERTIA_PAIRS_FORALL; mg_jzero_act;
    CONJUNCT2(CONJUNCT2(CONJUNCT2(MATCH_MP QBAR_RATIONAL_SETTING
     (CONJ (ASSUME `algebraically_closed_field (k:A ring)`)
           (ASSUME `algebraic_extension (rational_field,k) (h:real->A)`)))))]
  THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The covering with what the theorems on the good classes of a covering     *)
(* ask of it, and the bridge: a class killed by a power of q lies in         *)
(* jzero_inertia_divisible k h p (vp,mp) q exactly when it is a good class.  *)
(* One way by CURVE_COVER_FIXED_DIVISIBLE_GOOD; back: an inertial map fixes  *)
(* a good class whose q^j-th power is 1 (CURVE_COVER_INERT_ROOT_FIXED), and  *)
(* a good fixed class has good fixed q^i-th roots                            *)
(* (CURVE_COVER_GOOD_FIXED_ROOT).                                            *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_COVER = prove
 (`!(k:A ring) (h:real->A) p q vp mp.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\
    valuation_lies_over k (vp,mp) p
    ==> ?v abv pv
         (fb:(((1->num)->A->bool)#((1->num)->A->bool)->bool) ring) s
         w1 r1 dom1 nodes1 pm1 w2 r2 dom2 nodes2 pm2 m adom t1 t2 qe wd
         xs xt ig.
          curve_two_component_covering
            (k,modular_function_field_bar k h p) (laurent_const k)
            (v,abv,pv) (fb,s)
            (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
            (adom,t1,t2,qe,wd) (xs,xt) /\
          curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
          (!sg tg. (sg,tg) IN ig
                   ==> curve_cover_automorphism
                         (k,modular_function_field_bar k h p)
                         (laurent_const k) (v,abv) (fb,s) (w1,r1)
                         (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                         F (I,I,I) (sg,tg)) /\
          (?c. ~(c = 0) /\
               !j x. ~(ring_of_num fb j = ring_0 fb) /\
                     x IN group_carrier (jzero k h p) /\
                     group_pow (jzero k h p) x j = group_id (jzero k h p) /\
                     (!sg tg. (sg,tg) IN ig
                              ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x =
                                  x)
                     ==> curve_cover_good_class
                           (k,modular_function_field_bar k h p)
                           (laurent_const k) v (fb,s) (dom1,pm1) (dom2,pm2)
                           (group_pow (jzero k h p) x c)) /\
          (!j. ~(ring_of_num fb (q EXP j) = ring_0 fb)) /\
          (!j x. x IN group_carrier (jzero k h p) /\
                 group_pow (jzero k h p) x (q EXP j) =
                 group_id (jzero k h p)
                 ==> (x IN jzero_inertia_divisible k h p (vp,mp) q <=>
                      curve_cover_good_class
                        (k,modular_function_field_bar k h p)
                        (laurent_const k) v (fb,s) (dom1,pm1) (dom2,pm2)
                        x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `vp:A->bool`; `mp:A->bool`]
    X0GOOD_COVER_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun th ->
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["cov"; "g0"; "inert"; "desc"; "orb"; "nz"; "fixeq"]
          (CONJUNCTS th)))) THEN
  SUBGOAL_THEN
   `!j. ~(ring_of_num
           (fb:(((1->num)->A->bool)#((1->num)->A->bool)->bool) ring)
           (q EXP j) = ring_0 fb)`
  (LABEL_TAC "nzq") THENL
   [GEN_TAC THEN USE_THEN "nz" MATCH_MP_TAC THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC COPRIME_EXP THEN
    ASM_SMT_TAC[DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  W(fun gl ->
    MP_TAC(ISPECL (cv1_cover_args gl @ cv1_args gl ["ig"])
      CURVE_COVER_FIXED_COMPONENT_FINITE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sub" o CONJUNCT1 o CONJUNCT2) THEN
  W(fun gl ->
    MAP_EVERY EXISTS_TAC
     (tl(tl(tl(cv1_cover_args gl))) @ cv1_args gl ["ig"])) THEN
  USE_THEN "cov" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "g0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "inert" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "nzq" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[jzero_inertia_divisible; IN_ELIM_THM; jzero] THEN
  CONJ_TAC THENL
   [W(fun gl ->
      MP_TAC(ISPECL (cv1_cover_args gl @ cv1_args gl ["ig"])
        CURVE_COVER_FIXED_TORSION_POW_GOOD)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pw")) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
    USE_THEN "pw" (MP_TAC o SPECL [`j:num`; `x:mg_jzero_class`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "fixeq" (fun th -> REWRITE_TAC[GSYM th]) THEN EQ_TAC THENL
   [DISCH_TAC THEN
    W(fun gl ->
      MP_TAC(ISPECL (cv1_cover_args gl @ cv1_args gl ["ig"; "q"; "x"])
        CURVE_COVER_FIXED_DIVISIBLE_GOOD)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  SUBGOAL_THEN
   `!(sg:(((1->num)->A)#((1->num)->A)->bool)->
         ((1->num)->A)#((1->num)->A)->bool) (tg:A->A).
        (sg,tg) IN ig
        ==> IMAGE (frag_extend (frag_of o IMAGE sg)) (x:mg_jzero_class) = x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    W(fun gl ->
      MP_TAC(ISPECL (cv1_cover_args gl @ cv1_args gl ["sg"; "tg"] @
                     [`q EXP j`]) CURVE_COVER_INERT_ROOT_FIXED)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "inert" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o SPEC `x:mg_jzero_class`) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> W(fun gl ->
      MP_TAC(SPECL (cv1_args gl ["sg"; "tg"]) (CONJUNCT2 th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun gl ->
    MP_TAC(ISPECL (cv1_cover_args gl @ cv1_args gl ["ig"] @
                   [`q EXP i`] @ cv1_args gl ["x"])
      CURVE_COVER_GOOD_FIXED_ROOT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The classes fixed by all automorphisms of k have a finite set of          *)
(* representatives modulo jzero_inertia_divisible k h p (vp,mp) q: they are  *)
(* a subgroup of classes fixed by the inertia group, so finitely many of     *)
(* them represent them modulo the good classes                               *)
(* (CURVE_COVER_FIXED_REPRESENTATIVES), and a good class fixed by the        *)
(* inertia group has good fixed q^j-th roots for every j                     *)
(* (CURVE_COVER_GOOD_FIXED_ROOT).                                            *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_INDEX = prove
 (`!(k:A ring) (h:real->A) p q vp mp.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vp,mp) p
    ==> ?R0. FINITE R0 /\ R0 SUBSET group_carrier (jzero k h p) /\
             !x. x IN jzero_rational_classes k h p
                 ==> ?r. r IN R0 /\
                         group_div (jzero k h p) x r IN
                         jzero_inertia_divisible k h p (vp,mp) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `vp:A->bool`; `mp:A->bool`]
    X0GOOD_COVER_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun th ->
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["cov"; "g0"; "inert"; "desc"; "orb"; "nz"; "fixeq"]
          (CONJUNCTS th)))) THEN
  SUBGOAL_THEN
   `jzero_rational_classes (k:A ring) (h:real->A) p subgroup_of jzero k h p`
  (LABEL_TAC "ts") THENL
   [REWRITE_TAC[jzero_rational_classes] THEN
    MP_TAC(ISPECL
     [`jzero (k:A ring) (h:real->A) p`; `mg_jzero_act (k:A ring)`;
      `group_carrier (galois_group (subfield_generated (k:A ring) {},k) I)`]
     GROUP_FIXED_SUBGROUP) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] X0GOOD_JZERO_FACTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN jzero_rational_classes (k:A ring) (h:real->A) p
        ==> !(sg:(((1->num)->A)#((1->num)->A)->bool)->
                 ((1->num)->A)#((1->num)->A)->bool) (tg:A->A).
               (sg,tg) IN ig
               ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x`
  (LABEL_TAC "tf") THENL
   [GEN_TAC THEN REWRITE_TAC[jzero_rational_classes; IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "rat" o CONJUNCT2) THEN
    USE_THEN "fixeq" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
    USE_THEN "rat" MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`a:A->A`,`a:A->A`) THEN
    REWRITE_TAC[GSYM SUBSET; inertia_group;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  W(fun gl ->
    MP_TAC(ISPECL (cv1_cover_args gl @ cv1_args gl ["ig"] @
                   [`jzero_rational_classes (k:A ring) (h:real->A) p`])
      CURVE_COVER_FIXED_REPRESENTATIVES)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM jzero] THEN
    USE_THEN "ts" ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM jzero] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:mg_jzero_class->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "rt") (LABEL_TAC "rep")))) THEN
  EXISTS_TAC `r:mg_jzero_class->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `jzero_rational_classes (k:A ring) (h:real->A) p` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[jzero_rational_classes; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:mg_jzero_class` THEN DISCH_TAC THEN
  USE_THEN "rep" (MP_TAC o SPEC `x:mg_jzero_class`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:mg_jzero_class` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yr") (LABEL_TAC "gd")) THEN
  USE_THEN "yr" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `group_div (jzero (k:A ring) (h:real->A) p) x (y:mg_jzero_class) IN
    jzero_rational_classes k h p`
  (LABEL_TAC "dt") THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rt" (MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "yr" ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[jzero_inertia_divisible; IN_ELIM_THM] THEN CONJ_TAC THENL
   [USE_THEN "dt" MP_TAC THEN
    REWRITE_TAC[jzero_rational_classes; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN
  USE_THEN "fixeq" (fun th -> REWRITE_TAC[GSYM th]) THEN
  W(fun gl ->
    MP_TAC(ISPECL (cv1_cover_args gl @ cv1_args gl ["ig"] @
       [`q EXP j`;
        `group_div (jzero (k:A ring) (h:real->A) p) x (y:mg_jzero_class)`])
      CURVE_COVER_GOOD_FIXED_ROOT)) THEN
  REWRITE_TAC[GSYM jzero] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cov" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "g0" ACCEPT_TAC;
      USE_THEN "inert" ACCEPT_TAC;
      USE_THEN "nz" MATCH_MP_TAC THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC COPRIME_EXP THEN
      ASM_SMT_TAC[DISTINCT_PRIME_COPRIME];
      USE_THEN "gd" ACCEPT_TAC;
      USE_THEN "tf" MATCH_MP_TAC THEN USE_THEN "dt" ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN SIMP_TAC[]);;

the_interface := mg_x0good_cover_saved_interface;;
type_invention_error := mg_x0good_cover_saved_tie;;
