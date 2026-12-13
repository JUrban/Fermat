(* ========================================================================= *)
(* The q-expansion curve of a level G at a place of an algebraic closure of  *)
(* the rationals: the action of the decomposition group, and the constant    *)
(* reduction with a frame.                                                   *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals (along h), (v,m) a place   *)
(* of k, G a subgroup of finite index of SL2(Z) with the translation. The    *)
(* function field is the q-expansion field of G over k,                      *)
(*   laurent_base_change (rational_field,k) h                                *)
(*     (qexp_function_field_c rational_field G),                             *)
(* a curve over k; the residue curve is the q-expansion field of G over the  *)
(* residue field of the place.                                               *)
(*                                                                           *)
(* ACL_QEXP_ACTION. The inertia group of the place is normal in its          *)
(* decomposition group. An element sg of the decomposition group keeps v     *)
(* and m; its coefficient map is a semilinear automorphism of the function   *)
(* field that fixes j, so it carries places to places; the coefficient maps  *)
(* compose on the places and on the classes of degree 0 (curve_pic0), on     *)
(* which they act by group homomorphisms.                                    *)
(*                                                                           *)
(* ACL_QEXP_SETTING. For a place over a prime p, under the reduction inputs  *)
(* and equal genera of the two curves: the Gauss valuation ring (w,r) of     *)
(* the function field with the place reduction is a constant reduction over  *)
(* the residue curve, taken over its field of constants with the inclusion;  *)
(* there are g residue places u in general position and constants a y in v,  *)
(* fixed by the inertia group, such that j - a y lies in w, is regular on    *)
(* the fibre of y and has a residue of order 1 at y; and a class of the      *)
(* kernel of the reduction map of the classes holds a divisor whose          *)
(* push-forward is principal. These are the antecedents of the theorem on a  *)
(* frame of coordinates for that kernel.                                     *)
(*                                                                           *)
(* How the proofs go. The action: the semilinear data of an element of the   *)
(* decomposition group (FLT/mg_red_decomposition.ml), CURVE_PLACE_IMAGE      *)
(* and CURVE_PIC0_IMAGE_HOMOMORPHISM of FLT/curvegalois.ml; the              *)
(* composition of coefficient maps is computed on the coefficients;          *)
(* normality: the inertia group is the kernel of the action on the residue   *)
(* field (DECOMPOSITION_GROUP_RESIDUE_HOMOMORPHISM). The setting: the        *)
(* constant reduction of FLT/mg_red_const.ml; the residue curve over         *)
(* its constants by the transport theorems for an isomorphic field of        *)
(* constants; off a finite set of residue places j - c has order 1 at y and  *)
(* every residue class has a lift fixed by inertia; general position by      *)
(* CURVE_GENERAL_POSITION_ORD; the kernel by the formula of the reduction    *)
(* map on a class.                                                           *)
(*                                                                           *)
(* General lemmas: FINITE_FAMILY_FINITE_INVARIANT.                           *)
(* ========================================================================= *)

let mg_acl_qexp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_one.ml";;
type_invention_error := false;;
needs "FLT/mg_red_decomposition.ml";;
type_invention_error := false;;
needs "FLT/mg_goodred_placemap.ml";;

let mg_acl_qexp_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A family ff tu y (tu in a set dg, y in a finite set u) is finite when     *)
(* ff tu y depends on tu only through the values ov tu y' (y' in u) of an    *)
(* invariant each of which has finitely many values on dg.                   *)
(* ------------------------------------------------------------------------- *)

let FINITE_FAMILY_FINITE_INVARIANT = prove
 (`!(dg:A->bool) (u:B->bool) (ff:A->B->C) (ov:A->B->D).
        FINITE u /\
        (!y. y IN u ==> FINITE (IMAGE (\tu. ov tu y) dg)) /\
        (!tu tu' y. tu IN dg /\ tu' IN dg /\ y IN u /\
                    (!y'. y' IN u ==> ov tu y' = ov tu' y')
                    ==> ff tu y = ff tu' y)
        ==> FINITE {f | ?tu y. tu IN dg /\ y IN u /\ f = ff tu y}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{f | ?tu y. tu IN dg /\ y IN u /\ f = (ff:A->B->C) tu y} =
    IMAGE (\p. ff (FST p) (SND p)) (dg CROSS u)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`\p:A#B. (ff:A->B->C) (FST p) (SND p)`;
    `\p:A#B. (IMAGE (\y. (y,(ov:A->B->D) (FST p) y)) u,SND p)`;
    `(dg:A->bool) CROSS (u:B->bool)`] FINITE_IMAGE_FACTOR) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{t | t SUBSET
           (u:B->bool) CROSS
           UNIONS (IMAGE (\y. IMAGE (\tu. (ov:A->B->D) tu y) dg) u)} CROSS
      u` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_CROSS THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_POWERSET THEN MATCH_MP_TAC FINITE_CROSS THEN
      ASM_REWRITE_TAC[FINITE_UNIONS] THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE];
      GEN_REWRITE_TAC I [SUBSET] THEN
      REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                  IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`tu:A`; `y:B`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS; IN_UNIONS;
                  EXISTS_IN_IMAGE] THEN
      X_GEN_TAC `y':B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `y':B` THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `tu:A` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`tu:A`; `y:B`; `tu':A`; `y':B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y1:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(y1:B,(ov:A->B->D) tu y1)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE ACTION AT LEVEL G. For an algebraic closure k of the rationals with a *)
(* valuation ring v with maximal ideal m and G of finite index with the      *)
(* translation: the inertia group of m is normal in the decomposition group; *)
(* an element sg of the decomposition group keeps v and m, its coefficient   *)
(* map is a semilinear automorphism of the q-expansion field of G over k     *)
(* that fixes j, so it carries places to places; these maps compose on       *)
(* places and on the classes of degree 0, where they act by homomorphisms.   *)
(* ------------------------------------------------------------------------- *)

let ACL_QEXP_ACTION = prove
 (`!(k:B ring) (h:real->B) v m G.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
     G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
         sl2_t IN G
     ==> field k /\ v subring_of k /\ m SUBSET v /\
         (group_carrier(inertia_group(rational_field,k) h (subring_generated k
           v) m)) normal_subgroup_of decomposition_group(rational_field,k) h m
           /\
         field_extension (k,(laurent_base_change (rational_field,k) h
           (qexp_function_field_c rational_field G))) (laurent_const k) /\
         (!P. curve_place (k,(laurent_base_change (rational_field,k) h
           (qexp_function_field_c rational_field G))) (laurent_const k) P ==>
           curve_place_degree (k,(laurent_base_change (rational_field,k) h
           (qexp_function_field_c rational_field G))) (laurent_const k) P = 1)
           /\
         (!a. a IN ring_carrier k
              ==> ring_sub (laurent_base_change (rational_field,k) h
                (qexp_function_field_c rational_field G)) (modular_jq k)
                (laurent_const k a) IN
                  ring_carrier (laurent_base_change (rational_field,k) h
                    (qexp_function_field_c rational_field G))) /\
         (!sg. sg IN (group_carrier(decomposition_group(rational_field,k) h m))
               ==> ring_automorphism k sg /\
                   (!a. a IN v ==> sg a IN v) /\
                   (!a. a IN m ==> sg a IN m) /\
                   (!a. a IN ring_carrier k ==> (sg a IN v <=> a IN v)) /\
                   ring_automorphism (laurent_base_change (rational_field,k) h
                     (qexp_function_field_c rational_field G))
                     (laurent_coeffmap (k,k) sg) /\
                   (!c. c IN ring_carrier k
                        ==> laurent_coeffmap (k,k) sg (laurent_const k c) =
                            laurent_const k (sg c)) /\
                   (!a. a IN ring_carrier k
                        ==> laurent_coeffmap (k,k) sg (ring_sub
                          (laurent_base_change (rational_field,k) h
                          (qexp_function_field_c rational_field G)) (modular_jq
                          k) (laurent_const k a)) =
                            ring_sub (laurent_base_change (rational_field,k) h
                              (qexp_function_field_c rational_field G))
                              (modular_jq k) (laurent_const k (sg a))) /\
                   (!P. curve_place (k,(laurent_base_change (rational_field,k)
                     h (qexp_function_field_c rational_field G)))
                     (laurent_const k) P ==> curve_place
                     (k,(laurent_base_change (rational_field,k) h
                     (qexp_function_field_c rational_field G))) (laurent_const
                     k) (IMAGE (laurent_coeffmap (k,k) sg) P))) /\
         (!P. curve_place (k,(laurent_base_change (rational_field,k) h
           (qexp_function_field_c rational_field G))) (laurent_const k) P ==>
           IMAGE (laurent_coeffmap (k,k) I) P = P) /\
         (!sg tu P.
             sg IN (group_carrier(decomposition_group(rational_field,k) h m))
               /\ tu IN (group_carrier(decomposition_group(rational_field,k) h
               m)) /\ curve_place (k,(laurent_base_change (rational_field,k) h
               (qexp_function_field_c rational_field G))) (laurent_const k) P
             ==> IMAGE (laurent_coeffmap (k,k) (sg o tu)) P =
                 IMAGE (laurent_coeffmap (k,k) sg) (IMAGE (laurent_coeffmap
                   (k,k) tu) P)) /\
         (!sg P. sg IN (group_carrier(decomposition_group(rational_field,k) h
           m)) /\ P IN (group_carrier(curve_pic0 (k,(laurent_base_change
           (rational_field,k) h (qexp_function_field_c rational_field G)))
           (laurent_const k))) ==> IMAGE (frag_extend (frag_of o IMAGE
           (laurent_coeffmap (k,k) sg))) P IN (group_carrier(curve_pic0
           (k,(laurent_base_change (rational_field,k) h (qexp_function_field_c
           rational_field G))) (laurent_const k)))) /\
         (!P. P IN (group_carrier(curve_pic0 (k,(laurent_base_change
           (rational_field,k) h (qexp_function_field_c rational_field G)))
           (laurent_const k)))
              ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k)
                I))) P = P) /\
         (!sg tu P.
             sg IN (group_carrier(decomposition_group(rational_field,k) h m))
               /\ tu IN (group_carrier(decomposition_group(rational_field,k) h
               m)) /\ P IN (group_carrier(curve_pic0 (k,(laurent_base_change
               (rational_field,k) h (qexp_function_field_c rational_field G)))
               (laurent_const k)))
             ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k)
               (sg o tu)))) P =
                 IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k)
                   sg))) (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
                   (k,k) tu))) P)) /\
         (!sg P Q.
             sg IN (group_carrier(decomposition_group(rational_field,k) h m))
               /\ P IN (group_carrier(curve_pic0 (k,(laurent_base_change
               (rational_field,k) h (qexp_function_field_c rational_field G)))
               (laurent_const k))) /\ Q IN (group_carrier(curve_pic0
               (k,(laurent_base_change (rational_field,k) h
               (qexp_function_field_c rational_field G))) (laurent_const k)))
             ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k)
               sg))) ((group_mul(curve_pic0 (k,(laurent_base_change
               (rational_field,k) h (qexp_function_field_c rational_field G)))
               (laurent_const k))) P Q) = (group_mul(curve_pic0
               (k,(laurent_base_change (rational_field,k) h
               (qexp_function_field_c rational_field G))) (laurent_const k)))
               (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k)
               sg))) P) (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
               (k,k) sg))) Q))`,
 (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `(G:mat2->bool)`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let e = SYM(el 3 (CONJUNCTS th)) in
    let th' = PURE_REWRITE_RULE[e] th in
    LABEL_TAC "lqs" e THEN
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th')))
     ["fk",0; "fe",4; "dg1",9]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` (LABEL_TAC "vs") THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:B ring) v) = v`
  (LABEL_TAC "cv") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:B ring) v) m`
  (LABEL_TAC "mi") THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field (laurent_base_change (rational_field,k:B ring) h
    (qexp_function_field_c rational_field (G:mat2->bool)))` (LABEL_TAC "fl")
    THENL
   [USE_THEN "fe" (fun th -> MESON_TAC[th; field_extension]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN (group_carrier(decomposition_group(rational_field,k:B ring) h
     m))
         ==> ring_automorphism (k:B ring) sg /\
             (!a. a IN v ==> sg a IN v) /\
             ring_automorphism (laurent_base_change (rational_field,k:B ring) h
               (qexp_function_field_c rational_field (G:mat2->bool)))
               (laurent_coeffmap (k:B ring,k) sg) /\
             (!c. c IN ring_carrier k
                  ==> laurent_coeffmap (k:B ring,k) sg (laurent_const k c) =
                    laurent_const k (sg c)) /\
             ring_homomorphism (k,k) sg`
  (LABEL_TAC "dgd") THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`; `(G:mat2->bool)`;
       `sg:B->B`]
     QEXP_DECOMPOSITION_SEMILINEAR_DATA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "lqs" (fun e -> PURE_REWRITE_TAC[e]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P z. curve_place (k:B ring,(laurent_base_change (rational_field,k:B ring)
     h (qexp_function_field_c rational_field (G:mat2->bool)))) (laurent_const
     (k:B ring)) P /\ z IN P ==> z IN ring_carrier(laurent_field (k:B ring))`
  (LABEL_TAC "pls") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_SUBSET_LAURENT
     THEN
    EXISTS_TAC `(G:mat2->bool)` THEN USE_THEN "lqs" (fun e ->
      PURE_REWRITE_TAC[e]) THEN
    FIRST_X_ASSUM(MP_TAC o el 3 o CONJUNCTS o MATCH_MP CURVE_PLACE_IMP) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k:B ring,(laurent_base_change (rational_field,k:B ring) h
     (qexp_function_field_c rational_field (G:mat2->bool)))) (laurent_const
     (k:B ring)) P ==> IMAGE (laurent_coeffmap (k:B ring,k) I) P = P`
  (LABEL_TAC "pI") THENL
   [X_GEN_TAC `P:((((1->num)->B) # ((1->num)->B) -> bool) -> bool)` THEN
     DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM IMAGE_I] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `z:(((1->num)->B) # ((1->num)->B) -> bool)` THEN DISCH_TAC THEN
    REWRITE_TAC[laurent_coeffmap; I_THM] THEN
    MATCH_MP_TAC LAURENT_OF_COEFF THEN
    USE_THEN "fk" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pls" MATCH_MP_TAC THEN EXISTS_TAC `P:((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg tu P. sg IN (group_carrier(decomposition_group(rational_field,k:B ring)
     h m)) /\ tu IN (group_carrier(decomposition_group(rational_field,k:B ring)
     h m)) /\ curve_place (k:B ring,(laurent_base_change (rational_field,k:B
     ring) h (qexp_function_field_c rational_field (G:mat2->bool))))
     (laurent_const (k:B ring)) P
              ==> IMAGE (laurent_coeffmap (k:B ring,k) (sg o tu)) P =
                  IMAGE (laurent_coeffmap (k:B ring,k) sg) (IMAGE
                    (laurent_coeffmap (k:B ring,k) tu) P)`
  (LABEL_TAC "pc") THENL
   [MAP_EVERY X_GEN_TAC [`sg:B->B`; `tu:B->B`; `P:((((1->num)->B) #
     ((1->num)->B) -> bool) -> bool)`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `z:(((1->num)->B) # ((1->num)->B) -> bool)` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
    ONCE_REWRITE_TAC[laurent_coeffmap] THEN AP_TERM_TAC THEN ABS_TAC THEN
    REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `tu:B->B`; `z:(((1->num)->B) #
      ((1->num)->B) -> bool)`]
      LAURENT_COEFFMAP) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    USE_THEN "fk" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "dgd" (MP_TAC o SPEC `tu:B->B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "pls" MATCH_MP_TAC THEN EXISTS_TAC `P:((((1->num)->B) #
        ((1->num)->B) -> bool) -> bool)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
 (SUBGOAL_THEN
   `!sg. sg IN (group_carrier(decomposition_group(rational_field,k:B ring) h
     m)) ==> group_homomorphism (curve_pic0 (k:B ring,(laurent_base_change
     (rational_field,k:B ring) h (qexp_function_field_c rational_field
     (G:mat2->bool)))) (laurent_const (k:B ring)),curve_pic0 (k:B
     ring,(laurent_base_change (rational_field,k:B ring) h
     (qexp_function_field_c rational_field (G:mat2->bool)))) (laurent_const
     (k:B ring))) (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
     ring,k) sg))))`
  (LABEL_TAC "ph") THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    USE_THEN "dgd" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN
    EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P e w. P IN (group_carrier(curve_pic0 (k:B ring,(laurent_base_change
     (rational_field,k:B ring) h (qexp_function_field_c rational_field
     (G:mat2->bool)))) (laurent_const (k:B ring)))) /\ e IN P /\ w IN
     frag_support e ==> curve_place (k:B ring,(laurent_base_change
     (rational_field,k:B ring) h (qexp_function_field_c rational_field
     (G:mat2->bool)))) (laurent_const (k:B ring)) w`
  (LABEL_TAC "jm") THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "fl" (fun th -> REWRITE_TAC[MATCH_MP CURVE_PIC0 th]) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [IN_ELIM_THM] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag)`
       STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:B ring`; `(laurent_base_change (rational_field,k:B ring)
      h (qexp_function_field_c rational_field (G:mat2->bool)))`;
      `(laurent_const (k:B ring))`; `d:(((((1->num)->B) # ((1->num)->B) ->
      bool) -> bool)frag)`; `e:(((((1->num)->B) # ((1->num)->B) -> bool) ->
      bool)frag)`]
      CURVE_PIC0_COSET_MEMBER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(e:(((((1->num)->B) # ((1->num)->B)
       -> bool) -> bool)frag)) IN P` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]) THEN
 (REPEAT CONJ_TAC THENL
   [USE_THEN "fk" ACCEPT_TAC;
    USE_THEN "vs" ACCEPT_TAC;
    USE_THEN "mi" (MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`h:real->B`; `rational_field`; `k:B ring`;
      `subring_generated (k:B ring) v`; `m:B->bool`]
     DECOMPOSITION_GROUP_RESIDUE_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "dgd" (MP_TAC o SPEC `f:B->B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o MATCH_MP NORMAL_SUBGROUP_GROUP_KERNEL) SUBST1_TAC) THEN
    REWRITE_TAC[];
    USE_THEN "fe" ACCEPT_TAC;
    USE_THEN "dg1" ACCEPT_TAC;
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    USE_THEN "lqs" (fun e -> MP_TAC(PURE_REWRITE_RULE[e]
     (ISPECL [`k:B ring`; `(G:mat2->bool)`; `a:B`] QEXP_JQ_SUB_CONST))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC;
    USE_THEN "pI" ACCEPT_TAC;
    USE_THEN "pc" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`sg:B->B`; `P:(((((1->num)->B) # ((1->num)->B) ->
      bool) -> bool)frag -> bool)`] THEN STRIP_TAC THEN
    USE_THEN "ph" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `P:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag ->
      bool)` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM IMAGE_I] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `e:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag)` THEN
      DISCH_TAC THEN REWRITE_TAC[I_THM] THEN
    GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `w:((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN USE_THEN "pI" MATCH_MP_TAC THEN
    USE_THEN "jm" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`P:(((((1->num)->B) # ((1->num)->B) -> bool) ->
      bool)frag -> bool)`; `e:(((((1->num)->B) # ((1->num)->B) -> bool) ->
      bool)frag)`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`sg:B->B`; `tu:B->B`; `P:(((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)frag -> bool)`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `e:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag)` THEN
      DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    TRANS_TAC EQ_TRANS
     `frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg o
       laurent_coeffmap (k:B ring,k) tu)) (e:(((((1->num)->B) # ((1->num)->B)
       -> bool) -> bool)frag))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `w:((((1->num)->B) #
       ((1->num)->B) -> bool) -> bool)` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN REWRITE_TAC[IMAGE_o] THEN
      USE_THEN "pc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "jm" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`P:(((((1->num)->B) # ((1->num)->B) -> bool) ->
        bool)frag -> bool)`; `e:(((((1->num)->B) # ((1->num)->B) -> bool) ->
        bool)frag)`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FRAG_EXTEND_IMAGE_COMPOSE; o_THM]];
    MAP_EVERY X_GEN_TAC [`sg:B->B`; `P:(((((1->num)->B) # ((1->num)->B) ->
      bool) -> bool)frag -> bool)`; `Q:(((((1->num)->B) # ((1->num)->B) ->
      bool) -> bool)frag -> bool)`] THEN STRIP_TAC THEN
    USE_THEN "ph" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN ASM_REWRITE_TAC[]]) THEN
 (X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
  USE_THEN "dgd" (MP_TAC o SPEC `sg:B->B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    UNDISCH_TAC `(sg:B->B) IN
      (group_carrier(decomposition_group(rational_field,k:B ring) h m))` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN EQ_TAC THENL
     [ALL_TAC;
      DISCH_TAC THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC)] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`decomposition_group(rational_field,k:B ring) h m`;
      `sg:B->B`] GROUP_INV) THEN
    MP_TAC(ISPECL [`decomposition_group(rational_field,k:B ring) h m`;
      `sg:B->B`] GROUP_MUL_LINV) THEN
    ASM_REWRITE_TAC[CONJUNCT2 DECOMPOSITION_GROUP] THEN
    DISCH_THEN(MP_TAC o C AP_THM `a:B`) THEN REWRITE_TAC[o_THM; I_THM] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "dgd" (MP_TAC o SPEC `inverse (sg:B->B)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(sg:B->B) a` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    USE_THEN "lqs" (fun e -> MP_TAC(PURE_REWRITE_RULE[e]
     (ISPECL [`k:B ring`; `(G:mat2->bool)`; `sg:B->B`; `a:B`]
       QEXP_COEFFMAP_JQ_SUB_CONST))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    X_GEN_TAC `P:((((1->num)->B) # ((1->num)->B) -> bool) -> bool)` THEN
      DISCH_TAC THEN MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
    EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* THE SETTING AT LEVEL G. For an algebraic closure k of the rationals with  *)
(* a place (v,m) over p, G of finite index with the translation, under the   *)
(* reduction inputs and equal genera: the q-expansion field of G over k with *)
(* its Gauss valuation ring (w,r) and the place reduction is a constant      *)
(* reduction of a curve, and there are g residue places u in general         *)
(* position with constants a y in v, fixed by the inertia group, such that   *)
(* j - a y is in w, regular on the fibre of y, with residue of order 1 at y  *)
(* (the antecedent of the frame theorem, in its words); a class of the       *)
(* kernel of the reduction map holds a divisor with principal reduction.     *)
(* ------------------------------------------------------------------------- *)

let ACL_QEXP_SETTING = prove
 (`!(k:B ring) (h:real->B) p v m G.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     prime p /\ valuation_lies_over k (v,m) p /\
     G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
         sl2_t IN G /\
     reduction_inputs_qexp_mod_l k h (v,m) G /\
     curve_genus ((quotient_ring (subring_generated k v)
       m),(qexp_function_field_c (quotient_ring (subring_generated k v) m) G))
       (laurent_const (quotient_ring (subring_generated k v) m)) = curve_genus
       (k,(laurent_base_change (rational_field,k) h (qexp_function_field_c
       rational_field G))) (laurent_const k)
     ==> ?(w:((((1->num)->B) # ((1->num)->B) -> bool) -> bool))
       (r:((((1->num)->B) # ((1->num)->B) -> bool) -> (((1->num)->(B->bool)) #
       ((1->num)->(B->bool)) -> bool))) (u:(((((1->num)->(B->bool)) #
       ((1->num)->(B->bool)) -> bool) -> bool) -> bool))
       (a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) -> bool) ->
       B)).
          (field_extension (k,(laurent_base_change (rational_field,k) h
            (qexp_function_field_c rational_field G))) (laurent_const k) /\
            algebraically_closed_field k /\
           curve_over (k,(laurent_base_change (rational_field,k) h
             (qexp_function_field_c rational_field G))) (laurent_const k) /\
           finitely_generated_extension (k,(laurent_base_change
             (rational_field,k) h (qexp_function_field_c rational_field G)))
             (laurent_const k) /\
           valuation_subring k v /\
           regular_prolongation (k,(laurent_base_change (rational_field,k) h
             (qexp_function_field_c rational_field G))) (laurent_const k) v
             ((qexp_function_field_c (quotient_ring (subring_generated k v) m)
             G),(laurent_const (quotient_ring (subring_generated k v) m) o
             ring_coset (subring_generated k v) m)) (w,r) /\
           curve_over (subfield_generated (qexp_function_field_c (quotient_ring
             (subring_generated k v) m) G) (IMAGE (laurent_const (quotient_ring
             (subring_generated k v) m) o ring_coset (subring_generated k v) m)
             v),(qexp_function_field_c (quotient_ring (subring_generated k v)
             m) G)) I /\
           finitely_generated_extension (subfield_generated
             (qexp_function_field_c (quotient_ring (subring_generated k v) m)
             G) (IMAGE (laurent_const (quotient_ring (subring_generated k v) m)
             o ring_coset (subring_generated k v) m) v),(qexp_function_field_c
             (quotient_ring (subring_generated k v) m) G)) I /\
           (!P. curve_place (k,(laurent_base_change (rational_field,k) h
             (qexp_function_field_c rational_field G))) (laurent_const k) P ==>
             curve_place (subfield_generated (qexp_function_field_c
             (quotient_ring (subring_generated k v) m) G) (IMAGE (laurent_const
             (quotient_ring (subring_generated k v) m) o ring_coset
             (subring_generated k v) m) v),(qexp_function_field_c
             (quotient_ring (subring_generated k v) m) G)) I
             ((place_reduction_qexp_mod_l k h (v,m) G) P)) /\
           (!f d. f IN w /\ ~(r f = ring_0 (qexp_function_field_c
             (quotient_ring (subring_generated k v) m) G)) /\
                  d IN group_carrier (free_abelian_group {P | curve_place
                    (k,(laurent_base_change (rational_field,k) h
                    (qexp_function_field_c rational_field G))) (laurent_const
                    k) P}) /\
                  (!P. curve_place (k,(laurent_base_change (rational_field,k) h
                    (qexp_function_field_c rational_field G))) (laurent_const
                    k) P ==> dest_frag d P = curve_ord (laurent_base_change
                    (rational_field,k) h (qexp_function_field_c rational_field
                    G)) P f)
                  ==> !q. curve_place (subfield_generated
                    (qexp_function_field_c (quotient_ring (subring_generated k
                    v) m) G) (IMAGE (laurent_const (quotient_ring
                    (subring_generated k v) m) o ring_coset (subring_generated
                    k v) m) v),(qexp_function_field_c (quotient_ring
                    (subring_generated k v) m) G)) I q
                          ==> dest_frag (frag_extend (frag_of o
                            (place_reduction_qexp_mod_l k h (v,m) G)) d) q =
                              curve_ord (qexp_function_field_c (quotient_ring
                                (subring_generated k v) m) G) q (r f)) /\
           curve_genus (k,(laurent_base_change (rational_field,k) h
             (qexp_function_field_c rational_field G))) (laurent_const k) =
             curve_genus (subfield_generated (qexp_function_field_c
             (quotient_ring (subring_generated k v) m) G) (IMAGE (laurent_const
             (quotient_ring (subring_generated k v) m) o ring_coset
             (subring_generated k v) m) v),(qexp_function_field_c
             (quotient_ring (subring_generated k v) m) G)) I /\
           FINITE u /\ CARD u = curve_genus (k,(laurent_base_change
             (rational_field,k) h (qexp_function_field_c rational_field G)))
             (laurent_const k) /\
           (!y. y IN u ==> curve_place (subfield_generated
             (qexp_function_field_c (quotient_ring (subring_generated k v) m)
             G) (IMAGE (laurent_const (quotient_ring (subring_generated k v) m)
             o ring_coset (subring_generated k v) m) v),(qexp_function_field_c
             (quotient_ring (subring_generated k v) m) G)) I y) /\
           (!x. x IN ring_carrier (qexp_function_field_c (quotient_ring
             (subring_generated k v) m) G) /\
                (!y. curve_place (subfield_generated (qexp_function_field_c
                  (quotient_ring (subring_generated k v) m) G) (IMAGE
                  (laurent_const (quotient_ring (subring_generated k v) m) o
                  ring_coset (subring_generated k v) m)
                  v),(qexp_function_field_c (quotient_ring (subring_generated k
                  v) m) G)) I y /\ ~(y IN u) ==> &0 <= curve_ord
                  (qexp_function_field_c (quotient_ring (subring_generated k v)
                  m) G) y x) /\
                (!y. y IN u ==> -- &1 <= curve_ord (qexp_function_field_c
                  (quotient_ring (subring_generated k v) m) G) y x)
                ==> x IN IMAGE (laurent_const (quotient_ring (subring_generated
                  k v) m) o ring_coset (subring_generated k v) m) v) /\
           (!y. y IN u
                ==> (ring_sub (laurent_base_change (rational_field,k) h
                  (qexp_function_field_c rational_field G)) (modular_jq k)
                  (laurent_const k ((a:(((((1->num)->(B->bool)) #
                  ((1->num)->(B->bool)) -> bool) -> bool) -> B)) y))) IN w /\
                    (!P. curve_place (k,(laurent_base_change (rational_field,k)
                      h (qexp_function_field_c rational_field G)))
                      (laurent_const k) P /\ (place_reduction_qexp_mod_l k h
                      (v,m) G) P = y ==> (ring_sub (laurent_base_change
                      (rational_field,k) h (qexp_function_field_c
                      rational_field G)) (modular_jq k) (laurent_const k
                      ((a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
                      bool) -> bool) -> B)) y))) IN P) /\
                    curve_ord (qexp_function_field_c (quotient_ring
                      (subring_generated k v) m) G) y (r (ring_sub
                      (laurent_base_change (rational_field,k) h
                      (qexp_function_field_c rational_field G)) (modular_jq k)
                      (laurent_const k ((a:(((((1->num)->(B->bool)) #
                      ((1->num)->(B->bool)) -> bool) -> bool) -> B)) y)))) =
                      &1) /\
           (?a. a IN v /\ ~(a = ring_0 k) /\ ~(ring_inv k a IN v))) /\
          (!P. P IN (group_carrier(curve_pic0 (k,(laurent_base_change
            (rational_field,k) h (qexp_function_field_c rational_field G)))
            (laurent_const k))) /\ (reduction_qexp_mod_l k h (v,m) G) P =
            (group_id(curve_pic0 ((quotient_ring (subring_generated k v)
            m),(qexp_function_field_c (quotient_ring (subring_generated k v) m)
            G)) (laurent_const (quotient_ring (subring_generated k v) m))))
               ==> ?d. d IN P /\
                       frag_extend (frag_of o (place_reduction_qexp_mod_l k h
                         (v,m) G)) d IN
                       curve_principal_divisors (subfield_generated
                         (qexp_function_field_c (quotient_ring
                         (subring_generated k v) m) G) (IMAGE (laurent_const
                         (quotient_ring (subring_generated k v) m) o ring_coset
                         (subring_generated k v) m) v),(qexp_function_field_c
                         (quotient_ring (subring_generated k v) m) G)) I) /\
          (!y. y IN u
               ==> a y IN v /\ !sg. sg IN
                 (group_carrier(inertia_group(rational_field,k) h
                 (subring_generated k v) m)) ==> sg (a y) = a y) /\
          (!y. y IN u ==> curve_place ((quotient_ring (subring_generated k v)
            m),(qexp_function_field_c (quotient_ring (subring_generated k v) m)
            G)) (laurent_const (quotient_ring (subring_generated k v) m)) y)`,
 (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `(G:mat2->bool)`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let e = SYM(el 3 (CONJUNCTS th)) in
    let th' = PURE_REWRITE_RULE[e] th in
    LABEL_TAC "lqs" e THEN
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th')))
     ["fk",0; "c0",2; "fe",4; "jc",5; "fin",7; "co",8; "dg1",9]) THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `(G:mat2->bool)`]
    QEXP_RESIDUE_CURVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["vs",0; "cv",1; "mi",2; "ch",3; "sj",4; "ackb",5; "fkb",6; "feb",8;
      "jcb",9; "finb",11; "cob",12]) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
    `(G:mat2->bool)`]
    EXISTS_CONSTANT_REDUCTION_PIC0_MAP_EQ_REDUCTION_QEXP_MOD_L) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((((1->num)->B) # ((1->num)->B) -> bool) ->
    bool)` (X_CHOOSE_THEN `r:((((1->num)->B) # ((1->num)->B) -> bool) ->
    (((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool))`
   (CONJUNCTS_THEN2 (LABEL_TAC "rp") (CONJUNCTS_THEN2 (LABEL_TAC "pl")
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 (LABEL_TAC "redl")
       (LABEL_TAC "int"))))))) THEN
  SUBGOAL_THEN `finitely_generated_extension (k:B ring,(laurent_base_change
    (rational_field,k:B ring) h (qexp_function_field_c rational_field
    (G:mat2->bool)))) (laurent_const (k:B ring))`
  (LABEL_TAC "fg") THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `(modular_jq (k:B ring))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_extension ((quotient_ring (subring_generated
    (k:B ring) v) m),(qexp_function_field_c (quotient_ring (subring_generated
    (k:B ring) v) m) (G:mat2->bool))) (laurent_const (quotient_ring
    (subring_generated (k:B ring) v) m))`
  (LABEL_TAC "fgb") THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `(modular_jq (quotient_ring (subring_generated (k:B ring) v)
      m))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (qexp_function_field_c (quotient_ring (subring_generated
    (k:B ring) v) m) (G:mat2->bool)) /\ ring_homomorphism ((quotient_ring
    (subring_generated (k:B ring) v) m),(qexp_function_field_c (quotient_ring
    (subring_generated (k:B ring) v) m) (G:mat2->bool))) (laurent_const
    (quotient_ring (subring_generated (k:B ring) v) m))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "feb" (fun th ->
      MESON_TAC[th; field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (laurent_const (quotient_ring (subring_generated (k:B
    ring) v) m) o ring_coset (subring_generated (k:B ring) v) m) v = IMAGE
    (laurent_const (quotient_ring (subring_generated (k:B ring) v) m))
    (ring_carrier (quotient_ring (subring_generated (k:B ring) v) m))`
  (LABEL_TAC "imc") THENL
   [REWRITE_TAC[IMAGE_o] THEN AP_TERM_TAC THEN
    USE_THEN "mi" (fun th ->
      REWRITE_TAC[MATCH_MP (CONJUNCT1 QUOTIENT_RING) th]) THEN
    USE_THEN "cv" (fun th -> REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "imc" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`(laurent_const (quotient_ring (subring_generated (k:B ring)
    v) m))`; `(quotient_ring (subring_generated (k:B ring) v) m)`;
    `(qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
    (G:mat2->bool))`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sfi") (LABEL_TAC "iso")) THEN
  SUBGOAL_THEN `field_extension (subfield_generated (qexp_function_field_c
    (quotient_ring (subring_generated (k:B ring) v) m) (G:mat2->bool)) (IMAGE
    (laurent_const (quotient_ring (subring_generated (k:B ring) v) m))
    (ring_carrier (quotient_ring (subring_generated (k:B ring) v)
    m))),(qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
    m) (G:mat2->bool))) I` (LABEL_TAC "fec") THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. curve_place (subfield_generated (qexp_function_field_c
    (quotient_ring (subring_generated (k:B ring) v) m) (G:mat2->bool)) (IMAGE
    (laurent_const (quotient_ring (subring_generated (k:B ring) v) m))
    (ring_carrier (quotient_ring (subring_generated (k:B ring) v)
    m))),(qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
    m) (G:mat2->bool))) I y <=> curve_place ((quotient_ring (subring_generated
    (k:B ring) v) m),(qexp_function_field_c (quotient_ring (subring_generated
    (k:B ring) v) m) (G:mat2->bool))) (laurent_const (quotient_ring
    (subring_generated (k:B ring) v) m)) y`
  (LABEL_TAC "pleq") THENL
   [MP_TAC(ISPECL
     [`(quotient_ring (subring_generated (k:B ring) v) m)`; `subfield_generated
       (qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
       m) (G:mat2->bool)) (IMAGE (laurent_const (quotient_ring
       (subring_generated (k:B ring) v) m)) (ring_carrier (quotient_ring
       (subring_generated (k:B ring) v) m)))`;
      `(qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
        m) (G:mat2->bool))`; `(qexp_function_field_c (quotient_ring
        (subring_generated (k:B ring) v) m) (G:mat2->bool))`; `(laurent_const
        (quotient_ring (subring_generated (k:B ring) v) m))`;
        `I:(((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
        bool)->(((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)`;
        `(laurent_const (quotient_ring (subring_generated (k:B ring) v) m))`;
        `I:(((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
        bool)->(((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)`]
     CURVE_PLACE_TRANSPORT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_ISOMORPHISM_I; I_THM]; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_I] THEN SMT_TAC[];
    ALL_TAC]) THEN
 (SUBGOAL_THEN `curve_over (subfield_generated (qexp_function_field_c
    (quotient_ring (subring_generated (k:B ring) v) m) (G:mat2->bool)) (IMAGE
    (laurent_const (quotient_ring (subring_generated (k:B ring) v) m))
    (ring_carrier (quotient_ring (subring_generated (k:B ring) v)
    m))),(qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
    m) (G:mat2->bool))) I` (LABEL_TAC "coc") THENL
   [MP_TAC(ISPECL
     [`(quotient_ring (subring_generated (k:B ring) v) m)`; `subfield_generated
       (qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
       m) (G:mat2->bool)) (IMAGE (laurent_const (quotient_ring
       (subring_generated (k:B ring) v) m)) (ring_carrier (quotient_ring
       (subring_generated (k:B ring) v) m)))`;
      `(qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
        m) (G:mat2->bool))`; `(laurent_const (quotient_ring (subring_generated
        (k:B ring) v) m))`; `I:(((1->num)->(B->bool)) # ((1->num)->(B->bool))
        -> bool)->(((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)`;
        `(laurent_const (quotient_ring (subring_generated (k:B ring) v) m))`]
     CURVE_OVER_CONSTANT_FIELD_TRANSPORT_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "cob" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_extension (subfield_generated
    (qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
    (G:mat2->bool)) (IMAGE (laurent_const (quotient_ring (subring_generated
    (k:B ring) v) m)) (ring_carrier (quotient_ring (subring_generated (k:B
    ring) v) m))),(qexp_function_field_c (quotient_ring (subring_generated (k:B
    ring) v) m) (G:mat2->bool))) I` (LABEL_TAC "fgc") THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `(modular_jq (quotient_ring (subring_generated (k:B ring) v)
      m))` THEN
    USE_THEN "fec" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "jcb" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sfi" (fun th ->
      REWRITE_TAC[IMAGE_I; MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD th])
    THEN USE_THEN "finb" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_genus (k:B ring,(laurent_base_change (rational_field,k:B ring) h
     (qexp_function_field_c rational_field (G:mat2->bool)))) (laurent_const
     (k:B ring)) = curve_genus (subfield_generated (qexp_function_field_c
     (quotient_ring (subring_generated (k:B ring) v) m) (G:mat2->bool)) (IMAGE
     (laurent_const (quotient_ring (subring_generated (k:B ring) v) m))
     (ring_carrier (quotient_ring (subring_generated (k:B ring) v)
     m))),(qexp_function_field_c (quotient_ring (subring_generated (k:B ring)
     v) m) (G:mat2->bool))) I`
  (LABEL_TAC "gen") THENL
   [MP_TAC(ISPECL
     [`(quotient_ring (subring_generated (k:B ring) v) m)`; `subfield_generated
       (qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
       m) (G:mat2->bool)) (IMAGE (laurent_const (quotient_ring
       (subring_generated (k:B ring) v) m)) (ring_carrier (quotient_ring
       (subring_generated (k:B ring) v) m)))`;
      `(qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
        m) (G:mat2->bool))`; `(laurent_const (quotient_ring (subring_generated
        (k:B ring) v) m))`; `I:(((1->num)->(B->bool)) # ((1->num)->(B->bool))
        -> bool)->(((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)`;
        `(laurent_const (quotient_ring (subring_generated (k:B ring) v) m))`]
     CURVE_GENUS_PIC0_CONSTANT_FIELD_TRANSPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "rp" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["wv",0; "cw0",1; "rh",2; "rv",5]) THEN
  SUBGOAL_THEN `(w:((((1->num)->B) # ((1->num)->B) -> bool) -> bool))
    subring_of (laurent_base_change (rational_field,k:B ring) h
    (qexp_function_field_c rational_field (G:mat2->bool)))` (LABEL_TAC "ws")
    THENL
   [USE_THEN "wv" (fun th -> MESON_TAC[th; valuation_subring]); ALL_TAC] THEN
  USE_THEN "rh" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  USE_THEN "ws" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["rc",0; "r1",2; "rneg",3; "radd",4; "rmul",5]) THEN
  SUBGOAL_THEN
   `!x y. x IN w /\ y IN w
          ==> (r:((((1->num)->B) # ((1->num)->B) -> bool) ->
            (((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool))) (ring_sub
            (laurent_base_change (rational_field,k:B ring) h
            (qexp_function_field_c rational_field (G:mat2->bool))) x y) =
            ring_sub (qexp_function_field_c (quotient_ring (subring_generated
            (k:B ring) v) m) (G:mat2->bool)) (r x) (r y)`
  (LABEL_TAC "rsub") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    USE_THEN "radd" (MP_TAC o SPECL [`x:(((1->num)->B) # ((1->num)->B) ->
      bool)`; `ring_neg (laurent_base_change (rational_field,k:B ring) h
      (qexp_function_field_c rational_field (G:mat2->bool))) (y:(((1->num)->B)
      # ((1->num)->B) -> bool))`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_NEG THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN USE_THEN "rneg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(modular_jq (k:B ring)) IN w /\ (r:((((1->num)->B) #
    ((1->num)->B) -> bool) -> (((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
    bool))) (modular_jq (k:B ring)) = (modular_jq (quotient_ring
    (subring_generated (k:B ring) v) m))` STRIP_ASSUME_TAC THENL
   [USE_THEN "int" (MP_TAC o SPEC `(modular_jq (k:B ring))`) THEN
    ANTS_TAC THENL
     [USE_THEN "jc" (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPEC `k:B ring` MODULAR_JQ) THEN
      USE_THEN "fk" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
      GEN_TAC THEN COND_CASES_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_INT THEN USE_THEN "vs" ACCEPT_TAC;
        USE_THEN "vs" (fun th -> MESON_TAC[th; subring_of])];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_JQ_COEFFMAP_INTEGRAL THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN v
        ==> a IN ring_carrier (k:B ring) /\ laurent_const k a IN
          (w:((((1->num)->B) # ((1->num)->B) -> bool) -> bool)) /\
            (r:((((1->num)->B) # ((1->num)->B) -> bool) ->
              (((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)))
              (laurent_const k a) = (laurent_const (quotient_ring
              (subring_generated (k:B ring) v) m)) (ring_coset
              (subring_generated (k:B ring) v) m a)`
  (LABEL_TAC "cwv") THENL
   [X_GEN_TAC `a0:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a0:B) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(a0:B) IN v` THEN
      USE_THEN "vs" (fun th -> SMT_TAC[th; subring_of; SUBSET]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "cw0" (MP_TAC o SPEC `a0:B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "rv" (MP_TAC o SPEC `a0:B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[o_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
    `(G:mat2->bool)`;
                 `p:num`] REDUCTION_QEXP_MOD_L_GOOD_PLACES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bad:((((1->num)->(B->bool)) # ((1->num)->(B->bool))
    -> bool) -> bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bf") (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "gp")))) THEN
  MP_TAC(ISPECL [`(quotient_ring (subring_generated (k:B ring) v) m)`;
    `(qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
    (G:mat2->bool))`; `(laurent_const (quotient_ring (subring_generated (k:B
    ring) v) m))`; `bad:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
    bool) -> bool)->bool`]
    CURVE_GENERAL_POSITION_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(((((1->num)->(B->bool)) # ((1->num)->(B->bool))
    -> bool) -> bool) -> bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "uf") (CONJUNCTS_THEN2 (LABEL_TAC "up")
     (CONJUNCTS_THEN2 (LABEL_TAC "uc") (LABEL_TAC "ug"))))) THEN
  SUBGOAL_THEN
   `?a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) -> bool) ->
     B).
       !y. y IN u
           ==> a y IN v /\
               (!sg. sg IN (group_carrier(inertia_group(rational_field,k:B
                 ring) h (subring_generated k v) m)) ==> sg (a y) = a y) /\
               curve_ord (qexp_function_field_c (quotient_ring
                 (subring_generated (k:B ring) v) m) (G:mat2->bool)) y
                (ring_sub (qexp_function_field_c (quotient_ring
                  (subring_generated (k:B ring) v) m) (G:mat2->bool))
                  (modular_jq (quotient_ring (subring_generated (k:B ring) v)
                  m)) ((laurent_const (quotient_ring (subring_generated (k:B
                  ring) v) m)) (ring_coset (subring_generated (k:B ring) v) m
                  (a y)))) = &1 /\
               (!P. curve_place (k:B ring,(laurent_base_change
                 (rational_field,k:B ring) h (qexp_function_field_c
                 rational_field (G:mat2->bool)))) (laurent_const (k:B ring)) P
                 /\ (place_reduction_qexp_mod_l (k:B ring) h (v,m)
                 (G:mat2->bool)) P = y
                    ==> ?a'. a' IN v /\ ring_coset (subring_generated (k:B
                      ring) v) m a' = ring_coset (subring_generated (k:B ring)
                      v) m (a y) /\
                             &0 < curve_ord (laurent_base_change
                               (rational_field,k:B ring) h
                               (qexp_function_field_c rational_field
                               (G:mat2->bool))) P
                                   (ring_sub (laurent_base_change
                                     (rational_field,k:B ring) h
                                     (qexp_function_field_c rational_field
                                     (G:mat2->bool))) (modular_jq (k:B ring))
                                     (laurent_const k a')))`
  (X_CHOOSE_THEN `a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)
    -> bool) -> B)` (LABEL_TAC "ay")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
      bool)` THEN DISCH_TAC THEN
    USE_THEN "up" (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
      ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "gp" (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
      ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "g3") (K ALL_TAC))))) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `p:num`; `v:B->bool`;
                   `m:B->bool`; `c:B->bool`] VALUATION_INERTIA_FIXED_LIFT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a0:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
 (MAP_EVERY EXISTS_TAC [`w:((((1->num)->B) # ((1->num)->B) -> bool) -> bool)`;
    `r:((((1->num)->B) # ((1->num)->B) -> bool) -> (((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool))`; `u:(((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool) -> bool)`;
    `a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) -> bool) ->
    B)`] THEN
  USE_THEN "pleq" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fe" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "co" ACCEPT_TAC;
      USE_THEN "fg" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "rp" ACCEPT_TAC;
      USE_THEN "coc" ACCEPT_TAC;
      USE_THEN "fgc" ACCEPT_TAC;
      X_GEN_TAC `P:((((1->num)->B) # ((1->num)->B) -> bool) -> bool)` THEN
        DISCH_TAC THEN
      USE_THEN "pl" (MP_TAC o SPEC `P:((((1->num)->B) # ((1->num)->B) -> bool)
        -> bool)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "law" MATCH_ACCEPT_TAC;
      USE_THEN "gen" ACCEPT_TAC;
      USE_THEN "uf" ACCEPT_TAC;
      USE_THEN "uc" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
        bool)` THEN DISCH_TAC THEN
      USE_THEN "up" (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
        ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      X_GEN_TAC `x:(((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)`
        THEN DISCH_TAC THEN
      USE_THEN "ug" (MP_TAC o SPEC `x:(((1->num)->(B->bool)) #
        ((1->num)->(B->bool)) -> bool)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:B->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC;
      EXISTS_TAC `ring_of_int (k:B ring) (&p)` THEN
      UNDISCH_TAC `ring_of_int (k:B ring) (&p) IN m` THEN
      MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
        VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `~(ring_of_int (k:B ring) (&p) = ring_0 k)` ASSUME_TAC
      THENL
       [REWRITE_TAC[RING_OF_INT_EQ_0] THEN
        USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[INT_DIVIDES_ZERO; INT_OF_NUM_EQ] THEN
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `prime 0` THEN REWRITE_TAC[PRIME_0];
        POP_ASSUM(fun th -> SIMP_TAC[th])]];
    CONJ_TAC THENL
     [ALL_TAC;
      CONJ_TAC THEN X_GEN_TAC `y:((((1->num)->(B->bool)) #
        ((1->num)->(B->bool)) -> bool) -> bool)` THEN DISCH_TAC THENL
       [USE_THEN "ay" (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
         ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
        USE_THEN "up" (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
          ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]]]]) THENL
  [(X_GEN_TAC `y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
    bool)` THEN DISCH_TAC THEN
  USE_THEN "ay" (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "y4")))) THEN
  USE_THEN "cwv" (MP_TAC o SPEC `(a:(((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool) -> B)) y`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    USE_THEN "rsub" (MP_TAC o SPECL
     [`(modular_jq (k:B ring))`; `laurent_const (k:B ring)
       ((a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) -> bool)
       -> B)) y)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `P:((((1->num)->B) # ((1->num)->B) -> bool) -> bool)` THEN
    STRIP_TAC THEN
  USE_THEN "y4" (MP_TAC o SPEC `P:((((1->num)->B) # ((1->num)->B) -> bool) ->
    bool)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
    LABEL_TAC "ps" (el 2 cs) THEN LABEL_TAC "pk" (el 6 cs)) THEN
  USE_THEN "cwv" (MP_TAC o SPEC `a1:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (k:B ring) a1 IN ring_carrier (laurent_base_change
     (rational_field,k:B ring) h (qexp_function_field_c rational_field
     (G:mat2->bool))) /\
    laurent_const k a1 IN (P:((((1->num)->B) # ((1->num)->B) -> bool) -> bool))
      /\
    laurent_const k ((a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
      bool) -> bool) -> B)) y) IN P`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "ws" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of]) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub (laurent_base_change (rational_field,k:B ring) h
    (qexp_function_field_c rational_field (G:mat2->bool))) (modular_jq (k:B
    ring)) (laurent_const k a1) IN (P:((((1->num)->B) # ((1->num)->B) -> bool)
    -> bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `(laurent_base_change (rational_field,k:B ring) h
       (qexp_function_field_c rational_field (G:mat2->bool)))`; `(laurent_const
       (k:B ring))`; `P:((((1->num)->B) # ((1->num)->B) -> bool) -> bool)`;
      `ring_sub (laurent_base_change (rational_field,k:B ring) h
        (qexp_function_field_c rational_field (G:mat2->bool))) (modular_jq (k:B
        ring)) (laurent_const k (a1:B))`]
     CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "int_lt" o concl)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(modular_jq (k:B ring)) IN (P:((((1->num)->B) # ((1->num)->B)
    -> bool) -> bool))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(modular_jq (k:B ring)) =
      ring_add (laurent_base_change (rational_field,k:B ring) h
        (qexp_function_field_c rational_field (G:mat2->bool))) (ring_sub
        (laurent_base_change (rational_field,k:B ring) h (qexp_function_field_c
        rational_field (G:mat2->bool))) (modular_jq (k:B ring)) (laurent_const
        k (a1:B)))
                    (laurent_const k a1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_sub] THEN
      ASM_SIMP_TAC[GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG;
                   RING_ADD_RZERO];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]);
 (SUBGOAL_THEN `field (laurent_base_change (rational_field,k:B ring) h
    (qexp_function_field_c rational_field (G:mat2->bool)))` (LABEL_TAC "fl")
    THENL
   [USE_THEN "fe" (fun th -> MESON_TAC[th; field_extension]); ALL_TAC] THEN
  SUBGOAL_THEN `(curve_principal_divisors (k:B ring,(laurent_base_change
    (rational_field,k:B ring) h (qexp_function_field_c rational_field
    (G:mat2->bool)))) (laurent_const (k:B ring)) INTER {e |
    curve_divisor_degree (k,(laurent_base_change (rational_field,k:B ring) h
    (qexp_function_field_c rational_field (G:mat2->bool)))) (laurent_const (k:B
    ring)) e = &0}) subgroup_of (free_abelian_group {w | curve_place (k:B
    ring,(laurent_base_change (rational_field,k:B ring) h
    (qexp_function_field_c rational_field (G:mat2->bool)))) (laurent_const (k:B
    ring)) w}) /\ (curve_principal_divisors ((quotient_ring (subring_generated
    (k:B ring) v) m),(qexp_function_field_c (quotient_ring (subring_generated
    (k:B ring) v) m) (G:mat2->bool))) (laurent_const (quotient_ring
    (subring_generated (k:B ring) v) m)) INTER {e | curve_divisor_degree
    ((quotient_ring (subring_generated (k:B ring) v) m),(qexp_function_field_c
    (quotient_ring (subring_generated (k:B ring) v) m) (G:mat2->bool)))
    (laurent_const (quotient_ring (subring_generated (k:B ring) v) m)) e = &0})
    subgroup_of (free_abelian_group {q | curve_place ((quotient_ring
    (subring_generated (k:B ring) v) m),(qexp_function_field_c (quotient_ring
    (subring_generated (k:B ring) v) m) (G:mat2->bool))) (laurent_const
    (quotient_ring (subring_generated (k:B ring) v) m)) q})`
  (CONJUNCTS_THEN2 (LABEL_TAC "nk") (LABEL_TAC "nb")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THENL
     [EXISTS_TAC `{d:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag) |
       curve_divisor_degree (k:B ring,(laurent_base_change (rational_field,k:B
       ring) h (qexp_function_field_c rational_field (G:mat2->bool))))
       (laurent_const (k:B ring)) d = &0}`;
      EXISTS_TAC
       `{d:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)->bool)frag
         | curve_divisor_degree ((quotient_ring (subring_generated (k:B ring)
         v) m),(qexp_function_field_c (quotient_ring (subring_generated (k:B
         ring) v) m) (G:mat2->bool))) (laurent_const (quotient_ring
         (subring_generated (k:B ring) v) m)) d = &0}`]
    THEN MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
    MATCH_MP_TAC CURVE_PIC0_NORMAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `P:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag -> bool)`
    THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  USE_THEN "fl" (fun th -> REWRITE_TAC[MATCH_MP CURVE_PIC0 th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(((((1->num)->B) # ((1->num)->B) -> bool) ->
    bool)frag)`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)) THEN
  EXISTS_TAC `d:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag)` THEN
    CONJ_TAC THENL
   [MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
  USE_THEN "pleq" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM IN_CURVE_PRINCIPAL_DIVISORS] THEN
  USE_THEN "redl" (MP_TAC o SPEC `d:(((((1->num)->B) # ((1->num)->B) -> bool)
    -> bool)frag)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhand(concl th)) &&
    is_comb(rand(lhand(concl th))) &&
    fst(strip_comb(rand(lhand(concl th)))) = `right_coset:((((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)frag))group->((((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)frag)->bool)->(((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)frag)->(((((1->num)->B) # ((1->num)->B) ->
      bool) -> bool)frag)->bool`))
  THEN
  SUBGOAL_THEN `field (qexp_function_field_c (quotient_ring (subring_generated
    (k:B ring) v) m) (G:mat2->bool))` (fun th ->
    REWRITE_TAC[MATCH_MP CURVE_PIC0_ID th]) THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  REWRITE_TAC[EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `frag_extend (frag_of o (place_reduction_qexp_mod_l
    (k:B ring) h (v,m) (G:mat2->bool))) (d:(((((1->num)->B) # ((1->num)->B) ->
    bool) -> bool)frag))`) THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (q <=> p) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[IN_INTER]] THEN
  REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
              CONJUNCT2 FREE_ABELIAN_GROUP] THEN
  MAP_EVERY EXISTS_TAC
   [`frag_0:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
     bool)->bool)frag`; `frag_extend (frag_of o (place_reduction_qexp_mod_l
     (k:B ring) h (v,m) (G:mat2->bool))) (d:(((((1->num)->B) # ((1->num)->B) ->
     bool) -> bool)frag))`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "nb" (MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[CONJUNCT2 FREE_ABELIAN_GROUP];
    CONV_TAC FRAG_MODULE])]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_acl_qexp_saved_interface;;
type_invention_error := mg_acl_qexp_saved_tie;;
