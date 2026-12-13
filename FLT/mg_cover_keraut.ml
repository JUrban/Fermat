(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: AUTOMORPHISMS THAT KEEP     *)
(* THE CROSSINGS, WITHOUT A HYPOTHESIS ON THE VALUE GROUP.                   *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml) and an automorphism (sg,tg) of the covering in the      *)
(* sense of FLT/mg_cover_group_defs.ml (curve_cover_automorphism,            *)
(* without a swap of the charts) that maps every annulus into itself, the    *)
(* class of sg d - d is a good class for EVERY divisor d                     *)
(* (CURVE_COVER_KERNEL_AUTOMORPHISM); in particular for an inertial map      *)
(* (CURVE_COVER_KERNEL_INERT).                                               *)
(*                                                                           *)
(* These are the theorems CURVE_COVER_AUTOMORPHISM_GOOD_CLASS and            *)
(* CURVE_COVER_INERT_GOOD_CLASS of FLT/mg_cover_group.ml without the         *)
(* hypothesis valuation_values_rational: the automorphism keeps the          *)
(* absolute value of the parameter at the places of every annulus            *)
(* (CURVE_COVER_AUTOMORPHISM_DEPTH there), so the logarithmic sums of        *)
(* sg d - d along the annuli are 0, and the kernel theorem applies           *)
(* (CURVE_COVER_KERNEL_DEPTH_MAP of FLT/mg_cover_ker.ml) where the           *)
(* equal depth theorem needs rational values.                                *)
(*                                                                           *)
(* The file needs FLT/mg_cover_group.ml and FLT/mg_cover_ker.ml;             *)
(* its text is read with num on top, then real, then int, and the interface  *)
(* and type_invention_error are restored at the end.                         *)
(* ========================================================================= *)

let mg_cover_keraut_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_group.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_ker.ml";;
type_invention_error := true;;

let mg_cover_keraut_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* For an automorphism that keeps the charts and every crossing, and for     *)
(* EVERY divisor d, the class of sg d - d is a good class.                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KERNEL_AUTOMORPHISM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (ph1,ph2,pe) (sg,tg) /\
     (!e. e < m ==> pe e = e)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2)
                   (right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0})
                     (frag_sub (frag_extend (frag_of o IMAGE sg) d) d))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pid"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `ph1:C->C`; `ph2:C->C`;
    `pe:num->num`; `sg:B->B`; `tg:A->A`] CURVE_COVER_AUTOMORPHISM_DEPTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dp") THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I
              [CURVE_COVER_AUTOMORPHISM_KEEP] th) in
    LABEL_TAC "c1" (el 13 c) THEN LABEL_TAC "c2" (el 14 c) THEN
    LABEL_TAC "ca" (el 10 c)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `IMAGE (sg:B->B)`]
   CURVE_COVER_KERNEL_DEPTH_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "c1" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom1`)]);
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "c2" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom2`)]);
      MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
      USE_THEN "ca" (MP_TAC o C MP
       (CONJ (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`)) o
       SPECL [`e:num`; `P:B->bool`]) THEN
      USE_THEN "dp" (MP_TAC o C MP
       (CONJ (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`)) o
       SPECL [`e:num`; `P:B->bool`]) THEN
      USE_THEN "pid" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(e:num) < m`)]) THEN
      SIMP_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The same for an inertial map (the identity on the residue curve and on    *)
(* the set of the crossings).                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KERNEL_INERT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2)
                   (right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0})
                     (frag_sub (frag_extend (frag_of o IMAGE sg) d) d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_COVER_KERNEL_AUTOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`abv:A->real`; `pv:A`; `w1:B->bool`; `r1:B->C`;
    `nodes1:(C->bool)->bool`; `w2:B->bool`; `r2:B->C`;
    `nodes2:(C->bool)->bool`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `I:C->C`; `I:C->C`;
    `I:num->num`; `tg:A->A`] THEN
  ASM_REWRITE_TAC[I_THM]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_keraut_saved_interface;;
type_invention_error := mg_cover_keraut_saved_tie;;
