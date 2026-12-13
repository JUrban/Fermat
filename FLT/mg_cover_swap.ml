(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE CHART SWAP.             *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml: a function field l over a valued field k, two charts    *)
(* with one residue curve, m annuli adom e with parameters t1 e and moduli   *)
(* q e) this file proves:                                                    *)
(*                                                                           *)
(*  1. Let ph be an automorphism of l, semilinear over an automorphism tg    *)
(*     of k, that maps the union of the chart domains into itself and the    *)
(*     annulus e into the annulus pe e. Then pe is a permutation of the      *)
(*     annuli and ph maps each annulus ONTO its image (CURVE_COVER_ANNULUS_  *)
(*     PERMUTATION); a place lies on the annulus e exactly when its image    *)
(*     lies on the annulus pe e (CURVE_COVER_ANNULUS_MAP_IFF). If moreover   *)
(*     ph keeps the absolute value of the parameter, the moduli of e and     *)
(*     pe e have the same absolute value (CURVE_COVER_ANNULUS_MODULUS_MAP):  *)
(*     an annulus has a place with every parameter value in its band.        *)
(*  2. THE CHART SWAP (CURVE_COVER_SWAP_GOOD_CLASS_GEN). Let ws be an        *)
(*     automorphism of l over k that swaps the two chart domains, and        *)
(*     (ph,tg) a semilinear automorphism that keeps them and the absolute    *)
(*     value of k; let both carry the annulus e into the annulus pe e, ph    *)
(*     at the same depth (the absolute value of the parameter is kept) and   *)
(*     ws at the complementary depth (the product of the two absolute        *)
(*     values is abv (q e)). Then for EVERY class x of Pic0 of l the class   *)
(*     ws x + ph x is good. This is the kernel theorem of FLT/               *)
(*     mg_cover_ker.ml with lam = 0 and b (pe e) = the sum of the            *)
(*     coefficients of a divisor of x on the annulus e. No hypothesis on     *)
(*     the value group is needed; CURVE_COVER_SWAP_GOOD_CLASS is the same    *)
(*     statement under the hypothesis valuation_values_rational.             *)
(*                                                                           *)
(* GENERAL LEMMAS: CURVE_ANNULUS_PLACE_OF_VALUE;                             *)
(* COMPONENT_CHART_REDUCTION_DEGREE_MAP (for two charts, without a covering: *)
(* the degree of the reduction of a divisor moved by a map of places that    *)
(* carries one chart domain to the other).                                   *)
(*                                                                           *)
(* The file needs FLT/mg_cover_ker.ml only; its text is read with num        *)
(* on top, then real, then int, and the interface and type_invention_error   *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

let mg_cover_swap_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_ker.ml";;
type_invention_error := true;;

let mg_cover_swap_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An annulus has a place with every prescribed parameter value c in its     *)
(* band abv q < abv c < 1.                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_ANNULUS_PLACE_OF_VALUE = prove
 (`!k l (h:A->B) v (abv:A->real) dom t q c.
        field k /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        curve_annulus (k,l) h v (dom,t,q) /\
        q IN ring_carrier k /\ ~(q = ring_0 k) /\
        c IN ring_carrier k /\ abv q < abv c /\ abv c < &1
        ==> ?P. P IN dom /\ curve_eval (k,l) h P t = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `q:A`] ABSOLUTE_VALUE_POS_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`] ABSOLUTE_VALUE_0) THEN
    UNDISCH_TAC `(abv:A->real) q < abv c` THEN
    UNDISCH_TAC `&0 < (abv:A->real) q` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_ALPHA_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `mm = ring_mul k (ring_inv k c) (q:A)` THEN
  SUBGOAL_THEN
   `(mm:A) IN ring_carrier k /\ ~(mm = ring_0 k) /\
    (abv:A->real) mm < &1 /\ q = ring_mul k c mm`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0;
                 ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; RING_MUL_ASSOC;
                 FIELD_MUL_RINV; RING_MUL_LID] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    SUBGOAL_THEN `&0 < (abv:A->real) c` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `(abv:A->real) q` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `c:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `mm:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:A` o el 5 o CONJUNCTS o
    GEN_REWRITE_RULE I [curve_annulus]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `mm:A` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* ------------------------------------------------------------------------- *)
(* The degree of a reduction under a map u of the places: if u carries       *)
(* exactly the places of the domain of chart a into the domain of chart b,   *)
(* then the reduction on b of the image of a divisor has the degree of its   *)
(* reduction on a.                                                           *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_REDUCTION_DEGREE_MAP = prove
 (`!k l (h:A->B) v (fb:C ring) s wa ra doma nodesa pma
    wb rb domb nodesb pmb (u:(B->bool)->(B->bool)).
        component_chart (k,l) h v (fb,s) (wa,ra) (doma,nodesa,pma) /\
        component_chart (k,l) h v (fb,s) (wb,rb) (domb,nodesb,pmb) /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> curve_place_degree
                  (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
        (!P. curve_place (k,l) h P ==> curve_place (k,l) h (u P)) /\
        (!P. curve_place (k,l) h P ==> (u P IN domb <=> P IN doma))
        ==> !c. c IN group_carrier
                      (free_abelian_group {P | curve_place (k,l) h P})
                ==> curve_divisor_degree
                      (subfield_generated fb (IMAGE s v),fb) I
                      (curve_chart_reduction (domb,pmb)
                        (frag_extend (frag_of o u) c)) =
                    curve_divisor_degree
                      (subfield_generated fb (IMAGE s v),fb) I
                      (curve_chart_reduction (doma,pma) c)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ca cb d1 u0 uu" THEN
  USE_THEN "ca" (LABEL_TAC "ppa" o el 4 o CONJUNCTS o
    MATCH_MP COMPONENT_CHART_IMP) THEN
  USE_THEN "cb" (LABEL_TAC "ppb" o el 4 o CONJUNCTS o
    MATCH_MP COMPONENT_CHART_IMP) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF; FRAG_EXTEND_SUB; o_THM;
              CURVE_CHART_REDUCTION_SUB; CURVE_CHART_REDUCTION_OF;
              CURVE_CHART_REDUCTION_0; CURVE_DIVISOR_DEGREE_SUB;
              IN_ELIM_THM] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  USE_THEN "uu" (fun th -> REWRITE_TAC[MATCH_MP th
   (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[CURVE_DIVISOR_DEGREE_OF] THEN
  USE_THEN "u0" (ASSUME_TAC o C MATCH_MP
   (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
  USE_THEN "ppa" (ASSUME_TAC o C MATCH_MP
   (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
  USE_THEN "ppb" (ASSUME_TAC o C MATCH_MP
   (ASSUME `curve_place (k,l) (h:A->B) ((u:(B->bool)->(B->bool)) P)`)) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 1. AUTOMORPHISMS THAT PERMUTE THE ANNULI.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A semilinear automorphism that keeps the union of the two chart domains   *)
(* and carries the annulus e into the annulus pe e: pe is a permutation of   *)
(* the annuli, and the annulus e is carried ONTO the annulus pe e. (The      *)
(* image of a place is a place, every place is an image, and the covering    *)
(* is full; a map of a finite set onto itself is one to one.)                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_PERMUTATION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt ph tg (pe:num->num).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_automorphism l ph /\ ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> ph(h c) = h(tg c)) /\
     (!P. P IN dom1 \/ P IN dom2
          ==> IMAGE ph P IN dom1 \/ IMAGE ph P IN dom2) /\
     (!e. e < m ==> pe e < m) /\
     (!e P. e < m /\ P IN adom e ==> IMAGE ph P IN adom (pe e))
     ==> (!e'. e' < m ==> ?e. e < m /\ pe e = e') /\
         (!e e'. e < m /\ e' < m /\ pe e = pe e' ==> e = e') /\
         (!e Q. e < m /\ Q IN adom (pe e)
                ==> ?P. P IN adom e /\ IMAGE ph P = Q)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov pa ta pk pd pem pha" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 4 ths; el 5 ths; el 6 ths]) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "ann" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  USE_THEN "cov" (LABEL_TAC "auq" o CONJUNCT1 o
    MATCH_MP CURVE_COVER_ANNULUS_UNIQUE) THEN
  USE_THEN "pa" (X_CHOOSE_THEN `ph':B->B` (LABEL_TAC "iso") o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  SUBGOAL_THEN
   `!e' Q. e' < m /\ Q IN (adom:num->(B->bool)->bool) e'
           ==> ?e P. e < m /\ P IN adom e /\ (pe:num->num) e = e' /\
                     IMAGE (ph:B->B) P = Q`
  (LABEL_TAC "pre") THENL
   [MAP_EVERY X_GEN_TAC [`e':num`; `Q:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "anp" (STRIP_ASSUME_TAC o C MATCH_MP (CONJ
     (ASSUME `(e':num) < m`) (ASSUME `(Q:B->bool) IN adom (e':num)`))) THEN
    ABBREV_TAC `P = IMAGE (ph':B->B) Q` THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) P /\ IMAGE (ph:B->B) P = Q`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
        MAP_EVERY EXISTS_TAC [`ph:B->B`; `tg:A->A`] THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`l:B ring`; `ph:B->B`; `ph':B->B`; `Q:B->bool`]
          RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_SMT_TAC[CURVE_PLACE_IMP]; SIMP_TAC[]]];
      ALL_TAC] THEN
    USE_THEN "pl" (MP_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (ASSUME_TAC o CONJUNCT1)
     (DISJ_CASES_THEN2 (ASSUME_TAC o CONJUNCT1) MP_TAC)) THENL
     [REMOVE_THEN "pd" (MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "pd" (MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`e:num`; `P:B->bool`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "auq" MATCH_MP_TAC THEN EXISTS_TAC `Q:B->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "pem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "pha" (MP_TAC o C MATCH_MP (CONJ
     (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e'. e' < m ==> ?e. e < m /\ (pe:num->num) e = e'`
  (LABEL_TAC "sur") THENL
   [X_GEN_TAC `e':num` THEN DISCH_TAC THEN
    USE_THEN "ann" (MP_TAC o C MATCH_MP (ASSUME `(e':num) < m`)) THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `(adom:num->(B->bool)->bool) e'`; `(t1:num->B) e'`; `(q:num->A) e'`]
     CURVE_ANNULUS_TWO_DEPTHS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool`
     (X_CHOOSE_THEN `Q2:B->bool` STRIP_ASSUME_TAC)) THEN
    USE_THEN "pre" (MP_TAC o C MATCH_MP (CONJ
     (ASSUME `(e':num) < m`) (ASSUME `(Q:B->bool) IN adom (e':num)`))) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e e'. e < m /\ e' < m /\ (pe:num->num) e = pe e' ==> e = e'`
  (LABEL_TAC "inj") THENL
   [MP_TAC(ISPECL [`{e:num | e < m}`; `pe:num->num`]
      SURJECTIVE_IFF_INJECTIVE) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `Q:B->bool`] THEN STRIP_TAC THEN
  USE_THEN "pem" (ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  USE_THEN "pre" (MP_TAC o C MATCH_MP (CONJ
   (ASSUME `(pe:num->num) e < m`)
   (ASSUME `(Q:B->bool) IN adom ((pe:num->num) e)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `eb:num`
   (X_CHOOSE_THEN `P:B->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `P:B->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `eb:num = e` SUBST_ALL_TAC THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If moreover the automorphism keeps the absolute value of the parameters   *)
(* (abv(t1 (pe e) at ph P) = abv(t1 e at P) on the annulus e), then the      *)
(* annuli e and pe e have moduli of the same absolute value: the modulus of  *)
(* one annulus would otherwise be a parameter value on the other.            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_MODULUS_MAP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt ph tg (pe:num->num).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_automorphism l ph /\ ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> ph(h c) = h(tg c)) /\
     (!P. P IN dom1 \/ P IN dom2
          ==> IMAGE ph P IN dom1 \/ IMAGE ph P IN dom2) /\
     (!e. e < m ==> pe e < m) /\
     (!e P. e < m /\ P IN adom e
            ==> IMAGE ph P IN adom (pe e) /\
                abv(curve_eval (k,l) h (IMAGE ph P) (t1 (pe e))) =
                abv(curve_eval (k,l) h P (t1 e)))
     ==> !e. e < m ==> abv(q (pe e)) = abv(q e)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov pa ta pk pd pem pha" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `ph:B->B`; `tg:A->A`;
    `pe:num->num`] CURVE_COVER_ANNULUS_PERMUTATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "pha" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))]);
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "onto" o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 5 ths; el 6 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 13 ths]) THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "pem" (ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  USE_THEN "cov" (fun th ->
    let an = MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th
    and md = MATCH_MP CURVE_TWO_COMPONENT_COVERING_MODULUS th in
    ASSUME_TAC(CONJUNCT1(MATCH_MP an (ASSUME `(e:num) < m`))) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP an (ASSUME `(pe:num->num) e < m`))) THEN
    STRIP_ASSUME_TAC(MATCH_MP md (ASSUME `(e:num) < m`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP md (ASSUME `(pe:num->num) e < m`))) THEN
  MATCH_MP_TAC(REAL_ARITH `~(a < b) /\ ~(b < a) ==> a:real = b`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `(adom:num->(B->bool)->bool) ((pe:num->num) e)`;
      `(t1:num->B) ((pe:num->num) e)`; `(q:num->A) ((pe:num->num) e)`;
      `(q:num->A) e`] CURVE_ANNULUS_PLACE_OF_VALUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "onto" (MP_TAC o C MATCH_MP (CONJ (ASSUME `(e:num) < m`)
      (ASSUME `(Q:B->bool) IN adom ((pe:num->num) e)`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `P:B->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "pha" (MP_TAC o CONJUNCT2 o C MATCH_MP (CONJ
     (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`;
      `P:B->bool`] CURVE_ANNULUS_PLACE_BAND) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_ALPHA_TAC;
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`;
      `(q:num->A) ((pe:num->num) e)`] CURVE_ANNULUS_PLACE_OF_VALUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:B->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "pha" (STRIP_ASSUME_TAC o C MATCH_MP (CONJ
     (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `(adom:num->(B->bool)->bool) ((pe:num->num) e)`;
      `(t1:num->B) ((pe:num->num) e)`; `(q:num->A) ((pe:num->num) e)`;
      `IMAGE (ph:B->B) P`] CURVE_ANNULUS_PLACE_BAND) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_ALPHA_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A map u of the places that keeps the union of the chart domains and       *)
(* carries the annulus e into the annulus pe e, pe one to one: a place lies  *)
(* on the annulus e exactly when its image lies on the annulus pe e.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_MAP_IFF = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (u:(B->bool)->(B->bool)) (pe:num->num).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!P. P IN dom1 \/ P IN dom2 ==> u P IN dom1 \/ u P IN dom2) /\
     (!e. e < m ==> pe e < m) /\
     (!e e'. e < m /\ e' < m /\ pe e = pe e' ==> e = e') /\
     (!e P. e < m /\ P IN adom e ==> u P IN adom (pe e))
     ==> !e P. e < m /\ curve_place (k,l) h P
               ==> (u P IN adom (pe e) <=> P IN adom e)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ud pem inj ua" THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  USE_THEN "cov" (fun th ->
    let u1,u2 = CONJ_PAIR(MATCH_MP CURVE_COVER_ANNULUS_UNIQUE th) in
    LABEL_TAC "auq" u1 THEN LABEL_TAC "aud" u2) THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
  USE_THEN "pem" (ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  USE_THEN "pl" (MP_TAC o C MATCH_MP
   (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (ASSUME_TAC o CONJUNCT1)
   (DISJ_CASES_THEN2 (ASSUME_TAC o CONJUNCT1) MP_TAC)) THENL
   [MATCH_MP_TAC(TAUT `~a /\ ~b ==> (a <=> b)`) THEN CONJ_TAC THEN
    USE_THEN "aud" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ud" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(TAUT `~a /\ ~b ==> (a <=> b)`) THEN CONJ_TAC THEN
    USE_THEN "aud" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ud" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:num` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "ua" (ASSUME_TAC o C MATCH_MP (CONJ
   (ASSUME `(e0:num) < m`) (ASSUME `(P:B->bool) IN adom (e0:num)`))) THEN
  USE_THEN "pem" (ASSUME_TAC o C MATCH_MP (ASSUME `(e0:num) < m`)) THEN
  ASM_CASES_TAC `e:num = e0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~a /\ ~b ==> (a <=> b)`) THEN CONJ_TAC THEN
  DISCH_TAC THEN UNDISCH_TAC `~(e:num = e0)` THEN REWRITE_TAC[] THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "auq" MATCH_MP_TAC THEN
    EXISTS_TAC `(u:(B->bool)->(B->bool)) P` THEN ASM_REWRITE_TAC[];
    USE_THEN "auq" MATCH_MP_TAC THEN EXISTS_TAC `P:B->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 2. THE CHART SWAP.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let ws be an automorphism of l over k that swaps the two chart domains,   *)
(* and (ph,tg) a semilinear automorphism that keeps them and the absolute    *)
(* value; let both carry the annulus e into the annulus pe e, ph at the      *)
(* same depth and ws at the complementary depth. Then for EVERY class x of   *)
(* Pic0 the class ws x + ph x is good. Proof: pe is a permutation and the    *)
(* moduli of e and pe e have equal absolute values; for a divisor d of x     *)
(* the divisor ws d + ph d has on the annulus pe e the logarithmic sum       *)
(* n_e(d) log abv(q (pe e)), and its mass on chart 2 is that of d on both    *)
(* charts: the kernel theorem with lam = 0 and b (pe e) = n_e(d). No         *)
(* hypothesis on the value group is needed.                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SWAP_GOOD_CLASS_GEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v abv pv (fb:C ring) s
   w1 r1 dom1 nodes1 pm1 w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
   ws ph tg (pe:num->num) x.
    curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
      (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
      (adom,t1,t2,q,wd) (xs,xt) /\
    ring_automorphism l ws /\
    (!c. c IN ring_carrier k ==> ws(h c) = h c) /\
    (!P. P IN dom1 ==> IMAGE ws P IN dom2) /\
    (!P. P IN dom2 ==> IMAGE ws P IN dom1) /\
    ring_automorphism l ph /\ ring_automorphism k tg /\
    (!c. c IN ring_carrier k ==> ph(h c) = h(tg c)) /\
    (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
    (!P. P IN dom1 ==> IMAGE ph P IN dom1) /\
    (!P. P IN dom2 ==> IMAGE ph P IN dom2) /\
    (!e. e < m ==> pe e < m) /\
    (!e P. e < m /\ P IN adom e
           ==> IMAGE ph P IN adom (pe e) /\
               abv(curve_eval (k,l) h (IMAGE ph P) (t1 (pe e))) =
               abv(curve_eval (k,l) h P (t1 e))) /\
    (!e P. e < m /\ P IN adom e
           ==> IMAGE ws P IN adom (pe e) /\
               abv(curve_eval (k,l) h (IMAGE ws P) (t1 (pe e))) *
               abv(curve_eval (k,l) h P (t1 e)) = abv(q e)) /\
    x IN group_carrier(curve_pic0 (k,l) h)
    ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
          (group_mul (curve_pic0 (k,l) h)
             (IMAGE (frag_extend (frag_of o IMAGE ws)) x)
             (IMAGE (frag_extend (frag_of o IMAGE ph)) x))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov wa wk w12 w21 pa ta pk tabv p11 p22 pem pha wsa xin" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 5 ths; el 6 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 12 ths; el 13 ths]) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (fun th ->
    let d1,d2 = CONJ_PAIR
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT th) in
    LABEL_TAC "dj1" d1 THEN LABEL_TAC "dj2" d2) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "ann" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  USE_THEN "cov" (LABEL_TAC "aud" o CONJUNCT2 o
    MATCH_MP CURVE_COVER_ANNULUS_UNIQUE) THEN
  USE_THEN "cov" (LABEL_TAC "ds" o MATCH_MP CURVE_COVER_DEGREE_SPLIT) THEN
  REMOVE_THEN "xin" MP_TAC THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
     SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `ring_automorphism k (I:A->A) /\
    (!c. c IN ring_carrier k ==> (ws:B->B)(h c) = (h:A->B)(I c))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM] THEN USE_THEN "wk" ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `dw = frag_extend (frag_of o IMAGE (ws:B->B)) (d:(B->bool)frag)` THEN
  ABBREV_TAC
   `dp = frag_extend (frag_of o IMAGE (ph:B->B)) (d:(B->bool)frag)` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `ws:B->B`; `I:A->A`;
    `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `ph:B->B`; `tg:A->A`;
    `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `dw IN group_carrier
           (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    dp IN group_carrier
           (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (dw:(B->bool)frag) = &0 /\
    curve_divisor_degree (k,l) h (dp:(B->bool)frag) = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `ws:B->B`; `I:A->A`;
      `d:(B->bool)frag`] CURVE_DIVISOR_IMAGE) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `ph:B->B`; `tg:A->A`;
      `d:(B->bool)frag`] CURVE_DIVISOR_IMAGE) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `ws:B->B`; `I:A->A`;
      `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_IMAGE) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `ph:B->B`; `tg:A->A`;
      `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_add dw (dp:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    (!P. P IN frag_support (d:(B->bool)frag)
         ==> curve_place (k,l) (h:A->B) P)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dsup")) THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE];
      MP_TAC(ASSUME
       `(d:(B->bool)frag) IN
        group_carrier
         (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`) THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `dw:(B->bool)frag`;
    `dp:(B->bool)frag`] CURVE_PIC0_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(!P. P IN dom1 \/ P IN dom2
         ==> IMAGE (ph:B->B) P IN dom1 \/ IMAGE ph P IN dom2) /\
    (!P. P IN dom1 \/ P IN dom2
         ==> IMAGE (ws:B->B) P IN dom1 \/ IMAGE ws P IN dom2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "pdd") (LABEL_TAC "wdd")) THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THENL
     [USE_THEN "p11" (fun th -> REWRITE_TAC[MATCH_MP th
       (ASSUME `(P:B->bool) IN dom1`)]);
      USE_THEN "p22" (fun th -> REWRITE_TAC[MATCH_MP th
       (ASSUME `(P:B->bool) IN dom2`)]);
      USE_THEN "w12" (fun th -> REWRITE_TAC[MATCH_MP th
       (ASSUME `(P:B->bool) IN dom1`)]);
      USE_THEN "w21" (fun th -> REWRITE_TAC[MATCH_MP th
       (ASSUME `(P:B->bool) IN dom2`)])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `ph:B->B`; `tg:A->A`;
    `pe:num->num`] CURVE_COVER_ANNULUS_PERMUTATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "pha" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))]);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sur")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `ph:B->B`; `tg:A->A`;
    `pe:num->num`] CURVE_COVER_ANNULUS_MODULUS_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "eqm")] THEN
  SUBGOAL_THEN
   `(!P. curve_place (k,l) (h:A->B) P
         ==> curve_place (k,l) h (IMAGE (ws:B->B) P)) /\
    (!P. curve_place (k,l) (h:A->B) P
         ==> curve_place (k,l) h (IMAGE (ph:B->B) P))`
  (CONJUNCTS_THEN2 (LABEL_TAC "wpl") (LABEL_TAC "ppl")) THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_IMAGE THENL
     [EXISTS_TAC `I:A->A`; EXISTS_TAC `tg:A->A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!e P. e < m /\ curve_place (k,l) (h:A->B) P
           ==> (IMAGE (ws:B->B) P IN adom ((pe:num->num) e) <=>
                P IN adom e)) /\
    (!e P. e < m /\ curve_place (k,l) (h:A->B) P
           ==> (IMAGE (ph:B->B) P IN adom ((pe:num->num) e) <=>
                P IN adom e))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ew") (LABEL_TAC "ep")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_COVER_ANNULUS_MAP_IFF THEN
    MAP_EVERY EXISTS_TAC
     [`v:A->bool`; `abv:A->real`; `pv:A`; `fb:C ring`; `s:A->C`;
      `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
      `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `t1:num->B`; `t2:num->B`; `q:num->A`;
      `wd:num->num`; `xs:num->C->bool`; `xt:num->C->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THENL
     [USE_THEN "wsa" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))]);
      USE_THEN "pha" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!P. curve_place (k,l) (h:A->B) P
         ==> (IMAGE (ph:B->B) P IN dom2 <=> P IN dom2)) /\
    (!P. curve_place (k,l) (h:A->B) P
         ==> (IMAGE (ws:B->B) P IN dom2 <=> P IN dom1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "pl" (MP_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (ASSUME_TAC o CONJUNCT1)
     (DISJ_CASES_THEN2 (ASSUME_TAC o CONJUNCT1) STRIP_ASSUME_TAC)) THENL
     [USE_THEN "p11" (ASSUME_TAC o C MATCH_MP
       (ASSUME `(P:B->bool) IN dom1`)) THEN
      USE_THEN "dj1" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `(P:B->bool) IN dom1`);
        MATCH_MP th (ASSUME `IMAGE (ph:B->B) P IN dom1`)]);
      USE_THEN "p22" (fun th -> ASM_REWRITE_TAC
       [MATCH_MP th (ASSUME `(P:B->bool) IN dom2`)]);
      USE_THEN "pha" (ASSUME_TAC o CONJUNCT1 o C MATCH_MP (CONJ
       (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))) THEN
      USE_THEN "pem" (ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
      USE_THEN "anp" (fun th -> ASM_REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `(pe:num->num) e < m`)
       (ASSUME `IMAGE (ph:B->B) P IN adom ((pe:num->num) e)`))]);
      USE_THEN "w12" (fun th -> ASM_REWRITE_TAC
       [MATCH_MP th (ASSUME `(P:B->bool) IN dom1`)]);
      USE_THEN "w21" (ASSUME_TAC o C MATCH_MP
       (ASSUME `(P:B->bool) IN dom2`)) THEN
      USE_THEN "dj1" (fun th -> USE_THEN "dj2" (fun th2 -> REWRITE_TAC
       [MATCH_MP th (ASSUME `IMAGE (ws:B->B) P IN dom1`);
        MATCH_MP th2 (ASSUME `(P:B->bool) IN dom2`)]));
      USE_THEN "wsa" (ASSUME_TAC o CONJUNCT1 o C MATCH_MP (CONJ
       (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))) THEN
      USE_THEN "pem" (ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
      USE_THEN "anp" (fun th -> ASM_REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `(pe:num->num) e < m`)
       (ASSUME `IMAGE (ws:B->B) P IN adom ((pe:num->num) e)`))])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `IMAGE (ph:B->B)`] COMPONENT_CHART_REDUCTION_DEGREE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "m2p") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `IMAGE (ws:B->B)`] COMPONENT_CHART_REDUCTION_DEGREE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "m2w") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `frag_add dw (dp:(B->bool)frag)`;
    `\j:num. isum {i | i < m /\ (pe:num->num) i = j}
                  (\i. isum {P:B->bool | P IN frag_support d /\
                                         P IN adom i} (dest_frag d))`;
    `&0:real`] CURVE_COVER_KERNEL_GOOD_CLASS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[CURVE_CHART_REDUCTION_ADD; CURVE_DIVISOR_DEGREE_ADD] THEN
    USE_THEN "m2w" SUBST1_TAC THEN USE_THEN "m2p" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`pe:num->num`;
      `\i:num. isum {P:B->bool | P IN frag_support d /\ P IN adom i}
                    (dest_frag d)`;
      `{i:num | i < m}`; `{i:num | i < m}`] ISUM_GROUP) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ds" (MP_TAC o C MATCH_MP (ASSUME
     `(d:(B->bool)frag) IN
      group_carrier
       (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`)) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_ALPHA_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "sur" (MP_TAC o C MATCH_MP (ASSUME `(j:num) < m`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  USE_THEN "pem" (ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  USE_THEN "ann" (fun th ->
    let a1 = CONJUNCTS(MATCH_MP th (ASSUME `(e:num) < m`))
    and a2 = CONJUNCTS(MATCH_MP th (ASSUME `(pe:num->num) e < m`)) in
    MAP_EVERY ASSUME_TAC [el 0 a1; el 2 a1; el 0 a2; el 2 a2]) THEN
  SUBGOAL_THEN `{i:num | i < m /\ (pe:num->num) i = pe e} = {e}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `i:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ISUM_SING] THEN
  USE_THEN "eqm" (SUBST1_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  REWRITE_TAC[FRAG_WEIGHT_ADD] THEN MAP_EVERY EXPAND_TAC ["dw"; "dp"] THEN
  REWRITE_TAC[FRAG_WEIGHT_EXTEND] THEN
  SUBGOAL_THEN
   `{P:B->bool | P IN frag_support d /\
                 IMAGE (ws:B->B) P IN adom ((pe:num->num) e)} =
    {P | P IN frag_support d /\ P IN adom e} /\
    {P:B->bool | P IN frag_support d /\
                 IMAGE (ph:B->B) P IN adom ((pe:num->num) e)} =
    {P | P IN frag_support d /\ P IN adom e}`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [CONJ_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN
    ASM_CASES_TAC `(P:B->bool) IN frag_support d` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "dsup" (ASSUME_TAC o C MATCH_MP
     (ASSUME `(P:B->bool) IN frag_support d`)) THENL
     [USE_THEN "ew" MATCH_MP_TAC; USE_THEN "ep" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {P:B->bool | P IN frag_support d /\ P IN adom (e:num)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN REWRITE_TAC[FINITE_FRAG_SUPPORT];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP SUM_ADD th)]) THEN
  REWRITE_TAC[int_isum; REAL_ADD_LID; GSYM SUM_RMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN AP_TERM_TAC THEN
  USE_THEN "wsa" (STRIP_ASSUME_TAC o C MATCH_MP (CONJ
   (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))) THEN
  USE_THEN "pha" (fun th -> SUBST1_TAC(CONJUNCT2(MATCH_MP th (CONJ
   (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `(adom:num->(B->bool)->bool) ((pe:num->num) e)`;
    `(t1:num->B) ((pe:num->num) e)`; `(q:num->A) ((pe:num->num) e)`;
    `IMAGE (ws:B->B) P`] CURVE_ANNULUS_PLACE_BAND) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`;
    `P:B->bool`] CURVE_ANNULUS_PLACE_BAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(SPECL
   [`(abv:A->real)(curve_eval (k,l) (h:A->B) (IMAGE (ws:B->B) P)
                     (t1 ((pe:num->num) e)))`;
    `(abv:A->real)(curve_eval (k,l) (h:A->B) P (t1 (e:num)))`] LOG_MUL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_TRANS THENL
     [EXISTS_TAC `(abv:A->real)(q ((pe:num->num) e))`;
      EXISTS_TAC `(abv:A->real)(q (e:num))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_swap_saved_interface;;
type_invention_error := mg_cover_swap_saved_tie;;
