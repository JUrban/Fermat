(* ========================================================================= *)
(* Corestriction of group cohomology in positive degrees, and two lemmas on  *)
(* the image of a module map in the cohomology of a finite group.            *)
(*                                                                           *)
(* Let G be a finite group, h a subgroup, M a G-module over a ring r and n > *)
(* 0. The Tate corestriction in degree n is a homomorphism cor : H^n(h,M) -> *)
(* H^n(G,M) of the ordinary cohomology groups with cor(res x) = x^[G:h]      *)
(* (GROUP_COHOMOLOGY_CORESTRICTION_POSITIVE), and for a G-module map u : M   *)
(* -> N it commutes with the maps induced by u                               *)
(* (GROUP_COHOMOLOGY_CORESTRICTION_MAP_POSITIVE). These are the statements   *)
(* of the Tate corestriction (GROUP_TATE_COHOMOLOGY_CORESTRICTION,           *)
(* GROUP_TATE_COHOMOLOGY_CORESTRICTION_RESTRICTION,                          *)
(* GROUP_TATE_COHOMOLOGY_CORESTRICTION_MAP) read in the ordinary groups.     *)
(*                                                                           *)
(* Descent along a subgroup of index prime to the order                      *)
(* (GROUP_COHOMOLOGY_IMAGE_COPRIME_INDEX). Let x in H^n(G,N) with x^d = 1    *)
(* and d prime to [G:h]. If res x = u_*(e) for some e in H^n(h,M), then x =  *)
(* u_*(cor(e)^m') for m' with [G:h] m' = 1 mod d: u_*(cor e) = cor(u_* e) =  *)
(* cor(res x) = x^[G:h]. With h a Sylow subgroup this reduces questions on   *)
(* the p-primary part of the image of u_* to p-groups.                       *)
(*                                                                           *)
(* A cyclic count (GROUP_COHOMOLOGY_IMAGE_CYCLIC_TORSION), meant for degree  *)
(* 2. Let iv : H^n(G,N) -> Z/|G| be an isomorphism, let H^n(h,N) have |h|    *)
(* elements, and let z in H^n(h,M) and a homomorphism c : H^n(h,N) ->        *)
(* H^n(G,N) satisfy iv(c(u_* z)) = [G:h] mod |G|. Then every x in H^n(G,N)   *)
(* with x^|h| = 1 is u_*(e) for some e in H^n(G,M). Indeed u_* z has order   *)
(* |h| (a power of it that vanishes is sent by iv o c to a multiple of [G:h] *)
(* that vanishes mod |G|), so it generates H^n(h,N); x is a [G:h]-th power   *)
(* v^[G:h] = cor(res v) in the cyclic group H^n(G,N), and res v = (u_* z)^m  *)
(* = u_*(z^m), so x = u_*(cor(z^m)). The map c only measures the order of    *)
(* u_* z: it need not be the corestriction. The hypotheses are those of a    *)
(* module with a fundamental class, as in the Tate-Nakayama theorem          *)
(* (Algebra/tate_nakayama.ml), together with one class whose invariant is    *)
(* known.                                                                    *)
(*                                                                           *)
(* The file loads FLT/gstatenakayama.ml (Tate cohomology in all              *)
(* degrees), as Algebra/tate_nakayama.ml does.                               *)
(* ========================================================================= *)

let cohomology_corestriction_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/gstatenakayama.ml";;
type_invention_error := cohomology_corestriction_saved_tie;;

let cohomology_corestriction_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The corestriction in a positive degree.                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_CORESTRICTION_POSITIVE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n.
        group_module r G M act /\ FINITE(group_carrier G) /\
        h subgroup_of G /\ ~(n = 0)
        ==> module_homomorphism r
             (group_cohomology (subgroup_generated G h) M act n,
              group_cohomology G M act n)
             (group_tate_cohomology_corestriction G h M act (&n)) /\
            !x. x IN group_carrier(FST(group_cohomology G M act n))
                ==> group_tate_cohomology_corestriction G h M act (&n)
                      (group_cohomology_restriction G h M act n x) =
                    group_pow (FST(group_cohomology G M act n)) x
                      (CARD {left_coset G g h |g| g IN group_carrier G})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`; `&n:int`]
      GROUP_TATE_COHOMOLOGY_CORESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[GROUP_TATE_COHOMOLOGY_POSITIVE];
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`; `&n:int`;
                   `x:((num->K)->B)->bool`]
      GROUP_TATE_COHOMOLOGY_CORESTRICTION_RESTRICTION) THEN
    ASM_SIMP_TAC[GROUP_TATE_COHOMOLOGY_POSITIVE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_TATE_COHOMOLOGY_RESTRICTION_POSITIVE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]);;

let GROUP_COHOMOLOGY_CORESTRICTION_MAP_POSITIVE = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u n x.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\ h subgroup_of G /\
        group_module_homomorphism r G (M,N) (act,act') u /\ ~(n = 0) /\
        x IN group_carrier(FST(group_cohomology (subgroup_generated G h)
                                 M act n))
        ==> group_tate_cohomology_corestriction G h N act' (&n)
              (group_cohomology_map (subgroup_generated G h) N act' n u x) =
            group_cohomology_map G N act' n u
              (group_tate_cohomology_corestriction G h M act (&n) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':K->C->C`; `u:B->C`;
                 `&n:int`; `x:((num->K)->B)->bool`]
    GROUP_TATE_COHOMOLOGY_CORESTRICTION_MAP) THEN
  ASM_SIMP_TAC[GROUP_TATE_COHOMOLOGY_POSITIVE] THEN
  SUBGOAL_THEN
   `group_tate_cohomology_map (subgroup_generated G h)
      (N:C group#(A->C->C)) (act':K->C->C) (&n) (u:B->C) x =
    group_cohomology_map (subgroup_generated G h) N act' n u x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_TATE_COHOMOLOGY_MAP_POSITIVE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_tate_cohomology_map G (N:C group#(A->C->C)) (act':K->C->C)
      (&n) (u:B->C)
      (group_tate_cohomology_corestriction G h
         (M:B group#(A->B->B)) (act:K->B->B) (&n) x) =
    group_cohomology_map G N act' n u
      (group_tate_cohomology_corestriction G h M act (&n) x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_TATE_COHOMOLOGY_MAP_POSITIVE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`; `n:num`]
      GROUP_COHOMOLOGY_CORESTRICTION_POSITIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Descent of the image of a module map along a subgroup whose index is      *)
(* prime to the order of the class.                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_IMAGE_COPRIME_INDEX = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) u h n d x.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\ h subgroup_of G /\
        group_module_homomorphism r G (M,N) (act,act') u /\ ~(n = 0) /\
        coprime(d,CARD {left_coset G g h |g| g IN group_carrier G}) /\
        x IN group_carrier(FST(group_cohomology G N act' n)) /\
        group_pow (FST(group_cohomology G N act' n)) x d =
        group_id(FST(group_cohomology G N act' n)) /\
        (?e. e IN group_carrier(FST(group_cohomology (subgroup_generated G h)
                                      M act n)) /\
             group_cohomology_map (subgroup_generated G h) N act' n u e =
             group_cohomology_restriction G h N act' n x)
        ==> ?e. e IN group_carrier(FST(group_cohomology G M act n)) /\
                group_cohomology_map G N act' n u e = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `m = CARD {left_coset G g h |g| g IN group_carrier (G:K group)}` THEN
  MP_TAC(SPECL [`m:num`; `1`; `d:num`] CONG_SOLVE) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m':num`) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_CORESTRICTION_POSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "corh" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_tate_cohomology_corestriction G h (M:B group#(A->B->B))
      (act:K->B->B) (&n) e IN
    group_carrier(FST(group_cohomology G M act n))`
  (LABEL_TAC "cin") THENL
   [USE_THEN "corh" (MP_TAC o CONJUNCT1 o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_CORESTRICTION_POSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->K)->C)->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cr") THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':K->C->C`; `u:B->C`;
                 `n:num`; `e:((num->K)->B)->bool`]
    GROUP_COHOMOLOGY_CORESTRICTION_MAP_POSITIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nat") THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:C group#(A->C->C)`; `act':K->C->C`;
                 `u:B->C`; `n:num`] GROUP_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "uh" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  EXISTS_TAC
   `group_pow (FST(group_cohomology G (M:B group#(A->B->B))
                     (act:K->B->B) n))
      (group_tate_cohomology_corestriction G h M act (&n) e) m'` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_POW THEN USE_THEN "cin" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "uh" (fun th -> USE_THEN "cin" (fun ci ->
    REWRITE_TAC[MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW th) ci])) THEN
  USE_THEN "nat" (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_POW_POW] THEN
  MP_TAC(ISPECL [`FST(group_cohomology G (N:C group#(A->C->C))
                        (act':K->C->C) n)`;
                 `x:((num->K)->C)->bool`; `m * m':num`; `1`]
    GROUP_POW_EQ) THEN
  ASM_SIMP_TAC[GROUP_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`FST(group_cohomology G (N:C group#(A->C->C))
                        (act':K->C->C) n)`;
                 `x:((num->K)->C)->bool`; `d:num`] GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(m * m' == 1) (mod d)` THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* A cyclic count: modules with an invariant map.                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_IMAGE_CYCLIC_TORSION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) u h n iv c z.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\ h subgroup_of G /\
        group_module_homomorphism r G (M,N) (act,act') u /\ ~(n = 0) /\
        group_isomorphism
         (FST(group_cohomology G N act' n),
          integer_mod_group(CARD(group_carrier G))) iv /\
        group_carrier(FST(group_cohomology (subgroup_generated G h)
                            N act' n)) HAS_SIZE CARD h /\
        group_homomorphism
         (FST(group_cohomology (subgroup_generated G h) N act' n),
          FST(group_cohomology G N act' n)) c /\
        z IN group_carrier(FST(group_cohomology (subgroup_generated G h)
                                 M act n)) /\
        iv(c(group_cohomology_map (subgroup_generated G h) N act' n u z)) =
        &(CARD(group_carrier G) DIV CARD h) rem &(CARD(group_carrier G))
        ==> !x. x IN group_carrier(FST(group_cohomology G N act' n)) /\
                group_pow (FST(group_cohomology G N act' n)) x (CARD h) =
                group_id(FST(group_cohomology G N act' n))
                ==> ?e. e IN group_carrier(FST(group_cohomology G M act n)) /\
                        group_cohomology_map G N act' n u e = x`,
  let hin = prove
   (`!G G' (f:X->Y) x.
        group_homomorphism(G,G') f /\ x IN group_carrier G
        ==> f x IN group_carrier G'`,
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[])
  and lemma1 = prove
   (`!n q d m. q * d = n /\ ~(n = 0) /\
               (&m * (&q rem &n)) rem &n = (&0:int)
               ==> d divides m`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_MUL; INT_OF_NUM_EQ;
                MOD_MULT_RMOD; GSYM DIVIDES_MOD; IMP_CONJ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN CONV_TAC NUMBER_RULE)
  and lemma2 = prove
   (`!n q d (t:int).
        q * d = n /\ ~(n = 0) /\ &0 <= t /\ t < &n /\
        (&d * t) rem &n = &0
        ==> ?s:int. &0 <= s /\ s < &n /\ (&q * s) rem &n = t`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM INT_OF_NUM_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `tt:num` SUBST1_TAC) THEN
    REWRITE_TAC[INT_OF_NUM_LT; INT_OF_NUM_REM; INT_OF_NUM_MUL;
                INT_OF_NUM_EQ; GSYM DIVIDES_MOD] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `q divides tt` MP_TAC THENL
     [UNDISCH_TAC `(q * d) divides (d * tt)` THEN
      UNDISCH_TAC `~(d = 0)` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` SUBST_ALL_TAC) THEN
    EXISTS_TAC `&s:int` THEN
    REWRITE_TAC[INT_POS; INT_OF_NUM_LT; INT_OF_NUM_MUL; INT_OF_NUM_REM;
                INT_OF_NUM_EQ] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `q * s:num` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`1`; `q:num`; `s:num`] LE_MULT_RCANCEL) THEN
      ASM_SIMP_TAC[LE_1; MULT_CLAUSES];
      MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `x:((num->K)->C)->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  SUBGOAL_THEN
   `CARD {left_coset G g h |g| g IN group_carrier (G:K group)} =
    CARD(group_carrier G) DIV CARD h /\
    (CARD(group_carrier G) DIV CARD h) * CARD(h:K->bool) =
    CARD(group_carrier G) /\
    ~(CARD(group_carrier G) = 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `h:K->bool`] LAGRANGE_THEOREM_LEFT) THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`] LAGRANGE_THEOREM_LEFT_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_CORESTRICTION_POSITIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "corres" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_CORESTRICTION_POSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "corMh" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':K->C->C`; `u:B->C`; `n:num`]
    GROUP_COHOMOLOGY_MAP) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
               GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED] THEN
  DISCH_THEN(LABEL_TAC "uhs" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "resh" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ivh")
    (CONJUNCTS_THEN2 (LABEL_TAC "ivonto") (LABEL_TAC "ivinj"))) THEN
  ABBREV_TAC
   `zz = group_cohomology_map (subgroup_generated G h)
           (N:C group#(A->C->C)) (act':K->C->C) n (u:B->C) z` THEN
  SUBGOAL_THEN
   `(zz:((num->K)->C)->bool) IN
    group_carrier(FST(group_cohomology (subgroup_generated G h)
                        (N:C group#(A->C->C)) (act':K->C->C) n))`
  (LABEL_TAC "zzin") THENL
   [EXPAND_TAC "zz" THEN MATCH_MP_TAC hin THEN
    EXISTS_TAC `FST(group_cohomology (subgroup_generated G h)
                      (M:B group#(A->B->B)) (act:K->B->B) n)` THEN
    USE_THEN "uhs" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. group_pow (FST(group_cohomology (subgroup_generated G h)
                         (N:C group#(A->C->C)) (act':K->C->C) n)) zz m =
        group_id(FST(group_cohomology (subgroup_generated G h) N act' n))
        ==> CARD(h:K->bool) divides m`
  (LABEL_TAC "ord") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN MATCH_MP_TAC lemma1 THEN
    MAP_EVERY EXISTS_TAC
     [`CARD(group_carrier(G:K group))`;
      `CARD(group_carrier(G:K group)) DIV CARD(h:K->bool)`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(iv:(((num->K)->C)->bool)->int)
      (group_pow (FST(group_cohomology G (N:C group#(A->C->C))
                        (act':K->C->C) n))
         ((c:(((num->K)->C)->bool)->((num->K)->C)->bool) zz) m) = &0`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`FST(group_cohomology (subgroup_generated G h)
               (N:C group#(A->C->C)) (act':K->C->C) n)`;
        `FST(group_cohomology G (N:C group#(A->C->C)) (act':K->C->C) n)`;
        `c:(((num->K)->C)->bool)->((num->K)->C)->bool`]
       GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`zz:((num->K)->C)->bool`; `m:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`c:(((num->K)->C)->bool)->((num->K)->C)->bool`;
        `FST(group_cohomology (subgroup_generated G h)
               (N:C group#(A->C->C)) (act':K->C->C) n)`;
        `FST(group_cohomology G (N:C group#(A->C->C)) (act':K->C->C) n)`]
       GROUP_HOMOMORPHISM_OF_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`iv:(((num->K)->C)->bool)->int`;
        `FST(group_cohomology G (N:C group#(A->C->C)) (act':K->C->C) n)`;
        `integer_mod_group(CARD(group_carrier(G:K group)))`]
       GROUP_HOMOMORPHISM_OF_ID) THEN
      ASM_REWRITE_TAC[INTEGER_MOD_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(group_cohomology G (N:C group#(A->C->C)) (act':K->C->C) n)`;
      `integer_mod_group(CARD(group_carrier(G:K group)))`;
      `iv:(((num->K)->C)->bool)->int`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(c:(((num->K)->C)->bool)->((num->K)->C)->bool) zz`; `m:num`]) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC hin THEN
      EXISTS_TAC `FST(group_cohomology (subgroup_generated G h)
                        (N:C group#(A->C->C)) (act':K->C->C) n)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GROUP_POW_INTEGER_MOD_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(group_cohomology (subgroup_generated G h)
                                 (N:C group#(A->C->C)) (act':K->C->C) n))
        ==> ?m. y = group_pow (FST(group_cohomology (subgroup_generated G h)
                                     N act' n)) zz m`
  (LABEL_TAC "gen") THENL
   [SUBGOAL_THEN
     `group_element_order
        (FST(group_cohomology (subgroup_generated G h)
               (N:C group#(A->C->C)) (act':K->C->C) n)) zz =
      CARD(h:K->bool)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`FST(group_cohomology (subgroup_generated G h)
                 (N:C group#(A->C->C)) (act':K->C->C) n)`;
          `zz:((num->K)->C)->bool`]
         GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ord" MATCH_MP_TAC THEN
        MP_TAC(ISPECL
         [`FST(group_cohomology (subgroup_generated G h)
                 (N:C group#(A->C->C)) (act':K->C->C) n)`;
          `zz:((num->K)->C)->bool`;
          `group_element_order
            (FST(group_cohomology (subgroup_generated G h)
                   (N:C group#(A->C->C)) (act':K->C->C) n)) zz`]
         GROUP_POW_EQ_ID) THEN
        ASM_REWRITE_TAC[DIVIDES_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated
        (FST(group_cohomology (subgroup_generated G h)
               (N:C group#(A->C->C)) (act':K->C->C) n)) {zz}) =
      group_carrier(FST(group_cohomology (subgroup_generated G h)
                          N act' n))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
      MP_TAC(ISPECL
       [`FST(group_cohomology (subgroup_generated G h)
               (N:C group#(A->C->C)) (act':K->C->C) n)`;
        `zz:((num->K)->C)->bool`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `group_carrier(FST(group_cohomology (subgroup_generated G h)
                            (N:C group#(A->C->C)) (act':K->C->C) n))` THEN
      ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(group_cohomology (subgroup_generated G h)
             (N:C group#(A->C->C)) (act':K->C->C) n)`;
      `zz:((num->K)->C)->bool`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `t = (iv:(((num->K)->C)->bool)->int) x` THEN
  SUBGOAL_THEN `&0 <= t /\ t < &(CARD(group_carrier(G:K group)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`FST(group_cohomology G (N:C group#(A->C->C)) (act':K->C->C) n)`;
      `integer_mod_group(CARD(group_carrier(G:K group)))`;
      `iv:(((num->K)->C)->bool)->int`; `x:((num->K)->C)->bool`] hin) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&(CARD(h:K->bool)) * t) rem &(CARD(group_carrier(G:K group))) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`FST(group_cohomology G (N:C group#(A->C->C)) (act':K->C->C) n)`;
      `integer_mod_group(CARD(group_carrier(G:K group)))`;
      `iv:(((num->K)->C)->bool)->int`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`x:((num->K)->C)->bool`; `CARD(h:K->bool)`]) THEN
    ASM_REWRITE_TAC[GROUP_POW_INTEGER_MOD_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`iv:(((num->K)->C)->bool)->int`;
      `FST(group_cohomology G (N:C group#(A->C->C)) (act':K->C->C) n)`;
      `integer_mod_group(CARD(group_carrier(G:K group)))`]
     GROUP_HOMOMORPHISM_OF_ID) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_GROUP];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`CARD(group_carrier(G:K group))`;
    `CARD(group_carrier(G:K group)) DIV CARD(h:K->bool)`;
    `CARD(h:K->bool)`; `t:int`] lemma2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?v. v IN group_carrier(FST(group_cohomology G (N:C group#(A->C->C))
                                 (act':K->C->C) n)) /\
        (iv:(((num->K)->C)->bool)->int) v = s`
  (X_CHOOSE_THEN `v:((num->K)->C)->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "vin") (LABEL_TAC "ivv"))) THENL
   [USE_THEN "ivonto" (MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    DISCH_THEN(MP_TAC o SPEC `s:int`) THEN
    ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1; IN_ELIM_THM; IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (FST(group_cohomology G (N:C group#(A->C->C))
                     (act':K->C->C) n)) v
      (CARD(group_carrier(G:K group)) DIV CARD(h:K->bool)) = x`
  (LABEL_TAC "vq") THENL
   [USE_THEN "ivinj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW] THEN
    MP_TAC(ISPECL
     [`FST(group_cohomology G (N:C group#(A->C->C)) (act':K->C->C) n)`;
      `integer_mod_group(CARD(group_carrier(G:K group)))`;
      `iv:(((num->K)->C)->bool)->int`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`v:((num->K)->C)->bool`;
      `CARD(group_carrier(G:K group)) DIV CARD(h:K->bool)`]) THEN
    ASM_REWRITE_TAC[GROUP_POW_INTEGER_MOD_GROUP];
    ALL_TAC] THEN
  USE_THEN "gen" (MP_TAC o SPEC
   `group_cohomology_restriction G h (N:C group#(A->C->C))
      (act':K->C->C) n v`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC hin THEN
    EXISTS_TAC `FST(group_cohomology G (N:C group#(A->C->C))
                      (act':K->C->C) n)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (LABEL_TAC "rv")) THEN
  SUBGOAL_THEN
   `group_pow (FST(group_cohomology (subgroup_generated G h)
                     (M:B group#(A->B->B)) (act:K->B->B) n)) z m IN
    group_carrier(FST(group_cohomology (subgroup_generated G h) M act n))`
  (LABEL_TAC "zmin") THENL
   [MATCH_MP_TAC GROUP_POW THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `group_tate_cohomology_corestriction G h (M:B group#(A->B->B))
      (act:K->B->B) (&n)
      (group_pow (FST(group_cohomology (subgroup_generated G h) M act n))
         z m)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC hin THEN
    EXISTS_TAC `FST(group_cohomology (subgroup_generated G h)
                      (M:B group#(A->B->B)) (act:K->B->B) n)` THEN
    USE_THEN "corMh" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "zmin" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `N:C group#(A->C->C)`; `act':K->C->C`; `u:B->C`;
    `n:num`;
    `group_pow (FST(group_cohomology (subgroup_generated G h)
                      (M:B group#(A->B->B)) (act:K->B->B) n)) z m`]
   GROUP_COHOMOLOGY_CORESTRICTION_MAP_POSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "uhs" (fun th ->
    MP_TAC(SPECL [`z:((num->K)->B)->bool`; `m:num`]
            (MATCH_MP GROUP_HOMOMORPHISM_POW th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "rv" (SUBST1_TAC o SYM) THEN
  USE_THEN "corres" (fun th -> USE_THEN "vin" (fun vi ->
    REWRITE_TAC[MATCH_MP th vi])) THEN
  USE_THEN "vq" ACCEPT_TAC);;

the_interface := cohomology_corestriction_saved_interface;;
type_invention_error := cohomology_corestriction_saved_tie;;
