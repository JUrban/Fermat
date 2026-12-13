(* ========================================================================= *)
(* BAER'S CRITERION OVER A PRINCIPAL IDEAL DOMAIN, WITHOUT FINITENESS: a     *)
(* homomorphism from a submodule into a divisible module extends to the      *)
(* whole module; in particular a homomorphism from a subgroup of an abelian  *)
(* group into a divisible abelian group extends to the whole group.          *)
(*                                                                           *)
(* Library/modules.ml has the case of a finitely generated module over the   *)
(* integers (MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE, by the maximal condition  *)
(* of a Noetherian module). Here the module is arbitrary and the maximal     *)
(* extension comes from Zorn's lemma (ZL_SUBSETS_UNIONS_NONEMPTY of          *)
(* Library/wo.ml) on the graphs of the partial homomorphisms, as in          *)
(* CHARACTER_EXTENSION_FROM_SUBGROUP of FLT/charactermodule.ml for the       *)
(* rational circle group.                                                    *)
(*                                                                           *)
(* THE THEOREMS.                                                             *)
(*  MODULE_HOMOMORPHISM_EXTEND_STEPWISE (any ring r): if every homomorphism  *)
(*     hk on a submodule k that extends hn can be extended by one more       *)
(*     element x (some w has hk (c x) = c w whenever c x lies in k: the      *)
(*     hypothesis of MODULE_HOMOMORPHISM_EXTEND_CYCLIC), then hn extends to  *)
(*     the whole module.                                                     *)
(*  MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE_PID: over a principal ideal domain  *)
(*     r a homomorphism from a submodule into a divisible module (c z = y    *)
(*     is solvable for every c <> 0) extends to the whole module.            *)
(*  MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE_GEN: the same over the integers:    *)
(*     MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE without its antecedent           *)
(*     finitely_generated_module; and _INJECTIVE_GEN: extension along a one  *)
(*     to one homomorphism.                                                  *)
(*  GROUP_HOMOMORPHISM_EXTEND_DIVISIBLE: for abelian groups G, H with H      *)
(*     divisible (group_pow H z n = y solvable for n <> 0) a homomorphism    *)
(*     from a subgroup s of G to H extends to G; and _INJECTIVE: extension   *)
(*     along a monomorphism.                                                 *)
(*                                                                           *)
(* The file needs library files only. The text is priority-robust (num on    *)
(* top, then real, then int); the interface and type_invention_error are     *)
(* restored at the end.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 6 theorems of this file are kept.    *)

let mg_divisible_extend_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/wo.ml";;
type_invention_error := false;;
needs "Library/modules.ml";;
type_invention_error := true;;

let mg_divisible_extend_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Zorn's lemma on the graphs of partial homomorphisms.                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_EXTEND_STEPWISE =
  let gr = prove
   (`!r G (e:A->B->B) H (f:A->C->C) n hn k1 g1.
        submodule r (G,e) k1 /\ n SUBSET k1 /\
        module_homomorphism r ((subgroup_generated G k1,e),(H,f)) g1 /\
        (!z. z IN n ==> g1 z = hn z)
        ==> (!x u. (x,u) IN {(z,g1 z) | z IN k1}
                   ==> x IN group_carrier G /\ u IN group_carrier H) /\
            (!x. x IN n ==> (x,hn x) IN {(z,g1 z) | z IN k1}) /\
            (!x u v. (x,u) IN {(z,g1 z) | z IN k1} /\
                     (x,v) IN {(z,g1 z) | z IN k1} ==> u = v) /\
            (!x u y v. (x,u) IN {(z,g1 z) | z IN k1} /\
                       (y,v) IN {(z,g1 z) | z IN k1}
                       ==> (group_mul G x y,group_mul H u v) IN
                           {(z,g1 z) | z IN k1}) /\
            (!x u. (x,u) IN {(z,g1 z) | z IN k1}
                   ==> (group_inv G x,group_inv H u) IN
                       {(z,g1 z) | z IN k1}) /\
            (!a x u. a IN ring_carrier r /\ (x,u) IN {(z,g1 z) | z IN k1}
                     ==> (e a x,f a u) IN {(z,g1 z) | z IN k1})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
    REPEAT CONJ_TAC THEN ASM_SMT_TAC[SUBSET]) in
  prove
   (`!r G (e:A->B->B) H (f:A->C->C) n hn.
        module r (G,e) /\ module r (H,f) /\ submodule r (G,e) n /\
        module_homomorphism r ((subgroup_generated G n,e),(H,f)) hn /\
        (!k hk x.
             submodule r (G,e) k /\ n SUBSET k /\
             module_homomorphism r ((subgroup_generated G k,e),(H,f)) hk /\
             (!z. z IN n ==> hk z = hn z) /\
             x IN group_carrier G /\ ~(x IN k)
             ==> ?w. w IN group_carrier H /\
                     !c. c IN ring_carrier r /\ e c x IN k
                         ==> hk(e c x) = f c w)
        ==> ?hg. module_homomorphism r ((G,e),(H,f)) hg /\
                 !z. z IN n ==> hg z = hn z`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "MG") (CONJUNCTS_THEN2
     (LABEL_TAC "MH") (CONJUNCTS_THEN2 (LABEL_TAC "SN") (CONJUNCTS_THEN2
       (LABEL_TAC "HN") MP_TAC)))) THEN
    SUBGOAL_THEN `group_id G IN (n:B->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; IN_SUBGROUP_ID]; ALL_TAC] THEN
    MP_TAC(ISPEC
     `\s:(B#C)->bool.
        (!x u. (x,u) IN s
               ==> x IN group_carrier G /\ u IN group_carrier H) /\
        (!x. x IN n ==> (x,(hn:B->C) x) IN s) /\
        (!x u v. (x,u) IN s /\ (x,v) IN s ==> u = v) /\
        (!x u y v. (x,u) IN s /\ (y,v) IN s
                   ==> (group_mul G x y,group_mul H u v) IN s) /\
        (!x u. (x,u) IN s ==> (group_inv G x,group_inv H u) IN s) /\
        (!a x u. a IN ring_carrier r /\ (x,u) IN s
                 ==> ((e:A->B->B) a x,(f:A->C->C) a u) IN s)`
     ZL_SUBSETS_UNIONS_NONEMPTY) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [EXISTS_TAC `{(z,(hn:B->C) z) | z IN n}` THEN
        MATCH_MP_TAC gr THEN ASM_REWRITE_TAC[SUBSET_REFL];
        ALL_TAC] THEN
      X_GEN_TAC `c:((B#C)->bool)->bool` THEN
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
       [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
        FORALL_AND_THM]) THEN
      SUBGOAL_THEN
       `!s t (x:B) (u:C) y v.
          s IN c /\ t IN c /\ (x,u) IN s /\ (y,v) IN t
          ==> ?q. q IN c /\ (x,u) IN q /\ (y,v) IN q`
      ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[IN_UNIONS] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:(B#C)->bool`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "max"))) THEN
    SUBGOAL_THEN `?g:B->C. !x u. (x,u) IN s ==> g x = u`
     (X_CHOOSE_THEN `g:B->C` (LABEL_TAC "val")) THENL
     [EXISTS_TAC `\x:B. @u:C. (x,u) IN s` THEN REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
      GEN_TAC THEN BETA_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?k:B->bool. (!x u:C. (x,u) IN s ==> x IN k) /\
                  (!x. x IN k ==> ?u:C. (x,u) IN s)`
     (X_CHOOSE_THEN `k:B->bool` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `{x:B | ?u:C. (x,u) IN s}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule r (G,(e:A->B->B)) k /\ (n:B->bool) SUBSET k`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[submodule; subgroup_of; SUBSET] THEN
      REPEAT CONJ_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    SUBGOAL_THEN
     `module_homomorphism r
       ((subgroup_generated G k,(e:A->B->B)),(H,(f:A->C->C))) (g:B->C) /\
      (!z. z IN n ==> g z = (hn:B->C) z)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[module_homomorphism; GROUP_HOMOMORPHISM;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT CONJ_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `k = group_carrier(G:B group)` THENL
     [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `g:B->C` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `module_homomorphism r
         ((subgroup_generated G k,(e:A->B->B)),(H,(f:A->C->C))) (g:B->C)` THEN
      ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `?x:B. x IN group_carrier G /\ ~(x IN k)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(k:B->bool) subgroup_of G` THEN
      UNDISCH_TAC `~(k = group_carrier(G:B group))` THEN
      REWRITE_TAC[subgroup_of] THEN SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`k:B->bool`; `g:B->C`; `x:B`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                   `f:A->C->C`; `k:B->bool`; `g:B->C`; `x:B`; `w:C`]
      MODULE_HOMOMORPHISM_EXTEND_CYCLIC) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `pg:B->C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `submodule r (G,(e:A->B->B))
        (group_setmul G k (module_span r (G,e) {x:B})) /\
      k SUBSET group_setmul G k (module_span r (G,e) {x}) /\
      x IN group_setmul G k (module_span r (G,e) {x})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
        ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
        ASM_SIMP_TAC[MODULE_SPAN_0] THEN
        ASM_SMT_TAC[GROUP_MUL_RID; SUBGROUP_OF_IMP_SUBSET; SUBSET];
        MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:B`] THEN
        ASM_SIMP_TAC[GROUP_MUL_LID; IN_SUBGROUP_ID] THEN
        MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
        ASM_REWRITE_TAC[SING_SUBSET; IN_SING]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
      `n:B->bool`; `hn:B->C`;
      `group_setmul G k (module_span r (G,(e:A->B->B)) {x:B})`;
      `pg:B->C`] gr) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `k:B->bool` THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(z:B) IN k` ASSUME_TAC THENL
         [UNDISCH_TAC `(n:B->bool) SUBSET k` THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[]]];
      DISCH_TAC] THEN
    USE_THEN "max" (MP_TAC o SPEC
     `{(z,(pg:B->C) z) |
       z IN group_setmul G k (module_span r (G,(e:A->B->B)) {x:B})}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`a:B`; `v:C`] THEN DISCH_TAC THEN
      EXISTS_TAC `a:B` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(a:B) IN k /\ (g:B->C) a = v` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC
         `(k:B->bool) SUBSET
          group_setmul G k (module_span r (G,(e:A->B->B)) {x:B})` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_SMT_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `(x:B,(pg:B->C) x)` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Baer's criterion over a principal ideal domain: a divisible module is     *)
(* injective.                                                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE_PID = prove
 (`!r G (e:A->B->B) H (f:A->C->C) n hn.
        PID r /\ module r (G,e) /\ module r (H,f) /\
        (!c y. c IN ring_carrier r /\ ~(c = ring_0 r) /\
               y IN group_carrier H
               ==> ?z. z IN group_carrier H /\ f c z = y) /\
        submodule r (G,e) n /\
        module_homomorphism r ((subgroup_generated G n,e),(H,f)) hn
        ==> ?hg. module_homomorphism r ((G,e),(H,f)) hg /\
                 !z. z IN n ==> hg z = hn z`,
  REPEAT GEN_TAC THEN INTRO_TAC "PID MG MH DIV SN HN" THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EXTEND_STEPWISE THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`k:B->bool`; `hk:B->C`; `x:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `(!z. z IN k ==> (hk:B->C) z IN group_carrier H) /\
    (!a z. a IN ring_carrier r /\ z IN k
           ==> hk((e:A->B->B) a z) = (f:A->C->C) a (hk z)) /\
    hk(group_id G) = group_id H`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r
        ((subgroup_generated G (k:B->bool),(e:A->B->B)),
         (H:C group,(f:A->C->C))) (hk:B->C)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r ==> (e:A->B->B) c x IN group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r {c | c IN ring_carrier r /\ (e:A->B->B) c x IN k}`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBMODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `G:B group`;
                   `e:A->B->B`; `\a:A. (e:A->B->B) a x`; `k:B->bool`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[module_homomorphism; ring_module] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT;
                   RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[MODULE_MUL_SMUL];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d. (d IN ring_carrier r /\ (e:A->B->B) d x IN k) /\
        (!c. c IN ring_carrier r /\ e c x IN k ==> ring_divides r d c)`
  (X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (LABEL_TAC "DV"))) THENL
   [USE_THEN "PID" (MP_TAC o SPEC
      `{c | c IN ring_carrier r /\ (e:A->B->B) c x IN k}` o
      CONJUNCT2 o GEN_REWRITE_RULE I [PID]) THEN
    ASM_REWRITE_TAC[principal_ideal] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN
    DISCH_THEN(fun th ->
      let th1,th2 = CONJ_PAIR th in
      MP_TAC(GEN_REWRITE_RULE I [EXTENSION] th2) THEN
      REWRITE_TAC[MATCH_MP IN_IDEAL_GENERATED_SING_EQ th1; IN_ELIM_THM] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[RING_DIVIDES_REFL; th1]);
    ALL_TAC] THEN
  ASM_CASES_TAC `d:A = ring_0 r` THENL
   [EXISTS_TAC `group_id H:C` THEN REWRITE_TAC[GROUP_ID] THEN
    X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `c:A = ring_0 r` SUBST_ALL_TAC THENL
     [REMOVE_THEN "DV" (MP_TAC o SPEC `c:A`) THEN
      ASM_REWRITE_TAC[RING_DIVIDES_ZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_0_SMUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`] MODULE_0_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> SIMP_TAC[th; GROUP_ID]) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  REMOVE_THEN "DIV" (MP_TAC o SPECL
   [`d:A`; `(hk:B->C) ((e:A->B->B) d x)`]) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:C` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
  REMOVE_THEN "DV" (MP_TAC o SPEC `c:A`) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `ring_mul r (d:A) q = ring_mul r q d` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Over the integers: MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE and its           *)
(* companion along an injective map, without the antecedent                  *)
(* finitely_generated_module.                                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE_GEN = prove
 (`!G (e:int->B->B) (H:C group) (f:int->C->C) n hn.
        module integer_ring (G,e) /\
        module integer_ring (H,f) /\
        (!c y. ~(c = &0) /\ y IN group_carrier H
               ==> ?z. z IN group_carrier H /\ f c z = y) /\
        submodule integer_ring (G,e) n /\
        module_homomorphism integer_ring ((subgroup_generated G n,e),(H,f)) hn
        ==> ?hg. module_homomorphism integer_ring ((G,e),(H,f)) hg /\
                 !z. z IN n ==> hg z = hn z`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE_PID THEN
  ASM_REWRITE_TAC[PID_INTEGER_RING; INTEGER_RING; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* For abelian groups: a homomorphism from a subgroup into a divisible       *)
(* abelian group extends to the whole group; also along a monomorphism.      *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_EXTEND_DIVISIBLE = prove
 (`!(G:A group) (H:B group) s f.
        abelian_group G /\ abelian_group H /\ s subgroup_of G /\
        group_homomorphism (subgroup_generated G s,H) f /\
        (!n y. ~(n = 0) /\ y IN group_carrier H
               ==> ?z. z IN group_carrier H /\ group_pow H z n = y)
        ==> ?g. group_homomorphism (G,H) g /\ !x. x IN s ==> g x = f x`,
  REPEAT GEN_TAC THEN INTRO_TAC "AG AH SG HF DIV" THEN
  SUBGOAL_THEN
   `module integer_ring (G:A group,(\n x. group_zpow G x n)) /\
    module integer_ring (H:B group,(\n x. group_zpow H x n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_INTEGER_RING_ZPOW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule integer_ring (G:A group,(\n x. group_zpow G x n)) s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[submodule; IN_SUBGROUP_ZPOW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `\(n:int) (x:A). group_zpow G x n`; `H:B group`;
    `\(n:int) (x:B). group_zpow H x n`; `s:A->bool`; `f:A->B`]
   MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`c:int`; `y:B`] THEN STRIP_TAC THEN
      DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
       (SPEC `c:int` INT_IMAGE) THENL
       [USE_THEN "DIV" (MP_TAC o SPECL [`m:num`; `y:B`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(int_of_num m = &0)` THEN
          REWRITE_TAC[INT_OF_NUM_EQ];
          REWRITE_TAC[GROUP_NPOW]];
        USE_THEN "DIV" (MP_TAC o SPECL [`m:num`; `group_inv H (y:B)`]) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV] THEN
          UNDISCH_TAC `~(--(int_of_num m) = &0)` THEN
          REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ];
          MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
          ASM_SIMP_TAC[GROUP_ZPOW_POW; GROUP_INV_INV]]];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
      ASM_SIMP_TAC[FST; MODULE_SUBMODULE]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:A->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)
     ASSUME_TAC) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_divisible_extend_saved_interface;;
type_invention_error := mg_divisible_extend_saved_tie;;
