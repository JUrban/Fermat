(* ========================================================================= *)
(* Tame local cohomology at a prime q different from p. The predicate        *)
(* tame_local_structure is used only as a hypothesis of theorems. For a      *)
(* profinite group Gq (intended: the decomposition group at q), a subset Iq  *)
(* (inertia) and an element frob, it asserts at each open normal subgroup U  *)
(* the two finite-level facts: every g is frob^n times an element of <Iq u   *)
(* U>, and there are t in Iq and a normal W, U <= W <= <Iq u U>, whose       *)
(* elements have q-power order modulo U, with Iq <= <t> W and t^-q frob t    *)
(* frob^-1 in W. For decomposition groups these come from ramification       *)
(* theory: wild inertia is pro-q and frob t frob^-1 = t^q on tame inertia    *)
(* (Serre, Local Fields, IV).                                                *)
(*                                                                           *)
(* The bound (TAME_H1_BOUND): for a finite discrete k[Gq]-module M with char *)
(* k not dividing q, H^1 finite and Iq acting trivially, h^1 <= h^0 + dim {m *)
(* | frob m = q m}. All continuous crossed homomorphisms vanish on one open  *)
(* normal U acting trivially                                                 *)
(* (CONTINUOUS_CROSSED_HOMOMORPHISMS_COMMON_LEVEL). With t and W from        *)
(* tame_local_structure at U, each such c vanishes on W since q is a unit in *)
(* k, c is a multiple of c(t) on Iq, and frob c(t) = q c(t)                  *)
(* (TAME_CROSSED_HOMOMORPHISM); c is zero once c(t) and c(frob) are          *)
(* (TAME_CROSSED_HOMOMORPHISM_ZERO). So c |-> (c(t),c(frob)) embeds Z^1 in   *)
(* E_q x M, and h^1 - h^0 = dim Z^1 - dim M                                  *)
(* (MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CROSSED).                 *)
(*                                                                           *)
(* At a Taylor-Wiles prime (TAME_H1_BOUND_TRACE_ZERO_2): q = 1 in k, rb is   *)
(* unramified at q and rb(frob) is not scalar. For ad^0 of a rank-2          *)
(* representation in odd characteristic, E_q is the trace-zero commutant of  *)
(* rb(frob), of dimension 1 (MODULE_DIMENSION_TRACE_ZERO_COMMUTANT_2 of      *)
(* adjointzero.ml), so h^1(Gq,ad^0) <= h^0(Gq,ad^0) + 1, the local bound of  *)
(* the Taylor-Wiles count.                                                   *)
(* ========================================================================= *)

needs "FLT/contlocal.ml";;
needs "FLT/adjointzero.ml";;

(* ------------------------------------------------------------------------- *)
(* The tame structure at q, with Iq only a subset of Gq. Neither Gq/Iq =     *)
(* Z-hat nor closedness of Iq is needed.                                     *)
(* ------------------------------------------------------------------------- *)

let tame_local_structure = new_definition
 `tame_local_structure (Gq:E group,topq:E topology) (Iq:E->bool) (frob:E) q <=>
        Iq SUBSET group_carrier Gq /\ frob IN group_carrier Gq /\
        !U. U normal_subgroup_of Gq /\ open_in topq U
            ==> (!g. g IN group_carrier Gq
                     ==> ?n. group_mul Gq (group_inv Gq (group_pow Gq frob n)) g
                             IN group_carrier(subgroup_generated Gq
                                              (Iq UNION U))) /\
                ?t W. t IN Iq /\ W normal_subgroup_of Gq /\ U SUBSET W /\
                      W SUBSET group_carrier(subgroup_generated Gq
                                             (Iq UNION U)) /\
                      (!w. w IN W ==> ?a. group_pow Gq w (q EXP a) IN U) /\
                      (!i. i IN Iq
                           ==> ?a. group_mul Gq
                             (group_inv Gq (group_pow Gq t a))
                                     i IN W) /\
                      group_mul Gq (group_inv Gq (group_pow Gq t q))
                        (group_mul Gq (group_mul Gq frob t) (group_inv Gq frob))
                      IN W`;;

(* ------------------------------------------------------------------------- *)
(* Modules over a field: q-power torsion is trivial when q is a unit         *)
(* (FIELD_MODULE_POW_EXP_EQ_ID), and a map with trivial kernel does not      *)
(* raise dimension (MODULE_DIMENSION_KERNEL_TRIVIAL_LE). TAME_H1_BOUND also  *)
(* uses that the equalizer of two module maps is a submodule, as a local     *)
(* lemma; Algebra/flatness.ml has it as SUBMODULE_EQUALIZER, outside this    *)
(* file's dependencies.                                                      *)
(* ------------------------------------------------------------------------- *)

let FIELD_MODULE_POW_EXP_EQ_ID = prove
 (`!k G (e:A->B->B) q a x.
        field k /\ module k (G,e) /\ ~(ring_char k divides q) /\
        x IN group_carrier G /\ group_pow G x (q EXP a) = group_id G
        ==> x = group_id G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_MODULE_SMUL_EQ_ID THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `e:A->B->B`; `ring_of_num (k:A ring) (q EXP a)`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EXP] THEN
    ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0];
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_OF_NUM_SMUL th])]);;

let MODULE_DIMENSION_KERNEL_TRIVIAL_LE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        field r /\ module r (G,e) /\ module r (G',e') /\
        finitely_generated_module r (G,e) /\
        finitely_generated_module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) f /\
        (!x. x IN group_carrier G /\ f x = group_id G' ==> x = group_id G)
        ==> module_dimension r (G,e) <= module_dimension r (G',e')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`] MODULE_DIMENSION_KERNEL_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated G (group_kernel (G,G') (f:B->C)),
                   (e:A->B->B))`] MODULE_DIMENSION_TRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN
      EXISTS_TAC `e':A->C->C` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
      REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM; IN_SING] THEN
      ASM_MESON_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G':C group,(e':A->C->C))`;
                 `group_image (G,G') (f:B->C)`] MODULE_DIMENSION_QUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_GROUP_IMAGE THEN
    EXISTS_TAC `e:A->B->B` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Crossed homomorphisms at elements acting trivially: c(t^n) = n c(t)       *)
(* (CROSSED_HOMOMORPHISM_POW_FIXED) and c(g x g^-1) = g c(x)                 *)
(* (CROSSED_HOMOMORPHISM_CONJUGATE_FIXED). If the elements of s act          *)
(* trivially so do those of <s> (GROUP_ACTION_FIXED_SUBGROUP_GENERATED), and *)
(* c then vanishes on <s> if it vanishes on s                                *)
(* (CROSSED_HOMOMORPHISM_VANISH_SUBGROUP_GENERATED). If every g is a power   *)
(* of frob times an element of <s>, c is zero once it vanishes on <s> and at *)
(* frob (CROSSED_HOMOMORPHISM_FROBENIUS_ZERO).                               *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISM_POW_FIXED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f t n.
        group_module r G M act /\ f IN crossed_homomorphisms G M act /\
        t IN group_carrier G /\
        (!x. x IN group_carrier(FST M) ==> act t x = x)
        ==> f(group_pow G t n) = group_pow (FST M) (f t) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g. g IN group_carrier G ==> (f:K->B) g IN
                group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[crossed_homomorphisms; IN_ELIM_THM]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN REWRITE_TAC[group_pow] THENL
   [ASM_MESON_TAC[CROSSED_HOMOMORPHISM_ID]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`t:K`; `group_pow G (t:K) n`] o CONJUNCT2 o
    CONJUNCT2 o REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> concl th =
           `(f:K->B) IN crossed_homomorphisms G
            (M:B group#(A->B->B)) act`)) THEN
  ASM_SIMP_TAC[GROUP_POW]);;

let CROSSED_HOMOMORPHISM_CONJUGATE_FIXED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f g x.
        group_module r G M act /\ f IN crossed_homomorphisms G M act /\
        g IN group_carrier G /\ x IN group_carrier G /\
        (!y. y IN group_carrier(FST M) ==> act x y = y)
        ==> f(group_mul G (group_mul G g x) (group_inv G g)) = act g (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> concl th =
      `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `f:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(M:B group#(A->B->B))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST(M:B group#(A->B->B))) ((f:K->B) g)
      ((act:K->B->B) g (f(group_inv G g))) = group_id(FST M)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(f:K->B)(group_mul G g (group_inv G g))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_RINV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:K->B)(group_mul G (group_mul G g x) (group_inv G g)) =
    group_mul (FST(M:B group#(A->B->B)))
      (group_mul (FST M) (f g) ((act:K->B->B) g (f x)))
      (act g (f(group_inv G g)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_mul (FST(M:B group#(A->B->B))) ((f:K->B)(group_mul G g x))
        ((act:K->B->B) (group_mul G g x) (f(group_inv G g)))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
      BINOP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GROUP_INV]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST(M:B group#(A->B->B))) ((f:K->B) g) ((act:K->B->B) g (f x)) =
    group_mul (FST M) (act g (f x)) (f g)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `abelian_group(FST(M:B group#(A->B->B)))` THEN
    REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:K->B) g IN group_carrier(FST(M:B group#(A->B->B))) /\
    f x IN group_carrier(FST M) /\ f(group_inv G g) IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) g ((f:K->B) x) IN group_carrier(FST(M:B group#(A->B->B))) /\
    act g (f(group_inv G g)) IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RID]);;

let GROUP_ACTION_FIXED_SUBGROUP_GENERATED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s.
        group_module r G M act /\
        (!g x. g IN s /\ g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x = x)
        ==> !g x. g IN group_carrier(subgroup_generated G s) /\
                  x IN group_carrier(FST M)
                  ==> act g x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G (s:K->bool)) SUBSET
    group_stabilizer G (act:K->B->B) x`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER; group_stabilizer; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
      EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:K`) THEN ASM_SIMP_TAC[]]);;

let CROSSED_HOMOMORPHISM_VANISH_SUBGROUP_GENERATED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c s.
        group_module r G M act /\ c IN crossed_homomorphisms G M act /\
        (!g. g IN s /\ g IN group_carrier G
             ==> (!x. x IN group_carrier(FST M) ==> act g x = x) /\
                 c g = group_id(FST M))
        ==> !g. g IN group_carrier(subgroup_generated G s)
                ==> (!x. x IN group_carrier(FST M) ==> act g x = x) /\
                    c g = group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:K->bool`]
    GROUP_ACTION_FIXED_SUBGROUP_GENERATED) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> concl th =
      `(c:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `c:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
    concl th = `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  MP_TAC(ISPECL [`G:K group`; `s:K->bool`] SUBGROUP_SUBGROUP_GENERATED) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`;
    `\g. g IN group_carrier(subgroup_generated G s) /\
         (c:K->B) g = group_id(FST(M:B group#(A->B->B)))`;
    `s:K->bool`] SUBGROUP_GENERATED_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:K` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `s:K->bool`]
        SUBGROUP_GENERATED_SUBSET_CARRIER) THEN
      REWRITE_TAC[SUBSET; IN_INTER] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
        let vs,bod = strip_forall(concl th) in
        length vs = 1 && is_imp bod &&
        can (find_term ((=) `s:K->bool`)) bod &&
        not(can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "subgroup_generated")) bod))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:K` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:K->B)(group_inv G g) IN
                  group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:K->B->B) g ((c:K->B)(group_inv G g)) = c(group_inv G g)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        let vs,bod = strip_forall(concl th) in
        length vs = 2 && is_imp bod &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "subgroup_generated")) bod &&
        not(can (find_term ((=) `c:K->B`)) bod))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`g:K`; `group_inv G (g:K)`] o check (fun th ->
      let vs,bod = strip_forall(concl th) in
      length vs = 2 && can (find_term ((=) `c:K->B`)) bod &&
      can (find_term ((=) `group_mul (G:K group)`)) bod)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `g:K`] GROUP_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `(c:K->B)(group_inv G g)`]
      GROUP_MUL_LID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    MAP_EVERY X_GEN_TAC [`g:K`; `h:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G /\ (h:K) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]]);;

let CROSSED_HOMOMORPHISM_FROBENIUS_ZERO = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c frob s.
        group_module r G M act /\ c IN crossed_homomorphisms G M act /\
        frob IN group_carrier G /\ c frob = group_id(FST M) /\
        (!g. g IN group_carrier(subgroup_generated G s)
             ==> c g = group_id(FST M)) /\
        (!g. g IN group_carrier G
             ==> ?n. group_mul G (group_inv G (group_pow G frob n)) g IN
                     group_carrier(subgroup_generated G s))
        ==> !g. g IN group_carrier G ==> c g = group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> concl th =
      `(c:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `c:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. (c:K->B)(group_pow G frob n) =
                group_id(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`frob:K`; `group_pow G (frob:K) n`] o
      check (fun th ->
        let vs,bod = strip_forall(concl th) in
        length vs = 2 && can (find_term ((=) `c:K->B`)) bod &&
        can (find_term ((=) `group_mul (G:K group)`)) bod)) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `group_pow (G:K group) frob`)) (concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "group_inv"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(c:K->B)(group_mul G (group_inv G (group_pow G frob n)) g) =
    group_id(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `subgroup_generated (G:K group) s`)) (concl th) &&
      not(can (find_term ((=) `frob:K`)) (concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g = group_mul G (group_pow G frob n)
          (group_mul G (group_inv G (group_pow G frob n)) (g:K))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`group_pow G (frob:K) n`;
    `group_mul G (group_inv G (group_pow G frob n)) (g:K)`] o
    check (fun th ->
      let vs,bod = strip_forall(concl th) in
      length vs = 2 && can (find_term ((=) `c:K->B`)) bod &&
      can (find_term ((=) `group_mul (G:K group)`)) bod)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW; GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_ID; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Continuous crossed homomorphisms into a finite discrete module: finitely  *)
(* many when H^1 is finite (FINITE_CONTINUOUS_CROSSED_HOMOMORPHISMS), all    *)
(* trivial on one open normal subgroup that acts trivially                   *)
(* (CONTINUOUS_CROSSED_HOMOMORPHISMS_COMMON_LEVEL), and h^1 - h^0 = dim Z^1  *)
(* - dim M (MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CROSSED, from     *)
(* contlocal.ml's classes form with all of Z^1).                             *)
(* ------------------------------------------------------------------------- *)

let FINITE_CONTINUOUS_CROSSED_HOMOMORPHISMS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act /\
        FINITE(group_carrier(FST M)) /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top M act 1)))
        ==> FINITE(group_continuous_cocycles G top M act 1) /\
            FINITE(continuous_crossed_homomorphisms G top M act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
    SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_continuous_coboundaries G (top:K topology)
                  (M:B group#(A->B->B)) (act:K->B->B) 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\c. RESTRICTION (group_tuples G 1) (\t:num->K. (c:K->B)(t 0)))
            (principal_crossed_homomorphisms G (M:B group#(A->B->B))
               (act:K->B->B))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      REWRITE_TAC[principal_crossed_homomorphisms] THEN
      ASM_SIMP_TAC[FINITE_IMAGE];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:(num->K)->B` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(z:(num->K)->B) IN group_continuous_cocycles G (top:K topology)
                            (M:B group#(A->B->B)) (act:K->B->B) 1`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[GROUP_CONTINUOUS_COBOUNDARIES_SUBSET_COCYCLES; SUBSET];
      ALL_TAC] THEN
    EXISTS_TAC `RESTRICTION (group_carrier G)
                  (\g. (z:(num->K)->B)(\i:num. g))` THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `z:(num->K)->B`]
      GROUP_CONTINUOUS_COCYCLE_1_CROSSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `z:(num->K)->B`] GROUP_COBOUNDARIES_1) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`]
      GROUP_CONTINUOUS_COBOUNDARIES_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (FST(group_cochains G (M:B group#(A->B->B)) 1))
         (group_continuous_cocycles G (top:K topology) M (act:K->B->B) 1)`;
      `group_continuous_coboundaries G (top:K topology)
         (M:B group#(A->B->B)) (act:K->B->B) 1`]
     LAGRANGE_THEOREM_RIGHT_GEN) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[normal_subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated
        (FST(group_cochains G (M:B group#(A->B->B)) 1))
        (group_continuous_cocycles G (top:K topology) M (act:K->B->B) 1)) =
      group_continuous_cocycles G top M act 1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      ASM_SMT_TAC[SUBMODULE_GEN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
      CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o MATCH_MP CARD_FINITE_CONG) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARD_MUL_FINITE THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\z. RESTRICTION (group_carrier G)
                   (\g. (z:(num->K)->B)(\i:num. g)))
            (group_continuous_cocycles G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B) 1)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `c:K->B` THEN DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION (group_tuples G 1) (\t:num->K. (c:K->B)(t 0))` THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
      CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
    ASM_SIMP_TAC[]]);;

let CONTINUOUS_CROSSED_HOMOMORPHISMS_COMMON_LEVEL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act /\
        FINITE(group_carrier(FST M)) /\
        FINITE(continuous_crossed_homomorphisms G top M act)
        ==> ?U. U normal_subgroup_of G /\ open_in top U /\
                (!g x. g IN U /\ x IN group_carrier(FST M) ==> act g x = x) /\
                (!c g. c IN continuous_crossed_homomorphisms G top M act /\
                       g IN U
                       ==> c g = group_id(FST M))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [topological_group]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [discrete_group_module]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `INTERS (IMAGE (\x. group_stabilizer G (act:K->B->B) x)
                  (group_carrier(FST(M:B group#(A->B->B)))) UNION
            IMAGE (\c. {g | g IN group_carrier G /\
                            (c:K->B) g = group_id(FST M)})
                  (continuous_crossed_homomorphisms G top M act))`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTERS THEN
      ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; EMPTY_UNION; IMAGE_EQ_EMPTY] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; DE_MORGAN_THM] THEN
        DISJ1_TAC THEN EXISTS_TAC `group_id(FST(M:B group#(A->B->B)))` THEN
        REWRITE_TAC[GROUP_ID];
        ALL_TAC] THEN
      REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `c:K->B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:K->B`; `top:K topology`;
                     `discrete_topology
                        (group_carrier(FST(M:B group#(A->B->B))))`;
                     `{group_id(FST(M:B group#(A->B->B)))}`]
        OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[OPEN_IN_DISCRETE_TOPOLOGY; SING_SUBSET; GROUP_ID] THEN
        ASM_MESON_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
        ASM_REWRITE_TAC[IN_SING]];
      REWRITE_TAC[IN_INTERS; FORALL_IN_UNION; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[group_stabilizer; IN_ELIM_THM; GROUP_ID] THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `c:K->B` THEN DISCH_TAC THEN
      MATCH_MP_TAC CROSSED_HOMOMORPHISM_ID THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `act:K->B->B`] THEN
      ASM_MESON_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM]];
    DISCH_THEN(X_CHOOSE_THEN `U:K->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `U:K->bool` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_INTERS; FORALL_IN_UNION;
                                FORALL_IN_IMAGE; group_stabilizer;
                                IN_ELIM_THM]) THEN
    ASM_SMT_TAC[]]);;

let MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CROSSED = prove
 (`!k G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        field k /\ profinite_group G top /\
        discrete_group_module k G top M act /\
        finitely_generated_module k M /\
        finitely_generated_module k
          (subgroup_generated
             (FST(product_module (group_carrier G) (\g:K. M)))
             (continuous_crossed_homomorphisms G top M act),
           SND(product_module (group_carrier G) (\g:K. M)))
        ==> &(module_dimension k
               (group_continuous_cohomology G top M act 1)) -
            &(module_dimension k
               (group_continuous_cohomology G top M act 0)):int =
            &(module_dimension k
               (subgroup_generated
                  (FST(product_module (group_carrier G) (\g:K. M)))
                  (continuous_crossed_homomorphisms G top M act),
                SND(product_module (group_carrier G) (\g:K. M)))) -
            &(module_dimension k M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `continuous_crossed_homomorphisms G (top:K topology)
                    (M:B group#(A->B->B)) (act:K->B->B)`]
    MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_0) THEN
  ASM_SIMP_TAC[SUBSET_REFL; SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `continuous_crossed_homomorphisms G (top:K topology)
                    (M:B group#(A->B->B)) (act:K->B->B)`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{z | z IN group_continuous_cocycles G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B) 1 /\
         RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN
         continuous_crossed_homomorphisms G top M act} =
    group_continuous_cocycles G top M act 1`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:(num->K)->B` THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `z:(num->K)->B`]
      GROUP_CONTINUOUS_COCYCLES_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; PAIR]);;

(* ------------------------------------------------------------------------- *)
(* The tame bound. TAME_CROSSED_HOMOMORPHISM gives the three facts about a   *)
(* crossed homomorphism c that vanishes on U, TAME_CROSSED_HOMOMORPHISM_ZERO *)
(* the injectivity of c |-> (c(t),c(frob)), and TAME_H1_BOUND the count.     *)
(* ------------------------------------------------------------------------- *)

let TAME_CROSSED_HOMOMORPHISM = prove
 (`!k Gq (M:B group#(A->B->B)) (act:E->B->B) c Iq U W frob t q.
        field k /\ ~(ring_char k divides q) /\
        group_module k Gq M act /\ c IN crossed_homomorphisms Gq M act /\
        Iq SUBSET group_carrier Gq /\ U SUBSET group_carrier Gq /\
        frob IN group_carrier Gq /\ t IN Iq /\
        (!g x. g IN Iq /\ x IN group_carrier(FST M) ==> act g x = x) /\
        (!g x. g IN U /\ x IN group_carrier(FST M) ==> act g x = x) /\
        (!g. g IN U ==> c g = group_id(FST M)) /\
        W SUBSET group_carrier(subgroup_generated Gq (Iq UNION U)) /\
        (!w. w IN W ==> ?a. group_pow Gq w (q EXP a) IN U) /\
        (!i. i IN Iq
             ==> ?a. group_mul Gq (group_inv Gq (group_pow Gq t a)) i IN W) /\
        group_mul Gq (group_inv Gq (group_pow Gq t q))
          (group_mul Gq (group_mul Gq frob t) (group_inv Gq frob)) IN W
        ==> (!w. w IN W ==> c w = group_id(FST M)) /\
            (!i. i IN Iq ==> ?a. c i = group_pow (FST M) (c t) a) /\
            act frob (c t) = SND M (ring_of_num k q) (c t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> concl th =
      `(c:E->B) IN crossed_homomorphisms Gq (M:B group#(A->B->B)) act`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `Gq:E group`; `M:B group#(A->B->B)`;
                 `act:E->B->B`; `Iq UNION U:E->bool`]
    GROUP_ACTION_FIXED_SUBGROUP_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION] THEN ASM_SMT_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `(t:E) IN group_carrier Gq` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B))) ==> act (t:E) x = x`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:E. w IN W ==> w IN group_carrier Gq` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN W ==> (c:E->B) w = group_id(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:E` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(w:E) IN W`) o check
     (fun th -> is_forall(concl th) &&
        can (find_term ((=) `q EXP a`)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`k:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
     FIELD_MODULE_POW_EXP_EQ_ID)) THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `a:num`] THEN
    SUBGOAL_THEN `(w:E) IN group_carrier Gq` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `Gq:E group`; `M:B group#(A->B->B)`;
                   `act:E->B->B`; `c:E->B`; `w:E`; `q EXP a`]
      CROSSED_HOMOMORPHISM_POW_FIXED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `Iq UNION U:E->bool`)) (concl th))) THEN
      ASM SET_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:E) IN group_carrier Gq` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:E) IN Iq`) o check
     (fun th -> is_forall(concl th) &&
        can (find_term ((=) `group_pow (Gq:E group) t a`)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN EXISTS_TAC `a:num` THEN
    SUBGOAL_THEN
     `(c:E->B)(group_mul Gq (group_inv Gq (group_pow Gq t a)) i) =
      group_id(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `i = group_mul Gq (group_pow Gq t a)
            (group_mul Gq (group_inv Gq (group_pow Gq t a)) (i:E))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`group_pow Gq (t:E) a`;
      `group_mul Gq (group_inv Gq (group_pow Gq t a)) (i:E)`] o
      check (fun th ->
        let vs,bod = strip_forall(concl th) in
        length vs = 2 && can (find_term ((=) `c:E->B`)) bod &&
        can (find_term ((=) `group_mul (Gq:E group)`)) bod)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW; GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_MUL_RID] THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISM_POW_FIXED THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `act:E->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `y = group_mul Gq (group_mul Gq frob t) (group_inv Gq frob):E` THEN
  SUBGOAL_THEN `(y:E) IN group_carrier Gq` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:E->B) y = (act:E->B->B) frob (c t)` (SUBST1_TAC o SYM) THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC CROSSED_HOMOMORPHISM_CONJUGATE_FIXED THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `M:B group#(A->B->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y = group_mul Gq (group_pow Gq t q)
          (group_mul Gq (group_inv Gq (group_pow Gq t q)) (y:E))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:E->B)(group_mul Gq (group_inv Gq (group_pow Gq t q)) y) =
    group_id(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`group_pow Gq (t:E) q`;
    `group_mul Gq (group_inv Gq (group_pow Gq t q)) (y:E)`] o
    check (fun th ->
      let vs,bod = strip_forall(concl th) in
      length vs = 2 && can (find_term ((=) `c:E->B`)) bod &&
      can (find_term ((=) `group_mul (Gq:E group)`)) bod)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW; GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_MUL_RID] THEN
  MP_TAC(ISPECL [`k:A ring`; `Gq:E group`; `M:B group#(A->B->B)`;
                 `act:E->B->B`; `c:E->B`; `t:E`; `q:num`]
    CROSSED_HOMOMORPHISM_POW_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`] MODULE_OF_NUM_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let TAME_CROSSED_HOMOMORPHISM_ZERO = prove
 (`!k Gq (M:B group#(A->B->B)) (act:E->B->B) c Iq U W frob t q.
        field k /\ ~(ring_char k divides q) /\
        group_module k Gq M act /\ c IN crossed_homomorphisms Gq M act /\
        Iq SUBSET group_carrier Gq /\ U SUBSET group_carrier Gq /\
        frob IN group_carrier Gq /\ t IN Iq /\
        (!g x. g IN Iq /\ x IN group_carrier(FST M) ==> act g x = x) /\
        (!g x. g IN U /\ x IN group_carrier(FST M) ==> act g x = x) /\
        (!g. g IN U ==> c g = group_id(FST M)) /\
        (!g. g IN group_carrier Gq
             ==> ?n. group_mul Gq (group_inv Gq (group_pow Gq frob n)) g IN
                     group_carrier(subgroup_generated Gq (Iq UNION U))) /\
        W SUBSET group_carrier(subgroup_generated Gq (Iq UNION U)) /\
        (!w. w IN W ==> ?a. group_pow Gq w (q EXP a) IN U) /\
        (!i. i IN Iq
             ==> ?a. group_mul Gq (group_inv Gq (group_pow Gq t a)) i IN W) /\
        group_mul Gq (group_inv Gq (group_pow Gq t q))
          (group_mul Gq (group_mul Gq frob t) (group_inv Gq frob)) IN W /\
        c t = group_id(FST M) /\ c frob = group_id(FST M)
        ==> !g. g IN group_carrier Gq ==> c g = group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Gq:E group`; `M:B group#(A->B->B)`;
                 `act:E->B->B`; `c:E->B`; `Iq:E->bool`; `U:E->bool`;
                 `W:E->bool`; `frob:E`; `t:E`; `q:num`]
    TAME_CROSSED_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[GROUP_POW_ID] THEN STRIP_TAC THEN
  MATCH_MP_TAC CROSSED_HOMOMORPHISM_FROBENIUS_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `act:E->B->B`; `frob:E`; `Iq UNION U:E->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `Gq:E group`; `M:B group#(A->B->B)`;
                 `act:E->B->B`; `c:E->B`; `Iq UNION U:E->bool`]
    CROSSED_HOMOMORPHISM_VANISH_SUBGROUP_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION] THEN X_GEN_TAC `g:E` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    SIMP_TAC[]]);;

let TAME_H1_BOUND = prove
 (`!(k:K ring) (Gq:E group) topq Iq frob q (M:X group#(K->X->X)) (act:E->X->X).
        field k /\ ~(ring_char k divides q) /\
        profinite_group Gq topq /\ discrete_group_module k Gq topq M act /\
        FINITE(group_carrier(FST M)) /\
        FINITE(group_carrier
                 (FST(group_continuous_cohomology Gq topq M act 1))) /\
        tame_local_structure (Gq,topq) Iq frob q /\
        (!g x. g IN Iq /\ x IN group_carrier(FST M) ==> act g x = x)
        ==> module_dimension k (group_continuous_cohomology Gq topq M act 1) <=
            module_dimension k (group_continuous_cohomology Gq topq M act 0) +
            module_dimension k
              (subgroup_generated (FST M)
                 {x | x IN group_carrier(FST M) /\
                      act frob x = SND M (ring_of_num k q) x},
               SND M)`,
  let equalizer = prove
   (`!r G (e:A->B->B) G' (e':A->C->C) f g.
          module r (G,e) /\
          module_homomorphism r ((G,e),(G',e')) f /\
          module_homomorphism r ((G,e),(G',e')) g
          ==> submodule r (G,e) {x | x IN group_carrier G /\ f x = g x}`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th])) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `topq:E topology`;
                 `M:X group#(K->X->X)`; `act:E->X->X`]
    FINITE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `topq:E topology`;
                 `M:X group#(K->X->X)`; `act:E->X->X`]
    SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module k (product_module (group_carrier Gq)
                (\g:E. (M:X group#(K->X->X))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module k
      (subgroup_generated
         (FST(product_module (group_carrier Gq)
                (\g:E. (M:X group#(K->X->X)))))
         (continuous_crossed_homomorphisms Gq topq M act),
       SND(product_module (group_carrier Gq) (\g:E. M)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
      (subgroup_generated
        (FST(product_module (group_carrier Gq)
               (\g:E. (M:X group#(K->X->X)))))
        (continuous_crossed_homomorphisms Gq topq M act)) =
    continuous_crossed_homomorphisms Gq topq M act`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC(ISPEC `k:K ring` SUBMODULE_IMP_SUBGROUP) THEN
    EXISTS_TAC
     `SND(product_module (group_carrier Gq)
            (\g:E. (M:X group#(K->X->X))))` THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k (M:X group#(K->X->X)) /\
    finitely_generated_module k
      (subgroup_generated
         (FST(product_module (group_carrier Gq)
                (\g:E. (M:X group#(K->X->X)))))
         (continuous_crossed_homomorphisms Gq topq M act),
       SND(product_module (group_carrier Gq) (\g:E. M)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `topq:E topology`;
                 `M:X group#(K->X->X)`; `act:E->X->X`]
    MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `topq:E topology`;
                 `M:X group#(K->X->X)`; `act:E->X->X`]
    CONTINUOUS_CROSSED_HOMOMORPHISMS_COMMON_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:E->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tame_local_structure]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `U:E->bool`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t:E` (X_CHOOSE_THEN `W:E->bool` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `U SUBSET group_carrier(Gq:E group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[normal_subgroup_of; subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule k (M:X group#(K->X->X))
      {x | x IN group_carrier(FST M) /\
           (act:E->X->X) frob x = SND M (ring_of_num k q) x}`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`; `FST(M:X group#(K->X->X))`; `SND(M:X group#(K->X->X))`;
      `FST(M:X group#(K->X->X))`; `SND(M:X group#(K->X->X))`;
      `(act:E->X->X) frob`; `SND(M:X group#(K->X->X)) (ring_of_num k q)`]
     equalizer)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_module]) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:K ring`; `FST(M:X group#(K->X->X))`;
                     `SND(M:X group#(K->X->X))`; `ring_of_num k q:K`]
        MODULE_HOMOMORPHISM_SCALAR) THEN
      ASM_REWRITE_TAC[PAIR; RING_OF_NUM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `Eq = {x | x IN group_carrier(FST(M:X group#(K->X->X))) /\
              (act:E->X->X) frob x = SND M (ring_of_num k q) x}` THEN
  SUBGOAL_THEN
   `module k (subgroup_generated (FST(M:X group#(K->X->X))) Eq,SND M) /\
    finitely_generated_module k (subgroup_generated (FST M) Eq,SND M) /\
    group_carrier(subgroup_generated (FST M) Eq) = Eq`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p /\ r ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
      STRIP_TAC THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(M:X group#(K->X->X)))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPEC `k:K ring` SUBMODULE_IMP_SUBSET) THEN
      EXISTS_TAC `SND(M:X group#(K->X->X))` THEN ASM_REWRITE_TAC[PAIR];
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      MATCH_MP_TAC(ISPEC `k:K ring` SUBMODULE_IMP_SUBGROUP) THEN
      EXISTS_TAC `SND(M:X group#(K->X->X))` THEN ASM_REWRITE_TAC[PAIR]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `(subgroup_generated (FST(M:X group#(K->X->X))) Eq,SND M)`;
                 `M:X group#(K->X->X)`] MODULE_DIMENSION_PROD_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:E) IN group_carrier Gq` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN continuous_crossed_homomorphisms Gq topq M act
        ==> c IN crossed_homomorphisms Gq (M:X group#(K->X->X)) (act:E->X->X)`
  ASSUME_TAC THENL
   [SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier Gq
        ==> module_homomorphism k
              ((subgroup_generated
                 (FST(product_module (group_carrier Gq)
                        (\g:E. (M:X group#(K->X->X)))))
                 (continuous_crossed_homomorphisms Gq topq M act),
                SND(product_module (group_carrier Gq) (\g:E. M))),M)
              (\c:E->X. c g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:E` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    MP_TAC(ISPECL [`k:K ring`; `group_carrier(Gq:E group)`;
                   `\g:E. (M:X group#(K->X->X))`; `g:E`]
      MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`k:K ring`;
    `subgroup_generated
       (FST(product_module (group_carrier Gq)
              (\g:E. (M:X group#(K->X->X)))))
       (continuous_crossed_homomorphisms Gq topq M act)`;
    `SND(product_module (group_carrier Gq) (\g:E. (M:X group#(K->X->X))))`;
    `FST(prod_module (subgroup_generated (FST(M:X group#(K->X->X))) Eq,SND M)
                     M)`;
    `SND(prod_module (subgroup_generated (FST(M:X group#(K->X->X))) Eq,SND M)
                     M)`;
    `\c:E->X. (c t,c frob)`] MODULE_DIMENSION_KERNEL_TRIVIAL_LE)) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) = `:int`)) THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC] THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_HOMOMORPHISM_PAIRED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:E->X` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      let l,r = dest_eq(concl th) in
      if r = `Eq:X->bool` &&
         (try fst(dest_const(rator l)) = "GSPEC" with Failure _ -> false)
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(c:E->X) IN crossed_homomorphisms Gq (M:X group#(K->X->X)) act`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o check (fun th ->
        concl th =
        `(c:E->X) IN crossed_homomorphisms Gq (M:X group#(K->X->X)) act`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `M:X group#(K->X->X)`;
                   `act:E->X->X`; `c:E->X`; `Iq:E->bool`; `U:E->bool`;
                   `W:E->bool`; `frob:E`; `t:E`; `q:num`]
      TAME_CROSSED_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `c:E->X` THEN
  ASM_REWRITE_TAC[PROD_MODULE_ALT; PROD_GROUP; SUBGROUP_GENERATED; PAIR_EQ] THEN
  STRIP_TAC THEN REWRITE_TAC[product_module; PRODUCT_GROUP] THEN
  SUBGOAL_THEN
   `(c:E->X) IN crossed_homomorphisms Gq (M:X group#(K->X->X)) act`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `M:X group#(K->X->X)`;
                 `act:E->X->X`; `c:E->X`; `Iq:E->bool`; `U:E->bool`;
                 `W:E->bool`; `frob:E`; `t:E`; `q:num`]
    TAME_CROSSED_HOMOMORPHISM_ZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o check (fun th ->
      concl th =
      `(c:E->X) IN crossed_homomorphisms Gq (M:X group#(K->X->X)) act`)) THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `g:E` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ad^0 at a Taylor-Wiles prime. A module map f is fixed by g under the      *)
(* conjugation action exactly when it commutes with g                        *)
(* (HOM_MODULE_ACTION_FIXED); with q = 1 in k the eigenspace of the bound is *)
(* the trace-zero commutant of rb(frob).                                     *)
(* ------------------------------------------------------------------------- *)

let HOM_MODULE_ACTION_FIXED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) g f.
        group_module r G M act /\ g IN group_carrier G /\
        f IN group_carrier(FST(hom_module r (M,M)))
        ==> (hom_module_action G M act act g f = f <=>
             !x. x IN group_carrier(FST M) ==> f(act g x) = act g (f x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`]
    HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(f:B->B) IN group_carrier(FST(hom_module r
                 ((M:B group#(A->B->B)),M)))` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; EXTENSIONAL] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  REWRITE_TAC[hom_module_action] THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(AP_THM th `(act:K->B->B) g x`)) THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`G:K group`; `group_carrier(FST(M:B group#(A->B->B)))`;
                   `act:K->B->B`; `g:K`; `x:B`] GROUP_ACTION_LINV) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(act:K->B->B) (group_inv G g) x` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `(act:K->B->B) g`)) (concl th) &&
        can (find_term ((=) `f:B->B`)) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC GROUP_ACTION_RINV THEN
    EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
    ASM_REWRITE_TAC[]]);;

let TAME_H1_BOUND_TRACE_ZERO_2 = prove
 (`!(k:K ring) (Gq:E group) topq Iq frob q (rb:E->(num->K)->num->K).
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
        ring_of_num k q = ring_1 k /\
        profinite_group Gq topq /\
        discrete_group_module k Gq topq (free_module k {i:num | i < 2}) rb /\
        FINITE(group_carrier(FST(group_continuous_cohomology Gq topq
                  (trace_zero_module k (free_module k {i | i < 2}))
                  (hom_module_action Gq (free_module k {i | i < 2}) rb rb)
                  1))) /\
        tame_local_structure (Gq,topq) Iq frob q /\
        (!g x. g IN Iq /\ x IN group_carrier(FST(free_module k {i | i < 2}))
               ==> rb g x = x) /\
        ~(?c. c IN ring_carrier k /\
              !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                  ==> rb frob x = SND(free_module k {i | i < 2}) c x)
        ==> module_dimension k
              (group_continuous_cohomology Gq topq
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (hom_module_action Gq (free_module k {i | i < 2}) rb rb)
                 1) <=
            module_dimension k
              (group_continuous_cohomology Gq topq
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (hom_module_action Gq (free_module k {i | i < 2}) rb rb)
                 0) + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  SUBGOAL_THEN `~(ring_char (k:K ring) divides q)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `Iq SUBSET group_carrier(Gq:E group) /\ frob IN group_carrier Gq`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tame_local_structure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_carrier(FST(trace_zero_module (k:K ring)
                        (free_module k {i:num | i < 2}))) =
    {f | f IN group_carrier(FST(hom_module k (free_module k {i | i < 2},
                                             free_module k {i | i < 2}))) /\
         module_trace k (free_module k {i | i < 2}) f = ring_0 k}`
  ASSUME_TAC THENL
   [REWRITE_TAC[trace_zero_module] THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`k:K ring`; `Gq:E group`;
                   `free_module (k:K ring) {i:num | i < 2}`;
                   `rb:E->(num->K)->num->K`] GROUP_SUBMODULE_TRACE_ZERO) THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
                 FINITE_NUMSEG_LT; CARD_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
    REWRITE_TAC[group_submodule] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i | i < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i | i < 2}))`]
     SUBMODULE_IMP_SUBGROUP))) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g f. g IN Iq /\
          f IN group_carrier(FST(trace_zero_module (k:K ring)
                                   (free_module k {i:num | i < 2})))
          ==> hom_module_action (Gq:E group) (free_module k {i | i < 2})
                rb rb g f = f`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:E`; `f:(num->K)->num->K`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `Gq:E group`;
                   `free_module (k:K ring) {i:num | i < 2}`;
                   `rb:E->(num->K)->num->K`; `g:E`; `f:(num->K)->num->K`]
      HOM_MODULE_ACTION_FIXED) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                   `free_module (k:K ring) {i:num | i < 2}`]
                     HOM_MODULE_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `(f:(num->K)->num->K) IN
      group_carrier(FST(hom_module k (free_module k {i:num | i < 2},
                                     free_module k {i | i < 2})))` THEN
      REWRITE_TAC[th; IN_ELIM_THM]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
               CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPEC `x:num->K`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(trace_zero_module (k:K ring)
                                (free_module k {i:num | i < 2}))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(FST(hom_module (k:K ring)
                  (free_module k {i:num | i < 2},free_module k {i | i < 2})))`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_HOM_MODULE THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_FREE_MODULE; FINITE_NUMSEG_LT];
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module k Gq topq
      (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
      (hom_module_action (Gq:E group) (free_module k {i | i < 2}) rb rb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `Gq:E group`; `topq:E topology`; `Iq:E->bool`; `frob:E`;
    `q:num`; `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
    `hom_module_action (Gq:E group) (free_module (k:K ring) {i:num | i < 2})
       (rb:E->(num->K)->num->K) rb`]
    TAME_H1_BOUND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `d = 1 ==> h1 <= h0 + d ==> h1 <= h0 + 1`) THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST(trace_zero_module (k:K ring)
                                  (free_module k {i:num | i < 2}))) /\
         hom_module_action (Gq:E group) (free_module k {i | i < 2}) rb rb
           frob x =
         SND(trace_zero_module k (free_module k {i | i < 2}))
           (ring_of_num k q) x} =
    {f | f IN group_carrier(FST(hom_module k (free_module k {i | i < 2},
                                             free_module k {i | i < 2}))) /\
         module_trace k (free_module k {i | i < 2}) f = ring_0 k /\
         !x. x IN group_carrier(FST(free_module k {i | i < 2}))
             ==> f(rb frob x) = rb frob (f x)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `f:(num->K)->num->K` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `(f:(num->K)->num->K) IN
      group_carrier(FST(hom_module k (free_module k {i:num | i < 2},
                                     free_module k {i | i < 2})))` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `module_trace (k:K ring) (free_module k {i:num | i < 2}) f = ring_0 k`
    THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (ring_1 k) f = f`
    SUBST1_TAC THENL
     [REWRITE_TAC[trace_zero_module] THEN
      MP_TAC(ISPECL [`k:K ring`;
                     `hom_module (k:K ring) (free_module k {i:num | i < 2},
                                             free_module k {i | i < 2})`]
        MODULE_1_SMUL_GEN) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC(ISPECL [`k:K ring`; `Gq:E group`]
                   HOM_MODULE_ACTION_FIXED) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[trace_zero_module] THEN
  SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SUBSET; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:K ring`; `(rb:E->(num->K)->num->K) frob`]
    MODULE_DIMENSION_TRACE_ZERO_COMMUTANT_2) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  ASM_REWRITE_TAC[]);;
