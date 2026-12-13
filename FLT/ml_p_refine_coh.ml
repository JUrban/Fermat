(* ========================================================================= *)
(* REFINE, the second antecedent of the rung at p (COHCARRIER_RUNG_AT_P,     *)
(* FLT/cohrungp.ml): LEMMAS ON H^1 (modularity lifting, at p).               *)
(*                                                                           *)
(* The text REFINE asks, for the corner cs of level N r (r the auxiliary     *)
(* prime) with its ring cr0, for a part S1 of H^1 of level (N r) p with a    *)
(* Hecke action and a list of clauses. This file holds lemmas on H^1 alone   *)
(* (no Galois representation, no newform) for the objects of that text.      *)
(*                                                                           *)
(* Notation. lam = the maximal ideal of O; Wp M H = the image in             *)
(* H^1(Gamma_H(M),O) of the parabolic classes of Gamma_0(M); atp = the unit  *)
(* root of X^2 - tp X + p in the corner ring cr0; i_1, i_p, j_1, j_p the     *)
(* degeneracy maps.                                                          *)
(*                                                                           *)
(* The lemmas. (1) For a family of commuting operators on a finitely         *)
(* generated module over a complete local ring and a system of residues, the *)
(* generalized eigenspace is the corner of an idempotent of the algebra      *)
(* they generate, if it is not zero (MLRC_COMMUTING_FAMILY_CORNER, from the  *)
(* idempotent splittings iharasplit.ml, iharacornergen.ml,                   *)
(* iharacornerpow.ml). (2) Topological nilpotence is carried along maps      *)
(* that intertwine the operators (MLRC_NILPOTENT_TRANSPORT). (3) Wp is the   *)
(* set of parabolic classes fixed by the diamonds (cohleveldiamond.ml), so   *)
(* the degeneracy maps and the Hecke operators keep it. (4) The combined     *)
(* leg iota = i_1 atp - i_p does not kill an eigenvector, because alpha^2    *)
(* <> 1 (cohheckemf.ml).                                                     *)
(*                                                                           *)
(* The needs lines with a theorem that the file cites from each:             *)
(* cohleveldiamond.ml (COHCARRIER_I_DEG_ONE_IMAGE_PARABOLIC_HOMS),           *)
(* cohheckemf.ml (GAMMA0_PARABOLIC_EIGENVECTOR_UNIT_ROOT_SQ_NE_1_DVR),       *)
(* iharacornergen.ml (IHARA_MEM_CORNER_OF_POW_SUB_SMUL_IN_IDEAL_POW),        *)
(* heckedatamlprod.ml (QH_LOCAL_FINITE_QUADRATIC_HENSEL), localrings.ml      *)
(* (FINITE_ALGEBRA_LOCAL_IMAGE_MAXIMAL_SUBSET), mf_genuslb.ml                *)
(* (GAMMA0_GENUS_FORMULA_LE_DIM_S2), cohatkinlehner.ml                       *)
(* (COHCARRIER_EXISTS_GAMMA0_LIFT_DVD). No theorem of cohrungp.ml or of      *)
(* cohjdeghecke.ml is cited by name.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 35 theorems of this file are kept.  *)

let ml_p_refine_coh_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohrungp.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/cohheckemf.ml";;
type_invention_error := false;;
needs "FLT/iharacornergen.ml";;
type_invention_error := false;;
needs "FLT/heckedatamlprod.ml";;
type_invention_error := false;;
needs "FLT/localrings.ml";;
type_invention_error := false;;
needs "FLT/mf_genuslb.ml";;
type_invention_error := false;;
needs "FLT/cohatkinlehner_card.ml";;

let ml_p_refine_coh_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Iterates: two maps that agree on a set stable under the first have the    *)
(* same iterates there; a map that intertwines two maps on a stable set      *)
(* intertwines their iterates.                                               *)
(* ------------------------------------------------------------------------- *)

let MLRC_ITER_EQ_ON = prove
 (`!(s:A->bool) f g n x.
        (!y. y IN s ==> f y IN s /\ f y = g y) /\ x IN s
        ==> ITER n f x IN s /\ ITER n f x = ITER n g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_MESON_TAC[]]);;

let MLRC_ITER_INTERTWINE = prove
 (`!(f:A->B) a1 a2 (s:A->bool) n x.
        (!y. y IN s ==> a1 y IN s /\ f (a1 y) = a2 (f y)) /\ x IN s
        ==> ITER n a1 x IN s /\ f (ITER n a1 x) = ITER n a2 (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A ring b of maps of a group G into itself that acts on G by evaluation    *)
(* (module b (G,I)): the powers of an element are its iterates, and the      *)
(* powers of g - hb c, hb c acting as the scalar c of a second ring, are the *)
(* iterates of y |-> g y - c y.                                              *)
(* ------------------------------------------------------------------------- *)

let MLRC_RING_POW_APPLY = prove
 (`!(b:(M->M)ring) (G:M group) f n x.
        module b (G,I) /\ f IN ring_carrier b /\ x IN group_carrier G
        ==> ring_pow b f n x = ITER n f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow; ITER] THENL
   [FIRST_ASSUM(MP_TAC o SPEC `x:M` o MATCH_MP MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[I_THM];
    FIRST_ASSUM(MP_TAC o SPECL [`f:M->M`; `ring_pow b (f:M->M) n`; `x:M`] o
      MATCH_MP MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[RING_POW; I_THM]]);;

let MLRC_RING_SUB_POW_APPLY = prove
 (`!(r:A ring) (b:(M->M)ring) hb (G:M group) so g c n x.
        module b (G,I) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> hb a y = so a y) /\
        g IN ring_carrier b /\ hb c IN ring_carrier b /\
        c IN ring_carrier r /\ x IN group_carrier G
        ==> ring_pow b (ring_sub b g (hb c)) n x IN group_carrier G /\
            ring_pow b (ring_sub b g (hb c)) n x =
            ITER n (\y. group_div G (g y) (so c y)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub b (g:M->M) (hb (c:A)) IN ring_carrier b`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:(M->M)ring`; `G:M group`;
                 `ring_sub b (g:M->M) (hb (c:A))`; `n:num`; `x:M`]
    MLRC_RING_POW_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MLRC_ITER_EQ_ON THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:M` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(SPECL [`ring_sub b (g:M->M) (hb (c:A))`; `y:M`]
      (MATCH_MP MODULE_SMUL th)) THEN
    MP_TAC(SPECL [`g:M->M`; `(hb:A->M->M) c`; `y:M`]
      (MATCH_MP MODULE_SUB_SMUL th))) THEN
  ASM_SIMP_TAC[I_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Let b be a ring of operators on a finitely generated module G over a      *)
(* noetherian local ring r, with an idempotent splitting (e,mb). If the      *)
(* component e i v of a vector v is not zero and an operator t is            *)
(* topologically nilpotent at v (for every k some power of t maps v into     *)
(* mo^k G), then t lies in the maximal ideal mb i: otherwise a power of t    *)
(* is invertible on the corner of e i, and e i v lies in every mo^k G,       *)
(* which is zero by Krull's intersection theorem.                            *)
(* ------------------------------------------------------------------------- *)

let MLRC_SPLITTING_NILPOTENT_IN_MAXIMAL = prove
 (`!(r:A ring) mo (b:(M->M)ring) hb (G:M group) so n e mb i t v.
        local_ring r /\ noetherian_ring r /\ maximal_ideal r mo /\
        ring_homomorphism(r,b) hb /\ module r (G,so) /\ module b (G,I) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> hb a y = so a y) /\
        finitely_generated_module r (G,so) /\
        ihara_idempotent_splitting b n e mb /\ i < n /\
        t IN ring_carrier b /\ v IN group_carrier G /\
        ~(e i v = group_id G) /\
        (!k. ?d. ring_pow b t d v IN module_ideal_pow r (G,so) mo k)
        ==> t IN mb i`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [ihara_idempotent_splitting]) THEN
  UNDISCH_TAC `~((e:num->M->M) i v = group_id (G:M group))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:M group,so:A->M->M)`; `mo:A->bool`;
                 `(e:num->M->M) i v`] KRULL_INTERSECTION_LOCAL) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; FST] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d:num` o SPEC `k:num`) THEN
  SUBGOAL_THEN
   `maximal_ideal b ((mb:num->(M->M)->bool) i) /\
    (e:num->M->M) i IN ring_carrier b /\
    ring_mul b (e i) (e i) = e i`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow b (t:M->M) d IN ring_carrier b /\
    ~(ring_pow b t d IN (mb:num->(M->M)->bool) i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    MP_TAC(ISPECL [`b:(M->M)ring`; `(mb:num->(M->M)->bool) i`; `t:M->M`;
                   `d:num`] RING_POW_IN_PRIME_IDEAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL];
    ALL_TAC] THEN
  ABBREV_TAC `s = ring_pow b (t:M->M) d` THEN
  MP_TAC(ISPECL [`b:(M->M)ring`; `(e:num->M->M) i`;
                 `(mb:num->(M->M)->bool) i`; `s:M->M`]
    IHARA_EXISTS_MUL_MUL_EQ_OF_NOT_IN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IHARA_IDEMPOTENT_SPLITTING_OTHER_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC
     [`b:(M->M)ring`; `n:num`; `mb:num->(M->M)->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:M->M` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ring_mul b (ring_mul b (a:M->M) ((e:num->M->M) i)) s = e i`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_mul b (ring_mul b (a:M->M) s) ((e:num->M->M) i)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:A ring) a s e.
        a IN ring_carrier r /\ s IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_mul r (ring_mul r a e) s =
            ring_mul r (ring_mul r a s) e`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:num->M->M) i v = ring_mul b (a:M->M) (e i) ((s:M->M) v)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      SPECL [`ring_mul b (a:M->M) ((e:num->M->M) i)`; `s:M->M`; `v:M`] o
      MATCH_MP MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[RING_MUL; I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `b:(M->M)ring`; `hb:A->M->M`; `G:M group`;
                 `so:A->M->M`; `I:(M->M)->M->M`; `mo:A->bool`; `k:num`;
                 `ring_mul b (a:M->M) ((e:num->M->M) i)`; `(s:M->M) v`]
    IHARA_TOWER_SMUL_IN_MODULE_IDEAL_POW) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; MAXIMAL_IMP_RING_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* The generalized eigenspace of a commuting family is a corner. Let r be a  *)
(* complete noetherian local ring with maximal ideal mo, G a finitely        *)
(* generated r-module, b a finite r-algebra of operators on G (acting by     *)
(* evaluation) and P a set of pairs (g,c) of an operator g of b and a        *)
(* scalar c of r such that the g and the scalars generate b. If some         *)
(* nonzero vector v0 has g - c topologically nilpotent at v0 for every       *)
(* (g,c) in P, then there are a maximal ideal mm of b that contains every    *)
(* g - hb c and its idempotent ex, and the corner of ex is exactly the set   *)
(* of the vectors at which every g - c is topologically nilpotent.           *)
(* X is the set of the first components of P (a parameter, so that the       *)
(* generation hypothesis can be given for a set written in another way).     *)
(* ------------------------------------------------------------------------- *)

let MLRC_COMMUTING_FAMILY_CORNER = prove
 (`!(r:A ring) mo (b:(M->M)ring) hb (G:M group) so
    (P:(M->M)#A->bool) (X:(M->M)->bool) v0.
        local_ring r /\ noetherian_ring r /\ maximal_ideal r mo /\
        adically_complete r mo /\ finite_algebra (r,b) hb /\
        module r (G,so) /\ module b (G,I) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier G
               ==> hb a y = so a y) /\
        finitely_generated_module r (G,so) /\
        (!g c. (g,c) IN P ==> g IN ring_carrier b /\ c IN ring_carrier r) /\
        (!g. g IN X <=> ?c. (g,c) IN P) /\
        ring_carrier(subring_generated b
                       (X UNION IMAGE hb (ring_carrier r))) =
        ring_carrier b /\
        v0 IN group_carrier G /\ ~(v0 = group_id G) /\
        (!g c k. (g,c) IN P
                 ==> ?d. ITER d (\y. group_div G (g y) (so c y)) v0 IN
                         module_ideal_pow r (G,so) mo k)
        ==> ?mm ex.
              maximal_ideal b mm /\
              (!g c. (g,c) IN P ==> ring_sub b g (hb c) IN mm) /\
              (!a. a IN mo ==> hb a IN mm) /\
              ex IN ring_carrier b /\ ring_mul b ex ex = ex /\
              ~(ex IN mm) /\
              (!J. maximal_ideal b J /\ ~(J = mm) ==> ex IN J) /\
              (!v. v IN ihara_corner_submodule (G,I) ex <=>
                   v IN group_carrier G /\
                   !g c k. (g,c) IN P
                           ==> ?d. ITER d (\y. group_div G (g y) (so c y))
                                     v IN
                                   module_ideal_pow r (G,so) mo k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,b) (hb:A->M->M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (hb:A->M->M) c IN ring_carrier b`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* a pair of P gives powers that are iterates *)
  SUBGOAL_THEN
   `!g c d v. (g,c) IN (P:(M->M)#A->bool) /\ v IN group_carrier G
              ==> ring_pow b (ring_sub b g ((hb:A->M->M) c)) d v =
                  ITER d (\y. group_div G (g y) (so c y)) v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `b:(M->M)ring`; `hb:A->M->M`; `G:M group`;
                   `so:A->M->M`; `g:M->M`; `c:A`; `d:num`; `v:M`]
      MLRC_RING_SUB_POW_APPLY) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `b:(M->M)ring`; `hb:A->M->M`; `mo:A->bool`]
    IHARA_EXISTS_IDEMPOTENT_SPLITTING_OF_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `e:num->M->M`
    (X_CHOOSE_THEN `mb:num->(M->M)->bool` ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [ihara_idempotent_splitting]) THEN
  (* some component of v0 is not zero *)
  SUBGOAL_THEN
   `?i. i < n /\ ~((e:num->M->M) i v0 = group_id (G:M group))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    UNDISCH_TAC `~(v0:M = group_id G)` THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `I (ring_sum b {i:num | i < n} (e:num->M->M)) (v0:M)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL o check (fun th ->
        concl th = `module (b:(M->M)ring) (G:M group,I)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`b:(M->M)ring`; `G:M group`; `I:(M->M)->M->M`;
                   `{i:num | i < n}`; `e:num->M->M`; `v0:M`]
      MODULE_RING_SUM_SMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
    REWRITE_TAC[IN_ELIM_THM; I_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal b ((mb:num->(M->M)->bool) i) /\
    (e:num->M->M) i IN ring_carrier b /\
    ring_mul b (e i) (e i) = e i /\ ~(e i IN mb i)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the residues *)
  SUBGOAL_THEN
   `!g c. (g,c) IN (P:(M->M)#A->bool)
          ==> ring_sub b g ((hb:A->M->M) c) IN (mb:num->(M->M)->bool) i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MLRC_SPLITTING_NILPOTENT_IN_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `mo:A->bool`; `b:(M->M)ring`; `hb:A->M->M`; `G:M group`;
      `so:A->M->M`; `n:num`; `e:num->M->M`; `v0:M`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:M->M`; `c:A`; `k:num`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `mo:A->bool`)) (concl th) &&
        can (find_term ((=) `v0:M`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `d:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(mb:num->(M->M)->bool) i`; `(e:num->M->M) i`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:(M->M)ring`; `hb:A->M->M`; `mo:A->bool`;
                   `(mb:num->(M->M)->bool) i`]
      FINITE_ALGEBRA_LOCAL_IMAGE_MAXIMAL_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IHARA_IDEMPOTENT_SPLITTING_OTHER_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC
     [`b:(M->M)ring`; `n:num`; `mb:num->(M->M)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:M` THEN EQ_TAC THENL
   [(* from the corner to nilpotence *)
    DISCH_TAC THEN
    SUBGOAL_THEN `(v:M) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(v:M) IN ihara_corner_submodule (G,I) ((e:num->M->M) i)` THEN
      REWRITE_TAC[ihara_corner_submodule; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:M` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
        concl th = `module (b:(M->M)ring) (G:M group,I)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`g:M->M`; `c:A`; `k:num`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `b:(M->M)ring`; `hb:A->M->M`;
                   `n:num`; `e:num->M->M`; `mb:num->(M->M)->bool`; `i:num`;
                   `ring_sub b (g:M->M) ((hb:A->M->M) c)`; `G:M group`;
                   `so:A->M->M`; `I:(M->M)->M->M`; `k:num`]
      IHARA_EXISTS_POW_SMUL_CORNER_IN_MODULE_IDEAL_POW) THEN
    ASM_SIMP_TAC[I_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `d:num` THEN DISCH_THEN(MP_TAC o SPEC `v:M`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* from nilpotence to the corner *)
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `b:(M->M)ring`; `hb:A->M->M`;
                 `G:M group`; `I:(M->M)->M->M`; `so:A->M->M`; `n:num`;
                 `e:num->M->M`; `mb:num->(M->M)->bool`; `i:num`;
                 `X:(M->M)->bool`;
                 `\g:M->M. @c:A. (g,c) IN (P:(M->M)#A->bool)`; `v:M`]
    IHARA_MEM_CORNER_OF_POW_SUB_SMUL_IN_IDEAL_POW) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN (X:(M->M)->bool)
        ==> (g,(@c:A. (g,c) IN (P:(M->M)#A->bool))) IN P`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:M` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:M group,so:A->M->M)`; `mo:A->bool`;
                   `w:M`] KRULL_INTERSECTION_LOCAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; FST];
    REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
    X_GEN_TAC `g:M->M` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:M->M,(@c:A. (g,c) IN (P:(M->M)#A->bool))) IN P`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`g:M->M`; `k:num`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:M->M,(@c:A. (g,c) IN (P:(M->M)#A->bool))) IN P`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPECL [`g:M->M`; `@c:A. (g,c) IN (P:(M->M)#A->bool)`; `k:num`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `mo:A->bool`)) (concl th) &&
        can (find_term ((=) `v:M`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `d:num` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Topological nilpotence is carried along a module homomorphism f that      *)
(* intertwines a1 with a2 on a set s stable under a1.                        *)
(* ------------------------------------------------------------------------- *)

let MLRC_NILPOTENT_TRANSPORT = prove
 (`!(r:A ring) j (M1:M group#(A->M->M)) (M2:N group#(A->N->N)) f a1 a2
    (s:M->bool) k x.
        module r M1 /\ module r M2 /\ ring_ideal r j /\
        module_homomorphism r (M1,M2) f /\
        (!y. y IN s ==> a1 y IN s /\ f (a1 y) = a2 (f y)) /\ x IN s /\
        (?d. ITER d a1 x IN module_ideal_pow r M1 j k)
        ==> ?d. ITER d a2 (f x) IN module_ideal_pow r M2 j k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d:num`) THEN EXISTS_TAC `d:num` THEN
  MP_TAC(ISPECL [`f:M->N`; `a1:M->M`; `a2:N->N`; `s:M->bool`; `d:num`;
                 `x:M`] MLRC_ITER_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:M group#(A->M->M)`;
                 `M2:N group#(A->N->N)`; `j:A->bool`; `f:M->N`; `k:num`]
    MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The unit root of a quadratic. In a local ring s that is a finite algebra  *)
(* over a complete noetherian ring, X^2 - t X + q with t a unit and q not a  *)
(* unit has a root a that is a unit, and a - t lies in the ideal (q): by     *)
(* Hensel's lemma for quadratics, X^2 - t X + q = (X - a)(X - b) with a      *)
(* near t and b near 0, so b = q / a.                                        *)
(* ------------------------------------------------------------------------- *)

let MLRC_QUADRATIC_UNIT_ROOT = prove
 (`!(r:A ring) mo (s:B ring) h t q.
        noetherian_ring r /\ maximal_ideal r mo /\ adically_complete r mo /\
        finite_algebra (r,s) h /\ local_ring s /\
        ring_unit s t /\ q IN ring_carrier s /\ ~ring_unit s q
        ==> ?a. a IN ring_carrier s /\ ring_unit s a /\
                ring_add s (ring_sub s (ring_mul s a a) (ring_mul s t a)) q =
                ring_0 s /\
                ring_sub s a t IN ideal_generated s {q}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `mo:A->bool`; `s:B ring`; `h:A->B`; `t:B`;
                 `q:B`; `t:B`; `ring_0 s:B`]
    QH_LOCAL_FINITE_QUADRATIC_HENSEL) THEN
  ASM_SIMP_TAC[RING_0; RING_ADD_RZERO; RING_MUL_RZERO; RING_SUB_RZERO;
               RING_SUB_REFL; RING_UNIT_0; LOCAL_IMP_NONTRIVIAL_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit s (a:B)` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:B ring`;
                   `{x:B | x IN ring_carrier s /\ ~ring_unit s x}`;
                   `a:B`; `ring_sub s (a:B) t`] IN_RING_IDEAL_SUB) THEN
    ASM_SIMP_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS; IN_ELIM_THM; RING_SUB] THEN
    SUBGOAL_THEN `ring_sub s a (ring_sub s (a:B) t) = t` SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!(r:A ring) a t.
          a IN ring_carrier r /\ t IN ring_carrier r
          ==> ring_sub r a (ring_sub r a t) = t`) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `a:B`; `b:B`]
     (RING_RULE
     `!(r:A ring) a b.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_add r (ring_sub r (ring_mul r a a)
                                   (ring_mul r (ring_add r a b) a))
                       (ring_mul r a b) = ring_0 r`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub s (a:B) t = ring_mul s (ring_neg s (ring_inv s a)) q`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `a:B`; `b:B`; `ring_inv s (a:B)`]
     (RING_RULE
     `!(r:A ring) a b a'.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        a' IN ring_carrier r /\ ring_mul r a' a = ring_1 r
        ==> ring_sub r a (ring_add r a b) =
            ring_mul r (ring_neg r a') (ring_mul r a b)`))
    THEN ASM_SIMP_TAC[RING_INV; RING_MUL_LINV];
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_NEG; RING_INV] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_SING]]);;

(* ========================================================================= *)
(* Section 2. The image Wp of the parabolic classes of Gamma_0(M) in         *)
(* H^1(Gamma_H(M),V), and the maps that keep it. (General lemmas on the      *)
(* carrier of FLT/cohcarrier.ml.)                                            *)
(* ========================================================================= *)

let MLRC_SUBMODULE_SUBSET = prove
 (`!(r:A ring) (M:B group#(A->B->B)) s.
        submodule r M s ==> s SUBSET group_carrier(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN MESON_TAC[SUBMODULE_IMP_SUBSET]);;

let MLRC_SUBMODULE_SUBGROUP = prove
 (`!(r:A ring) (M:B group#(A->B->B)) s.
        submodule r M s ==> s subgroup_of FST M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN MESON_TAC[SUBMODULE_IMP_SUBGROUP]);;

let MLRC_TRACE_CONJ_LOWER = prove
 (`!d (g:int^2^2).
        ring_matrix_trace integer_ring (cohcarrier_conj_lower d g) =
        ring_matrix_trace integer_ring g`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
                           RING_MATRIX_TRACE_INTEGER_MAT2]);;

(* ------------------------------------------------------------------------- *)
(* Parabolic homomorphisms: membership spelled out, and the map i_deg d.     *)
(* ------------------------------------------------------------------------- *)

let MLRC_PARABOLIC_HOMS_ALT = prove
 (`!(r:R ring) M (H:int->bool) (V:B group) (e:R->B->B) f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e)
        ==> (f IN period_parabolic_homs (cohcarrier_gamma_h M H) (V,e) <=>
             f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
             !g. g IN cohcarrier_gamma_h M H /\
                 ring_matrix_trace integer_ring g pow 2 = &4
                 ==> f g = group_id V)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; FST;
              IN_ELIM_THM; CONJ_ASSOC]);;

let MLRC_PARABOLIC_HOMS_IN_H1 = prove
 (`!(r:R ring) M (H:int->bool) (V:B group) (e:R->B->B) f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)
        ==> f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`] MLRC_PARABOLIC_HOMS_ALT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let MLRC_I_DEG_IN_H1 = prove
 (`!(r:R ring) M M' (H:int->bool) (H':int->bool) d (V:B group)
    (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_i_deg M' H' d f IN
            group_carrier(FST(cohcarrier_h1 M' H' (V,e)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `M':num`; `H:int->bool`;
                 `H':int->bool`; `d:num`; `V:B group`; `e:R->B->B`]
    COHCARRIER_I_DEG_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let MLRC_I_DEG_MEM_PARABOLIC_HOMS = prove
 (`!(r:R ring) M M' (H:int->bool) (H':int->bool) d (V:B group)
    (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        f IN period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)
        ==> cohcarrier_i_deg M' H' d f IN
            period_parabolic_homs (cohcarrier_gamma_h M' H') (V,e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`] MLRC_PARABOLIC_HOMS_ALT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M':num`; `H':int->bool`; `V:B group`;
                 `e:R->B->B`; `cohcarrier_i_deg M' H' d (f:int^2^2->B)`]
    MLRC_PARABOLIC_HOMS_ALT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLRC_I_DEG_IN_H1 THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `M:num`; `H:int->bool`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[cohcarrier_i_deg; RESTRICTION; o_THM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MLRC_TRACE_CONJ_LOWER] THEN
    MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
    MAP_EVERY EXISTS_TAC [`M':num`; `H':int->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 3. Corners of an idempotent, and a corner ring that is            *)
(* isomorphic to a local Hecke algebra.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The action of a ring ta of operators on the corner of an idempotent e:    *)
(* e a acts as a, the corner is stable, e is the identity on it.             *)
(* ------------------------------------------------------------------------- *)

let MLRC_CORNER_ACTION = prove
 (`!(ta:(M->M)ring) (G:M group) e a y.
        module ta (G,I) /\ e IN ring_carrier ta /\ ring_mul ta e e = e /\
        a IN ring_carrier ta /\ y IN ihara_corner_submodule (G,I) e
        ==> ring_mul ta e a y = a y /\
            a y IN ihara_corner_submodule (G,I) e /\
            e y = y /\ y IN group_carrier G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ihara_corner_submodule; IN_IMAGE; I_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w:M`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(REWRITE_RULE[I_THM] (MATCH_MP MODULE_MUL_SMUL th)) THEN
    ASSUME_TAC(REWRITE_RULE[I_THM] (MATCH_MP MODULE_SMUL th))) THEN
  SUBGOAL_THEN `ring_mul ta (a:M->M) e = ring_mul ta e a` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:M->M) w IN group_carrier G /\ (e:M->M) w IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:M->M) (e w) = e w` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:M->M) (e w) = e (a w)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:M->M) (e (a w)) = e (a (w:M))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[]; EXISTS_TAC `(a:M->M) w` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 6. The combined leg does not kill an eigenvector.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* What a module homomorphism does, in one statement; values of H^1.         *)
(* ------------------------------------------------------------------------- *)

let MLRC_MODULE_HOMOMORPHISM_FACTS = prove
 (`!(r:A ring) (M1:M group#(A->M->M)) (M2:N group#(A->N->N)) f.
        module_homomorphism r (M1,M2) f
        ==> (!x. x IN group_carrier(FST M1)
                 ==> f x IN group_carrier(FST M2)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M1)
                   ==> f(SND M1 a x) = SND M2 a (f x)) /\
            (!x y. x IN group_carrier(FST M1) /\ y IN group_carrier(FST M1)
                   ==> f(group_mul (FST M1) x y) =
                       group_mul (FST M2) (f x) (f y)) /\
            (!x. x IN group_carrier(FST M1)
                 ==> f(group_inv (FST M1) x) = group_inv (FST M2) (f x)) /\
            (!x y. x IN group_carrier(FST M1) /\ y IN group_carrier(FST M1)
                   ==> f(group_div (FST M1) x y) =
                       group_div (FST M2) (f x) (f y)) /\
            f(group_id (FST M1)) = group_id (FST M2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [MATCH_MP GROUP_HOMOMORPHISM_DIV th; MATCH_MP GROUP_HOMOMORPHISM_INV th;
    MATCH_MP GROUP_HOMOMORPHISM_MUL th;
    MATCH_MP GROUP_HOMOMORPHISM_OF_ID th]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_refine_coh_saved_interface;;
type_invention_error := ml_p_refine_coh_saved_tie;;
