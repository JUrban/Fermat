(* ========================================================================= *)
(* The p-power tame forms of the numerical criterion, in the setting of      *)
(* FLT/localfield_tame.ml: k of characteristic 0 is Galois over Q0 =         *)
(* subfield_generated k {}, G = Gal(k/Q0), v is a valuation subring of k     *)
(* whose maximal ideal m lies over the prime q, D_V and I_V are the          *)
(* decomposition and inertia groups of m INTER O_k, f in D_V is a Frobenius  *)
(* lift and p is a prime other than q. The file adds no constants.           *)
(*                                                                           *)
(* Contents. QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ: for every i and every t in  *)
(* I_V, (f t f^-1) t^-q is a p^i-th power in I_V.                            *)
(* QBAR_INERTIA_TAME_GENERATOR_POW: for every n some gm in I_V has every t   *)
(* in I_V of the form gm^j x^(p^n) w^(p^n) with x and w in I_V. Both are     *)
(* also given with I_V in the subring form used by twtower (the _SUBRING     *)
(* versions).                                                                *)
(*                                                                           *)
(* Compactness in the profinite D_V. At each open normal U of D_V,           *)
(* QBAR_TAME_GENERATOR_LEVEL and lemma T (SUBGROUP_POW_COPRIME_ROOT) give    *)
(* both forms modulo U (QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ_LEVEL and         *)
(* QBAR_INERTIA_TAME_GENERATOR_POW_LEVEL). The finite intersection property  *)
(* (PROFINITE_GROUP_FIP_OPEN_NORMAL_SUBGROUPS), on closed sets indexed by U, *)
(* and PROFINITE_GROUP_INTERS_OPEN_NORMAL_SUBGROUPS then give the exact      *)
(* forms. For QBAR_INERTIA_TAME_GENERATOR_POW this is done for a closed      *)
(* subgroup of any profinite group, in two steps                             *)
(* (PROFINITE_GROUP_POW_GENERATOR_COMMON and                                 *)
(* PROFINITE_GROUP_POW_GENERATOR_EXACT).                                     *)
(*                                                                           *)
(* Needs: FLT/localfield_tame.ml (the level form, and D_V profinite) and     *)
(* FLT/tamecharacter.ml (QBAR_INERTIA_GROUP_SUBRING_EQ, for the subring      *)
(* forms).                                                                   *)
(* ========================================================================= *)

needs "FLT/localfield_tame.ml";;
needs "FLT/tamecharacter.ml";;

(* ------------------------------------------------------------------------- *)
(* Profinite groups: intersections and the finite intersection property.     *)
(* ------------------------------------------------------------------------- *)

(* (P-a) An element of a profinite group lying in every open normal subgroup *)
(* is the identity: the space is T1, so the complement of {x} is an open     *)
(* neighbourhood of 1 and contains an open normal subgroup.                  *)

let PROFINITE_GROUP_INTERS_OPEN_NORMAL_SUBGROUPS = prove
 (`!G (top:K topology) x.
        profinite_group G top /\ x IN group_carrier G /\
        (!u. u normal_subgroup_of G /\ open_in top u ==> x IN u)
        ==> x = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [profinite_group]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier(G:K group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `topspace top DIFF {x:K}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `closed_in top {x:K}` MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP HAUSDORFF_IMP_T1_SPACE) THEN
        REWRITE_TAC[T1_SPACE_CLOSED_IN_SING] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[closed_in]];
      ASM_REWRITE_TAC[IN_DIFF; IN_SING; GROUP_ID] THEN
      ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `u:K->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:K->bool`) THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[]]);;

(* (P-b) Closed nonempty sets s u, indexed by the open normal subgroups u    *)
(* and monotone in u, have a common point (COMPACT_SPACE_FIP): a finite      *)
(* intersection of the s u contains s of the intersection of the u, which is *)
(* open normal (OPEN_NORMAL_SUBGROUP_INTERS_CARRIER).                        *)

let PROFINITE_GROUP_FIP_OPEN_NORMAL_SUBGROUPS = prove
 (`!G (top:K topology) (s:(K->bool)->(K->bool)).
        profinite_group G top /\
        (!u. u normal_subgroup_of G /\ open_in top u
             ==> closed_in top (s u) /\ ~(s u = {})) /\
        (!u u'. u normal_subgroup_of G /\ open_in top u /\
                u' normal_subgroup_of G /\ open_in top u' /\ u SUBSET u'
                ==> s u SUBSET s u')
        ==> ?x. !u. u normal_subgroup_of G /\ open_in top u ==> x IN s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COMPACT_SPACE_FIP]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (s:(K->bool)->(K->bool))
          {u | u normal_subgroup_of G /\ open_in top u}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `f:(K->bool)->bool` THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [FINITE_SUBSET_IMAGE]) THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(K->bool)->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:K group`; `top:K topology`; `v:(K->bool)->bool`]
      OPEN_NORMAL_SUBGROUP_INTERS_CARRIER) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `~((s:(K->bool)->(K->bool)) (group_carrier G INTER INTERS v) = {}) /\
      (!w. w IN v ==> s (group_carrier G INTER INTERS v) SUBSET s w)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `group_carrier G INTER INTERS v:K->bool` o
          check (fun th -> is_forall(concl th) &&
            is_conj(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `w:K->bool` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM SET_TAC[]];
      REWRITE_TAC[INTERS_IMAGE] THEN SET_TAC[]];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; INTERS_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

(* (P-c) In a topological group a set saturated by the left cosets of an     *)
(* open subgroup is closed, its complement being a union of open cosets.     *)

let CLOSED_IN_SUBGROUP_SATURATED = prove
 (`!G (top:K topology) u s.
        topological_group G top /\ u subgroup_of G /\ open_in top u /\
        s SUBSET group_carrier G /\
        (!x y. x IN s /\ y IN group_carrier G /\
               group_mul G (group_inv G x) y IN u ==> y IN s)
        ==> closed_in top s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier(G:K group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  ASM_REWRITE_TAC[closed_in] THEN
  SUBGOAL_THEN
   `group_carrier G DIFF s =
    UNIONS {left_coset G y u | y | y IN group_carrier G DIFF (s:K->bool)}`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC; IN_DIFF] THEN
    ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES]] THEN
  REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_GSPEC; IN_DIFF] THEN
  X_GEN_TAC `z:K` THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `z:K` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    MAP_EVERY EXISTS_TAC [`z:K`; `group_id G:K`] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[subgroup_of];
    ALL_TAC] THEN
  REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:K` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `y':K` (X_CHOOSE_THEN `w:K` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(w:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  DISCH_TAC THEN UNDISCH_TAC `~((y:K) IN s)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `group_mul G y (w:K)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (group_mul G y w)) (y:K) = group_inv G w`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    ASM_MESON_TAC[subgroup_of]]);;

(* (P-d) Powers of a continuous map into a topological group are continuous. *)

let CONTINUOUS_MAP_GROUP_POW = prove
 (`!G (top:K topology) (top':A topology) f n.
        topological_group G top /\ continuous_map (top',top) f
        ==> continuous_map (top',top) (\x. group_pow G (f x) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    ASM_MESON_TAC[topological_group; GROUP_ID];
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Groups: lemma T and congruences modulo a normal subgroup.                 *)
(* ------------------------------------------------------------------------- *)

(* Lemma T. If w^(q^b) is in a subgroup u and N is coprime to q, then w^-1   *)
(* (w^e)^N is in u for some e (e N == 1 mod q^b, CONG_SOLVE): (w^e)^N = w^(1 *)
(* + d q^b) = w (w^(q^b))^d.                                                 *)

let SUBGROUP_POW_COPRIME_ROOT = prove
 (`!G (u:K->bool) w q b N.
        u subgroup_of G /\ w IN group_carrier G /\
        group_pow G w (q EXP b) IN u /\ coprime(N,q)
        ==> ?e. group_mul G (group_inv G w) (group_pow G (group_pow G w e) N)
                IN u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(N,q EXP b)` MP_TAC THENL
   [ASM_SIMP_TAC[COPRIME_REXP]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP CONG_SOLVE) THEN
  DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN EXISTS_TAC `e:num` THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONG_TO_1]) THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `(w:K) IN u` ASSUME_TAC THENL
     [UNDISCH_TAC `group_pow G (w:K) (q EXP b) IN u` THEN
      ASM_SIMP_TAC[GROUP_POW_1];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN
    ASM_MESON_TAC[IN_SUBGROUP_POW];
    ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GROUP_POW_MUL] THEN
    ASM_MESON_TAC[IN_SUBGROUP_POW]]);;

(* For a normal subgroup u, x^-1 y in u gives (x^n)^-1 y^n in u, by          *)
(* induction: (x x^n)^-1 (y y^n) is a conjugate of x^-1 y times (x^n)^-1     *)
(* y^n.                                                                      *)

(* If s^a == t and s^q == f s f^-1 modulo a normal w (in the sense x^-1 y IN *)
(* w), then (f t f^-1) t^-q is in w: modulo w, f t f^-1 == f s^a f^-1 = (f s *)
(* f^-1)^a == s^(qa) == t^q.                                                 *)

let NORMAL_SUBGROUP_POW_CONJUGATE_TWIST = prove
 (`!G (w:K->bool) f s t a q.
        w normal_subgroup_of G /\
        f IN group_carrier G /\ s IN group_carrier G /\
        t IN group_carrier G /\
        group_mul G (group_inv G (group_pow G s a)) t IN w /\
        group_mul G (group_inv G (group_pow G s q))
                    (group_mul G (group_mul G f s) (group_inv G f)) IN w
        ==> group_mul G (group_mul G (group_mul G f t) (group_inv G f))
                        (group_inv G (group_pow G t q)) IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NORMAL_SUBGROUP_CONJUGATION]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
  REWRITE_TAC[IMP_IMP; RIGHT_IMP_FORALL_THM] THEN
  DISCH_THEN(LABEL_TAC "conj" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `group_pow G (group_mul G (group_mul G f s) (group_inv G f)) a =
    group_mul G (group_mul G f (group_pow G s a)) (group_inv G (f:K))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `f:K`] GROUP_HOMOMORPHISM_CONJUGATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:K`; `a:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[group_conjugation; GROUP_MUL_ASSOC; GROUP_INV; GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `w:K->bool`; `group_pow G (s:K) a`; `t:K`;
                 `q:num`] NORMAL_SUBGROUP_POW_LCONG) THEN
  MP_TAC(ISPECL [`G:K group`; `w:K->bool`; `group_pow G (s:K) q`;
                 `group_mul G (group_mul G f s) (group_inv G (f:K))`;
                 `a:num`] NORMAL_SUBGROUP_POW_LCONG) THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_MUL; GROUP_INV; GROUP_POW_POW] THEN
  SUBST1_TAC(SPECL [`q:num`; `a:num`] MULT_SYM) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (group_mul G f t) (group_inv G f))
                (group_inv G (group_pow G t q)) =
    group_mul G (group_mul G (group_mul G f t) (group_inv G f))
     (group_mul G
       (group_mul G
         (group_mul G
           (group_inv G
             (group_mul G (group_inv G (group_pow G s (a * q)))
                          (group_pow G t q)))
           (group_mul G (group_inv G (group_pow G s (a * q)))
             (group_mul G (group_mul G f (group_pow G s a))
                          (group_inv G f))))
         (group_mul G f
           (group_mul G (group_mul G (group_inv G (group_pow G s a)) t)
                        (group_inv G f))))
       (group_inv G (group_mul G (group_mul G f t) (group_inv G (f:K)))))`
  SUBST1_TAC THENL
   [GROUP_TAC THEN ASM_SIMP_TAC[GROUP_NMUL_EQ_POW; GROUP_POW];
    ALL_TAC] THEN
  REMOVE_THEN "conj" (fun th -> MATCH_MP_TAC th THEN ASSUME_TAC th) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Profinite groups: a common generator modulo N-th powers.                  *)
(* ------------------------------------------------------------------------- *)

(* QBAR_INERTIA_TAME_GENERATOR_POW step 1, for a closed subgroup h: if each  *)
(* open normal u has a g in h such that every t in h is g^j x^N modulo u (x  *)
(* in h), then one g does this for every u. The sets h INTER A_u of such g   *)
(* are closed, A_u being u-saturated (normality of u and                     *)
(* NORMAL_SUBGROUP_POW_LCONG), so (P-b) applies.                             *)

let PROFINITE_GROUP_POW_GENERATOR_COMMON = prove
 (`!G (top:K topology) h N.
        profinite_group G top /\ h subgroup_of G /\ closed_in top h /\
        (!u. u normal_subgroup_of G /\ open_in top u
             ==> ?g. g IN h /\
                     !t. t IN h
                         ==> ?j x. x IN h /\
                                   group_mul G
                                    (group_inv G
                                      (group_mul G (group_pow G g j)
                                                   (group_pow G x N)))
                                    t IN u)
        ==> ?g. g IN h /\
                !u t. u normal_subgroup_of G /\ open_in top u /\ t IN h
                      ==> ?j x. x IN h /\
                                group_mul G
                                 (group_inv G
                                   (group_mul G (group_pow G g j)
                                                (group_pow G x N)))
                                 t IN u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL
   [`G:K group`; `top:K topology`;
    `\u. h INTER
         {g | g IN group_carrier G /\
              !t. t IN h
                  ==> ?j x. x IN h /\
                            group_mul G
                             (group_inv G
                               (group_mul G (group_pow G g j)
                                            (group_pow G x N)))
                             t IN (u:K->bool)}`]
   PROFINITE_GROUP_FIP_OPEN_NORMAL_SUBGROUPS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `u:K->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
       [(* closed: h is closed and the second set is u-saturated *)
        MATCH_MP_TAC CLOSED_IN_INTER THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CLOSED_IN_SUBGROUP_SATURATED THEN
        MAP_EVERY EXISTS_TAC [`G:K group`; `u:K->bool`] THEN
        ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
        CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a"))
          STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
        REMOVE_THEN "a" (MP_TAC o SPEC `t:K`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `j:num`
          (X_CHOOSE_THEN `x:K` STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC [`j:num`; `x:K`] THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:K group`; `u:K->bool`; `a:K`; `b:K`; `j:num`]
          NORMAL_SUBGROUP_POW_LCONG) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(x:K) IN group_carrier G /\ (t:K) IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
        FIRST_ASSUM(MP_TAC o
          GEN_REWRITE_RULE I [NORMAL_SUBGROUP_CONJUGATION] o
          check (is_comb o concl)) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
        REWRITE_TAC[IMP_IMP; RIGHT_IMP_FORALL_THM] THEN
        DISCH_THEN(LABEL_TAC "conj" o CONJUNCT2) THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G (group_mul G (group_pow G b j)
                                               (group_pow G x N))) t =
          group_mul G
           (group_mul G (group_inv G (group_pow G x N))
             (group_mul G
               (group_inv G (group_mul G (group_inv G (group_pow G a j))
                                         (group_pow G b j)))
               (group_inv G (group_inv G (group_pow G (x:K) N)))))
           (group_mul G (group_inv G (group_mul G (group_pow G a j)
                                                  (group_pow G x N))) t)`
        SUBST1_TAC THENL
         [GROUP_TAC THEN ASM_SIMP_TAC[GROUP_NMUL_EQ_POW; GROUP_POW];
          ALL_TAC] THEN
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        REMOVE_THEN "conj" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_POW; IN_SUBGROUP_INV; GROUP_MUL];
        (* nonempty: the level generator *)
        FIRST_ASSUM(MP_TAC o SPEC `u:K->bool` o
          check (fun th -> free_in `N:num` (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `g:K` STRIP_ASSUME_TAC) THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `g:K` THEN
        ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN ASM SET_TAC[]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
      UNDISCH_TAC `(u:K->bool) SUBSET u'` THEN REWRITE_TAC[SUBSET] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:K` (LABEL_TAC "all")) THEN
  EXISTS_TAC `g:K` THEN CONJ_TAC THENL
   [REMOVE_THEN "all" (MP_TAC o SPEC `group_carrier G:K->bool`) THEN
    ASM_SIMP_TAC[CARRIER_NORMAL_SUBGROUP_OF] THEN
    ASM_MESON_TAC[OPEN_IN_TOPSPACE];
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "all" (MP_TAC o SPEC `u:K->bool`) THEN
    ASM_SIMP_TAC[]]);;

(* QBAR_INERTIA_TAME_GENERATOR_POW step 2: if t is g^j x^N modulo every open *)
(* normal u, then t = g^j x^N w^N exactly, with x and w in h. At each u, j   *)
(* can be taken below N, as g^j = g^(j MOD N) (g^(j DIV N))^N; one j0 < N    *)
(* works at every u (else a finite intersection of the failing u is an open  *)
(* normal subgroup where none works); (P-b) twice, for x through a saturated *)
(* set and then for w, and (P-a) finish.                                     *)

let PROFINITE_GROUP_POW_GENERATOR_EXACT = prove
 (`!G (top:K topology) h N g t.
        profinite_group G top /\ h subgroup_of G /\ closed_in top h /\
        ~(N = 0) /\ g IN h /\ t IN h /\
        (!u. u normal_subgroup_of G /\ open_in top u
             ==> ?j x. x IN h /\
                       group_mul G
                        (group_inv G
                          (group_mul G (group_pow G g j) (group_pow G x N)))
                        t IN u)
        ==> ?j x w. x IN h /\ w IN h /\
                    t = group_mul G
                          (group_mul G (group_pow G g j) (group_pow G x N))
                          (group_pow G w N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "lev"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `(g:K) IN group_carrier G /\ (t:K) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  (* at each u, j may be taken below N: g^j = g^(j MOD N) (g^(j DIV N))^N *)
  SUBGOAL_THEN
   `!u. u normal_subgroup_of G /\ open_in top u
        ==> ?j0. j0 < N /\
                 ?x1 w1. x1 IN h /\ w1 IN h /\
                         group_mul G
                          (group_inv G
                            (group_mul G
                              (group_mul G (group_pow G g j0)
                                           (group_pow G x1 N))
                              (group_pow G w1 N)))
                          t IN (u:K->bool)`
  (LABEL_TAC "red") THENL
   [X_GEN_TAC `u:K->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "lev" (MP_TAC o SPEC `u:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num`
      (X_CHOOSE_THEN `x:K` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `j MOD N` THEN ASM_SIMP_TAC[MOD_LT_EQ] THEN
    MAP_EVERY EXISTS_TAC [`group_pow G g (j DIV N):K`; `x:K`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_POW] THEN
    SUBGOAL_THEN
     `group_pow G g j =
      group_mul G (group_pow G g (j MOD N))
                  (group_pow G (group_pow G (g:K) (j DIV N)) N)`
    (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_MUL; GSYM GROUP_POW_ADD] THEN
    AP_TERM_TAC THEN MP_TAC(SPECL [`j:num`; `N:num`] DIVISION) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[ADD_SYM];
    ALL_TAC] THEN
  (* pigeonhole: one j0 < N works at every u *)
  SUBGOAL_THEN
   `?j0. j0 < N /\
         !u. u normal_subgroup_of G /\ open_in top u
             ==> ?x1 w1. x1 IN h /\ w1 IN h /\
                         group_mul G
                          (group_inv G
                            (group_mul G
                              (group_mul G (group_pow G g j0)
                                           (group_pow G x1 N))
                              (group_pow G w1 N)))
                          t IN (u:K->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM; NOT_FORALL_THM;
      TAUT `~(a /\ b) <=> a ==> ~b`; NOT_IMP; RIGHT_IMP_EXISTS_THM;
      SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `V:num->K->bool`) THEN
    MP_TAC(ISPECL [`G:K group`; `top:K topology`;
                   `IMAGE (V:num->K->bool) {j0 | j0 < N}`]
      OPEN_NORMAL_SUBGROUP_INTERS_CARRIER) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
    STRIP_TAC THEN
    REMOVE_THEN "red" (MP_TAC o SPEC
     `group_carrier G INTER INTERS (IMAGE (V:num->K->bool) {j0 | j0 < N})`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j0:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `x1:K` (X_CHOOSE_THEN `w1:K` STRIP_ASSUME_TAC)))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j0:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x1:K`; `w1:K`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_mul G
       (group_inv G
         (group_mul G (group_mul G (group_pow G g j0) (group_pow G x1 N))
                      (group_pow G w1 N)))
       t IN group_carrier G INTER
            INTERS (IMAGE (V:num->K->bool) {j0 | j0 < N})` THEN
    REWRITE_TAC[IN_INTER; INTERS_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "j0"))) THEN
  EXISTS_TAC `j0:num` THEN
  SUBGOAL_THEN
   `!u c z. u normal_subgroup_of G /\ c IN group_carrier G /\ z IN u
            ==> group_mul G c (group_mul G z (group_inv G c)) IN (u:K->bool)`
  (LABEL_TAC "nconj") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[group_conjugation];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u normal_subgroup_of G /\ open_in top u ==> closed_in top (u:K->bool)`
  (LABEL_TAC "cl") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `G:K group` THEN ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP];
    ALL_TAC] THEN
  (* (P-b) for x1: the u-saturated B_u = {z | ?w1. (z w1^N)^-1 t IN u} *)
  MP_TAC(ISPECL
   [`G:K group`; `top:K topology`;
    `\u. {x1 | x1 IN h /\
               ?w1. w1 IN h /\
                    group_mul G
                     (group_inv G
                       (group_mul G
                         (group_mul G (group_pow G g j0) (group_pow G x1 N))
                         (group_pow G w1 N)))
                     t IN (u:K->bool)}`]
   PROFINITE_GROUP_FIP_OPEN_NORMAL_SUBGROUPS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `u:K->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
       [ALL_TAC;
        USE_THEN "j0" (MP_TAC o SPEC `u:K->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      UNDISCH_TAC `(u:K->bool) SUBSET u'` THEN REWRITE_TAC[SUBSET] THEN
      MESON_TAC[]];
    ALL_TAC] THENL
   [SUBGOAL_THEN
     `{x1 | x1 IN h /\
            ?w1. w1 IN h /\
                 group_mul G
                  (group_inv G
                    (group_mul G
                      (group_mul G (group_pow G g j0) (group_pow G x1 N))
                      (group_pow G w1 N)))
                  t IN u} =
      {x1 | x1 IN h /\
            (\x1:K. group_mul G (group_pow G g j0) (group_pow G x1 N)) x1 IN
            {z | z IN group_carrier G /\
                 ?w1. w1 IN h /\
                      group_mul G
                       (group_inv G (group_mul G z (group_pow G w1 N)))
                       t IN (u:K->bool)}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:K` THEN
      ASM_CASES_TAC `(y:K) IN h` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p ==> (q <=> p /\ q)`) THEN
      ASM_SMT_TAC[GROUP_MUL; GROUP_POW; SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE_GEN THEN
    EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_POW];
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_POW THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_ID]];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_SUBGROUP_SATURATED THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `u:K->bool`] THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `w1:K` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `w1:K` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(w1:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G (group_mul G b (group_pow G w1 N))) t =
      group_mul G
       (group_mul G (group_inv G (group_pow G w1 N))
         (group_mul G (group_inv G (group_mul G (group_inv G a) b))
           (group_inv G (group_inv G (group_pow G (w1:K) N)))))
       (group_mul G (group_inv G (group_mul G a (group_pow G w1 N))) t)`
    SUBST1_TAC THENL
     [GROUP_TAC THEN ASM_SIMP_TAC[GROUP_NMUL_EQ_POW; GROUP_POW]; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    USE_THEN "nconj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_POW; IN_SUBGROUP_INV; GROUP_MUL;
                 NORMAL_SUBGROUP_IMP_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:K` (LABEL_TAC "x1")) THEN
  EXISTS_TAC `x1:K` THEN
  SUBGOAL_THEN `(x1:K) IN h` ASSUME_TAC THENL
   [USE_THEN "x1" (MP_TAC o SPEC `group_carrier G:K->bool`) THEN
    ASM_SIMP_TAC[CARRIER_NORMAL_SUBGROUP_OF] THEN
    ASM_SMT_TAC[OPEN_IN_TOPSPACE];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC
   `y = group_mul G (group_pow G g j0) (group_pow G (x1:K) N)` THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SMT_TAC[GROUP_MUL; GROUP_POW; SUBSET];
    ALL_TAC] THEN
  (* (P-b) for w1, then (P-a) *)
  MP_TAC(ISPECL
   [`G:K group`; `top:K topology`;
    `\u. {w1 | w1 IN h /\
               group_mul G
                (group_inv G (group_mul G y (group_pow G w1 N)))
                t IN (u:K->bool)}`]
   PROFINITE_GROUP_FIP_OPEN_NORMAL_SUBGROUPS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `u:K->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE_GEN THEN
        EXISTS_TAC `top:K topology` THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_POW THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
        USE_THEN "x1" (MP_TAC o SPEC `u:K->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      UNDISCH_TAC `(u:K->bool) SUBSET u'` THEN REWRITE_TAC[SUBSET] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:K` (LABEL_TAC "w1")) THEN
  EXISTS_TAC `w1:K` THEN
  SUBGOAL_THEN `(w1:K) IN h` ASSUME_TAC THENL
   [USE_THEN "w1" (MP_TAC o SPEC `group_carrier G:K->bool`) THEN
    ASM_SIMP_TAC[CARRIER_NORMAL_SUBGROUP_OF] THEN
    ASM_SMT_TAC[OPEN_IN_TOPSPACE];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(w1:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`;
                 `group_mul G (group_inv G (group_mul G y (group_pow G w1 N)))
                              (t:K)`]
    PROFINITE_GROUP_INTERS_OPEN_NORMAL_SUBGROUPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
      REPEAT STRIP_TAC THEN USE_THEN "w1" (MP_TAC o SPEC `u:K->bool`) THEN
      ASM_SIMP_TAC[]];
    GROUP_TAC THEN ASM_SIMP_TAC[GROUP_NMUL_EQ_POW; GROUP_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Inertia at the levels U, from the level form.                             *)
(* ------------------------------------------------------------------------- *)

(* (Q-a) I_V is normal in D_V (INERTIA_GROUP_NORMAL_SUBGROUP) and closed for *)
(* the subspace Krull topology: it is D_V cut down by {g | !x IN O_k. g x -  *)
(* x IN Q}, whose complement is a union of basic open sets {g | g x = y}     *)
(* (OPEN_IN_POINTWISE_TOPOLOGY_POINT).                                       *)

let QBAR_INERTIA_GROUP_CLOSED_NORMAL = prove
 (`!(k:A ring) v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> group_carrier
             (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers k)))
            normal_subgroup_of
            decomposition_group(subfield_generated k {},k) I
              (m INTER ring_carrier(ring_of_integers k)) /\
            closed_in
             (subtopology (krull_topology(subfield_generated k {},k) I)
               (group_carrier
                 (decomposition_group(subfield_generated k {},k) I
                   (m INTER ring_carrier(ring_of_integers k)))))
             (group_carrier
               (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INERTIA_GROUP_NORMAL_SUBGROUP THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[CLOSED_IN_SUBTOPOLOGY] THEN
  EXISTS_TAC
   `{g | g IN group_carrier
               (galois_group(subfield_generated k {},k) I) /\
         !x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (g x) x IN
                 m INTER ring_carrier(ring_of_integers (k:A ring))}` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `ring_of_integers k:A ring`;
                   `m INTER ring_carrier(ring_of_integers (k:A ring))`]
      (CONJUNCT1 INERTIA_GROUP)) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS;
                    DECOMPOSITION_GROUP_RING_OF_INTEGERS] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[]] THEN
  REWRITE_TAC[krull_topology; closed_in; TOPSPACE_POINTWISE_TOPOLOGY] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (galois_group (subfield_generated k {},k) I) DIFF
    {g | g IN
         group_carrier (galois_group (subfield_generated k {},k) I) /\
         (!x. x IN ring_carrier (ring_of_integers k)
              ==> ring_sub k (g x) x IN
                  m INTER ring_carrier (ring_of_integers (k:A ring)))} =
    UNIONS {{g | g IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                 g x = y} |
            x,y | x IN ring_carrier(ring_of_integers k) /\
                  ~(ring_sub k y x IN
                    m INTER ring_carrier(ring_of_integers (k:A ring)))}`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC OPEN_IN_UNIONS THEN
    REWRITE_TAC[FORALL_IN_GSPEC; OPEN_IN_POINTWISE_TOPOLOGY_POINT]] THEN
  REWRITE_TAC[EXTENSION; IN_UNIONS; IN_DIFF; IN_ELIM_THM] THEN
  X_GEN_TAC `z:A->A` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `{g | g IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
           g x = (z:A->A) x}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `(z:A->A) x`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:(A->A)->bool` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC))
      ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:A->A` o check (fun th ->
      is_forall(concl th) && is_iff(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x0:A`) THEN ASM_REWRITE_TAC[]]);;

(* QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ modulo an open normal U of D_V. With   *)
(* t_U and W_U of QBAR_TAME_GENERATOR_LEVEL, c = (f t f^-1) t^-q is in W_U   *)
(* (NORMAL_SUBGROUP_POW_CONJUGATE_TWIST) and in I_V, and lemma T with N =    *)
(* p^i gives c^-1 (c^e)^(p^i) IN U.                                          *)

let QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ_LEVEL = prove
 (`!(k:A ring) q v m f p U i t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        f IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k))) /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (f x) (ring_pow k x q) IN m) /\
        prime p /\ ~(p = q) /\
        U normal_subgroup_of
         decomposition_group(subfield_generated k {},k) I
           (m INTER ring_carrier(ring_of_integers k)) /\
        open_in
         (subtopology (krull_topology(subfield_generated k {},k) I)
           (group_carrier
             (decomposition_group(subfield_generated k {},k) I
               (m INTER ring_carrier(ring_of_integers k))))) U /\
        t IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> ?w. w IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (ring_of_integers k)
                         (m INTER ring_carrier(ring_of_integers k))) /\
                group_mul (galois_group(subfield_generated k {},k) I)
                 (group_inv (galois_group(subfield_generated k {},k) I)
                   (group_mul
                     (galois_group(subfield_generated k {},k) I)
                     (group_mul
                       (galois_group(subfield_generated k {},k) I)
                       (group_mul
                         (galois_group(subfield_generated k {},k) I)
                         f t)
                       (group_inv
                         (galois_group(subfield_generated k {},k) I)
                         f))
                     (group_inv
                       (galois_group(subfield_generated k {},k) I)
                       (group_pow
                         (galois_group(subfield_generated k {},k) I)
                         t q))))
                 (group_pow (galois_group(subfield_generated k {},k) I)
                   w (p EXP i)) IN U`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC
   `D = decomposition_group(subfield_generated k {},k) I
          (m INTER ring_carrier(ring_of_integers (k:A ring)))` THEN
  ABBREV_TAC
   `Iv = inertia_group(subfield_generated k {},k) I
          (ring_of_integers k)
          (m INTER ring_carrier(ring_of_integers (k:A ring)))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul D = group_mul G /\ group_inv D = group_inv G /\
    group_pow D = group_pow G /\ group_id D = group_id (G:(A->A)group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "G"] THEN
    REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED;
                CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier Iv subgroup_of (G:(A->A)group) /\
    group_carrier D SUBSET group_carrier (G:(A->A)group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Iv"; "D"; "G"] THEN
    REWRITE_TAC[inertia_group; decomposition_group;
                SUBGROUP_SUBGROUP_GENERATED;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:(A->A)->bool) subgroup_of G` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP
     (ASSUME `(U:(A->A)->bool) normal_subgroup_of D`)) THEN
    MAP_EVERY EXPAND_TAC ["D"; "G"] THEN
    SIMP_TAC[decomposition_group; SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_CLOSED_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    MP_TAC(GEN_REWRITE_RULE I [NORMAL_SUBGROUP_CONJUGATION] th)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
  ASM_REWRITE_TAC[IMP_IMP; RIGHT_IMP_FORALL_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "conj")) THEN
  SUBGOAL_THEN
   `(t:A->A) IN group_carrier D /\ t IN group_carrier G /\
    (f:A->A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET
     (ASSUME `group_carrier Iv subgroup_of (D:(A->A)group)`)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  (* The level form at U: t_U and W_U *)
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                 `U:(A->A)->bool`] QBAR_TAME_GENERATOR_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tu:A->A` (X_CHOOSE_THEN `W:(A->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "wpow")
      (CONJUNCTS_THEN2 (LABEL_TAC "gen") (LABEL_TAC "twist"))))))))) THEN
  REMOVE_THEN "gen" (MP_TAC o SPEC `t:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  SUBGOAL_THEN `(tu:A->A) IN group_carrier D` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET
     (ASSUME `group_carrier Iv subgroup_of (D:(A->A)group)`)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  (* c = (f t f^-1) t^-q is in W_U and in I_V *)
  MP_TAC(ISPECL [`D:(A->A)group`; `W:(A->A)->bool`; `f:A->A`; `tu:A->A`;
                 `t:A->A`; `a:num`; `q:num`]
    NORMAL_SUBGROUP_POW_CONJUGATE_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (group_mul G f t) (group_inv G f))
                (group_inv G (group_pow G (t:A->A) q)) IN group_carrier Iv`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_POW] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = group_mul G (group_mul G (group_mul G f t) (group_inv G f))
                    (group_inv G (group_pow G (t:A->A) q))` THEN
  (* lemma T with N = p^i *)
  REMOVE_THEN "wpow" (MP_TAC o SPEC `c:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
  SUBGOAL_THEN `(c:A->A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->A)group`; `U:(A->A)->bool`; `c:A->A`; `q:num`;
                 `b:num`; `p EXP i`] SUBGROUP_POW_COPRIME_ROOT) THEN
  ASM_REWRITE_TAC[COPRIME_LEXP] THEN ANTS_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `e:num`)] THEN
  EXISTS_TAC `group_pow G (c:A->A) e` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]);;

(* QBAR_INERTIA_TAME_GENERATOR_POW modulo U: t_U works for every n and t.    *)
(* With t = t_U^a w0 and w0 in W_U, lemma T with N = p^n gives x = w0^e with *)
(* (t_U^a x^(p^n))^-1 t IN U.                                                *)

let QBAR_INERTIA_TAME_GENERATOR_POW_LEVEL = prove
 (`!(k:A ring) q v m f p U.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        f IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k))) /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (f x) (ring_pow k x q) IN m) /\
        prime p /\ ~(p = q) /\
        U normal_subgroup_of
         decomposition_group(subfield_generated k {},k) I
           (m INTER ring_carrier(ring_of_integers k)) /\
        open_in
         (subtopology (krull_topology(subfield_generated k {},k) I)
           (group_carrier
             (decomposition_group(subfield_generated k {},k) I
               (m INTER ring_carrier(ring_of_integers k))))) U
        ==> ?g. g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (ring_of_integers k)
                         (m INTER ring_carrier(ring_of_integers k))) /\
                !n t.
                  t IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                           (ring_of_integers k)
                           (m INTER ring_carrier(ring_of_integers k)))
                  ==> ?j x.
                        x IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                           (ring_of_integers k)
                           (m INTER ring_carrier(ring_of_integers k))) /\
                        group_mul
                         (galois_group(subfield_generated k {},k) I)
                         (group_inv
                          (galois_group(subfield_generated k {},k) I)
                          (group_mul
                           (galois_group(subfield_generated k {},k) I)
                           (group_pow
                            (galois_group(subfield_generated k {},k)
                              I) g j)
                           (group_pow
                            (galois_group(subfield_generated k {},k)
                              I) x (p EXP n))))
                         t IN U`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC
   `D = decomposition_group(subfield_generated k {},k) I
          (m INTER ring_carrier(ring_of_integers (k:A ring)))` THEN
  ABBREV_TAC
   `Iv = inertia_group(subfield_generated k {},k) I
          (ring_of_integers k)
          (m INTER ring_carrier(ring_of_integers (k:A ring)))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul D = group_mul G /\ group_inv D = group_inv G /\
    group_pow D = group_pow G /\ group_id D = group_id (G:(A->A)group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "G"] THEN
    REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED;
                CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier Iv subgroup_of (G:(A->A)group) /\
    group_carrier D SUBSET group_carrier (G:(A->A)group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Iv"; "D"; "G"] THEN
    REWRITE_TAC[inertia_group; decomposition_group;
                SUBGROUP_SUBGROUP_GENERATED;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:(A->A)->bool) subgroup_of G` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP
     (ASSUME `(U:(A->A)->bool) normal_subgroup_of D`)) THEN
    MAP_EVERY EXPAND_TAC ["D"; "G"] THEN
    SIMP_TAC[decomposition_group; SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                 `U:(A->A)->bool`] QBAR_TAME_GENERATOR_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tu:A->A` (X_CHOOSE_THEN `W:(A->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "wpow")
      (CONJUNCTS_THEN2 (LABEL_TAC "gen") (LABEL_TAC "twist"))))))))) THEN
  EXISTS_TAC `tu:A->A` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `t:A->A`] THEN DISCH_TAC THEN
  REMOVE_THEN "gen" (MP_TAC o SPEC `t:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  ABBREV_TAC `w0 = group_mul G (group_inv G (group_pow G tu a)) (t:A->A)` THEN
  SUBGOAL_THEN `(w0:A->A) IN group_carrier Iv` ASSUME_TAC THENL
   [EXPAND_TAC "w0" THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "wpow" (MP_TAC o SPEC `w0:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
  SUBGOAL_THEN
   `(w0:A->A) IN group_carrier G /\ tu IN group_carrier G /\
    t IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->A)group`; `U:(A->A)->bool`; `w0:A->A`; `q:num`;
                 `b:num`; `p EXP n`] SUBGROUP_POW_COPRIME_ROOT) THEN
  ASM_REWRITE_TAC[COPRIME_LEXP] THEN ANTS_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `e:num`)] THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `group_pow G (w0:A->A) e`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* (t_U^a x^N)^-1 t is the inverse of w0^-1 x^N *)
  SUBGOAL_THEN
   `group_pow G (group_pow G (w0:A->A) e) (p EXP n) IN group_carrier G`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  UNDISCH_TAC
   `group_mul G (group_inv G w0)
      (group_pow G (group_pow G w0 e) (p EXP n)) IN (U:(A->A)->bool)` THEN
  SPEC_TAC(`group_pow G (group_pow G (w0:A->A) e) (p EXP n)`,`z:A->A`) THEN
  EXPAND_TAC "w0" THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_INV o
    CONJ (ASSUME `(U:(A->A)->bool) subgroup_of G`)) THEN
  MATCH_MP_TAC(SET_RULE `(x:A->A) = y ==> x IN s ==> y IN s`) THEN
  GROUP_TAC THEN ASM_SIMP_TAC[GROUP_NMUL_EQ_POW; GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ and QBAR_INERTIA_TAME_GENERATOR_POW.   *)
(* ------------------------------------------------------------------------- *)

(* The sets {w IN I_V | c^-1 w^(p^i) IN U} are closed (I_V is closed and w   *)
(* |-> c^-1 w^(p^i) continuous), nonempty by the level form and monotone,    *)
(* so (P-b) gives a common w, and (P-a) gives w^(p^i) = c.                   *)

let QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ = prove
 (`!(k:A ring) q v m f p.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        f IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k))) /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (f x) (ring_pow k x q) IN m) /\
        prime p /\ ~(p = q)
        ==> !i t.
              t IN group_carrier
                    (inertia_group(subfield_generated k {},k) I
                      (ring_of_integers k)
                      (m INTER ring_carrier(ring_of_integers k)))
              ==> ?w. w IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                              (ring_of_integers k)
                              (m INTER ring_carrier(ring_of_integers k))) /\
                      group_pow
                       (galois_group(subfield_generated k {},k) I)
                       w (p EXP i) =
                      group_mul
                       (galois_group(subfield_generated k {},k) I)
                       (group_mul
                         (galois_group(subfield_generated k {},k) I)
                         (group_mul
                           (galois_group(subfield_generated k {},k) I)
                           f t)
                         (group_inv
                           (galois_group(subfield_generated k {},k) I)
                           f))
                       (group_inv
                         (galois_group(subfield_generated k {},k) I)
                         (group_pow
                           (galois_group(subfield_generated k {},k) I)
                           t q))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC
   `D = decomposition_group(subfield_generated k {},k) I
          (m INTER ring_carrier(ring_of_integers (k:A ring)))` THEN
  ABBREV_TAC
   `Iv = inertia_group(subfield_generated k {},k) I
          (ring_of_integers k)
          (m INTER ring_carrier(ring_of_integers (k:A ring)))` THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `t:A->A`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul D = group_mul G /\ group_inv D = group_inv G /\
    group_pow D = group_pow G /\ group_id D = group_id (G:(A->A)group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "G"] THEN
    REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED;
                CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier Iv subgroup_of (G:(A->A)group) /\
    group_carrier D SUBSET group_carrier (G:(A->A)group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Iv"; "D"; "G"] THEN
    REWRITE_TAC[inertia_group; decomposition_group;
                SUBGROUP_SUBGROUP_GENERATED;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `top = subtopology (krull_topology(subfield_generated k {},k) I)
                      (group_carrier(D:(A->A)group))` THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A->bool`]
    QBAR_DECOMPOSITION_GROUP_PROFINITE) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_CLOSED_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NORMAL_SUBGROUP_CONJUGATION]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
  ASM_REWRITE_TAC[IMP_IMP; RIGHT_IMP_FORALL_THM] THEN
  DISCH_THEN(LABEL_TAC "conj" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(t:A->A) IN group_carrier D /\ t IN group_carrier G /\
    (f:A->A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (group_mul G f t) (group_inv G f))
                (group_inv G (group_pow G (t:A->A) q)) IN group_carrier Iv`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_POW] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = group_mul G (group_mul G (group_mul G f t) (group_inv G f))
                    (group_inv G (group_pow G (t:A->A) q))` THEN
  SUBGOAL_THEN `(c:A->A) IN group_carrier D /\ c IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  (* x |-> c^-1 x^(p^i) is continuous *)
  SUBGOAL_THEN
   `continuous_map (top,top)
     (\w:A->A. group_mul G (group_inv G c) (group_pow G w (p EXP i)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`D:(A->A)group`; `top:(A->A)topology`;
                   `top:(A->A)topology`; `\w:A->A. group_inv D (c:A->A)`;
                   `\w:A->A. group_pow D w (p EXP i)`]
      CONTINUOUS_MAP_GROUP_MUL) THEN
    MP_TAC(ISPECL [`D:(A->A)group`; `top:(A->A)topology`;
                   `top:(A->A)topology`; `\w:A->A. w`; `p EXP i`]
      CONTINUOUS_MAP_GROUP_POW) THEN
    SIMP_TAC[GROUP_INV; CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
             ASSUME `topological_group D (top:(A->A)topology)`;
             ASSUME `topspace top = group_carrier(D:(A->A)group)`;
             ASSUME `(c:A->A) IN group_carrier D`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* (P-b) on s U = {w IN I_V | c^-1 w^(p^i) IN U} *)
  MP_TAC(ISPECL
   [`D:(A->A)group`; `top:(A->A)topology`;
    `\U. {w | w IN group_carrier Iv /\
              group_mul G (group_inv G c) (group_pow G w (p EXP i))
              IN (U:(A->A)->bool)}`]
   PROFINITE_GROUP_FIP_OPEN_NORMAL_SUBGROUPS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `U:(A->A)->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `{w | w IN group_carrier Iv /\
               group_mul G (group_inv G c) (group_pow G w (p EXP i)) IN U} =
          group_carrier Iv INTER
          {w | w IN topspace top /\
               (\w:A->A. group_mul G (group_inv G c)
                           (group_pow G w (p EXP i))) w
               IN (U:(A->A)->bool)}`
        SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `top:(A->A)topology` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
        EXISTS_TAC `D:(A->A)group` THEN
        ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP];
        MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
                       `f:A->A`; `p:num`; `U:(A->A)->bool`; `i:num`;
                       `t:A->A`] QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ_LEVEL) THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  (* the common point w; (P-a) for c^-1 w^(p^i) *)
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->A` (LABEL_TAC "all")) THEN
  EXISTS_TAC `w:A->A` THEN
  SUBGOAL_THEN `(w:A->A) IN group_carrier Iv` ASSUME_TAC THENL
   [REMOVE_THEN "all" (MP_TAC o SPEC `group_carrier(D:(A->A)group)`) THEN
    ASM_SIMP_TAC[CARRIER_NORMAL_SUBGROUP_OF] THEN
    ASM_SMT_TAC[OPEN_IN_TOPSPACE];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`D:(A->A)group`; `top:(A->A)topology`;
                 `group_mul G (group_inv G c)
                    (group_pow G (w:A->A) (p EXP i))`]
    PROFINITE_GROUP_INTERS_OPEN_NORMAL_SUBGROUPS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(w:A->A) IN group_carrier D` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(c:A->A) IN group_carrier D` THEN
      REWRITE_TAC[GSYM(ASSUME `group_mul D = group_mul (G:(A->A)group)`);
                  GSYM(ASSUME `group_inv D = group_inv (G:(A->A)group)`);
                  GSYM(ASSUME `group_pow D = group_pow (G:(A->A)group)`)] THEN
      SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
      REPEAT STRIP_TAC THEN
      REMOVE_THEN "all" (MP_TAC o SPEC `u:(A->A)->bool`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  GROUP_TAC THEN ASM_SIMP_TAC[GROUP_NMUL_EQ_POW; GROUP_POW]);;

(* QBAR_INERTIA_TAME_GENERATOR_POW. A Frobenius lift (QBAR_FROBENIUS_LIFT)   *)
(* gives the level form at every U, and the two generic steps apply in D_V   *)
(* to the closed subgroup I_V.                                               *)

let QBAR_INERTIA_TAME_GENERATOR_POW = prove
 (`!(k:A ring) q v m p.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        prime p /\ ~(p = q)
        ==> !n. ?gm.
             gm IN group_carrier
                    (inertia_group(subfield_generated k {},k) I
                      (ring_of_integers k)
                      (m INTER ring_carrier(ring_of_integers k))) /\
             !t. t IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                         (ring_of_integers k)
                         (m INTER ring_carrier(ring_of_integers k)))
                 ==> ?j x w.
                      x IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                              (ring_of_integers k)
                              (m INTER ring_carrier(ring_of_integers k))) /\
                      w IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                              (ring_of_integers k)
                              (m INTER ring_carrier(ring_of_integers k))) /\
                      t =
                      group_mul
                       (galois_group(subfield_generated k {},k) I)
                       (group_mul
                         (galois_group(subfield_generated k {},k) I)
                         (group_pow
                           (galois_group(subfield_generated k {},k) I)
                           gm j)
                         (group_pow
                           (galois_group(subfield_generated k {},k) I)
                           x (p EXP n)))
                       (group_pow
                         (galois_group(subfield_generated k {},k) I)
                         w (p EXP n))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC
   `D = decomposition_group(subfield_generated k {},k) I
          (m INTER ring_carrier(ring_of_integers (k:A ring)))` THEN
  ABBREV_TAC
   `Iv = inertia_group(subfield_generated k {},k) I
          (ring_of_integers k)
          (m INTER ring_carrier(ring_of_integers (k:A ring)))` THEN
  STRIP_TAC THEN X_GEN_TAC `n:num` THEN
  (* work in D_V, with G's operations *)
  SUBGOAL_THEN
   `group_mul G = group_mul D /\ group_inv G = group_inv D /\
    group_pow G = group_pow (D:(A->A)group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "G"] THEN
    REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED;
                CONJUNCT2 SUBGROUP_GENERATED];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC
   `top = subtopology (krull_topology(subfield_generated k {},k) I)
                      (group_carrier(D:(A->A)group))` THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A->bool`]
    QBAR_DECOMPOSITION_GROUP_PROFINITE) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_CLOSED_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) ASSUME_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  (* a Frobenius lift, for the level form *)
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
    QBAR_FROBENIUS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  (* step 1: one generator gm at all levels *)
  MP_TAC(ISPECL [`D:(A->A)group`; `top:(A->A)topology`;
                 `group_carrier Iv:(A->A)->bool`; `p EXP n`]
    PROFINITE_GROUP_POW_GENERATOR_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `U:(A->A)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                   `p:num`; `U:(A->A)->bool`]
      QBAR_INERTIA_TAME_GENERATOR_POW_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `gm:A->A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `gm:A->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
  (* step 2: the exact form *)
  MATCH_MP_TAC PROFINITE_GROUP_POW_GENERATOR_EXACT THEN
  EXISTS_TAC `top:(A->A)topology` THEN
  ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]);;

(* QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ and QBAR_INERTIA_TAME_GENERATOR_POW    *)
(* with I_V in its subring form inertia_group(Q0,k) I (subring_generated k   *)
(* v) m, as in twtower; the carriers agree (QBAR_INERTIA_GROUP_SUBRING_EQ).  *)

let QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ_SUBRING = prove
 (`!(k:A ring) q v m f p.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        f IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k))) /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (f x) (ring_pow k x q) IN m) /\
        prime p /\ ~(p = q)
        ==> !i t.
              t IN group_carrier
                    (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
              ==> ?w. w IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                              (subring_generated k v) m) /\
                      group_pow
                       (galois_group(subfield_generated k {},k) I)
                       w (p EXP i) =
                      group_mul
                       (galois_group(subfield_generated k {},k) I)
                       (group_mul
                         (galois_group(subfield_generated k {},k) I)
                         (group_mul
                           (galois_group(subfield_generated k {},k) I)
                           f t)
                         (group_inv
                           (galois_group(subfield_generated k {},k) I)
                           f))
                       (group_inv
                         (galois_group(subfield_generated k {},k) I)
                         (group_pow
                           (galois_group(subfield_generated k {},k) I)
                           t q))`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                 `p:num`]
    QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ) THEN
  ASM_REWRITE_TAC[]);;

let QBAR_INERTIA_TAME_GENERATOR_POW_SUBRING = prove
 (`!(k:A ring) q v m p.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        prime p /\ ~(p = q)
        ==> !n. ?gm.
             gm IN group_carrier
                    (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m) /\
             !t. t IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m)
                 ==> ?j x w.
                      x IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                              (subring_generated k v) m) /\
                      w IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                              (subring_generated k v) m) /\
                      t =
                      group_mul
                       (galois_group(subfield_generated k {},k) I)
                       (group_mul
                         (galois_group(subfield_generated k {},k) I)
                         (group_pow
                           (galois_group(subfield_generated k {},k) I)
                           gm j)
                         (group_pow
                           (galois_group(subfield_generated k {},k) I)
                           x (p EXP n)))
                       (group_pow
                         (galois_group(subfield_generated k {},k) I)
                         w (p EXP n))`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `p:num`]
    QBAR_INERTIA_TAME_GENERATOR_POW) THEN
  ASM_REWRITE_TAC[]);;
