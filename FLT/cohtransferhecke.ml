(* ========================================================================= *)
(* Transfer of 1-cocycles and Hecke operators on 1-cocycles, on the first    *)
(* cohomology module and on the invariants. For a G-module M (group_module), *)
(* subgroups s1 and s2 of G with s2 of finite index, a homomorphism c from   *)
(* s2 to s1 and a module endomorphism tphi of M twisted by c, the            *)
(* corestriction sum over the right cosets of s2 (with chosen                *)
(* representatives and the slip cocycle) sends cocycles on s2 to crossed     *)
(* homomorphisms on G and coboundaries to principal crossed homomorphisms;   *)
(* the Hecke operator f |-> corestriction of s |-> tphi(f(c s)) is a module  *)
(* homomorphism of the crossed homomorphisms and descends to one of the      *)
(* first cohomology module (the quotient by the principal crossed            *)
(* homomorphisms); the norm map a |-> sum over the cosets of rep(q)^-1 .     *)
(* tphi(a) restricts to the Hecke operator on the invariants. The cocycles   *)
(* and their module are crossed_homomorphisms as a submodule of the product  *)
(* module over group_carrier G (Library/group_cohomology.ml). The file needs *)
(* Library/group_cohomology.ml.                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 27 theorems of this file are kept.  *)

needs "Library/group_cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Twisted endomorphisms.                                                    *)
(* ------------------------------------------------------------------------- *)

(* A map tphi on M is twisted by c:s2->s1 if tphi(act (c s) a) = act s (tphi *)
(* a) for s in s2 and a in M.                                                *)
let hcoh_is_twist = new_definition
 `hcoh_is_twist (s2:K->bool) (c:K->K) (M:B group#(A->B->B)) (act:K->B->B)
                (tphi:B->B) <=>
        !s a. s IN s2 /\ a IN group_carrier(FST M)
              ==> tphi(act (c s) a) = act s (tphi a)`;;

(* If tphi is a twisted module endomorphism and f a crossed homomorphism on  *)
(* G, then s |-> tphi(f(c s)) satisfies the cocycle identity on s2.          *)
let HCOH_TRANSPORT_COCYCLE = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi f s t.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi /\
        f IN crossed_homomorphisms G M act /\ s IN s2 /\ t IN s2
        ==> tphi (f (c (group_mul G s t))) =
            group_mul (FST M) (act s (tphi (f (c t)))) (tphi (f (c s)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; `c:K->K`;
    `H:B group`; `e:A->B->B`; `act:K->B->B`; `tphi:B->B`; `f:K->B`;
    `s:K`; `t:K`] THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; hcoh_is_twist; FST] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `(c:K->K) s IN group_carrier G /\ c t IN group_carrier G /\
    c(group_mul G s t) = group_mul G (c s) (c t)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                         (c:K->K)` THEN
    ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
  SUBGOAL_THEN `(f:K->B)((c:K->K) (s:K)) IN group_carrier H /\
                f(c (t:K)) IN group_carrier H /\ s IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [module_def]) THEN
  REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Right cosets, representatives and the slip cocycle.                       *)
(* ------------------------------------------------------------------------- *)

(* A chosen element of a right coset.                                        *)
let hcoh_rep = new_definition
 `hcoh_rep (q:K->bool) = @y. y IN q`;;

(* The chosen representative of a right coset of s2 lies in it and in G, and *)
(* its coset is the given one.                                               *)
let HCOH_REP = prove
 (`!G s2 q:K->bool.
        s2 subgroup_of G /\ q IN {right_coset G s2 x | x | x IN group_carrier G}
        ==> hcoh_rep q IN q /\ hcoh_rep q IN group_carrier G /\
            right_coset G s2 (hcoh_rep q) = q`,
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `hcoh_rep (right_coset G s2 (x:K)) IN right_coset G s2 x`
  ASSUME_TAC THENL
   [REWRITE_TAC[hcoh_rep] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `x:K` THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
    ALL_TAC] THEN
  ABBREV_TAC `y = hcoh_rep (right_coset G s2 (x:K))` THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:K) IN right_coset G s2 x` THEN
    REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
    ASM_MESON_TAC[subgroup_of; SUBSET; GROUP_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; group_div] THEN
  ASM_MESON_TAC[IN_RIGHT_COSET; subgroup_of]);;

(* The right coset s2 x of x.                                                *)
let hcoh_cls = new_definition
 `hcoh_cls (G:K group) s2 (x:K) = right_coset G s2 x`;;

(* For a coset q and g in G, slip q g = rep(q) g rep(q g)^-1, an element of  *)
(* s2.                                                                       *)
let hcoh_slip = new_definition
 `hcoh_slip (G:K group) s2 (q:K->bool) g =
        group_mul G (group_mul G (hcoh_rep q) g)
         (group_inv G
           (hcoh_rep (right_coset G s2 (group_mul G (hcoh_rep q) g))))`;;

(* The coset of rep(s2 x) d is the coset of x d.                             *)
let HCOH_CLS_REP_MUL = prove
 (`!G s2 x d:K.
        s2 subgroup_of G /\ x IN group_carrier G /\ d IN group_carrier G
        ==> hcoh_cls G s2 (group_mul G (hcoh_rep (hcoh_cls G s2 x)) d) =
            hcoh_cls G s2 (group_mul G x d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hcoh_cls] THEN
  MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `right_coset G s2 (x:K)`]
    HCOH_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
                  ALL_TAC] THEN
  ABBREV_TAC `y = hcoh_rep (right_coset G s2 (x:K))` THEN STRIP_TAC THEN
  UNDISCH_TAC `right_coset G s2 (y:K) = right_coset G s2 x` THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
  SUBGOAL_THEN `group_div G (group_mul G y d) (group_mul G x d) =
                group_div G (y:K) x` (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV; GROUP_MUL;
               GROUP_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
      GROUP_INV]);;

(* slip q g lies in s2.                                                      *)
let HCOH_SLIP_IN = prove
 (`!G s2 q g:K.
        s2 subgroup_of G /\
        q IN {right_coset G s2 x | x | x IN group_carrier G} /\
        g IN group_carrier G
        ==> hcoh_slip G s2 q g IN s2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hcoh_slip] THEN
  MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `y = group_mul G (hcoh_rep q) (g:K)` THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `right_coset G s2 (y:K)`]
    HCOH_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
                  ALL_TAC] THEN
  ABBREV_TAC `z = hcoh_rep (right_coset G s2 (y:K))` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM group_div] THEN ASM_MESON_TAC[RIGHT_COSET_EQ]);;

(* The cocycle identity of slip: slip q (g d) = slip q g * slip (q g) d.     *)
let HCOH_SLIP_MUL = prove
 (`!G s2 q g d:K.
        s2 subgroup_of G /\
        q IN {right_coset G s2 x | x | x IN group_carrier G} /\
        g IN group_carrier G /\ d IN group_carrier G
        ==> hcoh_slip G s2 q (group_mul G g d) =
            group_mul G (hcoh_slip G s2 q g)
             (hcoh_slip G s2 (hcoh_cls G s2 (group_mul G (hcoh_rep q) g)) d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `s2:K->bool`;
                 `right_coset G s2 (group_mul G (hcoh_rep q) (g:K))`]
    HCOH_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[GROUP_MUL];
                  STRIP_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `s2:K->bool`;
         `right_coset G s2 (group_mul G (group_mul G (hcoh_rep q) g) (d:K))`]
    HCOH_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[GROUP_MUL];
                  STRIP_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `group_mul G (hcoh_rep q) (g:K)`;
                 `d:K`] HCOH_CLS_REP_MUL) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN REWRITE_TAC[hcoh_cls] THEN DISCH_TAC THEN
  REWRITE_TAC[hcoh_slip; hcoh_cls] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u = hcoh_rep (right_coset G s2 (group_mul G (hcoh_rep q) (g:K)))` THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
  SUBGOAL_THEN `!x:K. x IN group_carrier G
                      ==> group_mul G (group_mul G x (group_inv G u)) u = x`
   (fun th -> ASM_SIMP_TAC[th; GROUP_MUL]) THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID]);;

(* Right multiplication of right cosets by g.                                *)
let hcoh_mul_right = new_definition
 `hcoh_mul_right (G:K group) (g:K) (q:K->bool) =
        IMAGE (\x. group_mul G x g) q`;;

(* q g is the coset of rep(q) g.                                             *)
let HCOH_MUL_RIGHT_APPLY = prove
 (`!G s2 q g:K.
        s2 subgroup_of G /\
        q IN {right_coset G s2 x | x | x IN group_carrier G} /\
        g IN group_carrier G
        ==> hcoh_mul_right G g q =
            right_coset G s2 (group_mul G (hcoh_rep q) g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[hcoh_mul_right; GSYM RIGHT_COSET_AS_IMAGE] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `right_coset G (right_coset G s2 (hcoh_rep q)) (g:K)` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RIGHT_COSET_RIGHT_COSET THEN ASM_SMT_TAC[subgroup_of]);;

(* Right multiplication by g permutes the right cosets of s2.                *)
let HCOH_MUL_RIGHT_BIJ = prove
 (`!G s2 g:K.
        s2 subgroup_of G /\ g IN group_carrier G
        ==> IMAGE (hcoh_mul_right G g)
                  {right_coset G s2 x | x | x IN group_carrier G} =
            {right_coset G s2 x | x | x IN group_carrier G} /\
            (!q q'. q IN {right_coset G s2 x | x | x IN group_carrier G} /\
                    q' IN {right_coset G s2 x | x | x IN group_carrier G} /\
                    hcoh_mul_right G g q = hcoh_mul_right G g q'
                    ==> q = q')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset (G:K group) s2 x | x | x IN group_carrier G}
        ==> q SUBSET group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[RIGHT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[subgroup_of; SUBSET; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h q. h IN group_carrier (G:K group) /\
          q IN {right_coset G s2 x | x | x IN group_carrier G}
          ==> hcoh_mul_right G h q IN
              {right_coset G s2 x | x | x IN group_carrier G}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HCOH_MUL_RIGHT_APPLY] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[HCOH_REP; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:K->bool.
        q SUBSET group_carrier (G:K group)
        ==> hcoh_mul_right G (group_inv G (g:K)) (hcoh_mul_right G g q) = q /\
            hcoh_mul_right G g (hcoh_mul_right G (group_inv G g) q) = q`
  ASSUME_TAC THENL
   [REWRITE_TAC[hcoh_mul_right; GSYM IMAGE_o; o_DEF] THEN
    REPEAT STRIP_TAC THEN
    (MATCH_MP_TAC(SET_RULE `(!x:K. x IN q ==> f x = x) ==> IMAGE f q = q`) THEN
     X_GEN_TAC `x:K` THEN DISCH_TAC THEN
     SUBGOAL_THEN `(x:K) IN group_carrier G` ASSUME_TAC THENL
      [ASM SET_TAC[]; ALL_TAC] THEN
     ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                  GROUP_MUL_LINV; GROUP_MUL_RID]);
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `q:K->bool` THEN
    DISCH_TAC THEN
    EXISTS_TAC `hcoh_mul_right (G:K group) (group_inv G g) q` THEN
    ASM_MESON_TAC[GROUP_INV]]);;

(* A sum over the right cosets is unchanged by reindexing along q |-> q g.   *)
let HCOH_SUM_MUL_RIGHT = prove
 (`!G s2 (H:B group) g (u:(K->bool)->B).
        abelian_group H /\ s2 subgroup_of G /\ g IN group_carrier G
        ==> group_sum H {right_coset G s2 x | x | x IN group_carrier G}
                      (\q. u(hcoh_mul_right G g q)) =
            group_sum H {right_coset G s2 x | x | x IN group_carrier G} u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `g:K`] HCOH_MUL_RIGHT_BIJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM th])
  THEN
  MP_TAC(ISPECL [`H:B group`; `hcoh_mul_right G (g:K)`; `u:(K->bool)->B`;
                 `{right_coset G s2 x | x | x IN group_carrier (G:K group)}`]
    GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The corestriction sum.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The corestriction sum: for g on s2, the function on G sending x to the    *)
(* sum over the right cosets q of rep(q)^-1 . g(slip q x).                   *)
let hcoh_cor_fun = new_definition
 `hcoh_cor_fun (G:K group) s2 (M:B group#(A->B->B)) (act:K->B->B) (f:K->B) =
        RESTRICTION (group_carrier G)
         (\g. group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
               (\q. act (group_inv G (hcoh_rep q)) (f (hcoh_slip G s2 q g))))`;;

(* If s2 has finite index and g satisfies the cocycle identity on s2, the    *)
(* corestriction sum of g is a crossed homomorphism on G.                    *)
let HCOH_COR_FUN_MEM_COCYCLES1 = prove
 (`!r G s2 (M:B group#(A->B->B)) act (g:K->B).
   group_module r G M act /\ s2 subgroup_of G /\
   FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
   (!s. s IN s2 ==> g s IN group_carrier(FST M)) /\
   (!s t. s IN s2 /\ t IN s2
          ==> g(group_mul G s t) = group_mul (FST M) (act s (g t)) (g s))
   ==> hcoh_cor_fun G s2 M act g IN crossed_homomorphisms G M act`,
  let th_key = prove
   (`!r G s2 (M:B group#(A->B->B)) act (g:K->B) q x y.
     group_module r G M act /\ s2 subgroup_of G /\
     (!s. s IN s2 ==> g s IN group_carrier(FST M)) /\
     (!s t. s IN s2 /\ t IN s2
            ==> g(group_mul G s t) = group_mul (FST M) (act s (g t)) (g s)) /\
     q IN {right_coset G s2 x | x | x IN group_carrier G} /\
     x IN group_carrier G /\ y IN group_carrier G
     ==> act (group_inv G (hcoh_rep q)) (g (hcoh_slip G s2 q (group_mul G x y)))
         =
         group_mul (FST M)
          (act x (act (group_inv G (hcoh_rep (hcoh_mul_right G x q)))
                      (g (hcoh_slip G s2 (hcoh_mul_right G x q) y))))
          (act (group_inv G (hcoh_rep q)) (g (hcoh_slip G s2 q x)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[HCOH_MUL_RIGHT_APPLY; HCOH_SLIP_MUL] THEN
    REWRITE_TAC[hcoh_cls] THEN
    ABBREV_TAC `q' = right_coset G s2 (group_mul G (hcoh_rep q) (x:K))` THEN
    SUBGOAL_THEN `q' IN {right_coset G s2 x | x | x IN group_carrier
        (G:K group)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `hcoh_slip G s2 q (x:K) IN s2 /\ hcoh_slip G s2 q' (y:K) IN s2`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[HCOH_SLIP_IN]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `hcoh_slip G s2 q (x:K) IN group_carrier G /\
      hcoh_slip G s2 q' (y:K) IN group_carrier G /\
      hcoh_rep q' IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET; HCOH_REP];
                            ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `(act:K->B->B)
      (group_mul G (group_inv G (hcoh_rep q)) (hcoh_slip G s2 q x))
      (g (hcoh_slip G s2 q' (y:K)))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (G:K group) (group_inv G (hcoh_rep q)) (hcoh_slip G s2 q x) =
      group_mul G (x:K) (group_inv G (hcoh_rep q'))`
    SUBST1_TAC THENL
     [REWRITE_TAC[hcoh_slip] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      ASM_SIMP_TAC[GROUP_INV]]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [UNDISCH_TAC `module (r:A ring) (M:B group#(A->B->B))` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_def] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; hcoh_cor_fun;
              RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_SUM] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `group_sum (FST(M:B group#(A->B->B)))
     {right_coset G s2 x | x | x IN group_carrier G}
     (\q. group_mul (FST M)
           ((act:K->B->B) x
             (act (group_inv G (hcoh_rep (hcoh_mul_right G x q)))
                  ((g:K->B) (hcoh_slip G s2 (hcoh_mul_right G x q) y))))
           (act (group_inv G (hcoh_rep q)) (g (hcoh_slip G s2 q x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `g:K->B`;
                   `q:K->bool`; `x:K`; `y:K`] th_key) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q z. q IN {right_coset G s2 x | x | x IN group_carrier (G:K group)} /\
          z IN group_carrier G
          ==> (act:K->B->B) (group_inv G (hcoh_rep q))
                ((g:K->B) (hcoh_slip G s2 q z)) IN
              group_carrier (FST(M:B group#(A->B->B)))`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`G:K group`; `s2:K->bool`;
       `q:K->bool`] HCOH_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV; HCOH_SLIP_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier (G:K group)}
        ==> hcoh_mul_right G (x:K) q IN
            {right_coset G s2 x | x | x IN group_carrier G}`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `x:K`] HCOH_MUL_RIGHT_BIJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_TAC THEN DISCH_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1 th)]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) x
     (group_sum (FST(M:B group#(A->B->B)))
       {right_coset G s2 x | x | x IN group_carrier (G:K group)}
       (\q. act (group_inv G (hcoh_rep q)) ((g:K->B) (hcoh_slip G s2 q y)))) =
    group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
     (\q. act x (act (group_inv G (hcoh_rep (hcoh_mul_right G x q)))
                     (g (hcoh_slip G s2 (hcoh_mul_right G x q) y))))`
   SUBST1_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `FST(M:B group#(A->B->B))`;
                   `x:K`;
                   `\q. (act:K->B->B) (group_inv G (hcoh_rep q))
                          ((g:K->B) (hcoh_slip G s2 q y))`]
                  HCOH_SUM_MUL_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                   `(act:K->B->B) x`;
                   `{right_coset G s2 x | x | x IN group_carrier (G:K group)}`;
                   `\q. (act:K->B->B)
                          (group_inv G (hcoh_rep (hcoh_mul_right G x q)))
                          ((g:K->B) (hcoh_slip G s2 (hcoh_mul_right G x q) y))`]
                  GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FINITE_RESTRICT];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `group_mul (FST(M:B group#(A->B->B)))
     (group_sum (FST M)
       {right_coset G s2 x | x | x IN group_carrier (G:K group)}
       (\q. (act:K->B->B) x
             (act (group_inv G (hcoh_rep (hcoh_mul_right G x q)))
                  ((g:K->B) (hcoh_slip G s2 (hcoh_mul_right G x q) y)))))
     (group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
       (\q. act (group_inv G (hcoh_rep q)) (g (hcoh_slip G s2 q x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_MUL THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[pairwise] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ASSUME `abelian_group(FST(M:B group#(A->B->B)))`) THEN
    REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    MP_TAC(ASSUME `abelian_group(FST(M:B group#(A->B->B)))`) THEN
    REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GROUP_SUM]]);;

(* The corestriction sum of the coboundary s |-> s a - a is the coboundary   *)
(* of the sum of rep(q)^-1 . a.                                              *)
let HCOH_COR_FUN_COBOUNDARY = prove
 (`!r G s2 (M:B group#(A->B->B)) (act:K->B->B) a.
     group_module r G M act /\ s2 subgroup_of G /\
     FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
     a IN group_carrier(FST M)
     ==> hcoh_cor_fun G s2 M act
           (\s. group_mul (FST M) (act s a) (group_inv (FST M) a)) =
         RESTRICTION (group_carrier G)
          (\g. group_mul (FST M)
                (act g (group_sum (FST M)
                         {right_coset G s2 x | x | x IN group_carrier G}
                         (\q. act (group_inv G (hcoh_rep q)) a)))
                (group_inv (FST M)
                  (group_sum (FST M)
                    {right_coset G s2 x | x | x IN group_carrier G}
                    (\q. act (group_inv G (hcoh_rep q)) a))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [UNDISCH_TAC `module (r:A ring) (M:B group#(A->B->B))` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_def] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_cor_fun; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:K` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier (G:K group)}
        ==> hcoh_rep q IN group_carrier G /\
            hcoh_rep (hcoh_mul_right G (x:K) q) IN group_carrier G /\
            group_inv G (hcoh_rep q) IN group_carrier G /\
            hcoh_slip G s2 q x IN group_carrier G /\
            hcoh_mul_right G x q IN
              {right_coset G s2 x | x | x IN group_carrier G} /\
            (act:K->B->B) (group_inv G (hcoh_rep q)) a IN
              group_carrier(FST(M:B group#(A->B->B)))`
   ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `hcoh_mul_right G (x:K) q IN
      {right_coset G s2 x | x | x IN group_carrier (G:K group)}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `x:K`] HCOH_MUL_RIGHT_BIJ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1 th)]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `hcoh_slip G s2 q (x:K) IN group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `s2:K->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HCOH_SLIP_IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `hcoh_mul_right G (x:K) q`]
      HCOH_REP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `group_sum (FST(M:B group#(A->B->B)))
     {right_coset G s2 x | x | x IN group_carrier (G:K group)}
     (\q. group_mul (FST M)
           ((act:K->B->B) x
              (act (group_inv G (hcoh_rep (hcoh_mul_right G x q))) a))
           (group_inv (FST M) (act (group_inv G (hcoh_rep q)) a)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `q:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `(act:K->B->B)
       (group_mul G (group_inv G (hcoh_rep q)) (hcoh_slip G s2 q x)) a` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `group_mul G (group_inv G (hcoh_rep q)) (hcoh_slip G s2 q x) =
        group_mul G (x:K) (group_inv G (hcoh_rep (hcoh_mul_right G x q)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[hcoh_slip] THEN
        MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`; `x:K`]
          HCOH_MUL_RIGHT_APPLY) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
                     GROUP_MUL_LID];
        ASM_SIMP_TAC[GROUP_INV]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) x
     (group_sum (FST(M:B group#(A->B->B)))
       {right_coset G s2 x | x | x IN group_carrier (G:K group)}
       (\q. act (group_inv G (hcoh_rep q)) a)) =
    group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
     (\q. act x (act (group_inv G (hcoh_rep (hcoh_mul_right G x q))) a))`
   SUBST1_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `FST(M:B group#(A->B->B))`;
                   `x:K`; `\q. (act:K->B->B) (group_inv G (hcoh_rep q)) a`]
                  HCOH_SUM_MUL_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                   `(act:K->B->B) x`;
                   `{right_coset G s2 x | x | x IN group_carrier (G:K group)}`;
                   `\q. (act:K->B->B)
                          (group_inv G (hcoh_rep (hcoh_mul_right G x q))) a`]
                  GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FINITE_RESTRICT];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (FST(M:B group#(A->B->B)))
     (group_sum (FST M)
       {right_coset G s2 x | x | x IN group_carrier (G:K group)}
       (\q. (act:K->B->B) (group_inv G (hcoh_rep q)) a)) =
    group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
     (\q. group_inv (FST M) (act (group_inv G (hcoh_rep q)) a))`
   SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_INV THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[pairwise] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ASSUME `abelian_group(FST(M:B group#(A->B->B)))`) THEN
    REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_MUL THEN ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV] THEN
  REWRITE_TAC[pairwise] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `abelian_group(FST(M:B group#(A->B->B)))`) THEN
  REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV]);;

(* The corestriction sum is additive.                                        *)
let HCOH_COR_FUN_ADD = prove
 (`!r G s2 (M:B group#(A->B->B)) (act:K->B->B) (g:K->B) g'.
     group_module r G M act /\ s2 subgroup_of G /\
     FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
     (!s. s IN s2 ==> g s IN group_carrier(FST M)) /\
     (!s. s IN s2 ==> g' s IN group_carrier(FST M))
     ==> hcoh_cor_fun G s2 M act (\s. group_mul (FST M) (g s) (g' s)) =
         group_mul (FST(product_module (group_carrier G) (\g:K. M)))
          (hcoh_cor_fun G s2 M act g) (hcoh_cor_fun G s2 M act g')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [UNDISCH_TAC `module (r:A ring) (M:B group#(A->B->B))` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_def] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; FST; hcoh_cor_fun] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `x:K` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier (G:K group)}
        ==> group_inv G (hcoh_rep q) IN group_carrier G /\
            hcoh_slip G s2 q (x:K) IN s2`
   ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; HCOH_SLIP_IN];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `group_sum (FST(M:B group#(A->B->B)))
     {right_coset G s2 x | x | x IN group_carrier (G:K group)}
     (\q. group_mul (FST M)
           ((act:K->B->B) (group_inv G (hcoh_rep q))
              ((g:K->B) (hcoh_slip G s2 q x)))
           (act (group_inv G (hcoh_rep q)) (g' (hcoh_slip G s2 q x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `q:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC GROUP_SUM_MUL THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[pairwise] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ASSUME `abelian_group(FST(M:B group#(A->B->B)))`) THEN
    REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* The corestriction sum commutes with the scalars.                          *)
let HCOH_COR_FUN_SMUL = prove
 (`!r G s2 (M:B group#(A->B->B)) (act:K->B->B) (a:A) (g:K->B).
     group_module r G M act /\ s2 subgroup_of G /\
     FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
     a IN ring_carrier r /\
     (!s. s IN s2 ==> g s IN group_carrier(FST M))
     ==> hcoh_cor_fun G s2 M act (\s. SND M a (g s)) =
         SND(product_module (group_carrier G) (\g:K. M)) a
          (hcoh_cor_fun G s2 M act g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [UNDISCH_TAC `module (r:A ring) (M:B group#(A->B->B))` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_def] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (FST(M:B group#(A->B->B)),FST M) (SND M (a:A))`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `a:A`]
                  GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  REWRITE_TAC[product_module; SND; hcoh_cor_fun] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `x:K` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier (G:K group)}
        ==> group_inv G (hcoh_rep q) IN group_carrier G /\
            hcoh_slip G s2 q (x:K) IN s2`
   ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; HCOH_SLIP_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B)) (a:A)`;
                 `{right_coset G s2 x | x | x IN group_carrier (G:K group)}`;
                 `\q. (act:K->B->B) (group_inv G (hcoh_rep q))
                        ((g:K->B) (hcoh_slip G s2 q x))`]
                GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `q:K->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator on 1-cocycles.                                         *)
(* ------------------------------------------------------------------------- *)

(* The Hecke operator on 1-cocycles: f |-> the corestriction sum of s |->    *)
(* tphi(f(c s)).                                                             *)
let hcoh_z1 = new_definition
 `hcoh_z1 (G:K group) s2 (c:K->K) (M:B group#(A->B->B)) (act:K->B->B)
          (tphi:B->B) (f:K->B) =
        hcoh_cor_fun G s2 M act (\s. tphi (f (c s)))`;;

(* The value of the Hecke operator at g in G.                                *)
let HCOH_Z1_APPLY = prove
 (`!G s2 (c:K->K) (M:B group#(A->B->B)) act tphi f g.
        g IN group_carrier G
        ==> hcoh_z1 G s2 c M act tphi f g =
            group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
             (\q. act (group_inv G (hcoh_rep q))
                      (tphi (f (c (hcoh_slip G s2 q g)))))`,
  SIMP_TAC[hcoh_z1; hcoh_cor_fun; RESTRICTION]);;

(* The Hecke operator restricted to the crossed homomorphisms.               *)
let hcoh_z1_lin = new_definition
 `hcoh_z1_lin (G:K group) s2 (c:K->K) (M:B group#(A->B->B)) (act:K->B->B)
              (tphi:B->B) =
        RESTRICTION (crossed_homomorphisms G M act)
                    (hcoh_z1 G s2 c M act tphi)`;;

(* On crossed homomorphisms it is the Hecke operator.                        *)
let HCOH_Z1_LIN_APPLY = prove
 (`!G s2 (c:K->K) (M:B group#(A->B->B)) act tphi f.
        f IN crossed_homomorphisms G M act
        ==> hcoh_z1_lin G s2 c M act tphi f = hcoh_z1 G s2 c M act tphi f`,
  SIMP_TAC[hcoh_z1_lin; RESTRICTION]);;

(* The Hecke operator maps crossed homomorphisms to crossed homomorphisms.   *)
let HCOH_Z1_IN_CROSSED_HOMOMORPHISMS = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi f.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi /\
        f IN crossed_homomorphisms G M act
        ==> hcoh_z1 G s2 c M act tphi f IN crossed_homomorphisms G M act`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hcoh_z1] THEN
  MATCH_MP_TAC HCOH_COR_FUN_MEM_COCYCLES1 THEN EXISTS_TAC `r:A ring` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:K->K) s IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           (c:K->K)` THEN
      ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[subgroup_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:K->B) (c(s:K)) IN group_carrier(FST(M:B group#(A->B->B)))`
    MP_TAC THENL
     [UNDISCH_TAC
       `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
      REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `module_homomorphism r (M:B group#(A->B->B),M) tphi` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE; FST] THEN
    MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                   `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                   `tphi:B->B`; `f:K->B`; `s:K`; `t:K`]
                  HCOH_TRANSPORT_COCYCLE) THEN
    ASM_REWRITE_TAC[]]);;

(* It is a module homomorphism from the module of crossed homomorphisms to   *)
(* itself (that the Hecke operator maps crossed homomorphisms to crossed     *)
(* homomorphisms is HCOH_Z1_IN_CROSSED_HOMOMORPHISMS).                       *)
let MODULE_HOMOMORPHISM_HCOH_Z1_LIN = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi
        ==> module_homomorphism r
             ((subgroup_generated
                (FST(product_module (group_carrier G) (\g:K. M)))
                (crossed_homomorphisms G M act),
               SND(product_module (group_carrier G) (\g:K. M))),
              (subgroup_generated
                (FST(product_module (group_carrier G) (\g:K. M)))
                (crossed_homomorphisms G M act),
               SND(product_module (group_carrier G) (\g:K. M))))
             (hcoh_z1_lin G s2 c M act tphi)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `crossed_homomorphisms G M (act:K->B->B) subgroup_of
      FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))) /\
    (!a f. a IN ring_carrier r /\ f IN crossed_homomorphisms G M act
           ==> SND(product_module (group_carrier G) (\g:K. M)) a f IN
               crossed_homomorphisms G M act)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`] SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[product_module; submodule; FST; SND] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST M) ==> tphi x IN group_carrier(FST M)) /\
    (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
           ==> tphi (group_mul (FST M) x y) =
               group_mul (FST M) (tphi x) ((tphi:B->B) y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
           ==> tphi (SND M a x) = SND (M:B group#(A->B->B)) a (tphi x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r (M:B group#(A->B->B),M) tphi` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; GROUP_HOMOMORPHISM;
                SUBSET; FORALL_IN_IMAGE; FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN s2 ==> (c:K->K) s IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                         (c:K->K)` THEN
    ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN crossed_homomorphisms G M act /\ x IN group_carrier G
          ==> (f:K->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g1 g2. (!s. s IN s2 ==> g1 s = g2 s)
            ==> hcoh_cor_fun G s2 (M:B group#(A->B->B)) act g1 =
                hcoh_cor_fun G s2 M act (g2:K->B)`
  (LABEL_TAC "ext") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[hcoh_cor_fun; FUN_EQ_THM;
       RESTRICTION] THEN
    X_GEN_TAC `x:K` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[HCOH_SLIP_IN];
    ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  SUBGOAL_THEN
   `!f. f IN crossed_homomorphisms G M act
        ==> hcoh_z1 G s2 c M act tphi f IN
            crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                   `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                   `tphi:B->B`; `f:K->B`]
                  HCOH_Z1_IN_CROSSED_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HCOH_Z1_LIN_APPLY];
    MAP_EVERY X_GEN_TAC [`f:K->B`; `f':K->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (FST(product_module (group_carrier G)
                                    (\g:K. M:B group#(A->B->B)))) f f' IN
      crossed_homomorphisms G M (act:K->B->B)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `crossed_homomorphisms G M (act:K->B->B) subgroup_of
        FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))` THEN
      REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[HCOH_Z1_LIN_APPLY] THEN REWRITE_TAC[hcoh_z1] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `\s. (tphi:B->B) ((f:K->B) ((c:K->K) s))`;
                   `\s. (tphi:B->B) ((f':K->B) ((c:K->K) s))`]
                  HCOH_COR_FUN_ADD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ext" MATCH_MP_TAC THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST; RESTRICTION] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:K->B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[HCOH_Z1_LIN_APPLY] THEN REWRITE_TAC[hcoh_z1] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `a:A`;
                   `\s. (tphi:B->B) ((f:K->B) ((c:K->K) s))`]
                  HCOH_COR_FUN_SMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ext" MATCH_MP_TAC THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    REWRITE_TAC[product_module; SND; RESTRICTION] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The first cohomology module and the Hecke operator on it.                 *)
(* ------------------------------------------------------------------------- *)

(* The first cohomology module: the quotient of the module of crossed        *)
(* homomorphisms by the submodule of principal crossed homomorphisms         *)
(* (SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS of                             *)
(* Library/group_cohomology.ml).                                             *)
let hcoh_h1_space = new_definition
 `hcoh_h1_space (G:K group) (M:B group#(A->B->B)) (act:K->B->B) =
        quotient_module
         (subgroup_generated (FST(product_module (group_carrier G) (\g:K. M)))
                             (crossed_homomorphisms G M act),
          SND(product_module (group_carrier G) (\g:K. M)))
         (principal_crossed_homomorphisms G M act)`;;

(* The class of a crossed homomorphism in the first cohomology module, its   *)
(* coset of the principal crossed homomorphisms.                             *)
let hcoh_h1pi = new_definition
 `hcoh_h1pi (G:K group) (M:B group#(A->B->B)) (act:K->B->B) (f:K->B) =
        right_coset
         (subgroup_generated (FST(product_module (group_carrier G) (\g:K. M)))
                             (crossed_homomorphisms G M act))
         (principal_crossed_homomorphisms G M act) f`;;

(* The projection is a module epimorphism from the module of crossed         *)
(* homomorphisms onto the first cohomology module, a stronger form of the    *)
(* surjectivity.                                                             *)
let HCOH_H1PI_SURJECTIVE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> module_epimorphism r
             ((subgroup_generated
                (FST(product_module (group_carrier G) (\g:K. M)))
                (crossed_homomorphisms G M act),
               SND(product_module (group_carrier G) (\g:K. M))),
              hcoh_h1_space G M act)
             (hcoh_h1pi G M act)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hcoh_h1_space] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN REWRITE_TAC[hcoh_h1pi] THEN
  REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `submodule r (product_module (group_carrier G) (\g:K. M))
              (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS]; ALL_TAC] THEN
  SUBGOAL_THEN `module r (product_module (group_carrier G)
      (\g:K. M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_SMT_TAC[group_module];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_EPIMORPHISM_RIGHT_COSET THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
    MP_TAC(ISPECL
     [`r:A ring`; `FST(product_module (group_carrier G)
         (\g:K. M:B group#(A->B->B)))`;
      `SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
      `crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
      `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`]
     SUBMODULE_OF_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS] THEN
    ASM_MESON_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET]]);;

(* Crossed homomorphisms with the same class have images of the same class   *)
(* under the Hecke operator; the local lemma th_prin maps principal crossed  *)
(* homomorphisms to principal ones.                                          *)
let HCOH_Z1_DESCENDS = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi f f'.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi /\
        f IN crossed_homomorphisms G M act /\
        f' IN crossed_homomorphisms G M act /\
        hcoh_h1pi G M act f = hcoh_h1pi G M act f'
        ==> hcoh_h1pi G M act (hcoh_z1 G s2 c M act tphi f) =
            hcoh_h1pi G M act (hcoh_z1 G s2 c M act tphi f')`,
  let th_prin = prove
   (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi p.
       group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
       FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
       group_homomorphism (subgroup_generated G s2,subgroup_generated G s1) c /\
       module_homomorphism r (M,M) tphi /\
       hcoh_is_twist s2 c M act tphi /\
       p IN principal_crossed_homomorphisms G M act
       ==> hcoh_z1 G s2 c M act tphi p IN principal_crossed_homomorphisms G M
           act`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; `c:K->K`;
      `H:B group`; `e:A->B->B`; `act:K->B->B`; `tphi:B->B`; `p:K->B`] THEN
    REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE; FST] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
    SUBGOAL_THEN `(tphi:B->B) x IN group_carrier H /\
                  (!y. y IN group_carrier H ==> tphi y IN group_carrier H) /\
                  (!y. y IN group_carrier H
                       ==> tphi(group_inv H y) = group_inv H (tphi y)) /\
                  (!y z. y IN group_carrier H /\ z IN group_carrier H
                         ==> tphi(group_mul H y z) =
                             group_mul H (tphi y) (tphi z))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism (r:A ring) ((H:B group,e:A->B->B),(H,e))
         (tphi:B->B)` THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `group_sum H {right_coset G s2 x | x | x IN group_carrier G}
                (\q. (act:K->B->B) (group_inv G (hcoh_rep q)) (tphi(x:B)))` THEN
    REWRITE_TAC[GROUP_SUM] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
        `(H:B group,e:A->B->B)`;
                   `act:K->B->B`; `(tphi:B->B) x`] HCOH_COR_FUN_COBOUNDARY) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[hcoh_z1; hcoh_cor_fun; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN REWRITE_TAC[FST] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `hcoh_slip G s2 q (g:K) IN s2` MP_TAC THENL
     [ASM_SMT_TAC[HCOH_SLIP_IN]; ALL_TAC] THEN
    SPEC_TAC(`hcoh_slip G s2 q (g:K)`,`s:K`) THEN X_GEN_TAC `s:K` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(c:K->K) s IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           (c:K->K)` THEN
      ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[subgroup_of; SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(act:K->B->B) ((c:K->K) s) x IN group_carrier H /\
                  group_inv H x IN group_carrier H`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `hcoh_is_twist s2 c (H,e:A->B->B) (act:K->B->B) tphi` THEN
    REWRITE_TAC[hcoh_is_twist; FST] THEN ASM_SMT_TAC[]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`r:A ring`;
      `FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
      `SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`; t]
     SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS;
                 SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS] THEN
    DISCH_TAC)
   [`crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
    `principal_crossed_homomorphisms G (M:B group#(A->B->B))
        (act:K->B->B)`] THEN
  SUBGOAL_THEN
   `principal_crossed_homomorphisms G M (act:K->B->B) subgroup_of
    subgroup_generated
     (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
     (crossed_homomorphisms G M act)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hcoh_z1 G s2 c (M:B group#(A->B->B)) act tphi (f:K->B) IN
    crossed_homomorphisms G M act /\
    hcoh_z1 G s2 c M act tphi (f':K->B) IN crossed_homomorphisms G M act`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HCOH_Z1_IN_CROSSED_HOMOMORPHISMS THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `s1:K->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_h1pi] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `tphi:B->B`] MODULE_HOMOMORPHISM_HCOH_Z1_LIN) THEN
  ASM_REWRITE_TAC[module_homomorphism] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPECL [`f:K->B`; `f':K->B`]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; HCOH_Z1_LIN_APPLY] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_div
     (subgroup_generated
      (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G M (act:K->B->B))) f f' IN
    crossed_homomorphisms G M act`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_DIV; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HCOH_Z1_LIN_APPLY] THEN DISCH_TAC THEN
  MATCH_MP_TAC th_prin THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s1:K->bool`] THEN ASM_REWRITE_TAC[]);;

(* The kernel of the projection lies in the kernel of the projection after   *)
(* the Hecke operator on crossed homomorphisms.                              *)
let HCOH_KER_H1PI_LE = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi
        ==> group_kernel
             (subgroup_generated
               (FST(product_module (group_carrier G) (\g:K. M)))
               (crossed_homomorphisms G M act),
              FST(hcoh_h1_space G M act))
             (hcoh_h1pi G M act) SUBSET
            group_kernel
             (subgroup_generated
               (FST(product_module (group_carrier G) (\g:K. M)))
               (crossed_homomorphisms G M act),
              FST(hcoh_h1_space G M act))
             (hcoh_h1pi G M act o hcoh_z1_lin G s2 c M act tphi)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hcoh_h1_space; QUOTIENT_MODULE_ALT;
      FST] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] HCOH_H1PI_SURJECTIVE) THEN
  REWRITE_TAC[hcoh_h1_space; QUOTIENT_MODULE_ALT] THEN
  ASM_REWRITE_TAC[module_epimorphism] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
             CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `tphi:B->B`] MODULE_HOMOMORPHISM_HCOH_Z1_LIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
      `FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
      `SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
      `crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`]
     SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS] THEN
  DISCH_TAC THEN
  REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `x:K->B` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `tphi:B->B`; `x:K->B`;
                 `group_id(subgroup_generated
                   (FST(product_module (group_carrier G)
                         (\g:K. M:B group#(A->B->B))))
                   (crossed_homomorphisms G M (act:K->B->B)))`]
     HCOH_Z1_DESCENDS) THEN
  SUBGOAL_THEN
   `group_id(subgroup_generated
     (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
     (crossed_homomorphisms G M (act:K->B->B))) IN
    crossed_homomorphisms G M act`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID; CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM HCOH_Z1_LIN_APPLY]);;

(* The Hecke operator on the first cohomology module: the class of the image *)
(* under the Hecke operator of a chosen element of the class.                *)
let hcoh_h1 = new_definition
 `hcoh_h1 (G:K group) s2 (c:K->K) (M:B group#(A->B->B)) (act:K->B->B)
          (tphi:B->B) (x:(K->B)->bool) =
        hcoh_h1pi G M act (hcoh_z1 G s2 c M act tphi (@f. f IN x))`;;

(* The Hecke operator on the first cohomology module commutes with the       *)
(* projection.                                                               *)
let HCOH_H1_H1PI = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi f.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi /\
        f IN crossed_homomorphisms G M act
        ==> hcoh_h1 G s2 c M act tphi (hcoh_h1pi G M act f) =
            hcoh_h1pi G M act (hcoh_z1 G s2 c M act tphi f)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`r:A ring`;
      `FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
      `SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`; t]
     SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS;
                 SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS] THEN
    DISCH_TAC)
   [`crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
    `principal_crossed_homomorphisms G (M:B group#(A->B->B))
        (act:K->B->B)`] THEN
  SUBGOAL_THEN
   `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)
       subgroup_of
    subgroup_generated
     (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
     (crossed_homomorphisms G M act)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_h1] THEN
  ABBREV_TAC `y = @g:K->B. g IN hcoh_h1pi G (M:B group#(A->B->B)) (act:K->B->B)
      f` THEN
  SUBGOAL_THEN `(y:K->B) IN hcoh_h1pi G (M:B group#(A->B->B)) (act:K->B->B) f`
  (MP_TAC o REWRITE_RULE[hcoh_h1pi; RIGHT_COSET_AS_IMAGE; IN_IMAGE]) THENL
   [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `f:K->B` THEN
    REWRITE_TAC[hcoh_h1pi; RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC
     `group_id(subgroup_generated
       (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
       (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)))` THEN
    ASM_SMT_TAC[subgroup_of; GROUP_MUL_LID;
                  CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:K->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(p:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B))
      (act:K->B->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `tphi:B->B`; `y:K->B`; `f:K->B`] HCOH_Z1_DESCENDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `group_mul
     (subgroup_generated
      (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B))) p f IN
    crossed_homomorphisms G M act`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[hcoh_h1pi] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
               GROUP_MUL_RID; CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* It is a module homomorphism of the first cohomology module.               *)
let MODULE_HOMOMORPHISM_HCOH_H1 = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi
        ==> module_homomorphism r (hcoh_h1_space G M act,hcoh_h1_space G M act)
                                (hcoh_h1 G s2 c M act tphi)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`r:A ring`;
      `FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
      `SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`; t]
     SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS;
                 SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS] THEN
    DISCH_TAC)
   [`crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
    `principal_crossed_homomorphisms G (M:B group#(A->B->B))
        (act:K->B->B)`] THEN
  SUBGOAL_THEN
   `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)
       subgroup_of
    subgroup_generated
     (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
     (crossed_homomorphisms G M act)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (product_module (group_carrier G) (\g:K. M))
              (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)) /\
    module r (product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS];
       ALL_TAC] THEN
    MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_SMT_TAC[group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r ((subgroup_generated (FST(product_module
      (group_carrier G) (\g:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B))),
          (SND(product_module (group_carrier G)
          (\g:K. M:B group#(A->B->B)))))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] HCOH_H1PI_SURJECTIVE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `tphi:B->B`] HCOH_KER_H1PI_LE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `tphi:B->B`] MODULE_HOMOMORPHISM_HCOH_Z1_LIN) THEN
  ASM_REWRITE_TAC[hcoh_h1_space; QUOTIENT_MODULE_ALT; FST] THEN
  REWRITE_TAC[GSYM QUOTIENT_MODULE_ALT; module_epimorphism;
              group_epimorphism] THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated (FST(product_module
      (group_carrier G) (\g:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)))`;
          `(SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))`;
    `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
    `(quotient_group (subgroup_generated (FST(product_module (group_carrier G)
        (\g:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)))
      (principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)))`;
    `SND(quotient_module ((subgroup_generated (FST(product_module
        (group_carrier G) (\g:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B))),
          (SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))))
      (principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)))`;
    `hcoh_h1pi G (M:B group#(A->B->B)) (act:K->B->B) o
     hcoh_z1_lin G s2 c M act tphi`] QUOTIENT_MODULE_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(product_module (group_carrier G)
         (\g:K. M:B group#(A->B->B)))`; `SND(product_module (group_carrier G)
         (\g:K. M:B group#(A->B->B)))`;
        `crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
        `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`]
       SUBMODULE_OF_SUBGROUP_GENERATED) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS] THEN
      ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `((subgroup_generated (FST(product_module (group_carrier G)
          (\g:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B))),
          (SND(product_module (group_carrier G)
          (\g:K. M:B group#(A->B->B)))))` THEN
      ASM_REWRITE_TAC[QUOTIENT_MODULE_ALT; FST];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `group_kernel ((subgroup_generated (FST(product_module
        (group_carrier G) (\g:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B))),
       (quotient_group (subgroup_generated (FST(product_module (group_carrier G)
           (\g:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)))
      (principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B))))
      (hcoh_h1pi G (M:B group#(A->B->B)) (act:K->B->B))` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `p:K->B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; hcoh_h1pi] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET;
        SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP]
        THEN
    SUBGOAL_THEN `group_homomorphism ((subgroup_generated (FST(product_module
        (group_carrier G) (\g:K. M:B group#(A->B->B))))
        (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B))),
         (quotient_group (subgroup_generated (FST(product_module
             (group_carrier G) (\g:K. M:B group#(A->B->B))))
        (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)))
        (principal_crossed_homomorphisms G (M:B group#(A->B->B))
            (act:K->B->B))))
        (hcoh_h1pi G (M:B group#(A->B->B)) (act:K->B->B))` MP_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[hcoh_h1pi] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(p:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B))
        (act:K->B->B)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET; SUBSET];
         ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_ID; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 group_div; GROUP_INV_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:((K->B)->bool)->((K->B)->bool)`
    STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[QUOTIENT_MODULE_ALT; FST]) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `gg:((K->B)->bool)->((K->B)->bool)` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `((subgroup_generated (FST(product_module
       (group_carrier G) (\g:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B))),
          (SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))))`;
      `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`]
      MODULE_QUOTIENT_MODULE) THEN
    REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(product_module (group_carrier G)
        (\g:K. M:B group#(A->B->B)))`; `SND(product_module (group_carrier G)
        (\g:K. M:B group#(A->B->B)))`;
      `crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
      `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`]
     SUBMODULE_OF_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS] THEN
    ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `x:(K->B)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?y. y IN crossed_homomorphisms G (M:B group#(A->B->B))
      (act:K->B->B) /\
                    x = hcoh_h1pi G M act y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `tphi:B->B`; `y:K->B`] HCOH_H1_H1PI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[hcoh_h1pi; CARRIER_SUBGROUP_GENERATED_SUBGROUP; o_THM;
               HCOH_Z1_LIN_APPLY]);;

(* ------------------------------------------------------------------------- *)
(* The norm map and the Hecke operator on invariants.                        *)
(* ------------------------------------------------------------------------- *)

(* The norm map on M: a |-> the sum over the right cosets q of rep(q)^-1 .   *)
(* tphi(a).                                                                  *)
let hcoh_norm0 = new_definition
 `hcoh_norm0 (G:K group) s2 (M:B group#(A->B->B)) (act:K->B->B) (tphi:B->B) =
        \a:B. group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
                        (\q. act (group_inv G (hcoh_rep q)) (tphi a))`;;

(* The value of the norm map.                                                *)
let HCOH_NORM0_APPLY = prove
 (`!G s2 (M:B group#(A->B->B)) (act:K->B->B) tphi a.
        hcoh_norm0 G s2 M act tphi a =
        group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
                  (\q. act (group_inv G (hcoh_rep q)) (tphi a))`,
  REWRITE_TAC[hcoh_norm0]);;

(* If s2 has finite index and tphi is a module endomorphism of M, so is the  *)
(* norm map.                                                                 *)
let MODULE_HOMOMORPHISM_HCOH_NORM0 = prove
 (`!r G s2 (M:B group#(A->B->B)) (act:K->B->B) tphi.
        group_module r G M act /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        module_homomorphism r (M,M) tphi
        ==> module_homomorphism r (M,M) (hcoh_norm0 G s2 M act tphi)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `s2:K->bool`; `H:B group`; `e:A->B->B`;
    `act:K->B->B`; `tphi:B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
  UNDISCH_TAC
   `module_homomorphism (r:A ring) ((H:B group,e:A->B->B),(H,e))
       (tphi:B->B)` THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
      CONJ_ASSOC] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. hcoh_norm0 G s2 (H:B group,e:A->B->B) (act:K->B->B) tphi a =
        hcoh_cor_fun G s2 (H,e) act (\s:K. (tphi:B->B) a) (group_id G)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[HCOH_NORM0_APPLY; hcoh_cor_fun; RESTRICTION; GROUP_ID; FST];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[hcoh_cor_fun; RESTRICTION; GROUP_ID; GROUP_SUM; FST];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
                   `(H:B group,e:A->B->B)`; `act:K->B->B`;
                   `\s:K. (tphi:B->B) x`; `\s:K. (tphi:B->B) y`]
                  HCOH_COR_FUN_ADD) THEN
    ASM_SIMP_TAC[FST] THEN
    DISCH_THEN(MP_TAC o C AP_THM `group_id G:K`) THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST; RESTRICTION; GROUP_ID];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
                   `(H:B group,e:A->B->B)`; `act:K->B->B`; `a:A`;
                   `\s:K. (tphi:B->B) x`] HCOH_COR_FUN_SMUL) THEN
    ASM_SIMP_TAC[FST; SND] THEN
    DISCH_THEN(MP_TAC o C AP_THM `group_id G:K`) THEN
    REWRITE_TAC[product_module; SND; RESTRICTION; GROUP_ID]]);;

