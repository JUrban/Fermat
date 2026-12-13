(* ========================================================================= *)
(* Abelian groups with bounded quotients by the powers of a number.          *)
(*                                                                           *)
(* General lemmas on groups; no curve occurs. For an abelian group G, a      *)
(* number N and a bound B:                                                   *)
(*                                                                           *)
(*  - BOUNDED_QUOTIENT_COVER_SPLIT: let S be a family of commuting           *)
(*    endomorphisms of G closed under composition, and suppose that at most  *)
(*    B elements r represent G in the sense that every x has r, f in S and   *)
(*    w with f (x / r) = w^(N^(B+1)). Then every x has f in S, i <= B, t and *)
(*    w with t^(N^i) = 1 and f x = t * w^N. (Among the B + 1 elements        *)
(*    x^(N^i), i <= B, two have the same representative.)                    *)
(*  - BOUNDED_QUOTIENT_SPLIT: the case of the identity alone: if for every   *)
(*    m at most B elements represent G modulo the (q^m)-th powers, then      *)
(*    every x is t * w^(q^k) with t of q-power order, for every k.           *)
(*  - TWO_KERNELS_PRIME_TO_ORDER: the end game of a descent with two         *)
(*    subgroups K1, K2 (kernels of specializations) that have no q-power     *)
(*    torsion, are q-divisible and hold the M-th powers of the elements      *)
(*    fixed by an endomorphism.                                              *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

let mg_bounded_quotients_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/grouptheory.ml";;

let mg_bounded_quotients_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Identities in groups.                                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_MUL_DIV_SAME = prove
 (`!G (a:A) c.
        a IN group_carrier G /\ c IN group_carrier G
        ==> group_mul G (group_div G a c) c = a /\
            group_div G (group_mul G a c) c = a`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RINV; GROUP_MUL_RID]);;

let GROUP_HOMOMORPHISM_SELF_IN = prove
 (`!G (f:A->A) a.
        group_homomorphism (G,G) f /\ a IN group_carrier G
        ==> f a IN group_carrier G`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]);;

let ABELIAN_GROUP_POW_OF_DIV = prove
 (`!G (a:A) b n.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G
        ==> group_pow G (group_div G a b) n =
            group_div G (group_pow G a n) (group_pow G b n)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_div; ABELIAN_GROUP_MUL_POW; GROUP_INV; GROUP_INV_POW]);;

let GROUP_POW_EXP_SUC = prove
 (`!G (x:A) N i.
        x IN group_carrier G
        ==> group_pow G x (N EXP (SUC i)) =
            group_pow G (group_pow G x N) (N EXP i)`,
  SIMP_TAC[EXP; GROUP_POW_MUL]);;

let GROUP_POW_EXP_ADD_POW = prove
 (`!G (x:A) N d i.
        x IN group_carrier G
        ==> group_pow G x (N EXP (d + i)) =
            group_pow G (group_pow G x (N EXP d)) (N EXP i)`,
  SIMP_TAC[EXP_ADD; GROUP_POW_MUL]);;

let GROUP_DIV_DIV_MUL_SAME = prove
 (`!G (a:A) b c.
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
        ==> group_mul G (group_div G (group_div G a c) (group_div G b c)) b =
            a`,
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* If X^(N^i) = W^(N^(e+i+1)) * X^(N^(d+i+1)) in an abelian group, then X is *)
(* t * w^N with t^(N^i) = 1.                                                 *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_POWER_SPLIT = prove
 (`!G (X:A) W N i d e.
        abelian_group G /\ X IN group_carrier G /\ W IN group_carrier G /\
        group_pow G X (N EXP i) =
        group_mul G (group_pow G W (N EXP (e + SUC i)))
                    (group_pow G X (N EXP (d + SUC i)))
        ==> ?t w. t IN group_carrier G /\ w IN group_carrier G /\
                  group_pow G t (N EXP i) = group_id G /\
                  X = group_mul G t (group_pow G w N)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `w:A = group_mul G (group_pow G W (N EXP e)) (group_pow G X (N EXP d))` THEN
  SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (group_pow G (w:A) N) (N EXP i) = group_pow G X (N EXP i)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_EXP_SUC] THEN EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GSYM GROUP_POW_EXP_ADD_POW];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`group_div G (X:A) (group_pow G w N)`; `w:A`] THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_POW; GROUP_MUL; ABELIAN_GROUP_POW_OF_DIV;
               GROUP_DIV_REFL; GROUP_MUL_DIV_SAME]);;

let GROUP_HOMOMORPHISM_COMPOSE_DIV_POW = prove
 (`!G (f:A->A) g x r n.
        group_homomorphism (G,G) f /\ group_homomorphism (G,G) g /\
        x IN group_carrier G /\ r IN group_carrier G
        ==> f (g (group_div G (group_pow G x n) r)) =
            group_div G (group_pow G (f (g x)) n) (f (g r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!a. a IN group_carrier G ==> (f:A->A) a IN group_carrier G) /\
    (!a. a IN group_carrier G ==> (g:A->A) a IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_SELF_IN]; ALL_TAC] THEN
  MAP_EVERY (fun t ->
     MP_TAC(ISPECL [`G:A group`; `G:A group`; t] GROUP_HOMOMORPHISM_DIV) THEN
     MP_TAC(ISPECL [`G:A group`; `G:A group`; t] GROUP_HOMOMORPHISM_POW) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC)
   [`f:A->A`; `g:A->A`] THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The split for a commuting family of endomorphisms: the pigeonhole on the  *)
(* elements x^(N^i), i <= B.                                                 *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_QUOTIENT_COVER_SPLIT = prove
 (`!(G:A group) (S:(A->A)->bool) N B R.
        abelian_group G /\
        (!f. f IN S ==> group_homomorphism (G,G) f) /\
        (!f g. f IN S /\ g IN S ==> (f o g) IN S) /\
        (!f g x. f IN S /\ g IN S /\ x IN group_carrier G
                 ==> f (g x) = g (f x)) /\
        FINITE R /\ CARD R <= B /\
        (!x. x IN group_carrier G
             ==> ?r f w. r IN R /\ r IN group_carrier G /\ f IN S /\
                         w IN group_carrier G /\
                         f (group_div G x r) =
                         group_pow G w (N EXP (B + 1)))
        ==> !x. x IN group_carrier G
                ==> ?f i t w. f IN S /\ i <= B /\
                              t IN group_carrier G /\
                              w IN group_carrier G /\
                              group_pow G t (N EXP i) = group_id G /\
                              f x = group_mul G t (group_pow G w N)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab hom clo com fin card cov" THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. ?r f w. r IN R /\ r IN group_carrier G /\ f IN S /\
                w IN group_carrier G /\
                (f:A->A) (group_div G (group_pow G x (N EXP i)) r) =
                group_pow G w (N EXP (B + 1))`
  MP_TAC THENL
   [GEN_TAC THEN USE_THEN "cov" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`rr:num->A`; `ff:num->A->A`; `ww:num->A`] THEN
  DISCH_THEN(LABEL_TAC "sk") THEN
  SUBGOAL_THEN `?i j. i < j /\ j <= B /\ (rr:num->A) i = rr j`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rr:num->A`; `0..B`] CARD_IMAGE_INJ) THEN
    MP_TAC(ISPECL [`IMAGE (rr:num->A) (0..B)`; `R:A->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; SUBSET; FORALL_IN_IMAGE;
                    IN_NUMSEG; LE_0] THEN
    ASM_CASES_TAC
     `!a b. a <= B /\ b <= B /\ (rr:num->A) a = rr b ==> a = b` THEN
    ASM_REWRITE_TAC[] THENL
     [REPEAT DISCH_TAC THEN SUBGOAL_THEN `F` CONTR_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`CARD (IMAGE (rr:num->A) (0..B)) = (B + 1) - 0`;
        `CARD (IMAGE (rr:num->A) (0..B)) <= CARD(R:A->bool)`;
        `CARD(R:A->bool) <= B`] THEN
      ARITH_TAC;
      DISCH_THEN(K ALL_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
       `~(a:num = b) ==> a < b \/ b < a`)) THENL
       [MAP_EVERY EXISTS_TAC [`a:num`; `b:num`] THEN ASM_REWRITE_TAC[];
        MAP_EVERY EXISTS_TAC [`b:num`; `a:num`] THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `i <= B /\ ?d e. j = d + SUC i /\ B + 1 = e + SUC i`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC; MAP_EVERY EXISTS_TAC [`j - SUC i`; `B - i`]] THEN
    MAP_EVERY UNDISCH_TAC [`i < j`; `j <= B`] THEN ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "sk" (fun th ->
    STRIP_ASSUME_TAC(SPEC `i:num` th) THEN
    STRIP_ASSUME_TAC(SPEC `j:num` th)) THEN
  UNDISCH_THEN `(rr:num->A) i = rr j` SUBST_ALL_TAC THEN
  ABBREV_TAC `f:A->A = ff (i:num)` THEN ABBREV_TAC `g:A->A = ff (j:num)` THEN
  ABBREV_TAC `u:A = ww (i:num)` THEN ABBREV_TAC `v:A = ww (j:num)` THEN
  ABBREV_TAC `r:A = rr (j:num)` THEN
  UNDISCH_THEN `j = d + SUC i` SUBST_ALL_TAC THEN
  UNDISCH_THEN `B + 1 = e + SUC i` SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (G,G) (f:A->A) /\ group_homomorphism (G,G) (g:A->A)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) (f (x:A)) = f (g x) /\ g (f (r:A)) = f (g r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "com" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div G (group_pow G (f ((g:A->A) (x:A))) (N EXP i)) (f (g (r:A))) =
    group_pow G (g (u:A)) (N EXP (e + SUC i))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `g:A->A`; `f:A->A`; `x:A`; `r:A`; `N EXP i`]
      GROUP_HOMOMORPHISM_COMPOSE_DIV_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div G (group_pow G ((f:A->A) ((g:A->A) (x:A))) (N EXP (d + SUC i)))
                (f (g (r:A))) =
    group_pow G (f (v:A)) (N EXP (e + SUC i))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `f:A->A`; `g:A->A`; `x:A`; `r:A`;
                   `N EXP (d + SUC i)`]
      GROUP_HOMOMORPHISM_COMPOSE_DIV_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW];
    ALL_TAC] THEN
  ABBREV_TAC `X:A = f ((g:A->A) x)` THEN
  SUBGOAL_THEN
   `(X:A) IN group_carrier G /\ (f:A->A) (g (r:A)) IN group_carrier G /\
    (g:A->A) u IN group_carrier G /\ (f:A->A) v IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN ASM_SMT_TAC[GROUP_HOMOMORPHISM_SELF_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `X:A`; `group_div G ((g:A->A) u) ((f:A->A) v)`;
    `N:num`; `i:num`; `d:num`; `e:num`] ABELIAN_GROUP_POWER_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_DIV; ABELIAN_GROUP_POW_OF_DIV] THEN
    MP_TAC(ISPECL
     [`G:A group`; `group_pow G (X:A) (N EXP i)`;
      `group_pow G (X:A) (N EXP (d + SUC i))`; `(f:A->A) (g (r:A))`]
     GROUP_DIV_DIV_MUL_SAME) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`(f:A->A) o (g:A->A)`; `i:num`; `t:A`; `w:A`] THEN
  ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Roots in a q-divisible subgroup without q-power torsion: the root of an   *)
(* element fixed by an endomorphism s is fixed by s.                         *)
(* ------------------------------------------------------------------------- *)

let PRIME_POWER_FACTOR = prove
 (`!q M. 2 <= q /\ ~(M = 0) ==> ?a u. M = q EXP a * u /\ ~(q divides u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `q:num`] FACTORIZATION_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` SUBST_ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `u:num`] THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `SUC a`) THEN
  REWRITE_TAC[LT; EXP] THEN UNDISCH_TAC `q divides u` THEN
  SPEC_TAC(`q EXP a`,`e:num`) THEN GEN_TAC THEN CONV_TAC NUMBER_RULE);;

let SUBGROUP_PRIME_POWER_ROOT = prove
 (`!(J:A group) K q.
        K subgroup_of J /\
        (!x. x IN K ==> ?z. z IN K /\ group_pow J z q = x)
        ==> !b x. x IN K ==> ?z. z IN K /\ group_pow J z (q EXP b) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN K ==> x IN group_carrier J` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  INDUCT_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THENL
   [EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[EXP; GROUP_POW_1];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `!x:A. x IN K ==> ?z. z IN K /\ group_pow J z q = x` THEN
    DISCH_THEN(MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_EXP_SUC]]);;

let SUBGROUP_FIXED_ROOT_POWER = prove
 (`!(J:A group) K s h q a u x.
        abelian_group J /\ K subgroup_of J /\
        group_homomorphism (J,J) s /\ group_homomorphism (J,J) h /\
        (!z. z IN group_carrier J ==> h (s z) = s (h z)) /\
        (!x. x IN K ==> s x IN K) /\
        (!z. z IN group_carrier J /\ s z = z
             ==> group_pow J z (q EXP a * u) IN K) /\
        (!x n. x IN K /\ group_pow J x (q EXP n) = group_id J
               ==> x = group_id J) /\
        (!x. x IN K ==> ?z. z IN K /\ group_pow J z q = x) /\
        x IN K /\ s x = x
        ==> group_pow J (h x) u IN K`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab ks hs hh com st fp nt dv xk sx" THEN
  SUBGOAL_THEN `!x:A. x IN K ==> x IN group_carrier J` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`J:A group`; `K:A->bool`; `q:num`]
    SUBGROUP_PRIME_POWER_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:num`; `x:A`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `group_pow J ((s:A->A) z) (q EXP a) = x` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->A) z = z` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`J:A group`; `(s:A->A) z`; `z:A`] GROUP_DIV_EQ_ID) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "nt" MATCH_MP_TAC THEN EXISTS_TAC `a:num` THEN
    ASM_SIMP_TAC[IN_SUBGROUP_DIV; ABELIAN_GROUP_POW_OF_DIV; GROUP_DIV_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->A) z IN group_carrier J /\ (s:A->A) (h z) = h z`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_SELF_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow J ((h:A->A) x) u = group_pow J (h (z:A)) (q EXP a * u)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[GROUP_POW_MUL; GROUP_HOMOMORPHISM_POW];
    USE_THEN "fp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let SUBGROUP_POW_MUL_CANCEL = prove
 (`!(J:A group) K a b u.
        abelian_group J /\ K subgroup_of J /\
        a IN group_carrier J /\ b IN group_carrier J /\
        group_pow J (group_mul J a b) u IN K
        ==> (group_pow J a u IN K ==> group_pow J b u IN K) /\
            (group_pow J b u IN K ==> group_pow J a u IN K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `group_pow J (b:A) u =
      group_div J (group_pow J (group_mul J b a) u) (group_pow J a u)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_MUL_DIV_SAME];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul J (b:A) a = group_mul J a b` SUBST1_TAC THENL
     [ASM_MESON_TAC[abelian_group]; ASM_SIMP_TAC[IN_SUBGROUP_DIV]];
    SUBGOAL_THEN
     `group_pow J (a:A) u =
      group_div J (group_pow J (group_mul J a b) u) (group_pow J b u)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_MUL_DIV_SAME];
      ASM_SIMP_TAC[IN_SUBGROUP_DIV]]]);;

(* ------------------------------------------------------------------------- *)
(* J abelian, G a subgroup (the rational elements), c in G of finite order;  *)
(* K1, K2 subgroups without q-power torsion and q-divisible; s1, s2          *)
(* endomorphisms that fix G pointwise, with si Ki in Ki and                  *)
(* z^Mi in Ki for every z fixed by si; E a set of endomorphisms h that       *)
(* commute with s1, s2 and carry c to a power c^n, q not dividing n. If y    *)
(* lies in G and K1, y * c lies in K2, and for every a some h in E carries   *)
(* y to t * w^(q^a) with t, w in G and t of q-power order, then q does not   *)
(* divide the order of c.                                                    *)
(* ------------------------------------------------------------------------- *)

let TWO_KERNELS_PRIME_TO_ORDER = prove
 (`!(J:A group) G K1 K2 s1 s2 (E:(A->A)->bool) q c y M1 M2.
        abelian_group J /\ prime q /\
        G subgroup_of J /\ K1 subgroup_of J /\ K2 subgroup_of J /\
        group_homomorphism (J,J) s1 /\ group_homomorphism (J,J) s2 /\
        (!x. x IN G ==> s1 x = x /\ s2 x = x) /\
        (!x. x IN K1 ==> s1 x IN K1) /\ (!x. x IN K2 ==> s2 x IN K2) /\
        ~(M1 = 0) /\ ~(M2 = 0) /\
        (!z. z IN group_carrier J /\ s1 z = z ==> group_pow J z M1 IN K1) /\
        (!z. z IN group_carrier J /\ s2 z = z ==> group_pow J z M2 IN K2) /\
        (!x n. x IN K1 /\ group_pow J x (q EXP n) = group_id J
               ==> x = group_id J) /\
        (!x n. x IN K2 /\ group_pow J x (q EXP n) = group_id J
               ==> x = group_id J) /\
        (!x. x IN K1 ==> ?z. z IN K1 /\ group_pow J z q = x) /\
        (!x. x IN K2 ==> ?z. z IN K2 /\ group_pow J z q = x) /\
        (!h. h IN E
             ==> group_homomorphism (J,J) h /\
                 (!z. z IN group_carrier J
                      ==> h (s1 z) = s1 (h z) /\ h (s2 z) = s2 (h z)) /\
                 ?n. ~(q divides n) /\ h c = group_pow J c n) /\
        c IN G /\ ~(group_element_order J c = 0) /\
        y IN G /\ y IN K1 /\ group_mul J y c IN K2 /\
        (!a. ?h n t w. h IN E /\ t IN G /\ w IN G /\
                       group_pow J t (q EXP n) = group_id J /\
                       h y = group_mul J t (group_pow J w (q EXP a)))
        ==> ~(q divides group_element_order J c)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab pq gs k1s k2s hs1 hs2 fix st1 st2 m1 m2 fp1 fp2 nt1 nt2 \
             dv1 dv2 mult cg ord yg yk1 yck2 split" THEN
  REMOVE_THEN "nt1" (LABEL_TAC "nt1" o EQT_INTRO) THEN
  REMOVE_THEN "nt2" (LABEL_TAC "nt2" o EQT_INTRO) THEN
  GEN_REWRITE_TAC RAND_CONV [divides] THEN
  GEN_REWRITE_TAC I [TAUT `~p <=> p ==> F`] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (LABEL_TAC "oq")) THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "ord" MP_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `M1 * M2`] PRIME_POWER_FACTOR) THEN
  ASM_SIMP_TAC[PRIME_GE_2; MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `u:num`
    (CONJUNCTS_THEN2 (LABEL_TAC "mm") (LABEL_TAC "qu")))) THEN
  SUBGOAL_THEN
   `(!z:A. z IN group_carrier J /\ s1 z = z
           ==> group_pow J z (q EXP a * u) IN K1) /\
    (!z:A. z IN group_carrier J /\ s2 z = z
           ==> group_pow J z (q EXP a * u) IN K2)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "mm" (SUBST1_TAC o SYM) THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_MUL; IN_SUBGROUP_POW];
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GROUP_POW_MUL; IN_SUBGROUP_POW]];
    ALL_TAC] THEN
  REMOVE_THEN "split" (MP_TAC o SPEC `a:num`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:A->A`; `n:num`; `t:A`; `w:A`] THEN STRIP_TAC THEN
  USE_THEN "mult" (MP_TAC o SPEC `h:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hcom")
    (X_CHOOSE_THEN `nh:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(!x:A. x IN G ==> x IN group_carrier J) /\
    (!x:A. x IN K1 ==> x IN group_carrier J) /\
    (!x:A. x IN K2 ==> x IN group_carrier J)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A) IN group_carrier J /\ (w:A) IN group_carrier J /\
    (y:A) IN group_carrier J /\ (c:A) IN group_carrier J`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow J ((h:A->A) y) u IN K1` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`J:A group`; `K1:A->bool`; `s1:A->A`; `h:A->A`; `q:num`; `a:num`]
     SUBGROUP_FIXED_ROOT_POWER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow J (t:A) u IN K1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`J:A group`; `K1:A->bool`; `t:A`;
                   `group_pow J (w:A) (q EXP a)`; `u:num`]
      SUBGROUP_POW_MUL_CANCEL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[GROUP_POW_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `t:A = group_id J` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`J:A group`; `t:A`; `u:num`; `q EXP n`]
      GROUP_POW_COPRIME_EQ_ID) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COPRIME_EXP THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "nt1" (MATCH_MP_TAC o EQT_ELIM) THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->A) y = group_pow J w (q EXP a)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow J ((h:A->A) (group_mul J y c)) u IN K2`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`J:A group`; `K2:A->bool`; `s2:A->A`; `h:A->A`; `q:num`; `a:num`]
     SUBGROUP_FIXED_ROOT_POWER) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->A) (group_mul J y c) =
    group_mul J (group_pow J w (q EXP a)) (group_pow J c nh)`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_MUL]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `group_pow J (group_pow J (c:A) nh) u IN K2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`J:A group`; `K2:A->bool`; `group_pow J (w:A) (q EXP a)`;
                   `group_pow J (c:A) nh`; `u:num`]
      SUBGROUP_POW_MUL_CANCEL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW];
      SUBGOAL_THEN `group_pow J (group_pow J (w:A) (q EXP a)) u IN K2`
       (fun th -> SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[GROUP_POW_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow J (c:A) ((nh * u) * d) IN K2` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_pow J (c:A) ((nh * u) * d) =
      group_pow J (group_pow J (group_pow J c nh) u) d`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_POW; GROUP_POW; GSYM MULT_ASSOC];
      ASM_SIMP_TAC[IN_SUBGROUP_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow J (c:A) ((nh * u) * d) = group_id J` MP_TAC THENL
   [USE_THEN "nt2" (MATCH_MP_TAC o EQT_ELIM) THEN EXISTS_TAC `1` THEN
    ASM_SIMP_TAC[GROUP_POW_POW; EXP_1] THEN ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_RMUL2_EQ; PRIME_DIVPROD_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The case of the identity alone: bounded quotients by the q^m-th powers.   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_bounded_quotients_saved_interface;;
type_invention_error := mg_bounded_quotients_saved_tie;;
