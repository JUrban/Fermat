(* ========================================================================= *)
(* The transfer (Verlagerung) of homomorphisms into abelian groups, Mackey's *)
(* double coset formula, and the maps that correspondences between groups    *)
(* induce on homomorphisms.                                                  *)
(*                                                                           *)
(* For a subgroup h of finite index in a group G and a homomorphism f from h *)
(* to an abelian group A, the transfer of f is the homomorphism from G to A  *)
(*                                                                           *)
(*   group_transfer G h A f g = the sum over the left cosets X of h of       *)
(*                              f(r(g X)^-1 g r(X))                          *)
(*                                                                           *)
(* (r a choice of representatives: group_transfer_element of                 *)
(* Library/group_cohomology.ml); it is the corestriction in degree 1 for the *)
(* trivial action (GROUP_CORESTRICTION_COCHAIN_1_TRIVIAL). The file proves:  *)
(*                                                                           *)
(*   GROUP_TRANSFER_REPRESENTATIVES: the sum may be taken over any finite    *)
(*   system of representatives r(i), i in t, of the cosets, with the         *)
(*   permutation p of t that g induces: f(r(p i)^-1 g r(i)).                 *)
(*                                                                           *)
(*   GROUP_TRANSFER_NATURAL: for a homomorphism c from G1 to G whose image   *)
(*   meets every coset of h, the transfer of f at c(u) is the transfer of    *)
(*   f o c from the preimage of h, at u. The cosets of a preimage are        *)
(*   counted by CARD_LEFT_COSETS_HOMOMORPHIC_PREIMAGE, and the image meets   *)
(*   every coset exactly when the two indices agree                          *)
(*   (GROUP_HOMOMORPHISM_MEETS_COSETS,                                       *)
(*   GROUP_HOMOMORPHISM_PREIMAGE_LEFT_COSETS_CARD).                          *)
(*                                                                           *)
(*   GROUP_TRANSFER_TRANSITIVE: for subgroups k inside l the transfer from k *)
(*   to G is the transfer from l to G of the transfer from k to l.           *)
(*                                                                           *)
(*   GROUP_TRANSFER_HOMOMORPHISM: the transfer of f is a homomorphism of G   *)
(*   (GROUP_HOMOMORPHISM_TRANSFER of Library/central_extensions.ml is this   *)
(*   statement with the sum written out); it is multiplicative in f          *)
(*   (GROUP_TRANSFER_MUL, GROUP_TRANSFER_SUM).                               *)
(*                                                                           *)
(*   GROUP_TRANSFER_RESTRICTION: corestriction after restriction: the        *)
(*   transfer of the restriction of a homomorphism f of G is f to the power  *)
(*   of the index (GROUP_TRANSFER_RESTRICTION_GEN: through an intermediate   *)
(*   subgroup; GROUP_TRANSFER_WHOLE: the index 1).                           *)
(*                                                                           *)
(*   GROUP_TRANSFER_CONJUGATE: the transfer from a h a^-1 of                 *)
(*   x |-> f(a^-1 x a) is the transfer from h of f.                          *)
(*                                                                           *)
(*   GROUP_TRANSFER_MACKEY: the double coset formula of Mackey along a       *)
(*   homomorphism c from G1 to G: for a finite set s of representatives of   *)
(*   the double cosets c(G1) a h, the transfer of f at c(u) is the sum over  *)
(*   a in s of the transfers from {z | a^-1 c(z) a in h} of                  *)
(*   z |-> f(a^-1 c(z) a) (GROUP_TRANSFER_MACKEY_2: two double cosets). For  *)
(*   the inclusion of a subgroup k this is the sum over the double cosets    *)
(*   k d h of Library/double_cosets.ml of the transfers from the stabilisers *)
(*   k INTER r(d) h r(d)^-1, for any choice r of representatives             *)
(*   (GROUP_TRANSFER_DOUBLE_COSETS).                                         *)
(*                                                                           *)
(* A correspondence from G to G' is a subgroup k of finite index in G with a *)
(* homomorphism c from k to G'. It sends a homomorphism f on G' to the       *)
(* transfer of f o c,                                                        *)
(*                                                                           *)
(*   group_transfer_pullback G k c A f,                                      *)
(*                                                                           *)
(* a homomorphism of G (GROUP_TRANSFER_PULLBACK_HOMOMORPHISM).               *)
(*                                                                           *)
(*   GROUP_TRANSFER_PULLBACK_COMPOSE: the composition of correspondences: if *)
(*   c1(k1) meets every coset of k2, the composite of the maps of (k1,c1)    *)
(*   and (k2,c2) is the map of ({x in k1 | c1 x in k2}, c2 o c1).            *)
(*                                                                           *)
(*   GROUP_TRANSFER_PULLBACK_MACKEY: in general the composite is the sum,    *)
(*   over representatives a of the double cosets c1(k1) a k2, of the maps of *)
(*   ({x in k1 | a^-1 c1(x) a in k2}, x |-> c2(a^-1 c1(x) a)).               *)
(*                                                                           *)
(*   GROUP_TRANSFER_PULLBACK_EQ: the map depends on c only through its       *)
(*   values on k.                                                            *)
(*                                                                           *)
(* For subgroups h, k of a group G and an element a, the operator of the     *)
(* double coset h a k on H^1 with trivial coefficients (restriction,         *)
(* conjugation, corestriction: Shimura, Introduction to the Arithmetic       *)
(* Theory of Automorphic Functions, 3.1 and 8.3; Rhie and Whaples, Hecke     *)
(* operators in cohomology of groups, J. Math. Soc. Japan 22, 1970) is the   *)
(* map of the correspondence (h INTER a k a^-1, x |-> a^-1 x a) from h to k, *)
(*                                                                           *)
(*   group_double_coset_transfer G h k a A f,                                *)
(*                                                                           *)
(* a homomorphism of h for a homomorphism f of k                             *)
(* (GROUP_DOUBLE_COSET_TRANSFER_HOMOMORPHISM); the restriction to h of the   *)
(* transfer from k is the sum of these operators over the double cosets      *)
(* (GROUP_TRANSFER_DOUBLE_COSET_TRANSFERS).                                  *)
(* ========================================================================= *)

needs "Library/group_cohomology.ml";;
needs "Library/double_cosets.ml";;

let transfer_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The transfer, and a rearrangement lemma for finite sums in an abelian     *)
(* group: a permutation of the index set may be applied to one factor.       *)
(* ------------------------------------------------------------------------- *)

let group_transfer = new_definition
 `group_transfer (G:K group) h (A:B group) (f:K->B) g =
     group_sum A {left_coset G x h |x| x IN group_carrier G}
                 (\X. f(group_transfer_element G g X))`;;

let GROUP_TRANSFER = prove
 (`!(G:K group) h (A:B group) f g.
        group_transfer G h A f g IN group_carrier A`,
  REWRITE_TAC[group_transfer; GROUP_SUM]);;

let ABELIAN_GROUP_SUM_PERMUTATION_CANCEL = prove
 (`!(A:B group) (t:I->bool) p a u.
        abelian_group A /\ FINITE t /\
        (!i. i IN t
             ==> p i IN t /\ a i IN group_carrier A /\
                 u i IN group_carrier A) /\
        (!i j. i IN t /\ j IN t /\ p i = p j ==> i = j)
        ==> group_sum A t
              (\i. group_mul A (group_inv A (a(p i)))
                               (group_mul A (u i) (a i))) =
            group_sum A t u`,
  INTRO_TAC "!A t p a u; ab fin tp inj" THEN
  SUBGOAL_THEN `IMAGE (p:I->I) t = t` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM SET_TAC[]; MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_sum A t (\i. (a:I->B)(p i)) = group_sum A t a`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`A:B group`; `p:I->I`; `a:I->B`; `t:I->bool`]
      GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`A:B group`; `t:I->bool`; `\i:I. group_inv A ((a:I->B)(p i))`;
    `\i:I. group_mul A ((u:I->B) i) (a i)`] ABELIAN_GROUP_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV; GROUP_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`A:B group`; `t:I->bool`; `u:I->B`; `a:I->B`]
    ABELIAN_GROUP_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`A:B group`; `t:I->bool`; `\i:I. (a:I->B)(p i)`]
    ABELIAN_GROUP_SUM_INV) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = group_sum A t (a:I->B)` THEN
  ABBREV_TAC `v = group_sum A t (u:I->B)` THEN
  SUBGOAL_THEN `(s:B) IN group_carrier A /\ (v:B) IN group_carrier A`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul A v s:B = group_mul A s v` SUBST1_TAC THENL
   [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The transfer by an arbitrary finite system of representatives.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_REPRESENTATIVES = prove
 (`!(G:K group) h (A:B group) f g (t:I->bool) r p.
        h subgroup_of G /\ abelian_group A /\
        group_homomorphism (subgroup_generated G h,A) f /\
        g IN group_carrier G /\ FINITE t /\
        (!i. i IN t
             ==> r i IN group_carrier G /\ p i IN t /\
                 group_mul G (group_inv G (r(p i))) (group_mul G g (r i))
                 IN h) /\
        (!i j. i IN t /\ j IN t /\
               group_mul G (group_inv G (r i)) (r j) IN h
               ==> i = j) /\
        (!x. x IN group_carrier G
             ==> ?i. i IN t /\ group_mul G (group_inv G (r i)) x IN h)
        ==> group_transfer G h A f g =
            group_sum A t
             (\i. f(group_mul G (group_inv G (r(p i)))
                                (group_mul G g (r i))))`,
  INTRO_TAC "!G h A f g t r p; sub ab hom gG fin rp inj cov" THEN
  REMOVE_THEN "inj" (fun inj ->
  USE_THEN "sub" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "sub" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  USE_THEN "hom" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  INTRO_TAC "fc fm; fi" THEN
  ABBREV_TAC `e = \i:I. @y:K. y IN left_coset G (r i) h` THEN
  SUBGOAL_THEN `!i:I. (@y:K. y IN left_coset G (r i) h) = e i`
  (LABEL_TAC "edef") THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:I. i IN t
          ==> (e i:K) IN group_carrier G /\
              group_mul G (group_inv G (r i)) (e i) IN h`
  (LABEL_TAC "e") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `(r:I->K) i`]
      LEFT_COSET_REPRESENTATIVE) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[IN_LEFT_COSET];
    ALL_TAC] THEN
  REWRITE_TAC[group_transfer] THEN
  SUBGOAL_THEN
   `{left_coset G x h |x| x IN group_carrier G} =
    IMAGE (\i:I. left_coset G ((r:I->K) i) h) t`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `!x:K. x IN group_carrier G
            ==> ?i:I. i IN t /\ left_coset G (r i) h = left_coset G x h`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      USE_THEN "cov" (MP_TAC o SPEC `x:K`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:I` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LEFT_COSET_EQ];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`i:I`; `j:I`] THEN
    STRIP_TAC THEN MATCH_MP_TAC inj THEN
    ASM_MESON_TAC[LEFT_COSET_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL
   [`A:B group`; `t:I->bool`; `p:I->I`;
    `\i:I. (f:K->B)(group_mul G (group_inv G (r i)) (e i))`;
    `\i:I. (f:K->B)(group_mul G (group_inv G (r((p:I->I) i)))
                                (group_mul G g (r i)))`]
   ABELIAN_GROUP_SUM_PERMUTATION_CANCEL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `j:I`] THEN STRIP_TAC THEN
    MATCH_MP_TAC inj THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G ((r:I->K) i)) (r j) =
      group_mul G
       (group_inv G (group_mul G (group_inv G (r((p:I->I) i)))
                                 (group_mul G g (r i))))
       (group_mul G (group_inv G (r(p i))) (group_mul G g (r j)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(r:I->K) i IN group_carrier G /\ r j IN group_carrier G /\
        r((p:I->I) i) IN group_carrier G /\ g IN group_carrier G`
      MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MAP_EVERY (fun (a,b) -> SPEC_TAC(a,b))
       [`(r:I->K)((p:I->I) i)`,`rp:K`; `(r:I->K) i`,`ri:K`;
        `(r:I->K) j`,`rj:K`] THEN
      GROUP_TAC;
      ASM_MESON_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[group_transfer_element] THEN
  SUBGOAL_THEN
   `left_coset G g (left_coset G ((r:I->K) i) h) =
    left_coset G (r((p:I->I) i)) h`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL];
    ALL_TAC] THEN
  USE_THEN "edef" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G ((r:I->K)((p:I->I) i))) (e(p i)) IN h /\
    group_mul G (group_inv G (r(p i))) (group_mul G g (r i)) IN h /\
    group_mul G (group_inv G (r i)) (e i) IN h`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G ((e:I->K)((p:I->I) i))) (group_mul G g (e i)) =
    group_mul G
     (group_inv G (group_mul G (group_inv G (r(p i))) (e(p i))))
     (group_mul G
       (group_mul G (group_inv G (r(p i))) (group_mul G g (r i)))
       (group_mul G (group_inv G (r i)) (e i)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(e:I->K) i IN group_carrier G /\ e((p:I->I) i) IN group_carrier G /\
      (r:I->K) i IN group_carrier G /\ r(p i) IN group_carrier G /\
      g IN group_carrier G`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun (a,b) -> SPEC_TAC(a,b))
     [`(e:I->K)((p:I->I) i)`,`ep:K`; `(e:I->K) i`,`ei:K`;
      `(r:I->K)((p:I->I) i)`,`rp:K`; `(r:I->K) i`,`ri:K`] THEN
    GROUP_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* Naturality: a homomorphism c from G1 to G whose image meets every left   *)
(* coset of h identifies the cosets of the preimage of h in G1 with those of *)
(* h in G, and carries one transfer to the other.                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_NATURAL = prove
 (`!(G1:J group) (G:K group) (c:J->K) h (A:B group) f u.
        group_homomorphism (G1,G) c /\ h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        (!y. y IN group_carrier G
             ==> ?x. x IN group_carrier G1 /\ c x IN left_coset G y h) /\
        abelian_group A /\
        group_homomorphism (subgroup_generated G h,A) f /\
        u IN group_carrier G1
        ==> FINITE {left_coset G1 x
                      {z | z IN group_carrier G1 /\ c z IN h} |x|
                    x IN group_carrier G1} /\
            group_transfer G h A f (c u) =
            group_transfer G1 {z | z IN group_carrier G1 /\ c z IN h} A
                           (f o c) u`,
  INTRO_TAC "!G1 G c h A f u; c sub fin meet ab hom uG" THEN
  USE_THEN "sub" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "sub" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  USE_THEN "c" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  USE_THEN "c" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN INTRO_TAC "pc pm; pi" THEN
  ABBREV_TAC `h1 = {z:J | z IN group_carrier G1 /\ (c:J->K) z IN h}` THEN
  SUBGOAL_THEN `(h1:J->bool) subgroup_of G1` (LABEL_TAC "sub1") THENL
   [EXPAND_TAC "h1" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `G:K group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:J. z IN h1 <=> z IN group_carrier G1 /\ (c:J->K) z IN h`
  (LABEL_TAC "h1") THENL
   [EXPAND_TAC "h1" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `t = {left_coset G1 x (h1:J->bool) |x| x IN group_carrier G1}` THEN
  SUBGOAL_THEN
   `!Z:J->bool.
        Z IN t
        ==> left_coset G1 u Z IN t /\
            (@z. z IN Z) IN group_carrier G1 /\
            (@z. z IN left_coset G1 u Z) IN group_carrier G1 /\
            group_transfer_element G1 u Z IN h1 /\
            left_coset G1 (@z. z IN Z) h1 = Z`
  (LABEL_TAC "Z") THENL
   [X_GEN_TAC `Z:J->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G1:J group`; `h1:J->bool`; `u:J`; `Z:J->bool`]
      GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(Z:J->bool) IN t` THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:J`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Z Z':J->bool.
        Z IN t /\ Z' IN t /\
        group_mul G (group_inv G ((c:J->K)(@z. z IN Z)))
                    (c(@z. z IN Z')) IN h
        ==> Z = Z'`
  (fun inj ->
    SUBGOAL_THEN `FINITE(t:(J->bool)->bool)` (LABEL_TAC "fint") THENL
     [MP_TAC(ISPECL
       [`\Z:J->bool. left_coset G ((c:J->K)(@z. z IN Z)) h`;
        `t:(J->bool)->bool`] FINITE_IMAGE_INJ_EQ) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [MAP_EVERY X_GEN_TAC [`Z:J->bool`; `Z':J->bool`] THEN STRIP_TAC THEN
        MATCH_MP_TAC inj THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "Z" (MP_TAC o SPEC `Z:J->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        USE_THEN "Z" (MP_TAC o SPEC `Z':J->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        ASM_MESON_TAC[LEFT_COSET_EQ];
        DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{left_coset G x (h:K->bool) |x| x IN group_carrier G}` THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:K group`; `h:K->bool`; `A:B group`; `f:K->B`; `(c:J->K) u`;
      `t:(J->bool)->bool`; `\Z:J->bool. (c:J->K)(@z. z IN Z)`;
      `\Z:J->bool. left_coset G1 (u:J) Z`]
     GROUP_TRANSFER_REPRESENTATIVES) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `Z:J->bool` THEN DISCH_TAC THEN
        USE_THEN "Z" (MP_TAC o SPEC `Z:J->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `group_transfer_element G1 (u:J) Z IN h1` THEN
        USE_THEN "h1" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[group_transfer_element] THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        ACCEPT_TAC inj;
        X_GEN_TAC `y:K` THEN DISCH_TAC THEN
        USE_THEN "meet" (MP_TAC o SPEC `y:K`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:J` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `left_coset G1 (x:J) h1` THEN
        SUBGOAL_THEN `left_coset G1 (x:J) h1 IN t` ASSUME_TAC THENL
         [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G1:J group`; `h1:J->bool`; `x:J`]
          LEFT_COSET_REPRESENTATIVE) THEN
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `w = @z:J. z IN left_coset G1 x h1` THEN STRIP_TAC THEN
        SUBGOAL_THEN `group_mul G1 (group_inv G1 x) (w:J) IN h1` MP_TAC THENL
         [ASM_MESON_TAC[IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
        USE_THEN "h1" (fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[GROUP_INV] THEN STRIP_TAC THEN
        SUBGOAL_THEN `group_mul G (group_inv G y) ((c:J->K) x) IN h`
        ASSUME_TAC THENL [ASM_MESON_TAC[IN_LEFT_COSET]; ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G ((c:J->K) w)) y =
          group_inv G
           (group_mul G (group_mul G (group_inv G y) (c x))
                        (group_mul G (group_inv G (c x)) (c w)))`
        SUBST1_TAC THENL
         [SUBGOAL_THEN
           `(c:J->K) w IN group_carrier G /\ c x IN group_carrier G /\
            y IN group_carrier G`
          MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          MAP_EVERY (fun (a,b) -> SPEC_TAC(a,b))
           [`(c:J->K) w`,`pw:K`; `(c:J->K) x`,`px:K`] THEN
          GROUP_TAC;
          ASM_MESON_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[group_transfer] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `Z:J->bool` THEN DISCH_TAC THEN
    USE_THEN "Z" (MP_TAC o SPEC `Z:J->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[o_THM; group_transfer_element] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]) THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "Z" (MP_TAC o SPEC `Z:J->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "Z" (MP_TAC o SPEC `Z':J->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `left_coset G1 (@z:J. z IN Z) h1 = left_coset G1 (@z. z IN Z') h1`
    MP_TAC THENL
     [ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
      USE_THEN "h1" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism c from G1 to G and the preimage h1 of a subgroup h: two    *)
(* cosets of h1 agree exactly when their images lie in one coset of h, so    *)
(* the index of h1 is the number of cosets of h that the image of c meets;   *)
(* if the two indices are equal and finite, the image meets every coset.     *)
(* ------------------------------------------------------------------------- *)

let LEFT_COSET_EQ_HOMOMORPHIC_PREIMAGE = prove
 (`!(G1:J group) (G:K group) (c:J->K) h x x'.
        group_homomorphism (G1,G) c /\ h subgroup_of G /\
        x IN group_carrier G1 /\ x' IN group_carrier G1
        ==> (left_coset G1 x {z | z IN group_carrier G1 /\ c z IN h} =
             left_coset G1 x' {z | z IN group_carrier G1 /\ c z IN h} <=>
             left_coset G (c x) h = left_coset G (c x') h)`,
  INTRO_TAC "!G1 G c h x x'; c sub x x'" THEN
  USE_THEN "c" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  USE_THEN "c" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN INTRO_TAC "pc pm; pi" THEN
  MP_TAC(ISPECL [`G1:J group`; `G:K group`; `c:J->K`; `h:K->bool`]
    SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ; IN_ELIM_THM; GROUP_MUL; GROUP_INV]);;

let CARD_LEFT_COSETS_HOMOMORPHIC_PREIMAGE = prove
 (`!(G1:J group) (G:K group) (c:J->K) h.
        group_homomorphism (G1,G) c /\ h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G}
        ==> FINITE {left_coset G1 x
                      {z | z IN group_carrier G1 /\ c z IN h} |x|
                    x IN group_carrier G1} /\
            CARD {left_coset G1 x
                    {z | z IN group_carrier G1 /\ c z IN h} |x|
                  x IN group_carrier G1} =
            CARD {left_coset G (c x) h |x| x IN group_carrier G1}`,
  INTRO_TAC "!G1 G c h; c sub fin" THEN
  MP_TAC(ISPECL
   [`\x:J. left_coset G1 x {z | z IN group_carrier G1 /\ (c:J->K) z IN h}`;
    `\x:J. left_coset G ((c:J->K) x) h`;
    `group_carrier G1:J->bool`;
    `\X:J->bool. 1`; `\Y:K->bool. 1`] NSUM_IMAGE_SAME_FIBRES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LEFT_COSET_EQ_HOMOMORPHIC_PREIMAGE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM SIMPLE_IMAGE]] THEN
  SUBGOAL_THEN
   `FINITE {left_coset G ((c:J->K) x) h |x| x IN group_carrier G1}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{left_coset G x (h:K->bool) |x| x IN group_carrier G}` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[group_homomorphism; SUBSET; IN_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM]);;

let GROUP_HOMOMORPHISM_MEETS_COSETS = prove
 (`!(G1:J group) (G:K group) (c:J->K) h.
        group_homomorphism (G1,G) c /\ h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        CARD {left_coset G1 x {z | z IN group_carrier G1 /\ c z IN h} |x|
              x IN group_carrier G1} =
        CARD {left_coset G x h |x| x IN group_carrier G}
        ==> !y. y IN group_carrier G
                ==> ?x. x IN group_carrier G1 /\ c x IN left_coset G y h`,
  INTRO_TAC "!G1 G c h; c sub fin card" THEN
  MP_TAC(ISPECL [`G1:J group`; `G:K group`; `c:J->K`; `h:K->bool`]
    CARD_LEFT_COSETS_HOMOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!x:J. x IN group_carrier G1 ==> (c:J->K) x IN group_carrier G`
  (LABEL_TAC "pc") THENL
   [USE_THEN "c" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{left_coset G ((c:J->K) x) h |x| x IN group_carrier G1} =
    {left_coset G x h |x| x IN group_carrier G}`
  (LABEL_TAC "im") THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `left_coset G (y:K) h IN
    {left_coset G ((c:J->K) x) h |x| x IN group_carrier G1}`
  MP_TAC THENL
   [USE_THEN "im" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `x:J` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[IN_LEFT_COSET_SELF]);;

(* Conversely, if the image meets every coset of h, the two indices agree.   *)

let GROUP_HOMOMORPHISM_PREIMAGE_LEFT_COSETS_CARD = prove
 (`!(G':K group) (G:L group) (jm:K->L) (k:L->bool).
        group_homomorphism(G',G) jm /\ k subgroup_of G /\
        FINITE {left_coset G x k |x| x IN group_carrier G} /\
        (!g. g IN group_carrier G
             ==> ?x. x IN group_carrier G' /\
                     group_mul G (group_inv G (jm x)) g IN k)
        ==> CARD {left_coset G' x {y | y IN group_carrier G' /\ jm y IN k}
                  |x| x IN group_carrier G'} =
            CARD {left_coset G x k |x| x IN group_carrier G}`,
  INTRO_TAC "!G' G jm k; hom sub fin meet" THEN
  MP_TAC(ISPECL [`G':K group`; `G:L group`; `jm:K->L`; `k:L->bool`]
    CARD_LEFT_COSETS_HOMOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier G' ==> (jm:K->L) x IN group_carrier G`
  ASSUME_TAC THENL
   [USE_THEN "hom" MP_TAC THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(jm:K->L) x` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `g:L` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REMOVE_THEN "meet" (MP_TAC o SPEC `g:L`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Transitivity: for subgroups k inside l, with the pairs (X,Y) of a coset X *)
(* of l in G and a coset Y of k in l as index set and the products of their  *)
(* representatives as representatives of the cosets of k in G.               *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_TRANSITIVE = prove
 (`!(G:K group) k l (A:B group) f g.
        k subgroup_of G /\ l subgroup_of G /\ k SUBSET l /\
        FINITE {left_coset G x l |x| x IN group_carrier G} /\
        FINITE {left_coset G x k |x| x IN l} /\
        abelian_group A /\ group_homomorphism (subgroup_generated G k,A) f /\
        g IN group_carrier G
        ==> FINITE {left_coset G x k |x| x IN group_carrier G} /\
            group_transfer G k A f g =
            group_transfer G l A
              (group_transfer (subgroup_generated G l) k A f) g`,
  INTRO_TAC "!G k l A f g; subk subl kl finl fink ab hom gG" THEN
  USE_THEN "subk" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "subl" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "subk" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  USE_THEN "subl" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(k:K->bool) subgroup_of subgroup_generated G l`
  (LABEL_TAC "subkl") THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:K. x IN l ==> x IN group_carrier G) /\ (!x:K. x IN k ==> x IN l)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `cl = {left_coset G x (l:K->bool) |x| x IN group_carrier G}` THEN
  ABBREV_TAC `d = {left_coset G x (k:K->bool) |x| x IN l}` THEN
  SUBGOAL_THEN
   `!X:K->bool.
        X IN cl
        ==> left_coset G g X IN cl /\ (@y. y IN X) IN group_carrier G /\
            (@y. y IN left_coset G g X) IN group_carrier G /\
            group_transfer_element G g X IN l /\
            group_mul G (@y. y IN left_coset G g X)
                        (group_transfer_element G g X) =
            group_mul G g (@y. y IN X) /\
            left_coset G (@y. y IN X) l = X`
  (LABEL_TAC "X") THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `l:K->bool`; `g:K`; `X:K->bool`]
      GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(X:K->bool) IN cl` THEN EXPAND_TAC "cl" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:K`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u Y:K->bool.
        u IN l /\ Y IN d
        ==> left_coset G u Y IN d /\ (@y. y IN Y) IN l /\
            (@y. y IN left_coset G u Y) IN l /\
            group_mul G (group_inv G (@y. y IN left_coset G u Y))
                        (group_mul G u (@y. y IN Y)) IN k /\
            left_coset G (@y. y IN Y) k = Y`
  (LABEL_TAC "Y") THENL
   [MAP_EVERY X_GEN_TAC [`u:K`; `Y:K->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (l:K->bool)`; `k:K->bool`; `u:K`; `Y:K->bool`]
     GROUP_TRANSFER_ELEMENT) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 LEFT_COSET_SUBGROUP_GENERATED; group_transfer_element;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(Y:K->bool) IN d` THEN EXPAND_TAC "d" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:K`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`G:K group`; `k:K->bool`; `y:K`]
      LEFT_COSET_REPRESENTATIVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:K. x IN k ==> (f:K->B) x IN group_carrier A`
  (LABEL_TAC "fc") THENL
   [USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X Y:K->bool.
        X IN cl /\ Y IN d
        ==> group_mul G
             (group_inv G
               (group_mul G (@y. y IN left_coset G g X)
                 (@y. y IN left_coset G (group_transfer_element G g X) Y)))
             (group_mul G g (group_mul G (@y. y IN X) (@y. y IN Y))) =
            group_mul G
             (group_inv G
               (@y. y IN left_coset G (group_transfer_element G g X) Y))
             (group_mul G (group_transfer_element G g X) (@y. y IN Y))`
  (LABEL_TAC "idn") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "X" (MP_TAC o SPEC `X:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "Y" (MP_TAC o
      SPECL [`group_transfer_element G (g:K) X`; `Y:K->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `u = group_transfer_element G (g:K) X` THEN
    ABBREV_TAC `a = @y:K. y IN X` THEN
    ABBREV_TAC `a2 = @y:K. y IN left_coset G g X` THEN
    ABBREV_TAC `b = @y:K. y IN Y` THEN
    ABBREV_TAC `b2 = @y:K. y IN left_coset G u Y` THEN
    SUBGOAL_THEN
     `(u:K) IN group_carrier G /\ (b:K) IN group_carrier G /\
      (b2:K) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G g (group_mul G a b) =
      group_mul G (group_mul G a2 u) (b:K)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
    GROUP_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `t = {X:K->bool,Y:K->bool | X IN cl /\ Y IN d}` THEN
  SUBGOAL_THEN `FINITE(t:((K->bool)#(K->bool))->bool)` (LABEL_TAC "fint") THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC FINITE_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(X:K->bool) (Y:K->bool). (X,Y) IN t <=> X IN cl /\ Y IN d`
  (LABEL_TAC "tmem") THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_PAIR_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:(K->bool)#(K->bool).
        z IN t
        ==> group_mul G (@y. y IN FST z) (@y. y IN SND z) IN
            group_carrier G /\
            (left_coset G g (FST z),
             left_coset G (group_transfer_element G g (FST z)) (SND z)) IN t /\
            group_mul G
             (group_inv G
               (group_mul G (@y. y IN left_coset G g (FST z))
                 (@y. y IN left_coset G (group_transfer_element G g (FST z))
                                        (SND z))))
             (group_mul G g
               (group_mul G (@y. y IN FST z) (@y. y IN SND z))) IN k`
  (LABEL_TAC "rp") THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`X:K->bool`; `Y:K->bool`] THEN STRIP_TAC THEN
    USE_THEN "X" (MP_TAC o SPEC `X:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "Y" (MP_TAC o
      SPECL [`group_transfer_element G (g:K) X`; `Y:K->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "idn" (MP_TAC o SPECL [`X:K->bool`; `Y:K->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:K. x IN group_carrier G
          ==> ?z:(K->bool)#(K->bool).
                z IN t /\
                group_mul G
                 (group_inv G
                   (group_mul G (@y. y IN FST z) (@y. y IN SND z))) x IN k`
  (LABEL_TAC "cov") THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `left_coset G (x:K) l IN cl` ASSUME_TAC THENL
     [EXPAND_TAC "cl" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "X" (MP_TAC o SPEC `left_coset G (x:K) l`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `a0 = @y:K. y IN left_coset G x l` THEN
    SUBGOAL_THEN `group_mul G (group_inv G a0) (x:K) IN l` ASSUME_TAC THENL
     [ASM_MESON_TAC[LEFT_COSET_EQ]; ALL_TAC] THEN
    ABBREV_TAC `u0 = group_mul G (group_inv G a0) (x:K)` THEN
    SUBGOAL_THEN `left_coset G (u0:K) k IN d` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "Y" (MP_TAC o
      SPECL [`group_id G:K`; `left_coset G (u0:K) k`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `b0 = @y:K. y IN left_coset G u0 k` THEN
    EXISTS_TAC `(left_coset G (x:K) l,left_coset G (u0:K) k)` THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    SUBGOAL_THEN
     `(b0:K) IN group_carrier G /\ (u0:K) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G (group_mul G a0 b0)) (x:K) =
      group_mul G (group_inv G b0) u0`
    SUBST1_TAC THENL
     [EXPAND_TAC "u0" THEN GROUP_TAC; ASM_MESON_TAC[LEFT_COSET_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z':(K->bool)#(K->bool).
        z IN t /\ z' IN t /\
        group_mul G
         (group_inv G (group_mul G (@y. y IN FST z) (@y. y IN SND z)))
         (group_mul G (@y. y IN FST z') (@y. y IN SND z')) IN k
        ==> z = z'`
  (fun inj ->
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `IMAGE (\z:(K->bool)#(K->bool).
                 left_coset G
                  (group_mul G (@y. y IN FST z) (@y. y IN SND z)) k) t` THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      USE_THEN "cov" (MP_TAC o SPEC `x:K`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `z:(K->bool)#(K->bool)` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "rp" (MP_TAC o SPEC `z:(K->bool)#(K->bool)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_SIMP_TAC[LEFT_COSET_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:K group`; `k:K->bool`; `A:B group`; `f:K->B`; `g:K`;
      `t:((K->bool)#(K->bool))->bool`;
      `\z:(K->bool)#(K->bool).
          group_mul G (@y:K. y IN FST z) (@y. y IN SND z)`;
      `\z:(K->bool)#(K->bool).
          (left_coset G (g:K) (FST z),
           left_coset G (group_transfer_element G g (FST z)) (SND z))`]
     GROUP_TRANSFER_REPRESENTATIVES) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ACCEPT_TAC inj; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[group_transfer] THEN
    ASM_SIMP_TAC[LEFT_COSET_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MP_TAC(ISPECL
     [`A:B group`; `cl:(K->bool)->bool`; `d:(K->bool)->bool`;
      `\(X:K->bool) (Y:K->bool).
          (f:K->B)(group_transfer_element (subgroup_generated G l)
                     (group_transfer_element G g X) Y)`]
     GROUP_SUM_SUM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`X:K->bool`; `Y:K->bool`] THEN STRIP_TAC THEN
      USE_THEN "fc" MATCH_MP_TAC THEN
      USE_THEN "X" (MP_TAC o SPEC `X:K->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "Y" (MP_TAC o
        SPECL [`group_transfer_element G (g:K) X`; `Y:K->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [group_transfer_element] THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                      LEFT_COSET_SUBGROUP_GENERATED];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`X:K->bool`; `Y:K->bool`] THEN STRIP_TAC THEN
    USE_THEN "idn" (MP_TAC o SPECL [`X:K->bool`; `Y:K->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[group_transfer_element; CONJUNCT2 SUBGROUP_GENERATED;
                LEFT_COSET_SUBGROUP_GENERATED]) THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
     [`X:K->bool`; `Y:K->bool`; `X':K->bool`; `Y':K->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "X" (MP_TAC o SPEC `X:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "X" (MP_TAC o SPEC `X':K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "Y" (MP_TAC o SPECL [`group_id G:K`; `Y:K->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "Y" (MP_TAC o SPECL [`group_id G:K`; `Y':K->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `a = @y:K. y IN X` THEN ABBREV_TAC `a' = @y:K. y IN X'` THEN
    ABBREV_TAC `b = @y:K. y IN Y` THEN ABBREV_TAC `b' = @y:K. y IN Y'` THEN
    SUBGOAL_THEN `(b:K) IN group_carrier G /\ (b':K) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `X:K->bool = X'` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `l:K->bool`; `a:K`; `a':K`]
        LEFT_COSET_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G a) (a':K) =
        group_mul G b
         (group_mul G
           (group_mul G (group_inv G (group_mul G a b)) (group_mul G a' b'))
           (group_inv G b'))`
      SUBST1_TAC THENL [GROUP_TAC; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `a':K = a` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:K group`; `k:K->bool`; `b:K`; `b':K`]
      LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G b) (b':K) =
      group_mul G (group_inv G (group_mul G a b)) (group_mul G a b')`
    SUBST1_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The transfer depends on f only through its values on h, and it is a       *)
(* homomorphism from G to A.                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_EQ = prove
 (`!(G:K group) h (A:B group) f f' g.
        h subgroup_of G /\ g IN group_carrier G /\
        (!x. x IN h ==> f x = f' x)
        ==> group_transfer G h A f g = group_transfer G h A f' g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_transfer] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`; `X:K->bool`]
    GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[]);;

let GROUP_TRANSFER_HOMOMORPHISM = prove
 (`!(G:K group) h (A:B group) f.
        h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        abelian_group A /\ group_homomorphism (subgroup_generated G h,A) f
        ==> group_homomorphism (G,A) (group_transfer G h A f)`,
  INTRO_TAC "!G h A f; sub fin ab hom" THEN
  USE_THEN "sub" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  INTRO_TAC "fc fm" THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; group_transfer;
              GROUP_SUM] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `b:K`] LEFT_COSETS_LEFT_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = {left_coset G x (h:K->bool) |x| x IN group_carrier G}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "img") (MP_TAC o CONJUNCT1)) THEN
  DISCH_THEN(fun inj ->
  SUBGOAL_THEN
   `!X:K->bool.
        X IN t
        ==> group_transfer_element G a (left_coset G b X) IN h /\
            group_transfer_element G b X IN h /\
            group_transfer_element G (group_mul G a b) X =
            group_mul G (group_transfer_element G a (left_coset G b X))
                        (group_transfer_element G b X)`
  (LABEL_TAC "X") THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `a:K`; `b:K`; `X:K->bool`]
      GROUP_TRANSFER_ELEMENT_MUL) THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `b:K`; `X:K->bool`]
      GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `a:K`;
                   `left_coset G b (X:K->bool)`] GROUP_TRANSFER_ELEMENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum A t
     (\X. group_mul A
           ((f:K->B)(group_transfer_element G a (left_coset G b X)))
           (f(group_transfer_element G b X)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`A:B group`; `t:(K->bool)->bool`;
    `\X:K->bool. (f:K->B)(group_transfer_element G a (left_coset G b X))`;
    `\X:K->bool. (f:K->B)(group_transfer_element G b X)`]
   ABELIAN_GROUP_SUM_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`A:B group`; `left_coset (G:K group) b`;
    `\X:K->bool. (f:K->B)(group_transfer_element G a X)`;
    `t:(K->bool)->bool`] GROUP_SUM_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [ACCEPT_TAC inj; DISCH_THEN(ACCEPT_TAC o SYM)]));;

(* ------------------------------------------------------------------------- *)
(* The transfer of a finite sum of functions is the sum of the transfers.    *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_SUM = prove
 (`!(G:K group) h (A:B group) (s:I->bool) (f:I->K->B) g.
        h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        abelian_group A /\ FINITE s /\ g IN group_carrier G /\
        (!i x. i IN s /\ x IN h ==> f i x IN group_carrier A)
        ==> group_transfer G h A (\x. group_sum A s (\i. f i x)) g =
            group_sum A s (\i. group_transfer G h A (f i) g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_transfer] THEN
  MP_TAC(ISPECL
   [`A:B group`; `{left_coset G x (h:K->bool) |x| x IN group_carrier G}`;
    `s:I->bool`;
    `\(X:K->bool) (i:I). (f:I->K->B) i (group_transfer_element G g X)`]
   ABELIAN_GROUP_SUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`X:K->bool`; `i:I`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`; `X:K->bool`]
    GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The transfer of the restriction of a homomorphism of G is its power by    *)
(* the index (corestriction after restriction); for subgroups k inside l and *)
(* a homomorphism of l, the transfer from k is the power by the index of k   *)
(* in l of the transfer from l.                                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_RESTRICTION = prove
 (`!(G:K group) h (A:B group) f g.
        h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        abelian_group A /\ group_homomorphism (G,A) f /\
        g IN group_carrier G
        ==> group_transfer G h A f g =
            group_pow A (f g)
              (CARD {left_coset G x h |x| x IN group_carrier G})`,
  INTRO_TAC "!G h A f g; sub fin ab hom gG" THEN
  USE_THEN "hom" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN INTRO_TAC "fc fm; fi" THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`] LEFT_COSETS_LEFT_MUL) THEN
  ASM_REWRITE_TAC[group_transfer] THEN
  ABBREV_TAC `t = {left_coset G x (h:K->bool) |x| x IN group_carrier G}` THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_THEN(fun inj ->
  SUBGOAL_THEN
   `!X:K->bool.
        X IN t
        ==> left_coset G g X IN t /\ (@y. y IN X) IN group_carrier G /\
            (@y. y IN left_coset G g X) IN group_carrier G`
  (LABEL_TAC "X") THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`; `X:K->bool`]
      GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`A:B group`; `t:(K->bool)->bool`; `left_coset (G:K group) g`;
    `\X:K->bool. (f:K->B)(@y. y IN X)`; `\X:K->bool. (f:K->B) g`]
   ABELIAN_GROUP_SUM_PERMUTATION_CANCEL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ACCEPT_TAC inj];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_SUM_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[group_transfer_element] THEN
  USE_THEN "X" (MP_TAC o SPEC `X:K->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]));;

let GROUP_TRANSFER_RESTRICTION_GEN = prove
 (`!(G:K group) k l (A:B group) f g.
        k subgroup_of G /\ l subgroup_of G /\ k SUBSET l /\
        FINITE {left_coset G x l |x| x IN group_carrier G} /\
        FINITE {left_coset G x k |x| x IN l} /\
        abelian_group A /\ group_homomorphism (subgroup_generated G l,A) f /\
        g IN group_carrier G
        ==> group_transfer G k A f g =
            group_pow A (group_transfer G l A f g)
              (CARD {left_coset G x k |x| x IN l})`,
  INTRO_TAC "!G k l A f g; subk subl kl finl fink ab hom gG" THEN
  SUBGOAL_THEN `(k:K->bool) subgroup_of subgroup_generated G l`
  (LABEL_TAC "subkl") THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `k:K->bool`; `l:K->bool`; `A:B group`;
                 `f:K->B`; `g:K`] GROUP_TRANSFER_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "hom" (MP_TAC o ISPEC `k:K->bool` o
      MATCH_MP GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED) THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ABBREV_TAC `n = CARD {left_coset G x (k:K->bool) |x| x IN l}` THEN
  TRANS_TAC EQ_TRANS
   `group_transfer G l A (\u. group_pow A ((f:K->B) u) n) g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_TRANSFER_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (l:K->bool)`; `k:K->bool`; `A:B group`;
      `f:K->B`; `u:K`] GROUP_TRANSFER_RESTRICTION) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 LEFT_COSET_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[group_transfer] THEN
  MATCH_MP_TAC ABELIAN_GROUP_SUM_POW THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `l:K->bool`; `g:K`; `X:K->bool`]
    GROUP_TRANSFER_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
               FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The transfer from the whole group is the identity on homomorphisms.       *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_WHOLE = prove
 (`!(G:K group) (A:B group) f g.
        abelian_group A /\ group_homomorphism (G,A) f /\
        g IN group_carrier G
        ==> group_transfer G (group_carrier G) A f g = f g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{left_coset G x (group_carrier G) |x| x IN group_carrier G} =
    {group_carrier (G:K group)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(?x:K. x IN s) /\ (!x. x IN s ==> (f:K->L) x = a)
      ==> {f x |x| x IN s} = {a}`) THEN
    SIMP_TAC[LEFT_COSET_CARRIER] THEN MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `group_carrier G:K->bool`; `A:B group`;
                 `f:K->B`; `g:K`] GROUP_TRANSFER_RESTRICTION) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; FINITE_SING; CARD_SING] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_POW_1 THEN
  ASM_MESON_TAC[group_homomorphism; SUBSET; IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation: the transfer from a h a^-1 of f o (conjugation by a^-1) is   *)
(* the transfer from h of f.                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_CONJUGATE = prove
 (`!(G1:J group) (G:K group) (c:J->K) a.
        group_homomorphism (G1,G) c /\ a IN group_carrier G
        ==> group_homomorphism (G1,G)
             (\z. group_mul G (group_inv G a) (group_mul G (c z) a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:J. group_mul G (group_inv G a) (group_mul G ((c:J->K) z) a)) =
    group_conjugation G (group_inv G a) o c`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; o_THM; group_conjugation; GROUP_INV_INV];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `G:K group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION; GROUP_INV]]);;

let GROUP_TRANSFER_CONJUGATE = prove
 (`!(G:K group) h (A:B group) f a g.
        h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        a IN group_carrier G /\ abelian_group A /\
        group_homomorphism (subgroup_generated G h,A) f /\
        g IN group_carrier G
        ==> group_transfer G
              {x | x IN group_carrier G /\
                   group_mul G (group_inv G a) (group_mul G x a) IN h} A
              (\x. f(group_mul G (group_inv G a) (group_mul G x a))) g =
            group_transfer G h A f g`,
  INTRO_TAC "!G h A f a g; sub fin aG ab hom gG" THEN
  MP_TAC(ISPECL [`G:K group`; `G:K group`; `\x:K. x`; `a:K`]
    GROUP_HOMOMORPHISM_CONJUGATE) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
  ABBREV_TAC `c = \x:K. group_mul G (group_inv G a) (group_mul G x a)` THEN
  DISCH_THEN(LABEL_TAC "c") THEN
  SUBGOAL_THEN
   `!x:K. group_mul G (group_inv G a) (group_mul G x a) = c x`
  (fun th -> REWRITE_TAC[th] THEN LABEL_TAC "cdef" th) THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `G:K group`; `c:K->K`; `h:K->bool`; `A:B group`;
    `f:K->B`; `g:K`] GROUP_TRANSFER_NATURAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    EXISTS_TAC `group_mul G a (group_mul G y (group_inv G a)):K` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `(c:K->K) (group_mul G a (group_mul G y (group_inv G a))) = y`
    SUBST1_TAC THENL
     [REMOVE_THEN "cdef" (fun th -> REWRITE_TAC[GSYM th]) THEN GROUP_TAC;
      ASM_SIMP_TAC[IN_LEFT_COSET_SELF]];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `A:B group`; `f:K->B`]
    GROUP_TRANSFER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN INTRO_TAC "tc tm; ti" THEN
  REMOVE_THEN "cdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  ABBREV_TAC `v = group_transfer G h A (f:K->B) g` THEN
  ABBREV_TAC `w = group_transfer G h A (f:K->B) a` THEN
  SUBGOAL_THEN `(v:B) IN group_carrier A /\ (w:B) IN group_carrier A`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul A v w:B = group_mul A w v` SUBST1_TAC THENL
   [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The double coset formula of Mackey along a homomorphism c from G1 to G.   *)
(* Let s be a finite set of representatives of the double cosets c(G1) a h.  *)
(* Then the transfer of f from h, at c(u), is the sum over a in s of the     *)
(* transfers from {z | a^-1 c(z) a in h} of z |-> f(a^-1 c(z) a), at u. The  *)
(* index set is the set of pairs (a,Z) of an element a of s and a coset Z of *)
(* that subgroup of G1, with the representatives c(r(Z)) a.                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_MACKEY = prove
 (`!(G1:J group) (G:K group) (c:J->K) h (A:B group) f (s:K->bool) u.
        group_homomorphism (G1,G) c /\ h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        FINITE s /\ s SUBSET group_carrier G /\
        (!y. y IN group_carrier G
             ==> ?x a. x IN group_carrier G1 /\ a IN s /\
                       group_mul G (c x) a IN left_coset G y h) /\
        (!x a b. x IN group_carrier G1 /\ a IN s /\ b IN s /\
                 group_mul G (c x) a IN left_coset G b h
                 ==> a = b) /\
        abelian_group A /\
        group_homomorphism (subgroup_generated G h,A) f /\
        u IN group_carrier G1
        ==> group_transfer G h A f (c u) =
            group_sum A s
             (\a. group_transfer G1
                    {z | z IN group_carrier G1 /\
                         group_mul G (group_inv G a) (group_mul G (c z) a)
                         IN h} A
                    (\z. f(group_mul G (group_inv G a)
                                       (group_mul G (c z) a))) u)`,
  INTRO_TAC "!G1 G c h A f s u; c sub fin fins sG cov disj ab hom uG" THEN
  REMOVE_THEN "disj" (fun disj ->
  USE_THEN "sub" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "sub" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  USE_THEN "c" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  USE_THEN "c" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN INTRO_TAC "pc pm; pi" THEN
  USE_THEN "sG" (LABEL_TAC "sG'" o REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN `(c:J->K) u IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:K. x IN h ==> (f:K->B) x IN group_carrier A`
  (LABEL_TAC "fc") THENL
   [USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `ha = \a:K. {z:J | z IN group_carrier G1 /\
                      group_mul G (group_inv G a)
                                  (group_mul G ((c:J->K) z) a) IN h}` THEN
  SUBGOAL_THEN
   `!a:K. {z:J | z IN group_carrier G1 /\
                 group_mul G (group_inv G a)
                             (group_mul G ((c:J->K) z) a) IN h} = ha a`
  (fun th -> REWRITE_TAC[th] THEN LABEL_TAC "hadef" th) THENL
   [EXPAND_TAC "ha" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:K) (z:J).
        z IN ha a <=>
        z IN group_carrier G1 /\
        group_mul G (group_inv G a) (group_mul G ((c:J->K) z) a) IN h`
  (LABEL_TAC "ha") THENL
   [EXPAND_TAC "ha" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:K. a IN s
          ==> (ha a:J->bool) subgroup_of G1 /\
              FINITE {left_coset G1 x (ha a) |x| x IN group_carrier G1}`
  (LABEL_TAC "sa") THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G1:J group`; `G:K group`; `c:J->K`; `a:K`]
      GROUP_HOMOMORPHISM_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G1:J group`; `G:K group`;
      `\z:J. group_mul G (group_inv G a) (group_mul G ((c:J->K) z) a)`;
      `h:K->bool`] CARD_LEFT_COSETS_HOMOMORPHIC_PREIMAGE) THEN
    MP_TAC(ISPECL
     [`G1:J group`; `G:K group`;
      `\z:J. group_mul G (group_inv G a) (group_mul G ((c:J->K) z) a)`;
      `h:K->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:K) (Z:J->bool).
        a IN s /\ Z IN {left_coset G1 x (ha a) |x| x IN group_carrier G1}
        ==> left_coset G1 u Z IN
            {left_coset G1 x (ha a) |x| x IN group_carrier G1} /\
            (@z. z IN Z) IN group_carrier G1 /\
            (@z. z IN left_coset G1 u Z) IN group_carrier G1 /\
            group_mul G (group_inv G a)
              (group_mul G ((c:J->K)(group_transfer_element G1 u Z)) a)
            IN h /\
            left_coset G1 (@z. z IN Z) (ha a) = Z`
  (LABEL_TAC "Z") THENL
   [MAP_EVERY X_GEN_TAC [`a:K`; `Z:J->bool`] THEN STRIP_TAC THEN
    USE_THEN "sa" (MP_TAC o SPEC `a:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`G1:J group`; `(ha:K->J->bool) a`; `u:J`; `Z:J->bool`]
      GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(Z:J->bool) IN
      {left_coset G1 x ((ha:K->J->bool) a) |x| x IN group_carrier G1}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:J`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:K) (Z:J->bool).
        a IN s /\ Z IN {left_coset G1 x (ha a) |x| x IN group_carrier G1}
        ==> group_mul G
             (group_inv G
               (group_mul G ((c:J->K)(@z. z IN left_coset G1 u Z)) a))
             (group_mul G (c u) (group_mul G (c(@z. z IN Z)) a)) =
            group_mul G (group_inv G a)
              (group_mul G (c(group_transfer_element G1 u Z)) a)`
  (LABEL_TAC "idn") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "Z" (MP_TAC o SPECL [`a:K`; `Z:J->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[group_transfer_element] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `(c:J->K)(@z. z IN Z) IN group_carrier G /\
      c(@z. z IN left_coset G1 u Z) IN group_carrier G /\
      c u IN group_carrier G /\ (a:K) IN group_carrier G`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun (a,b) -> SPEC_TAC(a,b))
     [`(c:J->K)(@z. z IN left_coset G1 u Z)`,`r2:K`;
      `(c:J->K)(@z. z IN Z)`,`r1:K`; `(c:J->K) u`,`cu:K`] THEN
    GROUP_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `t = {a:K,Z:J->bool |
         a IN s /\
         Z IN {left_coset G1 x ((ha:K->J->bool) a) |x|
               x IN group_carrier G1}}` THEN
  SUBGOAL_THEN `FINITE(t:(K#(J->bool))->bool)` (LABEL_TAC "fint") THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:K) (Z:J->bool).
        (a,Z) IN t <=>
        a IN s /\
        Z IN {left_coset G1 x ((ha:K->J->bool) a) |x| x IN group_carrier G1}`
  (LABEL_TAC "tmem") THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_PAIR_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:K#(J->bool).
        z IN t
        ==> group_mul G ((c:J->K)(@y. y IN SND z)) (FST z) IN
            group_carrier G /\
            (FST z,left_coset G1 u (SND z)) IN t /\
            group_mul G
             (group_inv G
               (group_mul G (c(@y. y IN left_coset G1 u (SND z))) (FST z)))
             (group_mul G (c u)
               (group_mul G (c(@y. y IN SND z)) (FST z))) IN h`
  (LABEL_TAC "rp") THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `Z:J->bool`] THEN STRIP_TAC THEN
    USE_THEN "Z" (MP_TAC o SPECL [`a:K`; `Z:J->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "idn" (MP_TAC o SPECL [`a:K`; `Z:J->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:K. x IN group_carrier G
          ==> ?z:K#(J->bool).
                z IN t /\
                group_mul G
                 (group_inv G
                   (group_mul G ((c:J->K)(@y. y IN SND z)) (FST z))) x
                IN h`
  (LABEL_TAC "covt") THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    USE_THEN "cov" (MP_TAC o SPEC `x:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:J`
     (X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC)) THEN
    USE_THEN "sa" (MP_TAC o SPEC `a:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXISTS_TAC `(a:K,left_coset G1 (x1:J) (ha a))` THEN
    ASM_REWRITE_TAC[FST; SND] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x1:J` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G1:J group`; `(ha:K->J->bool) a`; `x1:J`]
      LEFT_COSET_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `w = @y:J. y IN left_coset G1 x1 (ha (a:K))` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`G1:J group`; `(ha:K->J->bool) a`; `x1:J`; `w:J`]
      LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`;
                   `group_mul G ((c:J->K) x1) a`; `x:K`] IN_LEFT_COSET) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G (group_mul G ((c:J->K) w) a)) x =
      group_inv G
       (group_mul G
         (group_mul G (group_inv G x) (group_mul G (c x1) a))
         (group_mul G (group_inv G a)
           (group_mul G (group_mul G (group_inv G (c x1)) (c w)) a)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(c:J->K) w IN group_carrier G /\ c x1 IN group_carrier G /\
        (a:K) IN group_carrier G /\ x IN group_carrier G`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY (fun (a,b) -> SPEC_TAC(a,b))
       [`(c:J->K) w`,`cy:K`; `(c:J->K) x1`,`cx:K`] THEN
      GROUP_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z':K#(J->bool).
        z IN t /\ z' IN t /\
        group_mul G
         (group_inv G (group_mul G ((c:J->K)(@y. y IN SND z)) (FST z)))
         (group_mul G (c(@y. y IN SND z')) (FST z')) IN h
        ==> z = z'`
  (fun inj ->
    MP_TAC(ISPECL
     [`G:K group`; `h:K->bool`; `A:B group`; `f:K->B`; `(c:J->K) u`;
      `t:(K#(J->bool))->bool`;
      `\z:K#(J->bool). group_mul G ((c:J->K)(@y. y IN SND z)) (FST z)`;
      `\z:K#(J->bool). (FST z,left_coset G1 (u:J) (SND z))`]
     GROUP_TRANSFER_REPRESENTATIVES) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ACCEPT_TAC inj; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[group_transfer] THEN
    MP_TAC(ISPECL
     [`A:B group`; `s:K->bool`;
      `\a:K. {left_coset G1 x ((ha:K->J->bool) a) |x|
              x IN group_carrier G1}`;
      `\(a:K) (Z:J->bool).
          (f:K->B)(group_mul G (group_inv G a)
            (group_mul G ((c:J->K)(group_transfer_element G1 u Z)) a))`]
     ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`a:K`; `Z:J->bool`] THEN STRIP_TAC THEN
      USE_THEN "fc" MATCH_MP_TAC THEN
      USE_THEN "Z" (MP_TAC o SPECL [`a:K`; `Z:J->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `Z:J->bool`] THEN STRIP_TAC THEN
    USE_THEN "idn" (MP_TAC o SPECL [`a:K`; `Z:J->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[]) THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `Z:J->bool`; `b:K`; `Z':J->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "Z" (MP_TAC o SPECL [`a:K`; `Z:J->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "Z" (MP_TAC o SPECL [`b:K`; `Z':J->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `e = @y:J. y IN Z` THEN ABBREV_TAC `e' = @y:J. y IN Z'` THEN
    SUBGOAL_THEN
     `(c:J->K) e IN group_carrier G /\ c e' IN group_carrier G /\
      (a:K) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(c:J->K)(group_mul G1 (group_inv G1 e) e') =
      group_mul G (group_inv G (c e)) (c e')`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ABBREV_TAC `ce = (c:J->K) e` THEN ABBREV_TAC `ce' = (c:J->K) e'` THEN
    ABBREV_TAC `d = group_mul G (group_inv G ce) (ce':K)` THEN
    SUBGOAL_THEN `(d:K) IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_inv G a) (group_mul G (d:K) b) IN h`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_mul G (group_inv G a) (group_mul G (d:K) b) =
        group_mul G (group_inv G (group_mul G ce a)) (group_mul G ce' b)`
      SUBST1_TAC THENL [EXPAND_TAC "d" THEN GROUP_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `a:K = b` SUBST_ALL_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC disj THEN
      EXISTS_TAC `group_mul G1 (group_inv G1 e) (e':J)` THEN
      ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    USE_THEN "sa" (MP_TAC o SPEC `b:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `left_coset G1 (e:J) (ha (b:K)) = left_coset G1 e' (ha b)`
    MP_TAC THENL
     [ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_INV];
      ASM_REWRITE_TAC[]]]));;

(* ------------------------------------------------------------------------- *)
(* The case of two double cosets: if G is the union of c(G1) a h and         *)
(* c(G1) b h and these are disjoint, the transfer at c(u) is the product of  *)
(* the two transfers for a and for b.                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_MACKEY_2 = prove
 (`!(G1:J group) (G:K group) (c:J->K) h (A:B group) f a b u.
        group_homomorphism (G1,G) c /\ h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        a IN group_carrier G /\ b IN group_carrier G /\
        (!y. y IN group_carrier G
             ==> ?x. x IN group_carrier G1 /\
                     (group_mul G (c x) a IN left_coset G y h \/
                      group_mul G (c x) b IN left_coset G y h)) /\
        (!x. x IN group_carrier G1
             ==> ~(group_mul G (c x) a IN left_coset G b h)) /\
        abelian_group A /\
        group_homomorphism (subgroup_generated G h,A) f /\
        u IN group_carrier G1
        ==> group_transfer G h A f (c u) =
            group_mul A
             (group_transfer G1
               {z | z IN group_carrier G1 /\
                    group_mul G (group_inv G a) (group_mul G (c z) a) IN h}
               A (\z. f(group_mul G (group_inv G a) (group_mul G (c z) a)))
               u)
             (group_transfer G1
               {z | z IN group_carrier G1 /\
                    group_mul G (group_inv G b) (group_mul G (c z) b) IN h}
               A (\z. f(group_mul G (group_inv G b) (group_mul G (c z) b)))
               u)`,
  INTRO_TAC "!G1 G c h A f a b u; c sub fin aG bG cov nomeet ab hom uG" THEN
  USE_THEN "sub" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "c" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  USE_THEN "c" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN INTRO_TAC "pc pm; pi" THEN
  SUBGOAL_THEN `(c:J->K) (group_id G1) = group_id G` (LABEL_TAC "cid") THENL
   [USE_THEN "c" MP_TAC THEN SIMP_TAC[group_homomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:K = b)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    REMOVE_THEN "nomeet" (MP_TAC o SPEC `group_id G1:J`) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; IN_LEFT_COSET_SELF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G1:J group`; `G:K group`; `c:J->K`; `h:K->bool`; `A:B group`;
    `f:K->B`; `{a:K,b}`; `u:J`] GROUP_TRANSFER_MACKEY) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET;
                  IN_INSERT; NOT_IN_EMPTY] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      USE_THEN "cov" (MP_TAC o SPEC `y:K`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:J`; `a':K`; `b':K`] THEN
      REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_REWRITE_TAC[] THENL
       [USE_THEN "nomeet" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        REMOVE_THEN "nomeet" (MP_TAC o SPEC `group_inv G1 (x:J)`) THEN
        ASM_SIMP_TAC[GROUP_INV] THEN
        SUBGOAL_THEN `(c:J->K) x IN group_carrier G` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `group_mul G ((c:J->K) x) b IN left_coset G a h` THEN
        ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL; GROUP_INV] THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G b)
            (group_mul G (group_inv G ((c:J->K) x)) a) =
          group_inv G
           (group_mul G (group_inv G a) (group_mul G (c x) b))`
        SUBST1_TAC THENL
         [ABBREV_TAC `cx = (c:J->K) x` THEN GROUP_TAC;
          MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]]]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_SING; GROUP_TRANSFER; IN_SING;
               GROUP_SUM_SING]);;

(* ------------------------------------------------------------------------- *)
(* The maps of correspondences and their composition.                        *)
(* ------------------------------------------------------------------------- *)

let group_transfer_pullback = new_definition
 `group_transfer_pullback (G:K group) k (c:K->L) (A:B group) (f:L->B) =
     RESTRICTION (group_carrier G) (group_transfer G k A (f o c))`;;

let GROUP_TRANSFER_PULLBACK_COMPOSE = prove
 (`!(G:K group) (G':L group) (A:B group) k1 (c1:K->L) k2 (c2:L->M) (f:M->B).
        k1 subgroup_of G /\
        FINITE {left_coset G x k1 |x| x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G k1,G') c1 /\
        k2 subgroup_of G' /\
        FINITE {left_coset G' y k2 |y| y IN group_carrier G'} /\
        (!y. y IN group_carrier G'
             ==> ?x. x IN k1 /\ c1 x IN left_coset G' y k2) /\
        abelian_group A /\
        group_homomorphism (subgroup_generated G' k2,A) (f o c2)
        ==> group_transfer_pullback G k1 c1 A
              (group_transfer_pullback G' k2 c2 A f) =
            group_transfer_pullback G {x | x IN k1 /\ c1 x IN k2}
              (c2 o c1) A f`,
  INTRO_TAC "!G G' A k1 c1 k2 c2 f; sub1 fin1 hom1 sub2 fin2 meet ab homf" THEN
  USE_THEN "sub1" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated G (k1:K->bool)) = k1`
  (LABEL_TAC "car1") THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  ABBREV_TAC `k3 = {x:K | x IN k1 /\ (c1:K->L) x IN k2}` THEN
  SUBGOAL_THEN `(k3:K->bool) SUBSET k1` (LABEL_TAC "k31") THENL
   [EXPAND_TAC "k3" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(k3:K->bool) subgroup_of subgroup_generated G k1`
  (LABEL_TAC "sub31") THENL
   [MP_TAC(ISPECL
     [`subgroup_generated G (k1:K->bool)`; `G':L group`; `c1:K->L`;
      `k2:L->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k3:K->bool) subgroup_of G` (LABEL_TAC "sub3") THENL
   [ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {left_coset G x (k3:K->bool) |x| x IN k1} /\
    !u. u IN k1
        ==> group_transfer G' k2 A ((f:M->B) o (c2:L->M)) ((c1:K->L) u) =
            group_transfer (subgroup_generated G k1) k3 A ((f o c2) o c1) u`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated G (k1:K->bool)`; `G':L group`; `c1:K->L`;
      `k2:L->bool`; `A:B group`; `(f:M->B) o (c2:L->M)`]
     GROUP_TRANSFER_NATURAL) THEN
    ASM_REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `group_id G:K`) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[subgroup_of]; SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated G k3,A)
      (((f:M->B) o (c2:L->M)) o (c1:K->L))`
  (LABEL_TAC "hom3") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated G' (k2:L->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN CONJ_TAC THENL
     [USE_THEN "hom1" (MP_TAC o ISPEC `k3:K->bool` o
        MATCH_MP GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED) THEN
      ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      EXPAND_TAC "k3" THEN SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_transfer_pullback; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN REWRITE_TAC[o_ASSOC] THEN
  TRANS_TAC EQ_TRANS
   `group_transfer G k1 A
     (group_transfer (subgroup_generated G k1) k3 A
        (((f:M->B) o (c2:L->M)) o (c1:K->L))) g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_TRANSFER_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:K` THEN DISCH_TAC THEN REWRITE_TAC[o_THM; RESTRICTION] THEN
    SUBGOAL_THEN `(c1:K->L) u IN group_carrier G'` ASSUME_TAC THENL
     [USE_THEN "hom1" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[]];
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`G:K group`; `k3:K->bool`; `k1:K->bool`; `A:B group`;
                   `((f:M->B) o (c2:L->M)) o (c1:K->L)`; `g:K`]
      GROUP_TRANSFER_TRANSITIVE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let GROUP_TRANSFER_PULLBACK_EQ = prove
 (`!(G:K group) k (c:K->L) c' (A:B group) (f:L->B).
        k subgroup_of G /\ (!x. x IN k ==> c x = c' x)
        ==> group_transfer_pullback G k c A f =
            group_transfer_pullback G k c' A f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_transfer_pullback; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_TRANSFER_EQ THEN
  ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Mackey's formula for the composite of two correspondences: for a finite   *)
(* set s of representatives of the double cosets c1(k1) a k2, the composite  *)
(* of the maps of (k1,c1) and (k2,c2) is the sum over a in s of the maps of  *)
(* the correspondences ({x in k1 | a^-1 c1(x) a in k2}, x |-> c2(a^-1 c1(x)  *)
(* a)). For s = {1} this is the composition law.                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_PULLBACK_MACKEY = prove
 (`!(G:K group) (G':L group) (A:B group) k1 (c1:K->L) k2 (c2:L->M) (f:M->B)
   (s:L->bool).
        k1 subgroup_of G /\
        FINITE {left_coset G x k1 |x| x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G k1,G') c1 /\
        k2 subgroup_of G' /\
        FINITE {left_coset G' y k2 |y| y IN group_carrier G'} /\
        FINITE s /\ s SUBSET group_carrier G' /\
        (!y. y IN group_carrier G'
             ==> ?x a. x IN k1 /\ a IN s /\
                       group_mul G' (c1 x) a IN left_coset G' y k2) /\
        (!x a b. x IN k1 /\ a IN s /\ b IN s /\
                 group_mul G' (c1 x) a IN left_coset G' b k2
                 ==> a = b) /\
        abelian_group A /\
        group_homomorphism (subgroup_generated G' k2,A) (f o c2)
        ==> group_transfer_pullback G k1 c1 A
              (group_transfer_pullback G' k2 c2 A f) =
            RESTRICTION (group_carrier G)
             (\g. group_sum A s
                   (\a. group_transfer_pullback G
                          {x | x IN k1 /\
                               group_mul G' (group_inv G' a)
                                 (group_mul G' (c1 x) a) IN k2}
                          (\x. c2(group_mul G' (group_inv G' a)
                                    (group_mul G' (c1 x) a))) A f g))`,
  INTRO_TAC "!G G' A k1 c1 k2 c2 f s;
             sub1 fin1 hom1 sub2 fin2 fins sG cov disj ab homf" THEN
  REMOVE_THEN "disj" (fun disj ->
  USE_THEN "sub1" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated G (k1:K->bool)) = k1`
  (LABEL_TAC "car1") THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  USE_THEN "sG" (LABEL_TAC "sG'" o REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN `!x:K. x IN k1 ==> (c1:K->L) x IN group_carrier G'`
  (LABEL_TAC "c1G") THENL
   [USE_THEN "hom1" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ka = \a:L. {x:K | x IN k1 /\
                      group_mul G' (group_inv G' a)
                                   (group_mul G' ((c1:K->L) x) a) IN k2}` THEN
  SUBGOAL_THEN
   `!a:L. {x:K | x IN k1 /\
                 group_mul G' (group_inv G' a)
                              (group_mul G' ((c1:K->L) x) a) IN k2} = ka a`
  (fun th -> REWRITE_TAC[th] THEN LABEL_TAC "kadef" th) THENL
   [EXPAND_TAC "ka" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:L. a IN s
          ==> (ka a:K->bool) subgroup_of G /\ ka a SUBSET k1 /\
              FINITE {left_coset G x (ka a) |x| x IN k1} /\
              group_homomorphism (subgroup_generated G (ka a),A)
               (\x. (f:M->B)((c2:L->M)
                      (group_mul G' (group_inv G' a)
                                    (group_mul G' ((c1:K->L) x) a))))`
  (LABEL_TAC "sa") THENL
   [X_GEN_TAC `a:L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (k1:K->bool)`; `G':L group`; `c1:K->L`; `a:L`]
     GROUP_HOMOMORPHISM_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "homa") THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (k1:K->bool)`; `G':L group`;
      `\z:K. group_mul G' (group_inv G' a) (group_mul G' ((c1:K->L) z) a)`;
      `k2:L->bool`] CARD_LEFT_COSETS_HOMOMORPHIC_PREIMAGE) THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (k1:K->bool)`; `G':L group`;
      `\z:K. group_mul G' (group_inv G' a) (group_mul G' ((c1:K->L) z) a)`;
      `k2:L->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN
    DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `(ka (a:L):K->bool) subgroup_of G /\ ka a SUBSET k1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV];
        EXPAND_TAC "ka" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\x:K. (f:M->B)((c2:L->M)
               (group_mul G' (group_inv G' a)
                             (group_mul G' ((c1:K->L) x) a)))) =
      (f o c2) o
      (\z. group_mul G' (group_inv G' a) (group_mul G' (c1 z) a))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated G' (k2:L->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN CONJ_TAC THENL
     [USE_THEN "homa" (MP_TAC o ISPEC `(ka:L->K->bool) a` o
        MATCH_MP GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED) THEN
      ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      EXPAND_TAC "ka" THEN SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_transfer_pullback; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  TRANS_TAC EQ_TRANS
   `group_transfer G k1 A
     (\u. group_sum A s
           (\a. group_transfer (subgroup_generated G k1)
                  ((ka:L->K->bool) a) A
                  (\z. (f:M->B)((c2:L->M)
                         (group_mul G' (group_inv G' a)
                                       (group_mul G' ((c1:K->L) z) a))))
                  u)) g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_TRANSFER_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM; RESTRICTION] THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (k1:K->bool)`; `G':L group`; `c1:K->L`;
      `k2:L->bool`; `A:B group`; `(f:M->B) o (c2:L->M)`; `s:L->bool`;
      `u:K`] GROUP_TRANSFER_MACKEY) THEN
    ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [ACCEPT_TAC disj; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `k1:K->bool`; `A:B group`; `s:L->bool`;
    `\(a:L) (u:K).
        group_transfer (subgroup_generated G k1) ((ka:L->K->bool) a) A
          (\z. (f:M->B)((c2:L->M)
                 (group_mul G' (group_inv G' a)
                               (group_mul G' ((c1:K->L) z) a)))) u`;
    `g:K`] GROUP_TRANSFER_SUM) THEN
  ASM_REWRITE_TAC[GROUP_TRANSFER; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `a:L` THEN DISCH_TAC THEN
  REWRITE_TAC[o_DEF] THEN
  USE_THEN "sa" (MP_TAC o SPEC `a:L`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`G:K group`; `(ka:L->K->bool) a`; `k1:K->bool`; `A:B group`;
    `\x:K. (f:M->B)((c2:L->M)
             (group_mul G' (group_inv G' a)
                           (group_mul G' ((c1:K->L) x) a)))`;
    `g:K`] GROUP_TRANSFER_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The transfer of a product of two functions; the map of a correspondence   *)
(* takes homomorphisms to homomorphisms of G.                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_MUL = prove
 (`!(G:K group) h (A:B group) f f' g.
        h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        abelian_group A /\ g IN group_carrier G /\
        (!x. x IN h ==> f x IN group_carrier A /\ f' x IN group_carrier A)
        ==> group_transfer G h A (\x. group_mul A (f x) (f' x)) g =
            group_mul A (group_transfer G h A f g)
                        (group_transfer G h A f' g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_transfer] THEN
  MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`; `X:K->bool`]
    GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[]);;

let GROUP_TRANSFER_PULLBACK_HOMOMORPHISM = prove
 (`!(G:K group) k (c:K->L) (A:B group) (f:L->B).
        k subgroup_of G /\
        FINITE {left_coset G x k |x| x IN group_carrier G} /\
        abelian_group A /\
        group_homomorphism (subgroup_generated G k,A) (f o c)
        ==> group_homomorphism (G,A) (group_transfer_pullback G k c A f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_transfer_pullback; GROUP_HOMOMORPHISM_RESTRICTION] THEN
  MATCH_MP_TAC GROUP_TRANSFER_HOMOMORPHISM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The transfer and the corestriction of 1-cochains: for the trivial action  *)
(* the corestriction of a 1-cochain f, at g, is the transfer of x |-> f(x).  *)
(* ------------------------------------------------------------------------- *)

let GROUP_CORESTRICTION_COCHAIN_1_TRIVIAL = prove
 (`!r (G:K group) (M:B group#(A->B->B)) h (f:(num->K)->B) g.
        module r M /\ g IN group_carrier G
        ==> group_corestriction_cochain_1 G h M (\g x. x) f (\i. g) =
            group_transfer G h (FST M) (\x. f(\i. x)) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `\(g:K) (x:B). x`;
    `h:K->bool`; `f:(num->K)->B`] GROUP_CORESTRICTION_COCHAIN_1) THEN
  ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; group_transfer]);;

(* ------------------------------------------------------------------------- *)
(* Mackey's formula on the double cosets k d h of a group G (c the inclusion *)
(* of a subgroup k): for any choice r of representatives, the restriction to *)
(* k of the transfer from h is the sum over the double cosets d of the       *)
(* transfers from the stabilisers k INTER r(d) h r(d)^-1.                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_GROUP_DOUBLE_COSETS_FINITE_INDEX = prove
 (`!(G:K group) h k.
        FINITE {left_coset G x k |x| x IN group_carrier G}
        ==> FINITE(group_double_cosets G h k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_double_cosets G h k =
    IMAGE (group_setmul G (h:K->bool))
          {left_coset G x k |x| x IN group_carrier G}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_double_cosets; group_double_coset] THEN
    REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF];
    ASM_SIMP_TAC[FINITE_IMAGE]]);;

let GROUP_TRANSFER_DOUBLE_COSETS = prove
 (`!(G:K group) h k (A:B group) f (r:(K->bool)->K) u.
        h subgroup_of G /\ k subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        (!d. d IN group_double_cosets G k h ==> r d IN d) /\
        abelian_group A /\
        group_homomorphism (subgroup_generated G h,A) f /\ u IN k
        ==> group_transfer G h A f u =
            group_sum A (group_double_cosets G k h)
             (\d. group_transfer (subgroup_generated G k)
                    (group_double_stabilizer G k h (r d)) A
                    (\z. f(group_mul G (group_inv G (r d))
                                       (group_mul G z (r d)))) u)`,
  INTRO_TAC "!G h k A f r u; subh subk fin r ab hom uk" THEN
  USE_THEN "subh" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "subk" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(!x:K. x IN h ==> x IN group_carrier G) /\
    (!x:K. x IN k ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `k:K->bool`; `h:K->bool`]
    FINITE_GROUP_DOUBLE_COSETS_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `dc = group_double_cosets G (k:K->bool) (h:K->bool)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!d:K->bool.
        d IN dc
        ==> (r d:K) IN d /\ r d IN group_carrier G /\
            group_double_coset G k h (r d) = d`
  (LABEL_TAC "rd") THENL
   [X_GEN_TAC `d:K->bool` THEN DISCH_TAC THEN
    USE_THEN "r" (MP_TAC o SPEC `d:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `k:K->bool`; `h:K->bool`; `d:K->bool`;
                   `(r:(K->bool)->K) d`] GROUP_DOUBLE_COSET_OF_MEMBER) THEN
    MP_TAC(ISPECL [`G:K group`; `k:K->bool`; `h:K->bool`; `d:K->bool`]
      GROUP_DOUBLE_COSETS_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (k:K->bool)`; `G:K group`; `\x:K. x`;
    `h:K->bool`; `A:B group`; `f:K->B`; `IMAGE (r:(K->bool)->K) dc`; `u:K`]
   GROUP_TRANSFER_MACKEY) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FINITE_IMAGE;
               GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               GROUP_HOMOMORPHISM_ID] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `group_double_coset G k h (y:K) IN dc` ASSUME_TAC THENL
       [EXPAND_TAC "dc" THEN
        ASM_SIMP_TAC[GROUP_DOUBLE_COSET_IN_GROUP_DOUBLE_COSETS];
        ALL_TAC] THEN
      USE_THEN "rd" (MP_TAC o SPEC `group_double_coset G k h (y:K)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_GROUP_DOUBLE_COSET] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `p:K` (X_CHOOSE_THEN `q:K`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`group_inv G (p:K)`;
        `(r:(K->bool)->K)(group_double_coset G k h y)`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_INV; FUN_IN_IMAGE] THEN
      SUBGOAL_THEN
       `(p:K) IN group_carrier G /\ q IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G p) (group_mul G p (group_mul G y q)) =
        group_mul G y (q:K)`
      SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL] THEN
      SUBGOAL_THEN `group_mul G (group_inv G y) (group_mul G y q) = (q:K)`
      SUBST1_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[]];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      X_GEN_TAC `d:K->bool` THEN DISCH_TAC THEN
      X_GEN_TAC `d':K->bool` THEN DISCH_TAC THEN
      USE_THEN "rd" (MP_TAC o SPEC `d:K->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "rd" (MP_TAC o SPEC `d':K->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ABBREV_TAC `a = (r:(K->bool)->K) d` THEN
      ABBREV_TAC `b = (r:(K->bool)->K) d'` THEN
      SUBGOAL_THEN `(x:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:K) IN group_double_coset G k h b` MP_TAC THENL
       [REWRITE_TAC[IN_GROUP_DOUBLE_COSET] THEN
        MAP_EVERY EXISTS_TAC
         [`group_inv G (x:K)`;
          `group_mul G (group_inv G b) (group_mul G x (a:K))`] THEN
        ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN GROUP_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `k:K->bool`; `h:K->bool`; `d':K->bool`;
                     `a:K`] GROUP_DOUBLE_COSET_OF_MEMBER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      ASM_MESON_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; group_double_stabilizer]);;

(* ------------------------------------------------------------------------- *)
(* The operator of a double coset h a k of G on homomorphisms into A: it     *)
(* sends a homomorphism f of k to the homomorphism of h that is the transfer *)
(* from h INTER a k a^-1 of x |-> f(a^-1 x a) (the Hecke operator of the     *)
(* double coset on H^1 with trivial coefficients). The restriction to h of   *)
(* the transfer from k is the sum of these operators over the double cosets. *)
(* ------------------------------------------------------------------------- *)

let group_double_coset_transfer = new_definition
 `group_double_coset_transfer (G:K group) h k a (A:B group) (f:K->B) =
        group_transfer_pullback (subgroup_generated G h)
          (group_double_stabilizer G h k a)
          (\x. group_mul G (group_inv G a) (group_mul G x a)) A f`;;

let GROUP_DOUBLE_COSET_TRANSFER_HOMOMORPHISM = prove
 (`!(G:K group) h k a (A:B group) f.
        h subgroup_of G /\ k subgroup_of G /\ a IN group_carrier G /\
        FINITE {left_coset G x k |x| x IN group_carrier G} /\
        abelian_group A /\ group_homomorphism (subgroup_generated G k,A) f
        ==> group_homomorphism (subgroup_generated G h,A)
             (group_double_coset_transfer G h k a A f)`,
  INTRO_TAC "!G h k a A f; subh subk aG fin ab hom" THEN
  REWRITE_TAC[group_double_coset_transfer] THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (h:K->bool)`; `G:K group`; `\x:K. x`; `a:K`]
   GROUP_HOMOMORPHISM_CONJUGATE) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               GROUP_HOMOMORPHISM_ID] THEN
  DISCH_THEN(LABEL_TAC "ca") THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (h:K->bool)`; `G:K group`;
    `\z:K. group_mul G (group_inv G a) (group_mul G z a)`; `k:K->bool`]
   CARD_LEFT_COSETS_HOMOMORPHIC_PREIMAGE) THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (h:K->bool)`; `G:K group`;
    `\z:K. group_mul G (group_inv G a) (group_mul G z a)`; `k:K->bool`]
   SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GSYM group_double_stabilizer] THEN
  DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC GROUP_TRANSFER_PULLBACK_HOMOMORPHISM THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `subgroup_generated G (k:K->bool)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN CONJ_TAC THENL
   [USE_THEN "ca" (ACCEPT_TAC o
      ISPEC `group_double_stabilizer G (h:K->bool) (k:K->bool) (a:K)` o
      MATCH_MP GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED);
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_GROUP_DOUBLE_STABILIZER] THEN
    SIMP_TAC[]]);;

let GROUP_TRANSFER_DOUBLE_COSET_TRANSFERS = prove
 (`!(G:K group) h k (A:B group) f (r:(K->bool)->K) u.
        h subgroup_of G /\ k subgroup_of G /\
        FINITE {left_coset G x k |x| x IN group_carrier G} /\
        (!d. d IN group_double_cosets G h k ==> r d IN d) /\
        abelian_group A /\
        group_homomorphism (subgroup_generated G k,A) f /\ u IN h
        ==> group_transfer G k A f u =
            group_sum A (group_double_cosets G h k)
             (\d. group_double_coset_transfer G h k (r d) A f u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `k:K->bool`; `h:K->bool`; `A:B group`; `f:K->B`;
    `r:(K->bool)->K`; `u:K`] GROUP_TRANSFER_DOUBLE_COSETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_double_coset_transfer; group_transfer_pullback] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICTION; o_DEF]);;

the_interface := transfer_saved_interface;;
