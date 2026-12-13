(* ========================================================================= *)
(* Counting in abelian groups of prime power torsion: two homomorphisms      *)
(* intertwined by an involution, subgroups of bounded index, towers of       *)
(* torsion, and a count with kernels.                                        *)
(*                                                                           *)
(* All groups are written multiplicatively; p is a prime. Nothing here is    *)
(* special to curves; the statements are made for the classes of a modular   *)
(* curve of level N p killed by powers of p, with the two push forwards to   *)
(* the level N, and proposed for Library/grouptheory.ml.                     *)
(*                                                                           *)
(*  GROUP_HECKE_DEGENERACY_EIGEN  a, b homomorphisms of G into an abelian    *)
(*     group H, t an endomorphism of H, u a map of G with                    *)
(*     a (u y) * b y = t (a y) and b (u y) = (a y)^p. If u (u x) = x then    *)
(*     t (t (a x)) = (a x)^((p + 1)^2) and (b x)^(p + 1) = (t (a x))^p.      *)
(*  GROUP_HECKE_DEGENERACY_BOUND  if moreover the elements z of H killed by  *)
(*     p^j with t (t z) = z^((p + 1)^2) are killed by p^e, and x is killed   *)
(*     by p^j, then a x and b x are killed by p^e.                           *)
(*  ABELIAN_GROUP_PRIME_POWER_INDEX_POW  a finite subgroup s killed by a     *)
(*     power of p and a subgroup t of s with CARD s <= CARD t * p^n: the     *)
(*     p^n-th powers of the elements of s lie in t.                          *)
(*  ABELIAN_GROUP_PRIME_POWER_TORSION_TOWER_CARD  a subgroup s whose         *)
(*     elements killed by p are finitely many, at most p^t: its elements     *)
(*     killed by p^j are finitely many, at most p^(t * j).                   *)
(*  ABELIAN_GROUP_KERNEL_COUNT_INDEX_POW  the count: a finite subgroup fs    *)
(*     killed by p^j, subgroups ts and cs of fs, homomorphisms a and b that  *)
(*     are trivial on ts, such that the p^c-th powers of the elements of fs  *)
(*     in both kernels lie in cs; if the images of fs under a and b have at  *)
(*     most p^u elements, cs at most p^s, the elements killed by p^c at      *)
(*     most p^d, and p^(2 u + 2 s) <= CARD fs * CARD ts, then an element x   *)
(*     of fs with (a x)^(p^e) = 1 = (b x)^(p^e) has x^(p^(e + c + 2 d)) in   *)
(*     ts.                                                                   *)
(*                                                                           *)
(* How the proofs go. The first: apply the two relations at x and at u x     *)
(* and apply t. The index: in the quotient of s by t the order of a coset    *)
(* divides a power of p and the order of the quotient. The tower: the p-th   *)
(* power maps the elements killed by p^(j + 1) to those killed by p^j, with  *)
(* kernel the elements killed by p. The count: three times "image times      *)
(* kernel", then the index statement for the p^c-th powers of ts inside cs.  *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs line;   *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_ip_count_groups_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/grouptheory.ml";;

let mg_ip_count_groups_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two small facts: a homomorphism maps the carrier into the carrier, and    *)
(* iterated powers commute.                                                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_CARRIER_IMP = prove
 (`!G H (f:A->B) x.
        group_homomorphism (G,H) f /\ x IN group_carrier G
        ==> f x IN group_carrier H`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let GROUP_POW_POW_SWAP = prove
 (`!G (y:A) m n.
        y IN group_carrier G
        ==> group_pow G (group_pow G y m) n =
            group_pow G (group_pow G y n) m`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_POW] THEN
  AP_TERM_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two homomorphisms a, b and an endomorphism t of the target with           *)
(* a (u y) * b y = t (a y) and b (u y) = (a y)^p: at a point x with          *)
(* u (u x) = x the element a x satisfies t (t (a x)) = (a x)^((p + 1)^2),    *)
(* and (b x)^(p + 1) = (t (a x))^p.                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_HECKE_DEGENERACY_EIGEN = prove
 (`!(G:A group) (H:B group) a b (u:A->A) (t:B->B) p x.
        abelian_group H /\
        group_homomorphism (G,H) a /\ group_homomorphism (G,H) b /\
        group_homomorphism (H,H) t /\
        (!y. y IN group_carrier G ==> u y IN group_carrier G) /\
        (!y. y IN group_carrier G
             ==> group_mul H (a (u y)) (b y) = t (a y)) /\
        (!y. y IN group_carrier G ==> b (u y) = group_pow H (a y) p) /\
        x IN group_carrier G /\ u (u x) = x
        ==> t (t (a x)) = group_pow H (a x) ((p + 1) EXP 2) /\
            group_pow H (b x) (p + 1) = group_pow H (t (a x)) p`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab ha hb ht uc l1 l2 xc ux" THEN
  SUBGOAL_THEN `(u:A->A) x IN group_carrier G` (LABEL_TAC "uxc") THENL
   [USE_THEN "uc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A->B) x IN group_carrier H /\ a (u x) IN group_carrier H /\
    (b:A->B) x IN group_carrier H /\ b (u x) IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_CARRIER_IMP THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul H ((a:A->B) (u x)) (b x) = t (a x)`
  (LABEL_TAC "e1") THENL
   [USE_THEN "l1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:A->B) (u (x:A)) = group_pow H (a x) p`
  (LABEL_TAC "e2") THENL
   [USE_THEN "l2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul H ((a:A->B) x) (b (u x)) = t (a (u x))`
  (LABEL_TAC "e3") THENL
   [USE_THEN "l1" (MP_TAC o SPEC `(u:A->A) x`) THEN
    USE_THEN "ux" SUBST1_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "uxc" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:A->B) x = group_pow H ((a:A->B) (u x)) p`
  (LABEL_TAC "e4") THENL
   [USE_THEN "l2" (MP_TAC o SPEC `(u:A->A) x`) THEN
    USE_THEN "ux" SUBST1_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "uxc" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B->B) (a ((u:A->A) x)) = group_pow H (a x) (p + 1)`
  (LABEL_TAC "ta1") THENL
   [USE_THEN "e3" (SUBST1_TAC o SYM) THEN USE_THEN "e2" SUBST1_TAC THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(t:B->B) ((b:A->B) x) =
      group_pow H (group_pow H (a x) (p + 1)) p`
    (LABEL_TAC "tb") THENL
     [USE_THEN "e4" SUBST1_TAC THEN USE_THEN "ta1" (SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`H:B group`; `H:B group`; `t:B->B`]
        GROUP_HOMOMORPHISM_POW) THEN
      USE_THEN "ht" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "e1" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`H:B group`; `H:B group`; `t:B->B`]
      GROUP_HOMOMORPHISM_MUL) THEN
    USE_THEN "ht" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SPECL [`(a:A->B) ((u:A->A) x)`; `(b:A->B) x`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ta1" SUBST1_TAC THEN USE_THEN "tb" SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_POW; GSYM GROUP_POW_ADD] THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXP_2] THEN ARITH_TAC;
    USE_THEN "e1" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW] THEN
    USE_THEN "e4" (SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* With a bound for the elements z of H killed by p^j such that              *)
(* t (t z) = z^((p + 1)^2): both a x and b x are killed by p^e when x is     *)
(* killed by p^j and u (u x) = x. For b x: (b x)^((p + 1) p^e) = 1 and       *)
(* (b x)^(p^j) = 1, and p + 1 is prime to p^j.                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_HECKE_DEGENERACY_BOUND = prove
 (`!(G:A group) (H:B group) a b (u:A->A) (t:B->B) p j e x.
        abelian_group H /\
        group_homomorphism (G,H) a /\ group_homomorphism (G,H) b /\
        group_homomorphism (H,H) t /\
        (!y. y IN group_carrier G ==> u y IN group_carrier G) /\
        (!y. y IN group_carrier G
             ==> group_mul H (a (u y)) (b y) = t (a y)) /\
        (!y. y IN group_carrier G ==> b (u y) = group_pow H (a y) p) /\
        (!z. z IN group_carrier H /\
             group_pow H z (p EXP j) = group_id H /\
             t (t z) = group_pow H z ((p + 1) EXP 2)
             ==> group_pow H z (p EXP e) = group_id H) /\
        x IN group_carrier G /\ group_pow G x (p EXP j) = group_id G /\
        u (u x) = x
        ==> group_pow H (a x) (p EXP e) = group_id H /\
            group_pow H (b x) (p EXP e) = group_id H`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab ha hb ht uc l1 l2 bd xc xt ux" THEN
  MP_TAC(ISPECL
   [`G:A group`; `H:B group`; `a:A->B`; `b:A->B`; `u:A->A`; `t:B->B`;
    `p:num`; `x:A`] GROUP_HECKE_DEGENERACY_EIGEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tt") (LABEL_TAC "bp")) THEN
  SUBGOAL_THEN
   `(a:A->B) x IN group_carrier H /\ (b:A->B) x IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_CARRIER_IMP THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B->B) ((a:A->B) x) IN group_carrier H` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_CARRIER_IMP THEN
    EXISTS_TAC `H:B group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A->B) (group_id G) = group_id H /\
    (b:A->B) (group_id G) = group_id H /\
    (t:B->B) (group_id H) = group_id H`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "ha" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]);
      USE_THEN "hb" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]);
      USE_THEN "ht" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism])] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow H ((a:A->B) x) (p EXP j) = group_id H /\
    group_pow H ((b:A->B) x) (p EXP j) = group_id H`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `H:B group`; `a:A->B`]
        GROUP_HOMOMORPHISM_POW);
      MP_TAC(ISPECL [`G:A group`; `H:B group`; `b:A->B`]
        GROUP_HOMOMORPHISM_POW)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:A`; `p EXP j`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow H ((a:A->B) x) (p EXP e) = group_id H`
  (LABEL_TAC "ae") THENL
   [USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "ae" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`H:B group`; `group_pow H ((b:A->B) x) (p EXP e)`; `p + 1`; `p EXP j`]
   GROUP_POW_COPRIME_EQ_ID) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW] THEN MATCH_MP_TAC COPRIME_EXP THEN
    CONV_TAC NUMBER_RULE;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`H:B group`; `(b:A->B) x`; `p EXP e`; `p + 1`]
      GROUP_POW_POW_SWAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "bp" SUBST1_TAC THEN
    MP_TAC(ISPECL [`H:B group`; `(t:B->B) ((a:A->B) x)`; `p:num`; `p EXP e`]
      GROUP_POW_POW_SWAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`H:B group`; `H:B group`; `t:B->B`]
      GROUP_HOMOMORPHISM_POW) THEN
    USE_THEN "ht" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SPECL [`(a:A->B) x`; `p EXP e`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ae" SUBST1_TAC THEN ASM_REWRITE_TAC[GROUP_POW_ID];
    MP_TAC(ISPECL [`H:B group`; `(b:A->B) x`; `p EXP e`; `p EXP j`]
      GROUP_POW_POW_SWAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[GROUP_POW_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The index: a finite subgroup sb of an abelian group killed by p^j and a   *)
(* subgroup tb of sb with CARD sb <= CARD tb * p^n. Then the p^n-th power    *)
(* of every element of sb lies in tb: the order of its coset in sb / tb      *)
(* divides p^j and the order of the quotient, which is at most p^n.          *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_PRIME_POWER_INDEX_POW = prove
 (`!(G:A group) p j n sb tb.
        abelian_group G /\ prime p /\
        sb subgroup_of G /\ FINITE sb /\ tb subgroup_of G /\ tb SUBSET sb /\
        (!x. x IN sb ==> group_pow G x (p EXP j) = group_id G) /\
        CARD sb <= CARD tb * p EXP n
        ==> !x. x IN sb ==> group_pow G x (p EXP n) IN tb`,
  let lemma = prove
   (`!q ct cs pa pb.
        q * ct = cs /\ cs <= ct * pb /\ ~(cs = 0) /\ (pa <= q \/ q = 0)
        ==> pa <= pb`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBST1_TAC(SPECL [`q:num`; `ct:num`] MULT_SYM) THEN
    REWRITE_TAC[LE_MULT_LCANCEL; MULT_EQ_0] THEN ARITH_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "ab pr ss fs st sub kill card" THEN
  X_GEN_TAC `x:A` THEN DISCH_THEN(LABEL_TAC "xs") THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [USE_THEN "pr" MP_TAC THEN MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated G (sb:A->bool)) = sb`
  (LABEL_TAC "car") THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tb:A->bool) subgroup_of subgroup_generated G sb`
  (LABEL_TAC "st'") THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(tb:A->bool) normal_subgroup_of subgroup_generated G sb`
  (LABEL_TAC "nor") THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id G IN (tb:A->bool)` (LABEL_TAC "it") THENL
   [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_id G IN (sb:A->bool)` (LABEL_TAC "is") THENL
   [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. group_pow G (x:A) m IN sb` (LABEL_TAC "xp") THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (x:A) (p EXP j) = group_id G`
  (LABEL_TAC "xk") THENL
   [USE_THEN "kill" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD (sb:A->bool) = 0)` (LABEL_TAC "cnz") THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `gs = subgroup_generated G (sb:A->bool)` THEN
  ABBREV_TAC `qg = quotient_group gs (tb:A->bool)` THEN
  SUBGOAL_THEN
   `group_carrier (qg:(A->bool)group) =
    {right_coset gs tb y | y | (y:A) IN sb} /\
    group_id qg = tb`
  (CONJUNCTS_THEN2 (LABEL_TAC "qc") (LABEL_TAC "qi")) THENL
   [EXPAND_TAC "qg" THEN ASM_SIMP_TAC[QUOTIENT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (group_carrier (qg:(A->bool)group))`
  (LABEL_TAC "qf") THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset gs tb (x:A) IN group_carrier (qg:(A->bool)group)`
  (LABEL_TAC "cq") THENL
   [USE_THEN "qc" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. group_pow qg (right_coset gs tb (x:A)) m =
        right_coset gs tb (group_pow G x m)`
  (LABEL_TAC "qp") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`gs:A group`; `tb:A->bool`; `x:A`; `m:num`]
      QUOTIENT_GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "gs" THEN REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `right_coset gs tb (group_id G:A) = tb`
  (LABEL_TAC "rid") THENL
   [MP_TAC(ISPECL [`gs:A group`; `tb:A->bool`; `group_id G:A`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gs:A group`; `tb:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lag") THEN
  ABBREV_TAC `od = group_element_order qg (right_coset gs tb (x:A))` THEN
  SUBGOAL_THEN `od divides p EXP j` MP_TAC THENL
   [MP_TAC(ISPECL
     [`qg:(A->bool)group`; `right_coset gs tb (x:A)`; `p EXP j`]
     GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "odi"))) THEN
  MP_TAC(ISPECL [`qg:(A->bool)group`; `right_coset gs tb (x:A)`]
    GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "le" o MATCH_MP DIVIDES_LE) THEN
  SUBGOAL_THEN `p EXP i <= p EXP n` MP_TAC THENL
   [MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC
     [`CARD {right_coset gs tb y | y | (y:A) IN sb}`;
      `CARD (tb:A->bool)`; `CARD (sb:A->bool)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LE_EXP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`qg:(A->bool)group`; `right_coset gs tb (x:A)`; `p EXP n`]
   GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[DIVIDES_EXP_LE_IMP] THEN
  MP_TAC(ISPECL [`gs:A group`; `tb:A->bool`; `group_pow G (x:A) (p EXP n)`]
    RIGHT_COSET_EQ_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tower: if the elements of a subgroup sb that are killed by p are      *)
(* finitely many, at most p^t, then its elements killed by p^j are finitely  *)
(* many, at most p^(t * j). Induction on j: the p-th power maps the elements *)
(* killed by p^(j + 1) to those killed by p^j, with kernel inside the        *)
(* elements killed by p.                                                     *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_PRIME_POWER_TORSION_TOWER_CARD = prove
 (`!(G:A group) p t sb.
        abelian_group G /\ sb subgroup_of G /\
        FINITE {x | x IN sb /\ group_pow G x p = group_id G} /\
        CARD {x | x IN sb /\ group_pow G x p = group_id G} <= p EXP t
        ==> !j. FINITE {x | x IN sb /\
                            group_pow G x (p EXP j) = group_id G} /\
                CARD {x | x IN sb /\
                          group_pow G x (p EXP j) = group_id G}
                <= p EXP (t * j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab ss f1 c1" THEN
  SUBGOAL_THEN `!x:A. x IN sb ==> x IN group_carrier G`
  (LABEL_TAC "sc") THENL
   [USE_THEN "ss" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. {x:A | x IN sb /\ group_pow G x n = group_id G} subgroup_of G`
  (LABEL_TAC "sg") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `{x:A | x IN sb /\ group_pow G x n = group_id G} =
      sb INTER group_kernel (G,G) (\x. group_pow G x n)`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_kernel; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      USE_THEN "sc" MP_TAC THEN MESON_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING]];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [SUBGOAL_THEN
     `{x:A | x IN sb /\ group_pow G x (p EXP 0) = group_id G} =
      {group_id G}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXP; EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
         [USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_POW_1];
        DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_POW_1; GROUP_ID]];
      REWRITE_TAC[FINITE_SING; CARD_SING; MULT_CLAUSES; EXP; LE_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "fj") (LABEL_TAC "cj")) THEN
  USE_THEN "sg" (LABEL_TAC "sgn" o SPEC `p EXP (SUC j)`) THEN
  ABBREV_TAC
   `sj = {x:A | x IN sb /\ group_pow G x (p EXP j) = group_id G}` THEN
  ABBREV_TAC
   `sn = {x:A | x IN sb /\ group_pow G x (p EXP (SUC j)) = group_id G}` THEN
  ABBREV_TAC `s1 = {x:A | x IN sb /\ group_pow G x p = group_id G}` THEN
  SUBGOAL_THEN `IMAGE (\x:A. group_pow G x p) sn SUBSET sj`
  (LABEL_TAC "i1") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    EXPAND_TAC "sn" THEN EXPAND_TAC "sj" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_POW_POW] THEN
      ASM_REWRITE_TAC[GSYM(CONJUNCT2 EXP)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sn INTER group_kernel (G,G) (\x:A. group_pow G x p) SUBSET s1 /\
    {x:A | x IN sn /\ group_pow G x p = group_id G} SUBSET s1`
  (CONJUNCTS_THEN2 (LABEL_TAC "i2") (LABEL_TAC "i3")) THENL
   [REWRITE_TAC[SUBSET; IN_INTER; group_kernel; IN_ELIM_THM] THEN
    EXPAND_TAC "sn" THEN EXPAND_TAC "s1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (sn:A->bool)` (LABEL_TAC "fn") THENL
   [MP_TAC(ISPECL
     [`subgroup_generated G (sn:A->bool)`; `G:A group`;
      `\x:A. group_pow G x p`] CARD_EQ_GROUP_IMAGE_KERNEL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[group_image; group_kernel;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CARD_FINITE_CONG) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARD_MUL_FINITE THEN CONJ_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC `sj:A->bool` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `s1:A->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `G:A group`; `\x:A. group_pow G x p`; `sn:A->bool`]
   CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `t * SUC j = t * j + t`; EXP_ADD] THEN
  MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `CARD (sj:A->bool)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
    TRANS_TAC LE_TRANS `CARD (s1:A->bool)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The count. fs is a finite subgroup killed by p^j, ts and cs subgroups of  *)
(* fs, a and b homomorphisms that are trivial on ts, and the p^c-th powers   *)
(* of the elements of fs in both kernels lie in cs. With the bounds p^u for  *)
(* the two images of fs, p^s for cs, p^d for the elements killed by p^c and  *)
(* p^(2 u + 2 s) <= CARD fs * CARD ts, the p^c-th powers of ts have index    *)
(* at most p^(2 d) in cs.                                                    *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_KERNEL_COUNT_INDEX_POW = prove
 (`!(G:A group) (H:B group) p j c u s d a b fs ts cs.
        abelian_group G /\ prime p /\
        group_homomorphism (G,H) a /\ group_homomorphism (G,H) b /\
        fs subgroup_of G /\ FINITE fs /\
        (!x. x IN fs ==> group_pow G x (p EXP j) = group_id G) /\
        ts subgroup_of G /\ ts SUBSET fs /\
        cs subgroup_of G /\ cs SUBSET fs /\
        (!x. x IN ts ==> a x = group_id H /\ b x = group_id H) /\
        (!x. x IN fs /\ a x = group_id H /\ b x = group_id H
             ==> group_pow G x (p EXP c) IN cs) /\
        CARD (IMAGE a fs) <= p EXP u /\ CARD (IMAGE b fs) <= p EXP u /\
        CARD cs <= p EXP s /\
        FINITE {x | x IN group_carrier G /\
                    group_pow G x (p EXP c) = group_id G} /\
        CARD {x | x IN group_carrier G /\
                  group_pow G x (p EXP c) = group_id G} <= p EXP d /\
        p EXP (2 * u + 2 * s) <= CARD fs * CARD ts
        ==> !e x. x IN fs /\
                  group_pow H (a x) (p EXP e) = group_id H /\
                  group_pow H (b x) (p EXP e) = group_id H
                  ==> group_pow G x (p EXP (e + c + 2 * d)) IN ts`,
  let lemma = prove
   (`!pu ps pd ia ib ip kp it kt.
        ia <= pu /\ ib <= pu /\ ip <= ps /\ kp <= pd /\ kt <= pd /\
        ~(pu = 0) /\ ~(ps = 0) /\
        (pu * pu) * (ps * ps) <= (ia * (ib * (ip * kp))) * (it * kt)
        ==> ps <= it * (pd * pd)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ia * (ib * (ip * (kp * kt))) <= pu * (pu * (ps * (pd * pd)))`
    ASSUME_TAC THENL
     [REPEAT(MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`(pu * pu) * ps`; `ps:num`; `it * (pd * pd)`]
      LE_MULT_LCANCEL) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC LE_TRANS `(ia * (ib * (ip * (kp * kt)))) * it` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `(pu * pu) * (ps * ps) <= (ia * (ib * (ip * kp))) * (it * kt)` THEN
      ARITH_TAC;
      TRANS_TAC LE_TRANS `(pu * (pu * (ps * (pd * pd)))) * it` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ARITH_TAC]]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab pr ha hb sf ff kill st tsub sc csub tk ck ba bb bc fk bk big"
  THEN
  SUBGOAL_THEN `~(p = 0)` (LABEL_TAC "pnz") THENL
   [USE_THEN "pr" MP_TAC THEN MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN fs ==> x IN group_carrier G) /\
    (!x:A. x IN ts ==> x IN fs) /\ (!x:A. x IN cs ==> x IN fs)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fc")
    (CONJUNCTS_THEN2 (LABEL_TAC "tf") (LABEL_TAC "cf"))) THENL
   [USE_THEN "sf" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    USE_THEN "tsub" MP_TAC THEN USE_THEN "csub" MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?pw. group_homomorphism (G,G) pw /\
         (!x:A. pw x = group_pow G x (p EXP c))`
  (X_CHOOSE_THEN `pw:A->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "hp") (LABEL_TAC "pwd"))) THENL
   [EXISTS_TAC `\x:A. group_pow G x (p EXP c)` THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ts:A->bool) /\ FINITE (cs:A->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `fs:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `k1 = fs INTER group_kernel (G,H) (a:A->B)` THEN
  SUBGOAL_THEN `(k1:A->bool) subgroup_of G /\ FINITE k1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k1" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
      ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL];
      ASM_SIMP_TAC[FINITE_INTER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN k1 <=> x IN fs /\ (a:A->B) x = group_id H`
  (LABEL_TAC "m1") THENL
   [GEN_TAC THEN EXPAND_TAC "k1" THEN
    REWRITE_TAC[IN_INTER; group_kernel; IN_ELIM_THM] THEN
    USE_THEN "fc" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `k2 = k1 INTER group_kernel (G,H) (b:A->B)` THEN
  SUBGOAL_THEN `(k2:A->bool) subgroup_of G /\ FINITE k2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k2" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
      ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL];
      ASM_SIMP_TAC[FINITE_INTER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN k2 <=>
          x IN fs /\ (a:A->B) x = group_id H /\ (b:A->B) x = group_id H`
  (LABEL_TAC "m2") THENL
   [GEN_TAC THEN EXPAND_TAC "k2" THEN
    REWRITE_TAC[IN_INTER; group_kernel; IN_ELIM_THM] THEN
    USE_THEN "m1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fc" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `a:A->B`; `fs:A->bool`]
    CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E1") THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `b:A->B`; `k1:A->bool`]
    CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E2") THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `pw:A->A`; `k2:A->bool`]
    CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E3") THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `pw:A->A`; `ts:A->bool`]
    CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E4") THEN
  SUBGOAL_THEN `CARD (IMAGE (b:A->B) k1) <= p EXP u` (LABEL_TAC "B1") THENL
   [TRANS_TAC LE_TRANS `CARD (IMAGE (b:A->B) fs)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN EXPAND_TAC "k1" THEN
    REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD (IMAGE (pw:A->A) k2) <= p EXP s` (LABEL_TAC "B2") THENL
   [TRANS_TAC LE_TRANS `CARD (cs:A->bool)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD (k2 INTER group_kernel (G,G) (pw:A->A)) <= p EXP d /\
    CARD (ts INTER group_kernel (G,G) (pw:A->A)) <= p EXP d`
  (CONJUNCTS_THEN2 (LABEL_TAC "B3") (LABEL_TAC "B4")) THENL
   [CONJ_TAC THEN
    TRANS_TAC LE_TRANS
     `CARD {x:A | x IN group_carrier G /\
                  group_pow G x (p EXP c) = group_id G}` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER; group_kernel; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `tq = IMAGE (pw:A->A) ts` THEN
  SUBGOAL_THEN `(tq:A->bool) subgroup_of G /\ tq SUBSET cs /\ tq SUBSET ts`
  (CONJUNCTS_THEN2 (LABEL_TAC "sq")
    (CONJUNCTS_THEN2 (LABEL_TAC "qc") (LABEL_TAC "qt"))) THENL
   [EXPAND_TAC "tq" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN USE_THEN "pwd" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ck" MATCH_MP_TAC THEN
      MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["tf"; "tk"] THEN
      UNDISCH_TAC `(x:A) IN ts` THEN MESON_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN USE_THEN "pwd" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "big" (LABEL_TAC "big2" o REWRITE_RULE[MULT_2; EXP_ADD]) THEN
  SUBGOAL_THEN `p EXP s <= CARD (tq:A->bool) * (p EXP d * p EXP d)`
  (LABEL_TAC "main") THENL
   [MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC
     [`p EXP u`; `CARD (IMAGE (a:A->B) fs)`; `CARD (IMAGE (b:A->B) k1)`;
      `CARD (IMAGE (pw:A->A) k2)`;
      `CARD (k2 INTER group_kernel (G,G) (pw:A->A))`;
      `CARD (ts INTER group_kernel (G,G) (pw:A->A))`] THEN
    ASM_REWRITE_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `p:num`; `j:num`; `2 * d`; `cs:A->bool`; `tq:A->bool`]
   ABELIAN_GROUP_PRIME_POWER_INDEX_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:A` THEN DISCH_TAC THEN USE_THEN "kill" MATCH_MP_TAC THEN
      USE_THEN "cf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[MULT_2; EXP_ADD] THEN TRANS_TAC LE_TRANS `p EXP s` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "idx")] THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `x:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "fc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (group_pow G (x:A) (p EXP e)) (p EXP c) IN cs`
  ASSUME_TAC THENL
   [USE_THEN "ck" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`G:A group`; `H:B group`; `a:A->B`]
        GROUP_HOMOMORPHISM_POW) THEN
      USE_THEN "ha" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(MP_TAC o SPECL [`x:A`; `p EXP e`]) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`G:A group`; `H:B group`; `b:A->B`]
        GROUP_HOMOMORPHISM_POW) THEN
      USE_THEN "hb" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(MP_TAC o SPECL [`x:A`; `p EXP e`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (group_pow G (group_pow G (x:A) (p EXP e)) (p EXP c))
              (p EXP (2 * d)) =
    group_pow G x (p EXP (e + c + 2 * d))`
  (LABEL_TAC "pe") THENL
   [ASM_SIMP_TAC[GROUP_POW_POW; GROUP_POW] THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXP_ADD; MULT_AC];
    ALL_TAC] THEN
  REMOVE_THEN "idx" (MP_TAC o SPEC
   `group_pow G (group_pow G (x:A) (p EXP e)) (p EXP c)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "pe" SUBST1_TAC THEN
  USE_THEN "qt" (MP_TAC o REWRITE_RULE[SUBSET]) THEN MESON_TAC[]);;

the_interface := mg_ip_count_groups_saved_interface;;
type_invention_error := mg_ip_count_groups_saved_tie;;
