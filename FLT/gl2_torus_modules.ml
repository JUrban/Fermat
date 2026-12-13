(* ========================================================================= *)
(* The non-split torus of GL2 of a finite field of odd order and the simple  *)
(* modules without a vector fixed by the unipotent matrices (the cuspidal    *)
(* modules): their dimension, and the character of the torus that gives      *)
(* their trace at the matrices without eigenvalue.                           *)
(*                                                                           *)
(* f is a finite field with q elements, q odd, dl a non-square of f, k an    *)
(* algebraically closed field of characteristic 0 and G = GL2(f).            *)
(*                                                                           *)
(*   - General lemmas (no GL2): sums over a finite group                     *)
(*     (RING_SUM_GROUP_TRANSLATE, RING_SUM_GROUP_INV, RING_SUM_IMAGE_FIBRES, *)
(*     RING_SUM_SHIFT_SQUARE); characters of a finite commutative group:     *)
(*     orthogonality (GROUP_CHARACTER_SUM_ORTHOGONAL), a simple module is a  *)
(*     character (ABELIAN_GROUP_IRREDUCIBLE_MODULE_CHARACTER), the character *)
(*     of a module is a sum of characters                                    *)
(*     (ABELIAN_GROUP_MODULE_CHARACTER_SUM), the number of equal pairs of    *)
(*     two families (GROUP_CHARACTER_FAMILIES_SUM, CARD_PAIRS_MATCHING), the *)
(*     inverse character and two characters whose sum is invariant under     *)
(*     inversion (GROUP_CHARACTER_INVERSE, GROUP_CHARACTER_PAIR_INVERSE); a  *)
(*     root of unity z with z + 1/z rational has z^4 = 1 or z^6 = 1          *)
(*     (ROOT_OF_UNITY_RATIONAL_TRACE, GROUP_CHARACTER_ROOTS_4_OR_6);         *)
(*     orthogonality of characters as a sum, and for three simple modules    *)
(*     (GROUP_CHARACTER_ORTHOGONALITY_SUM, RING_SUM_ORTHONORMAL_TRIPLE).     *)
(*   - The non-split torus gl2_nonsplit_torus f dl = the matrices            *)
(*     (a, dl b; b, a) <> 0, a commutative subgroup of G                     *)
(*     (GL2_NONSPLIT_TORUS_SUBGROUP, _GROUP), of size q^2 - 1 with q - 1     *)
(*     scalar matrices (GL2_NONSPLIT_TORUS_SPLIT); elliptic matrices         *)
(*     (gl2_elliptic: no eigenvalue in f): they fix no line, each is         *)
(*     conjugate to an element of the torus by a matrix (1 t; 0 d)           *)
(*     (GL2_ELLIPTIC_CONJUGATE_TORUS), and for a class function cf that is   *)
(*     0 off the elliptic matrices 2 SUM_G cf = q (q - 1) SUM cf over the    *)
(*     non-scalar elements of the torus (GL2_ELLIPTIC_SUM); the characters   *)
(*     of square 1 of the torus modulo the scalars                           *)
(*     (GL2_NONSPLIT_TORUS_QUADRATIC: 1 or -1 as the norm a^2 - dl b^2 is a  *)
(*     square or not).                                                       *)
(*   - Modules W of G over k without nonzero vector fixed by all (1 t; 0 1): *)
(*     dim W = (q - 1) dim of the vectors fixed by all (a 0; 0 1)            *)
(*     (GL2_NO_UNIPOTENT_FIXED_DIMENSION, GL2_NO_UNIPOTENT_FIXED_RANK), and  *)
(*     for dim W = q - 1 and trivial action of the scalars the trace at a    *)
(*     matrix with a fixed line is the number of fixed lines minus 2         *)
(*     (GL2_NO_UNIPOTENT_FIXED_CHARACTER_LINES).                             *)
(*   - THE TORUS LEMMA (GL2_NONSPLIT_TORUS_CHARACTER): for such a W that is  *)
(*     simple there is a character theta of the torus, trivial on the        *)
(*     scalars, with theta^2 <> 1, such that the trace of c = (a, dl b; b,   *)
(*     a), b <> 0, on W is -(theta(c) + 1/theta(c)). On the way: the class   *)
(*     function chi_W - chi_St + 1 and its two sums (GL2_CUSPIDAL_DELTA),    *)
(*     the sums of chi_W and chi_W^2 over the torus                          *)
(*     (GL2_CUSPIDAL_TORUS_SUMS, _VALUES), the two characters of the torus   *)
(*     modulo the scalars that are missing in W (GL2_CUSPIDAL_TORUS_MISSING).*)
(*                                                                           *)
(* The continuation (rational characters, orders 3, 4, 6, the congruences of *)
(* the trace, lattices) is FLT/gl2_torus_rational.ml.                        *)
(*                                                                           *)
(* The needs lines: FLT/gl2_projective_line.ml for the modules on the        *)
(* projective line, the trace of a module without fixed vector of the        *)
(* unipotent matrices at the matrices (a b; 0 1), and through it             *)
(* Library/representations.ml; Library/mat2_algebra.ml for the tactics       *)
(* RING_MAT2_NORM_TAC, RING_MAT2_EQ_TAC. The file sets the numeral priority  *)
(* to num and type_invention_error on for its text, and restores both at     *)
(* the end.                                                                  *)
(*                                                                           *)
(* The proof of the torus lemma goes through the pairs of equal characters   *)
(* of two families and does not use that the torus modulo the scalars is     *)
(* cyclic.                                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 62 of the 63 theorems of this file are kept.  *)

needs "FLT/gl2_projective_line.ml";;
needs "Library/mat2_algebra.ml";;

let gl2_torus_modules_saved_interface = !the_interface;;
let gl2_torus_modules_saved_invention = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The conclusion of GROUP_MODULE_ACTION as assumptions: the module, and the *)
(* labels clo, aid, amul, aadd, ainv, azero, asmul for the clauses on the    *)
(* action in the order of that theorem.                                      *)
(* ------------------------------------------------------------------------- *)

let gl2tm_action_tac =
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2 (LABEL_TAC "amul")
   (CONJUNCTS_THEN2 (LABEL_TAC "aadd") (CONJUNCTS_THEN2 (LABEL_TAC "ainv")
   (CONJUNCTS_THEN2 (LABEL_TAC "azero") (LABEL_TAC "asmul"))))))));;

(* ------------------------------------------------------------------------- *)
(* FIELD_TAC and the characteristic. For a statement over a field named      *)
(* f:A ring with the hypotheses field f and                                  *)
(* ~(ring_add f (ring_1 f) (ring_1 f) = ring_0 f), FIELD_TAC may leave side  *)
(* conditions ~(ring_char f divides 2^n). gl2tm_char2_tac puts these facts   *)
(* (n = 1..8) among the assumptions and leaves the statement as it is;       *)
(* gl2tm_field2_tac is FIELD_TAC after it.                                   *)
(* ------------------------------------------------------------------------- *)

let FIELD_CHAR_NOT_DIVIDES_2_EXP = prove
 (`!(f:A ring) n.
        field f /\ ~(ring_char f divides 2) /\ ~(n = 0)
        ==> ~(ring_char f divides (2 EXP n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_DOMAIN_CHAR o
    MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0; ARITH_EQ];
    ASM_MESON_TAC[PRIME_DIVEXP]]);;

let gl2tm_pow2_thms =
  map (fun n ->
    GEN `f:A ring`
     (REWRITE_RULE[ARITH_EQ]
       (CONV_RULE NUM_REDUCE_CONV
         (SPECL [`f:A ring`; mk_small_numeral n]
            FIELD_CHAR_NOT_DIVIDES_2_EXP)))) [2;3;4;5;6;7;8];;

let gl2tm_char2_tac =
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `field (f:A ring)` THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `ring_add f (ring_1 f) (ring_1 f):A = ring_0 f` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (f:A ring) divides 2)` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EQ_0; ARITH_RULE `2 = 1 + 1`;
                RING_OF_NUM_ADD; RING_OF_NUM_1];
    ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPEC `f:A ring` th) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
   gl2tm_pow2_thms;;

let gl2tm_field2_tac = gl2tm_char2_tac THEN FIELD_TAC;;

(* ========================================================================= *)
(* Sums over a finite group and over the fibres of a map.                    *)
(* ========================================================================= *)

let RING_SUM_GROUP_TRANSLATE = prove
 (`!(r:A ring) (G:K group) (f:K->A) h.
        h IN group_carrier G
        ==> ring_sum r (group_carrier G) (\gg. f(group_mul G h gg)) =
            ring_sum r (group_carrier G) f /\
            ring_sum r (group_carrier G) (\gg. f(group_mul G gg h)) =
            ring_sum r (group_carrier G) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (group_mul G (h:K)) (group_carrier G) = group_carrier G /\
    IMAGE (\gg. group_mul G gg (h:K)) (group_carrier G) = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THENL
     [EXISTS_TAC `group_mul G (group_inv G h) (x:K)`;
      EXISTS_TAC `group_mul G (x:K) (group_inv G h)`] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_LID] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `group_mul G (h:K)`; `f:K->A`;
                   `group_carrier(G:K group)`] RING_SUM_IMAGE);
    MP_TAC(ISPECL [`r:A ring`; `\gg. group_mul G gg (h:K)`; `f:K->A`;
                   `group_carrier(G:K group)`] RING_SUM_IMAGE)] THEN
  ASM_REWRITE_TAC[o_DEF] THEN
  (ANTS_TAC THENL
    [ASM_SMT_TAC[GROUP_MUL_LCANCEL; GROUP_MUL_RCANCEL];
     DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])]));;

(* ------------------------------------------------------------------------- *)
(* A sum over s of a function of f x, when all fibres of f over its image    *)
(* have n elements, is n times the sum over the image.                       *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_IMAGE_FIBRES = prove
 (`!(r:A ring) (f:K->L) (gg:L->A) s n.
        FINITE s /\
        (!y. y IN IMAGE f s ==> gg y IN ring_carrier r) /\
        (!y. y IN IMAGE f s ==> CARD {x | x IN s /\ f x = y} = n)
        ==> ring_sum r s (\x. gg(f x)) =
            ring_mul r (ring_of_num r n) (ring_sum r (IMAGE f s) gg)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:K->L`; `\x:K. (gg:L->A)(f x)`; `s:K->bool`]
    RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (IMAGE (f:K->L) s)
      (\y. ring_mul r (ring_of_num r n) ((gg:L->A) y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:L` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r {x | x IN s /\ (f:K->L) x = y} (\x. (gg:L->A) y)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(gg:L->A) y`;
                   `{x | x IN s /\ (f:K->L) x = y}`] RING_SUM_CONST) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT];
    MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_SIMP_TAC[RING_OF_NUM; FINITE_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Two multiplicative functions e1, e2 from a finite group H to a field: the *)
(* sum of e1(h) e2(h^-1) over H is |H| if they agree on H and 0 otherwise.   *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_SUM_ORTHOGONAL = prove
 (`!(k:A ring) (H:K group) (ea:K->A) (eb:K->A).
        field k /\ FINITE(group_carrier H) /\
        (!h. h IN group_carrier H
             ==> ea h IN ring_carrier k /\ eb h IN ring_carrier k) /\
        (!gg h. gg IN group_carrier H /\ h IN group_carrier H
               ==> ea(group_mul H gg h) = ring_mul k (ea gg) (ea h) /\
                   eb(group_mul H gg h) = ring_mul k (eb gg) (eb h)) /\
        ea(group_id H) = ring_1 k /\ eb(group_id H) = ring_1 k
        ==> ring_sum k (group_carrier H)
              (\h. ring_mul k (ea h) (eb(group_inv H h))) =
            if !h. h IN group_carrier H ==> ea h = eb h
            then ring_of_num k (CARD(group_carrier H)) else ring_0 k`,
  let fl = prove
   (`!(f:A ring) a s.
        field f /\ a IN ring_carrier f /\ s IN ring_carrier f /\
        ~(a = ring_1 f) /\ ring_mul f a s = s
        ==> s = ring_0 f`,
    FIELD_TAC)
  and rl1 = RING_RULE
   `!r (x:A) y z.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r x z = ring_1 r /\ ring_mul r z y = ring_1 r
        ==> x = y`
  and rl2 = RING_RULE
   `!r (a:A) b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
            ring_mul r (ring_mul r a c) (ring_mul r d b)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h:K. h IN group_carrier H
          ==> ring_mul k ((eb:K->A) h) (eb(group_inv H h)) = ring_1 k /\
              ring_mul k (eb(group_inv H h)) (eb h) = ring_1 k`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul H (h:K) (group_inv H h) = group_id H /\
      group_mul H (group_inv H h) h = group_id H /\
      group_inv H h IN group_carrier H`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_MUL_RINV; GROUP_INV]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`h:K`; `group_inv H (h:K)`] th) THEN
      MP_TAC(SPECL [`group_inv H (h:K)`; `h:K`] th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k (group_carrier H) (\h:K. ring_1 k:A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(ea:K->A) h = eb h` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[RING_SUM_CONST; RING_1; RING_MUL_RID; RING_OF_NUM]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `hz:K` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `sm = ring_sum k (group_carrier H)
          (\h:K. ring_mul k ((ea:K->A) h) (eb(group_inv H h)))` THEN
  MATCH_MP_TAC fl THEN
  EXISTS_TAC `ring_mul k ((ea:K->A) hz) (eb(group_inv H hz))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL; GROUP_INV];
    EXPAND_TAC "sm" THEN REWRITE_TAC[RING_SUM];
    DISCH_TAC THEN UNDISCH_TAC `~((ea:K->A) hz = eb hz)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC rl1 THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(eb:K->A)(group_inv H hz)`] THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sm = ring_sum k (group_carrier H)
          (\gg:K. ring_mul k ((ea:K->A)(group_mul H hz gg))
                            (eb(group_inv H (group_mul H hz gg))))`
  (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`k:A ring`; `H:K group`;
      `\h:K. ring_mul k ((ea:K->A) h) (eb(group_inv H h))`; `hz:K`]
     RING_SUM_GROUP_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (group_carrier H)
      (\h:K. ring_mul k (ring_mul k ((ea:K->A) hz) (eb(group_inv H hz)))
                        (ring_mul k (ea h) (eb(group_inv H h))))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "sm" THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL; GROUP_INV];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL] THEN
    MATCH_MP_TAC rl2 THEN ASM_SIMP_TAC[GROUP_INV]]);;

(* ========================================================================= *)
(* Modules of a finite abelian group H over an algebraically closed field k  *)
(* of characteristic 0. An irreducible module is a line: every h acts as a   *)
(* scalar e(h) (Schur), e is multiplicative and is the character (the        *)
(* orthogonality relation gives dimension 1). The character of any module    *)
(* with a finite basis is a finite sum of such multiplicative functions      *)
(* (complete reducibility).                                                  *)
(* ========================================================================= *)

let ABELIAN_GROUP_IRREDUCIBLE_MODULE_CHARACTER = prove
 (`!(k:A ring) (H:K group) (M:B group#(A->B->B)) act.
        algebraically_closed_field k /\ ring_char k = 0 /\
        FINITE(group_carrier H) /\ abelian_group H /\
        irreducible_group_module k H M act /\ finitely_generated_module k M
        ==> ?e. (!h. h IN group_carrier H ==> e h IN ring_carrier k) /\
                e(group_id H) = ring_1 k /\
                (!gg h. gg IN group_carrier H /\ h IN group_carrier H
                       ==> e(group_mul H gg h) = ring_mul k (e gg) (e h)) /\
                (!h x. h IN group_carrier H /\ x IN group_carrier(FST M)
                       ==> act h x = SND M (e h) x) /\
                (!h. h IN group_carrier H
                     ==> group_character k H M act h = e h)`,
  let fl = prove
   (`!(f:A ring) n x.
        field f /\ n IN ring_carrier f /\ x IN ring_carrier f /\
        ~(n = ring_0 f) /\
        ring_mul f (ring_inv f n) (ring_mul f n x) = ring_1 f
        ==> x = ring_1 f`,
    FIELD_TAC)
  and rl = RING_RULE
   `!r (x:A) y d.
        x IN ring_carrier r /\ y IN ring_carrier r /\ d IN ring_carrier r /\
        ring_mul r x y = ring_1 r
        ==> ring_mul r (ring_mul r x d) (ring_mul r y d) = ring_mul r d d` in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `H:K group`; `vg:B group`; `sm:A->B->B`; `act:K->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST] o
              GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(ISPECL [`k:A ring`; `H:K group`; `(vg:B group,sm:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN gl2tm_action_tac THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier H
        ==> ?c. c IN ring_carrier (k:A ring) /\
                !x. x IN group_carrier vg
                    ==> (act:K->B->B) h x = (sm:A->B->B) c x`
  MP_TAC THENL
   [X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `H:K group`; `(vg:B group,sm:A->B->B)`;
                   `act:K->B->B`; `(act:K->B->B) h`]
      SCHUR_LEMMA_ALGEBRAICALLY_CLOSED) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[group_module_homomorphism; FST] THEN CONJ_TAC THENL
     [UNDISCH_TAC `group_module k H (vg:B group,sm:A->B->B) (act:K->B->B)` THEN
      REWRITE_TAC[group_module] THEN ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`gg:K`; `x:B`] THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul H h gg) x` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_mul H (h:K) gg = group_mul H gg h` SUBST1_TAC THENL
       [ASM_SMT_TAC[abelian_group]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `e:K->A` THEN DISCH_THEN(LABEL_TAC "sc") THEN
  EXISTS_TAC `e:K->A` THEN
  SUBGOAL_THEN `?x0:B. x0 IN group_carrier vg /\ ~(x0 = group_id vg)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~trivial_group(vg:B group)` THEN
    REWRITE_TAC[trivial_group] THEN
    MP_TAC(ISPEC `vg:B group` GROUP_ID) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier k /\ b IN ring_carrier k /\
          (sm:A->B->B) a x0 = sm b x0 ==> a = b`
  (LABEL_TAC "canc") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(sm:A->B->B) (ring_sub k a b) x0 = group_id vg`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `vg:B group`; `sm:A->B->B`]
        MODULE_SUB_SMUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`; `x0:B`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN
      MP_TAC(ISPECL [`k:A ring`; `vg:B group`; `sm:A->B->B`] MODULE_SMUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `vg:B group`; `sm:A->B->B`;
                   `ring_sub k a b:A`; `x0:B`] FIELD_MODULE_SMUL_EQ_ID) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:K->A)(group_id H) = ring_1 k` (LABEL_TAC "e1") THENL
   [USE_THEN "canc" MATCH_MP_TAC THEN
    USE_THEN "sc" (MP_TAC o SPEC `group_id H:K`) THEN
    REWRITE_TAC[GROUP_ID] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x0:B`)) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `vg:B group`; `sm:A->B->B`] MODULE_1_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg h. gg IN group_carrier H /\ h IN group_carrier H
          ==> (e:K->A)(group_mul H gg h) = ring_mul k (e gg) (e h)`
  (LABEL_TAC "emul") THENL
   [MAP_EVERY X_GEN_TAC [`gg:K`; `h:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul H (gg:K) h IN group_carrier H` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "sc" (fun th ->
      MAP_EVERY (fun (l,t) ->
        CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC l) (MATCH_MP th (ASSUME t)))
       ["sg",`(gg:K) IN group_carrier H`;
        "sh",`(h:K) IN group_carrier H`;
        "sgh",`group_mul H (gg:K) h IN group_carrier H`]) THEN
    USE_THEN "canc" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul H gg h) x0` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "sgh" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(act:K->B->B) gg (act h x0)` THEN CONJ_TAC THENL
     [USE_THEN "amul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(sm:A->B->B) (e(gg:K)) (sm (e(h:K)) x0)` THEN
    CONJ_TAC THENL
     [USE_THEN "sh" (fun th -> SUBST1_TAC(MATCH_MP th
        (ASSUME `(x0:B) IN group_carrier vg`))) THEN
      USE_THEN "sg" MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `vg:B group`; `sm:A->B->B`] MODULE_SMUL) THEN
      ASM_SIMP_TAC[];
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `vg:B group`; `sm:A->B->B`]
        MODULE_MUL_SMUL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `vg:B group`; `sm:A->B->B`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier H
        ==> group_character k H (vg:B group,sm:A->B->B) (act:K->B->B) h =
            ring_mul k (e h) (ring_of_num k (CARD(b:B->bool)))`
  (LABEL_TAC "chi") THENL
   [X_GEN_TAC `h:K` THEN DISCH_TAC THEN REWRITE_TAC[group_character] THEN
    USE_THEN "sc" (fun th ->
      CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sh")
       (MATCH_MP th (ASSUME `(h:K) IN group_carrier H`))) THEN
    SUBGOAL_THEN
     `module_trace k (vg:B group,sm:A->B->B) ((act:K->B->B) h) =
      module_trace k (vg,sm) (\x. sm ((e:K->A) h) x)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      USE_THEN "sh" ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(vg:B group,sm:A->B->B)`; `\x:B. x`;
                   `(e:K->A) h`; `b:B->bool`] MODULE_TRACE_SMUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `(vg:B group,sm:A->B->B)`; `b:B->bool`]
      MODULE_TRACE_ID) THEN
    ASM_SIMP_TAC[SND; MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (k:A ring) (CARD(group_carrier(H:K group))) = ring_0 k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(b:B->bool) = 1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `H:K group`; `(vg:B group,sm:A->B->B)`;
                   `act:K->B->B`] GROUP_CHARACTER_ORTHOGONALITY_SELF) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sum k (group_carrier H)
        (\gg. ring_mul k
              (group_character k H (vg:B group,sm:A->B->B) (act:K->B->B)
                               (group_inv H gg))
              (group_character k H (vg,sm) act gg)) =
      ring_mul k (ring_of_num k (CARD(group_carrier H)))
                 (ring_of_num k (CARD(b:B->bool) * CARD b))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum k (group_carrier H)
          (\gg:K. ring_of_num k (CARD(b:B->bool) * CARD b):A)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `gg:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        USE_THEN "chi" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]) THEN
        REWRITE_TAC[RING_OF_NUM_MUL] THEN MATCH_MP_TAC rl THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "sc" (fun th -> MESON_TAC[th; GROUP_INV;
            ASSUME `(gg:K) IN group_carrier H`]);
          USE_THEN "sc" (fun th -> MESON_TAC[th;
            ASSUME `(gg:K) IN group_carrier H`]);
          REWRITE_TAC[RING_OF_NUM];
          REMOVE_THEN "emul"
           (MP_TAC o SPECL [`group_inv H (gg:K)`; `gg:K`]) THEN
          ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV]];
        ASM_SIMP_TAC[RING_SUM_CONST; RING_OF_NUM]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_of_num k (CARD(group_carrier(H:K group))):A`;
      `ring_of_num k (CARD(b:B->bool) * CARD b):A`] fl) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[CONG_MOD_0; MULT_EQ_1] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sc" (fun th -> MESON_TAC[th]);
    USE_THEN "sc" (fun th -> MESON_TAC[th]);
    X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    USE_THEN "chi" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[RING_OF_NUM_1] THEN MATCH_MP_TAC RING_MUL_RID THEN
    USE_THEN "sc" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(h:K) IN group_carrier H`))) THEN
    SIMP_TAC[]]);;

let ABELIAN_GROUP_MODULE_CHARACTER_SUM = prove
 (`!(k:A ring) (H:K group) (M:B group#(A->B->B)) act.
        algebraically_closed_field k /\ ring_char k = 0 /\
        FINITE(group_carrier H) /\ abelian_group H /\
        group_module k H M act /\ finitely_generated_module k M
        ==> ?sa (e:(B->bool)->K->A).
               FINITE sa /\
               (!t h. t IN sa /\ h IN group_carrier H
                      ==> e t h IN ring_carrier k) /\
               (!t. t IN sa ==> e t (group_id H) = ring_1 k) /\
               (!t gg h. t IN sa /\ gg IN group_carrier H /\
                        h IN group_carrier H
                        ==> e t (group_mul H gg h) =
                            ring_mul k (e t gg) (e t h)) /\
               (!h. h IN group_carrier H
                    ==> group_character k H M act h =
                        ring_sum k sa (\t. e t h)) /\
               (!h. h IN group_carrier H /\
                    (!x. x IN group_carrier(FST M) ==> act h x = x)
                    ==> !t. t IN sa ==> e t h = ring_1 k)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `H:K group`; `vg:B group`; `sm:A->B->B`; `act:K->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `~(ring_of_num (k:A ring) (CARD(group_carrier(H:K group))) = ring_0 k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `module k (vg:B group,sm:A->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:K group`; `(vg:B group,sm:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_COMPLETELY_REDUCIBLE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `sa:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "irr")
     (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un"))))) THEN
  EXISTS_TAC `sa:(B->bool)->bool` THEN
  SUBGOAL_THEN
   `!t. t IN sa
        ==> ?e. (!h. h IN group_carrier H ==> e h IN ring_carrier k) /\
                e(group_id H) = ring_1 k /\
                (!gg h. gg IN group_carrier H /\ h IN group_carrier H
                       ==> e(group_mul H gg h) = ring_mul k (e gg) (e h)) /\
                (!h. h IN group_carrier H
                     ==> group_character k H
                           (subgroup_generated vg t,sm:A->B->B)
                           (act:K->B->B) h = e h)`
  MP_TAC THENL
   [X_GEN_TAC `t:B->bool` THEN DISCH_TAC THEN
    USE_THEN "irr" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B->bool) IN sa`))) THEN
    MP_TAC(ISPECL [`k:A ring`; `H:K group`;
                   `(subgroup_generated vg (t:B->bool),sm:A->B->B)`;
                   `act:K->B->B`]
      ABELIAN_GROUP_IRREDUCIBLE_MODULE_CHARACTER) THEN
    ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(vg:B group,sm:A->B->B)`; `t:B->bool`]
        FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
      SUBGOAL_THEN `submodule k (vg:B group,sm:A->B->B) t` ASSUME_TAC THENL
       [ASM_SMT_TAC[group_submodule]; ALL_TAC] THEN
      ASM_REWRITE_TAC[submodule_generated] THEN
      MP_TAC(ISPECL [`k:A ring`; `(vg:B group,sm:A->B->B)`; `t:B->bool`]
        MODULE_SPAN_EQ_SELF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `e:(B->bool)->K->A` THEN DISCH_THEN(LABEL_TAC "e") THEN
  EXISTS_TAC `e:(B->bool)->K->A` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "e" (fun th -> MESON_TAC[th]);
    USE_THEN "e" (fun th -> MESON_TAC[th]);
    USE_THEN "e" (fun th -> MESON_TAC[th]);
    X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `H:K group`; `vg:B group`; `sm:A->B->B`;
                   `act:K->B->B`; `sa:(B->bool)->bool`; `h:K`]
      GROUP_CHARACTER_INTERNAL_SUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "irr" (fun th -> MESON_TAC[th]);
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "e" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(t:B->bool) IN sa`))) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `h:K` THEN STRIP_TAC THEN X_GEN_TAC `t:B->bool` THEN
    DISCH_TAC THEN
    USE_THEN "e" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B->bool) IN sa`))) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `h:K` th) THEN MP_TAC(SPEC `group_id H:K` th)) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[group_character] THEN
    MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier vg` ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `H:K group`; `(vg:B group,sm:A->B->B)`;
                   `act:K->B->B`] GROUP_MODULE_ACTION) THEN
    ASM_SIMP_TAC[FST]]);;

(* ========================================================================= *)
(* Roots of unity z in a field of characteristic 0 with z + 1/z rational:    *)
(* z^4 = 1 or z^6 = 1.                                                       *)
(* The sums u_j = z^j + z^-j satisfy u_(j+2) = (z + 1/z) u_(j+1) - u_j. If b *)
(* (z + 1/z) = a with integers a, b, then b^j u_j is an integer congruent to *)
(* a^j modulo b (j >= 1); as u_n = 2, b divides a^n, so z + 1/z = m is an    *)
(* integer when a, b are coprime. If |m| >= 3 the integers u_j grow          *)
(* strictly, against u_n = 2. The values m = 2, -2, 0, -1, 1 give z = 1, z = *)
(* -1, z^2 = -1, z^3 = 1, z^3 = -1.                                          *)
(* ========================================================================= *)

let RING_POW_INV_SUM_RECURRENCE = prove
 (`!(r:A ring) z w j.
        z IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r z w = ring_1 r
        ==> ring_add r (ring_pow r z (SUC(SUC j)))
                       (ring_pow r w (SUC(SUC j))) =
            ring_sub r
             (ring_mul r (ring_add r z w)
               (ring_add r (ring_pow r z (SUC j)) (ring_pow r w (SUC j))))
             (ring_add r (ring_pow r z j) (ring_pow r w j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_pow] THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `j:num`] RING_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:A`; `j:num`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_pow r (w:A) j`,`q:A`) THEN
  SPEC_TAC(`ring_pow r (z:A) j`,`p:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC);;

let ROOT_OF_UNITY_TRACE_SEQUENCE = prove
 (`!(r:A ring) z w a b.
        z IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r z w = ring_1 r /\
        ring_mul r (ring_of_int r b) (ring_add r z w) = ring_of_int r a
        ==> !j. ?ia ib.
              ring_mul r (ring_pow r (ring_of_int r b) j)
                (ring_add r (ring_pow r z j) (ring_pow r w j)) =
              ring_of_int r ia /\
              ring_mul r (ring_pow r (ring_of_int r b) (SUC j))
                (ring_add r (ring_pow r z (SUC j)) (ring_pow r w (SUC j))) =
              ring_of_int r ib /\
              (~(j = 0) ==> (ia == a pow j) (mod b)) /\
              (ib == a pow (SUC j)) (mod b)`,
  let rl = prove
   (`!(r:A ring) be al s p u0 u1 u2.
        be IN ring_carrier r /\ al IN ring_carrier r /\ s IN ring_carrier r /\
        p IN ring_carrier r /\ u0 IN ring_carrier r /\
        u1 IN ring_carrier r /\ u2 IN ring_carrier r /\
        ring_mul r be s = al /\
        u2 = ring_sub r (ring_mul r s u1) u0
        ==> ring_mul r (ring_mul r be (ring_mul r be p)) u2 =
            ring_sub r
             (ring_mul r al (ring_mul r (ring_mul r be p) u1))
             (ring_mul r (ring_pow r be 2) (ring_mul r p u0))`,
    RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&1 + &1:int`; `a:int`] THEN
    REWRITE_TAC[ring_pow; RING_OF_INT_ADD; RING_OF_INT_1; INT_POW;
                INT_MUL_RID; INT_CONG_REFL] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LID; RING_ADD; RING_1; RING_OF_INT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ia:int` (X_CHOOSE_THEN `ib:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "hA") (CONJUNCTS_THEN2 (LABEL_TAC "hB")
     STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`ib:int`; `a * ib - b pow 2 * ia:int`] THEN
  REWRITE_TAC[NOT_SUC] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "hB" ACCEPT_TAC;
    REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_POW] THEN
    USE_THEN "hA" (SUBST1_TAC o SYM) THEN
    USE_THEN "hB" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ring_of_int r b:A`; `ring_of_int r a:A`;
      `ring_add r z w:A`; `ring_pow r (ring_of_int r b:A) j`;
      `ring_add r (ring_pow r z j) (ring_pow r (w:A) j)`;
      `ring_add r (ring_pow r z (SUC j)) (ring_pow r (w:A) (SUC j))`;
      `ring_add r (ring_pow r z (SUC(SUC j)))
                  (ring_pow r (w:A) (SUC(SUC j)))`] rl) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INT; RING_ADD; RING_POW] THEN
      MATCH_MP_TAC RING_POW_INV_SUM_RECURRENCE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_pow]];
    ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[INT_POW] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b ia ib c:int.
        (ib == c) (mod b) ==> (a * ib - b pow 2 * ia == a * c) (mod b)`) THEN
    ASM_REWRITE_TAC[]]);;

let ROOT_OF_UNITY_RATIONAL_TRACE_INTEGER = prove
 (`!(k:A ring) z n a b.
        field k /\ ring_char k = 0 /\ z IN ring_carrier k /\ ~(n = 0) /\
        ring_pow k z n = ring_1 k /\ ~(b = &0) /\
        ring_mul k (ring_of_int k b) (ring_add k z (ring_inv k z)) =
        ring_of_int k a
        ==> ?m. ring_add k z (ring_inv k z) = ring_of_int k m`,
  let fl = prove
   (`!(f:A ring) gg b r a.
        field f /\ gg IN ring_carrier f /\ b IN ring_carrier f /\
        r IN ring_carrier f /\ a IN ring_carrier f /\ ~(gg = ring_0 f) /\
        ring_mul f (ring_mul f b gg) r = ring_mul f a gg
        ==> ring_mul f b r = a`,
    FIELD_TAC)
  and rlneg = prove
   (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r (ring_neg r (ring_1 r)) x = y
        ==> x = ring_neg r y`,
    RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k (ring_0 k:A) n = ring_1 k` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ABBREV_TAC `w:A = ring_inv k z` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k /\ ring_mul k z w = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (w:A) n = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `w:A`; `n:num`] RING_MUL_POW) THEN
    ASM_REWRITE_TAC[RING_POW_ONE] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`] INT_GCD_COPRIME_EXISTS) THEN
  SPEC_TAC(`gcd(a:int,b)`,`gg:int`) THEN GEN_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a':int`; `b':int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(gg:int = &0) /\ ~(b':int = &0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(b' * gg:int = &0)` THEN REWRITE_TAC[INT_ENTIRE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_int k b') (ring_add k z w) = ring_of_int k a':A`
  (LABEL_TAC "red") THENL
   [MATCH_MP_TAC fl THEN EXISTS_TAC `ring_of_int k gg:A` THEN
    ASM_SIMP_TAC[RING_OF_INT; RING_ADD; GSYM RING_OF_INT_MUL] THEN
    REWRITE_TAC[GSYM RING_OF_INT_0; RING_OF_INT_EQ] THEN
    ASM_REWRITE_TAC[INT_CONG_MOD_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `w:A`; `a':int`; `b':int`]
    ROOT_OF_UNITY_TRACE_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ia:int` (X_CHOOSE_THEN `ib:int`
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  REWRITE_TAC[GSYM RING_OF_INT_POW; GSYM RING_OF_INT_1;
              GSYM RING_OF_INT_ADD; GSYM RING_OF_INT_MUL; RING_OF_INT_EQ] THEN
  ASM_REWRITE_TAC[INT_CONG_MOD_0] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `b':int = &1 \/ b' = -- &1` MP_TAC THENL
   [REWRITE_TAC[GSYM INT_DIVIDES_ONE] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!b e:int. coprime(e,b) /\ b divides e ==> b divides &1`) THEN
    EXISTS_TAC `(a':int) pow n` THEN ASM_REWRITE_TAC[INT_COPRIME_LPOW] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!b c d e:int. (c * d == e) (mod b) /\ b divides c ==> b divides e`) THEN
    MAP_EVERY EXISTS_TAC [`(b':int) pow n`; `&1 + &1:int`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_DIVIDES_RPOW THEN
    ASM_REWRITE_TAC[INT_DIVIDES_REFL];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `a':int` THEN REMOVE_THEN "red" MP_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_1; RING_MUL_LID; RING_ADD];
    EXISTS_TAC `--a':int` THEN REMOVE_THEN "red" MP_TAC THEN
    REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_1] THEN DISCH_TAC THEN
    MATCH_MP_TAC rlneg THEN ASM_SIMP_TAC[RING_ADD; RING_OF_INT]]);;

let ROOT_OF_UNITY_INTEGER_TRACE_BOUND = prove
 (`!(k:A ring) z w n m.
        field k /\ ring_char k = 0 /\
        z IN ring_carrier k /\ w IN ring_carrier k /\
        ring_mul k z w = ring_1 k /\ ~(n = 0) /\
        ring_pow k z n = ring_1 k /\ ring_pow k w n = ring_1 k /\
        ring_add k z w = ring_of_int k m
        ==> abs m <= &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. ?ia ib.
        ring_add k (ring_pow k z j) (ring_pow k w j):A = ring_of_int k ia /\
        ring_add k (ring_pow k z (SUC j)) (ring_pow k w (SUC j)) =
        ring_of_int k ib /\
        abs ia < abs ib /\ (~(j = 0) ==> &3 <= abs ia) /\ &3 <= abs ib`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&1 + &1:int`; `m:int`] THEN
      REWRITE_TAC[ring_pow; RING_OF_INT_ADD; RING_OF_INT_1] THEN
      ASM_SIMP_TAC[RING_MUL_RID] THEN
      UNDISCH_TAC `&2 < abs(m:int)` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `ia:int` (X_CHOOSE_THEN `ib:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "hA") (CONJUNCTS_THEN2 (LABEL_TAC "hB")
       STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`ib:int`; `m * ib - ia:int`] THEN
    REWRITE_TAC[NOT_SUC] THEN
    SUBGOAL_THEN `&3 * abs(ib:int) <= abs(m * ib)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_ABS_MUL] THEN MATCH_MP_TAC INT_LE_RMUL THEN
      UNDISCH_TAC `&2 < abs(m:int)` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "hB" ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `w:A`; `j:num`]
        RING_POW_INV_SUM_RECURRENCE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL];
      MATCH_MP_TAC(INT_ARITH
       `!p ia ib:int. &3 * abs ib <= abs p /\ abs ia < abs ib
                    ==> abs ib < abs(p - ia)`) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(INT_ARITH
       `!p ia ib:int. &3 * abs ib <= abs p /\ abs ia < abs ib /\ &3 <= abs ib
                    ==> &3 <= abs(p - ia)`) THEN
      EXISTS_TAC `ib:int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ia:int` (X_CHOOSE_THEN `ib:int`
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))))))) THEN
  REWRITE_TAC[GSYM RING_OF_INT_1; GSYM RING_OF_INT_ADD; RING_OF_INT_EQ] THEN
  ASM_REWRITE_TAC[INT_CONG_MOD_0] THEN INT_ARITH_TAC);;

let ROOT_OF_UNITY_RATIONAL_TRACE = prove
 (`!(k:A ring) z n a b.
        field k /\ ring_char k = 0 /\ z IN ring_carrier k /\ ~(n = 0) /\
        ring_pow k z n = ring_1 k /\ ~(b = &0) /\
        ring_mul k (ring_of_int k b) (ring_add k z (ring_inv k z)) =
        ring_of_int k a
        ==> ring_pow k z 4 = ring_1 k \/ ring_pow k z 6 = ring_1 k`,
  let c1 = prove
   (`!(f:A ring) z w.
        field f /\ z IN ring_carrier f /\ w IN ring_carrier f /\
        ~(ring_char f divides 4) /\ ring_mul f z w = ring_1 f /\
        ring_add f z w = ring_add f (ring_1 f) (ring_1 f)
        ==> ring_pow f z 4 = ring_1 f`,
    FIELD_TAC)
  and c2 = prove
   (`!(f:A ring) z w.
        field f /\ z IN ring_carrier f /\ w IN ring_carrier f /\
        ~(ring_char f divides 4) /\ ring_mul f z w = ring_1 f /\
        ring_add f z w = ring_neg f (ring_add f (ring_1 f) (ring_1 f))
        ==> ring_pow f z 4 = ring_1 f`,
    FIELD_TAC)
  and c3 = prove
   (`!(f:A ring) z w.
        field f /\ z IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f z w = ring_1 f /\
        ring_add f z w = ring_neg f (ring_1 f)
        ==> ring_pow f z 6 = ring_1 f`,
    FIELD_TAC)
  and c4 = prove
   (`!(f:A ring) z w.
        field f /\ z IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f z w = ring_1 f /\ ring_add f z w = ring_0 f
        ==> ring_pow f z 4 = ring_1 f`,
    FIELD_TAC)
  and c5 = prove
   (`!(f:A ring) z w.
        field f /\ z IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f z w = ring_1 f /\ ring_add f z w = ring_1 f
        ==> ring_pow f z 6 = ring_1 f`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `n:num`; `a:int`; `b:int`]
    ROOT_OF_UNITY_RATIONAL_TRACE_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `m:int` MP_TAC) THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k (ring_0 k:A) n = ring_1 k` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ABBREV_TAC `w:A = ring_inv k z` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k /\ ring_mul k z w = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (w:A) n = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `w:A`; `n:num`] RING_MUL_POW) THEN
    ASM_REWRITE_TAC[RING_POW_ONE] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tr") THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `w:A`; `n:num`; `m:int`]
    ROOT_OF_UNITY_INTEGER_TRACE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INT_ARITH
   `abs(m:int) <= &2
    ==> m = --(&1 + &1) \/ m = -- &1 \/ m = &0 \/ m = &1 \/
        m = &1 + &1`)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REMOVE_THEN "tr" MP_TAC THEN
  REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_ADD; RING_OF_INT_1;
              RING_OF_INT_0] THEN
  DISCH_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC c2;
    DISJ2_TAC THEN MATCH_MP_TAC c3;
    DISJ1_TAC THEN MATCH_MP_TAC c4;
    DISJ2_TAC THEN MATCH_MP_TAC c5;
    DISJ1_TAC THEN MATCH_MP_TAC c1] THEN
  EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* A multiplicative function on a group whose values all satisfy x^4 = 1 or  *)
(* x^6 = 1: either all values satisfy x^4 = 1 or all satisfy x^6 = 1.        *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_ROOTS_4_OR_6 = prove
 (`!(k:A ring) (H:K group) (e:K->A).
        (!h. h IN group_carrier H ==> e h IN ring_carrier k) /\
        (!gg h. gg IN group_carrier H /\ h IN group_carrier H
               ==> e(group_mul H gg h) = ring_mul k (e gg) (e h)) /\
        (!h. h IN group_carrier H
             ==> ring_pow k (e h) 4 = ring_1 k \/
                 ring_pow k (e h) 6 = ring_1 k)
        ==> (!h. h IN group_carrier H ==> ring_pow k (e h) 4 = ring_1 k) \/
            (!h. h IN group_carrier H ==> ring_pow k (e h) 6 = ring_1 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "alt"))) THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `h1:K` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `h2:K` STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "alt" (fun th ->
    MP_TAC(SPEC `group_mul H (h1:K) h2` th) THEN
    MP_TAC(SPEC `h1:K` th) THEN MP_TAC(SPEC `h2:K` th)) THEN
  ASM_SIMP_TAC[GROUP_MUL; RING_MUL_POW; RING_MUL_RID; RING_MUL_LID;
               RING_POW]);;

(* ========================================================================= *)
(* GL2 of a field f of characteristic not 2: the elliptic matrices (no       *)
(* eigenvalue in f) and the non-split torus C of a non-square dl of f, the   *)
(* matrices (a, dl b; b, a) with (a,b) <> (0,0) (multiplication by a + b     *)
(* sqrt dl on f(sqrt dl) in the basis 1, sqrt dl). It is a commutative       *)
(* subgroup; its elements with b <> 0 are elliptic.                          *)
(* ========================================================================= *)

let FIELD_CHAR_NE_2 = prove
 (`!f:A ring. field f /\ ~(ring_char f = 2)
              ==> ~(ring_add f (ring_1 f) (ring_1 f) = ring_0 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(f:A ring) divides 2` MP_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD; RING_OF_NUM_1];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[prime; PRIME_2]
    `!n. n divides 2 ==> n = 1 \/ n = 2`)) THEN
  ASM_REWRITE_TAC[RING_CHAR_EQ_1; TRIVIAL_RING_10] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

let gl2_elliptic = new_definition
 `gl2_elliptic (f:A ring) (gm:A^2^2) <=>
        gm IN group_carrier(general_linear_group f) /\
        ~(?c. c IN ring_carrier f /\
              ring_add f
               (ring_sub f (ring_pow f c 2)
                           (ring_mul f (ring_matrix_trace f gm) c))
               (ring_matrix_det f gm) = ring_0 f)`;;

let gl2_nonsplit_torus = new_definition
 `gl2_nonsplit_torus (f:A ring) dl =
        {ring_mat2 a (ring_mul f dl b) b a | a,b |
         a IN ring_carrier f /\ b IN ring_carrier f /\
         ~(a = ring_0 f /\ b = ring_0 f)}`;;

let IN_GL2_NONSPLIT_TORUS = prove
 (`!(f:A ring) dl c.
        c IN gl2_nonsplit_torus f dl <=>
        ?a b. a IN ring_carrier f /\ b IN ring_carrier f /\
              ~(a = ring_0 f /\ b = ring_0 f) /\
              c = ring_mat2 a (ring_mul f dl b) b a`,
  REWRITE_TAC[gl2_nonsplit_torus; IN_ELIM_THM] THEN
  REWRITE_TAC[CONJ_ASSOC]);;

(* The norm a^2 - dl b^2 of a + b sqrt dl is not 0 unless a = b = 0.         *)

let GL2_NONSPLIT_NORM_NONZERO = prove
 (`!(f:A ring) dl a b.
        field f /\ dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f /\ b = ring_0 f)
        ==> ~(ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b) =
              ring_0 f)`,
  let l0 = prove
   (`!(f:A ring) dl a b.
        field f /\ dl IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ b = ring_0 f /\
        ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b) =
        ring_0 f
        ==> a = ring_0 f`,
    FIELD_TAC)
  and l1 = prove
   (`!(f:A ring) dl a b.
        field f /\ dl IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b) =
        ring_0 f
        ==> ring_mul f (ring_div f a b) (ring_div f a b) = dl`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nz")))))) THEN
  DISCH_TAC THEN ASM_CASES_TAC `b:A = ring_0 f` THENL
   [REMOVE_THEN "nz" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC l0 THEN MAP_EVERY EXISTS_TAC [`dl:A`; `b:A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REMOVE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `ring_div f a b:A` THEN ASM_SIMP_TAC[RING_DIV] THEN
    MATCH_MP_TAC l1 THEN ASM_REWRITE_TAC[]]);;

let GL2_NONSPLIT_TORUS_IN_GL = prove
 (`!(f:A ring) dl a b.
        field f /\ dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f /\ b = ring_0 f)
        ==> ring_mat2 a (ring_mul f dl b) b a IN
            group_carrier(general_linear_group f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_UNIT; RING_SUB] THEN
  MATCH_MP_TAC GL2_NONSPLIT_NORM_NONZERO THEN ASM_REWRITE_TAC[]);;

let GL2_NONSPLIT_TORUS_MUL = prove
 (`!(f:A ring) dl a b a' b'.
        dl IN ring_carrier f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        a' IN ring_carrier f /\ b' IN ring_carrier f
        ==> ring_matrix_mul f (ring_mat2 a (ring_mul f dl b) b a)
                              (ring_mat2 a' (ring_mul f dl b') b' a') =
            ring_mat2
             (ring_add f (ring_mul f a a') (ring_mul f dl (ring_mul f b b')))
             (ring_mul f dl (ring_add f (ring_mul f a b') (ring_mul f b a')))
             (ring_add f (ring_mul f a b') (ring_mul f b a'))
             (ring_add f (ring_mul f a a') (ring_mul f dl (ring_mul f b b')))`,
  REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC);;

let GL2_NONSPLIT_TORUS_COMM = prove
 (`!(f:A ring) dl a b a' b'.
        dl IN ring_carrier f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        a' IN ring_carrier f /\ b' IN ring_carrier f
        ==> ring_matrix_mul f (ring_mat2 a (ring_mul f dl b) b a)
                              (ring_mat2 a' (ring_mul f dl b') b' a') =
            ring_matrix_mul f (ring_mat2 a' (ring_mul f dl b') b' a')
                              (ring_mat2 a (ring_mul f dl b) b a)`,
  REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC);;

(* The inverse of (a, dl b; b, a) is (a, -dl b; -b, a) / (a^2 - dl b^2).     *)

let GL2_NONSPLIT_TORUS_INV = prove
 (`!(f:A ring) dl a b.
        field f /\ dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f /\ b = ring_0 f)
        ==> ~(ring_mul f
               (ring_inv f (ring_sub f (ring_mul f a a)
                              (ring_mul f (ring_mul f dl b) b))) a =
              ring_0 f /\
              ring_mul f
               (ring_inv f (ring_sub f (ring_mul f a a)
                              (ring_mul f (ring_mul f dl b) b)))
               (ring_neg f b) = ring_0 f) /\
            group_inv (general_linear_group f)
                      (ring_mat2 a (ring_mul f dl b) b a) =
            ring_mat2
             (ring_mul f
               (ring_inv f (ring_sub f (ring_mul f a a)
                              (ring_mul f (ring_mul f dl b) b))) a)
             (ring_mul f dl
               (ring_mul f
                 (ring_inv f (ring_sub f (ring_mul f a a)
                                (ring_mul f (ring_mul f dl b) b)))
                 (ring_neg f b)))
             (ring_mul f
               (ring_inv f (ring_sub f (ring_mul f a a)
                              (ring_mul f (ring_mul f dl b) b)))
               (ring_neg f b))
             (ring_mul f
               (ring_inv f (ring_sub f (ring_mul f a a)
                              (ring_mul f (ring_mul f dl b) b))) a)`,
  let li = prove
   (`!(f:A ring) a b n.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        n IN ring_carrier f /\ ~(n = ring_0 f) /\
        ring_mul f (ring_inv f n) a = ring_0 f /\
        ring_mul f (ring_inv f n) (ring_neg f b) = ring_0 f
        ==> a = ring_0 f /\ b = ring_0 f`,
    FIELD_TAC)
  and le = prove
   (`!(f:A ring) dl a b n.
        field f /\ dl IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ n IN ring_carrier f /\ ~(n = ring_0 f) /\
        ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b) = n
        ==> ring_add f (ring_mul f a (ring_mul f (ring_inv f n) a))
             (ring_mul f (ring_mul f dl b)
                (ring_mul f (ring_inv f n) (ring_neg f b))) = ring_1 f /\
            ring_add f
             (ring_mul f a
               (ring_mul f dl (ring_mul f (ring_inv f n) (ring_neg f b))))
             (ring_mul f (ring_mul f dl b) (ring_mul f (ring_inv f n) a)) =
            ring_0 f /\
            ring_add f (ring_mul f b (ring_mul f (ring_inv f n) a))
             (ring_mul f a (ring_mul f (ring_inv f n) (ring_neg f b))) =
            ring_0 f /\
            ring_add f
             (ring_mul f b
               (ring_mul f dl (ring_mul f (ring_inv f n) (ring_neg f b))))
             (ring_mul f a (ring_mul f (ring_inv f n) a)) = ring_1 f`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a:A`; `b:A`]
    GL2_NONSPLIT_NORM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `n:A = ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [STRIP_TAC THEN MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `n:A`] li) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC GROUP_LINV_UNIQUE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_NEG];
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a:A`; `b:A`; `n:A`] le) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv f (n:A) IN ring_carrier f /\
      ring_neg f (b:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_NEG]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MUL; RING_MATRIX_1_MAT2]]);;

let GL2_NONSPLIT_TORUS_SUBGROUP = prove
 (`!(f:A ring) dl.
        field f /\ dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl)
        ==> gl2_nonsplit_torus f dl subgroup_of general_linear_group f`,
  let lm = prove
   (`!(f:A ring) dl a b a' b'.
        field f /\ dl IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ a' IN ring_carrier f /\
        b' IN ring_carrier f /\
        ~(ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b) =
          ring_0 f) /\
        ~(ring_sub f (ring_mul f a' a') (ring_mul f (ring_mul f dl b') b') =
          ring_0 f) /\
        ring_add f (ring_mul f a a') (ring_mul f dl (ring_mul f b b')) =
        ring_0 f /\
        ring_add f (ring_mul f a b') (ring_mul f b a') = ring_0 f
        ==> ring_1 f = ring_0 f`,
    FIELD_TAC) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  REWRITE_TAC[subgroup_of] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_GL2_NONSPLIT_TORUS] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_GL2_NONSPLIT_TORUS; RING_MATRIX_1_MAT2] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 f:A`; `ring_0 f:A`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    X_GEN_TAC `c:A^2^2` THEN REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a:A`; `b:A`]
      GL2_NONSPLIT_TORUS_INV) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f
        (ring_inv f (ring_sub f (ring_mul f a a)
                       (ring_mul f (ring_mul f dl b) b))) a:A`;
      `ring_mul f
        (ring_inv f (ring_sub f (ring_mul f a a)
                       (ring_mul f (ring_mul f dl b) b)))
        (ring_neg f b):A`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_NEG; RING_SUB] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    MAP_EVERY X_GEN_TAC [`c:A^2^2`; `c':A^2^2`] THEN
    REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `b':A` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[GL2_NONSPLIT_TORUS_MUL] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add f (ring_mul f a a') (ring_mul f dl (ring_mul f b b')):A`;
      `ring_add f (ring_mul f a b') (ring_mul f b a'):A`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a:A`; `b:A`; `a':A`; `b':A`] lm) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC GL2_NONSPLIT_NORM_NONZERO THEN ASM_REWRITE_TAC[]]);;

let GL2_NONSPLIT_TORUS_SCALAR = prove
 (`!(f:A ring) dl z.
        dl IN ring_carrier f /\ z IN ring_carrier f /\ ~(z = ring_0 f)
        ==> ring_mat2 z (ring_0 f) (ring_0 f) z IN gl2_nonsplit_torus f dl`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
  MAP_EVERY EXISTS_TAC [`z:A`; `ring_0 f:A`] THEN
  ASM_SIMP_TAC[RING_0; RING_MUL_RZERO]);;

let GL2_NONSPLIT_TORUS_GROUP = prove
 (`!(f:A ring) dl.
        field f /\ FINITE(ring_carrier f) /\ dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl)
        ==> group_carrier(subgroup_generated (general_linear_group f)
                            (gl2_nonsplit_torus f dl)) =
            gl2_nonsplit_torus f dl /\
            abelian_group(subgroup_generated (general_linear_group f)
                            (gl2_nonsplit_torus f dl)) /\
            FINITE(gl2_nonsplit_torus f dl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `dl:A`] GL2_NONSPLIT_TORUS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[abelian_group; CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GL2_NONSPLIT_TORUS_COMM THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(general_linear_group f:(A^2^2)group)` THEN
    ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Elliptic matrices: the conjugates of an elliptic matrix are elliptic, an  *)
(* elliptic matrix fixes no line, and the elements (a, dl b; b, a), b <> 0,  *)
(* of the torus are elliptic.                                                *)
(* ------------------------------------------------------------------------- *)

let GL2_ELLIPTIC_CONJUGATE = prove
 (`!(f:A ring) gg h.
        gl2_elliptic f gg /\ h IN group_carrier(general_linear_group f)
        ==> gl2_elliptic f
             (group_mul (general_linear_group f) h
               (group_mul (general_linear_group f) gg
                 (group_inv (general_linear_group f) h)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_elliptic] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE]);;

let GL2_ELLIPTIC_NO_FIXED_LINE = prove
 (`!(f:A ring) gm x.
        field f /\ gl2_elliptic f gm /\ x IN ring_lines f
        ==> ~(IMAGE (ring_matrix_vector_mul f gm) x = x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[gl2_elliptic; IN_GENERAL_LINEAR_GROUP; ring_lines;
              IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "nr"))
   (X_CHOOSE_THEN `v:A^2` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_vector_mul f gm v IN ring_vector_line f (v:A^2)`
  MP_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[RING_VECTOR_LINE_SELF];
    ALL_TAC] THEN
  REWRITE_TAC[ring_vector_line; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "nr" MP_TAC THEN REWRITE_TAC[] THEN EXISTS_TAC `c:A` THEN
  ASM_SIMP_TAC[RING_POW_2] THEN
  MP_TAC(ISPECL [`f:A ring`; `gm:A^2^2`; `c:A`]
    RING_MAT2_EIGENVECTOR_CHARPOLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `v:A^2` THEN ASM_REWRITE_TAC[]);;

let GL2_NONSPLIT_TORUS_ELLIPTIC = prove
 (`!(f:A ring) dl a b.
        field f /\ dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)
        ==> gl2_elliptic f (ring_mat2 a (ring_mul f dl b) b a)`,
  let le = prove
   (`!(f:A ring) dl a b c.
        field f /\ dl IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ c IN ring_carrier f /\ ~(b = ring_0 f) /\
        ring_add f
         (ring_sub f (ring_pow f c 2) (ring_mul f (ring_add f a a) c))
         (ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b)) =
        ring_0 f
        ==> ring_mul f (ring_div f (ring_sub f c a) b)
                       (ring_div f (ring_sub f c a) b) = dl`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[gl2_elliptic] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
  EXISTS_TAC `ring_div f (ring_sub f c a) b:A` THEN
  ASM_SIMP_TAC[RING_DIV; RING_SUB] THEN MATCH_MP_TAC le THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In a finite field two non-squares differ by a nonzero square (the         *)
(* squares have index 2 in the multiplicative group).                        *)
(* ------------------------------------------------------------------------- *)

let FIELD_NONSQUARE_RATIO = prove
 (`!(f:A ring) dl d.
        field f /\ FINITE(ring_carrier f) /\
        dl IN ring_carrier f /\ d IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = d)
        ==> ?y. y IN ring_carrier f /\ ~(y = ring_0 f) /\
                ring_mul f dl (ring_mul f y y) = d`,
  let lodd = prove
   (`!i j. ODD i /\ ODD j /\ i <= j ==> ?m. j = i + 2 * m`,
    REWRITE_TAC[ODD_EXISTS] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `m' - m:num` THEN ASM_ARITH_TAC)
  and lf = prove
   (`!(f:A ring) dl d p.
        field f /\ dl IN ring_carrier f /\ d IN ring_carrier f /\
        p IN ring_carrier f /\ ~(dl = ring_0 f) /\
        dl = ring_mul f d (ring_mul f p p)
        ==> ~(ring_inv f p = ring_0 f) /\
            ring_mul f dl (ring_mul f (ring_inv f p) (ring_inv f p)) = d`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "n2")))))) THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_PRIMITIVE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "gen")))) THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier f /\
          ~(?y. y IN ring_carrier f /\ ring_mul f y y = x)
          ==> ~(x = ring_0 f) /\ ?i. ODD i /\ ring_pow f gg i = x`
  (LABEL_TAC "odd") THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 f:A` o
        GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
      SIMP_TAC[RING_0; RING_MUL_LZERO];
      DISCH_TAC] THEN
    USE_THEN "gen" (fun th -> MP_TAC(MATCH_MP th
     (CONJ (ASSUME `(x:A) IN ring_carrier f`)
           (ASSUME `~(x:A = ring_0 f)`)))) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[GSYM NOT_EVEN; EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_pow f gg m:A` o
      GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD] THEN
    ASM_REWRITE_TAC[GSYM MULT_2];
    ALL_TAC] THEN
  REMOVE_THEN "odd" (fun th ->
    MP_TAC(SPEC `d:A` th) THEN MP_TAC(SPEC `dl:A` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
  DISJ_CASES_TAC(ARITH_RULE `i <= j \/ j <= i`) THENL
   [MP_TAC(SPECL [`i:num`; `j:num`] lodd) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    EXISTS_TAC `ring_pow f gg m:A` THEN
    SUBGOAL_THEN
     `ring_mul f dl (ring_mul f (ring_pow f gg m) (ring_pow f gg m)) = d:A`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_pow f gg i = dl:A` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN ASM_REWRITE_TAC[GSYM MULT_2];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul f dl (ring_mul f (ring_pow f gg m) (ring_pow f gg m)) =
      d:A` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_0] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`j:num`; `i:num`] lodd) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    EXISTS_TAC `ring_inv f (ring_pow f gg m):A` THEN
    ASM_SIMP_TAC[RING_POW; RING_INV] THEN
    MATCH_MP_TAC lf THEN ASM_SIMP_TAC[RING_POW] THEN
    UNDISCH_TAC `ring_pow f gg j = d:A` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN ASM_REWRITE_TAC[GSYM MULT_2]]);;

(* ------------------------------------------------------------------------- *)
(* An elliptic matrix g is conjugate into the torus by a matrix (1 t; 0 d):  *)
(* with x = tr(g)/2 the element x^2 - det(g) is a non-square, so it is dl    *)
(* y^2, and g p = p (x, dl y; y, x) for p = (1, (g11 - x)/y; 0, g21/y).      *)
(* ------------------------------------------------------------------------- *)

let GL2_ELLIPTIC_CONJUGATE_TORUS = prove
 (`!(f:A ring) dl gg.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        gl2_elliptic f gg
        ==> ?t d a b.
              t IN ring_carrier f /\ d IN ring_carrier f /\
              ~(d = ring_0 f) /\
              a IN ring_carrier f /\ b IN ring_carrier f /\
              ~(b = ring_0 f) /\
              ring_matrix_mul f gg (ring_mat2 (ring_1 f) t (ring_0 f) d) =
              ring_matrix_mul f (ring_mat2 (ring_1 f) t (ring_0 f) d)
                                (ring_mat2 a (ring_mul f dl b) b a)`,
  let lx = prove
   (`!(f:A ring) s.
        field f /\ s IN ring_carrier f /\
        ~(ring_add f (ring_1 f) (ring_1 f) = ring_0 f)
        ==> ring_mul f (ring_add f (ring_1 f) (ring_1 f))
              (ring_div f s (ring_add f (ring_1 f) (ring_1 f))) = s`,
    gl2tm_field2_tac)
  and lr = prove
   (`!(r:A ring) x y tr dt.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        tr IN ring_carrier r /\ dt IN ring_carrier r /\
        ring_mul r (ring_add r (ring_1 r) (ring_1 r)) x = tr /\
        ring_mul r y y = ring_sub r (ring_mul r x x) dt
        ==> ring_add r
             (ring_sub r (ring_pow r (ring_add r x y) 2)
                         (ring_mul r tr (ring_add r x y))) dt = ring_0 r`,
    RING_TAC)
  and lg = prove
   (`!(r:A ring) al be ka.
        al IN ring_carrier r /\ be IN ring_carrier r /\ ka IN ring_carrier r
        ==> ring_add r
             (ring_sub r (ring_pow r al 2)
                         (ring_mul r (ring_add r al ka) al))
             (ring_sub r (ring_mul r al ka) (ring_mul r be (ring_0 r))) =
            ring_0 r`,
    RING_TAC)
  and ldiv = prove
   (`!(f:A ring) u y.
        field f /\ u IN ring_carrier f /\ y IN ring_carrier f /\
        ~(y = ring_0 f)
        ==> ring_mul f (ring_div f u y) y = u /\
            (ring_div f u y = ring_0 f ==> u = ring_0 f)`,
    FIELD_TAC)
  and lmat = prove
   (`!(f:A ring) al be ga ka dl x y t dv.
        field f /\ al IN ring_carrier f /\ be IN ring_carrier f /\
        ga IN ring_carrier f /\ ka IN ring_carrier f /\
        dl IN ring_carrier f /\ x IN ring_carrier f /\
        y IN ring_carrier f /\ t IN ring_carrier f /\
        dv IN ring_carrier f /\ ~(y = ring_0 f) /\
        ~(ring_add f (ring_1 f) (ring_1 f) = ring_0 f) /\
        ring_mul f t y = ring_sub f al x /\ ring_mul f dv y = ga /\
        ring_mul f (ring_add f (ring_1 f) (ring_1 f)) x = ring_add f al ka /\
        ring_mul f dl (ring_mul f y y) =
        ring_sub f (ring_mul f x x)
                   (ring_sub f (ring_mul f al ka) (ring_mul f be ga))
        ==> ring_matrix_mul f (ring_mat2 al be ga ka)
                              (ring_mat2 (ring_1 f) t (ring_0 f) dv) =
            ring_matrix_mul f (ring_mat2 (ring_1 f) t (ring_0 f) dv)
                              (ring_mat2 x (ring_mul f dl y) y x)`,
    gl2tm_char2_tac THEN REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN FIELD_TAC) in
  GEN_TAC THEN GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`al:A`; `be:A`; `ga:A`; `ka:A`] THEN
  REWRITE_TAC[gl2_elliptic; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     MP_TAC)))))) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2] THEN
  DISCH_THEN(LABEL_TAC "ell") THEN
  MP_TAC(ISPEC `f:A ring` FIELD_CHAR_NE_2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `x:A = ring_div f (ring_add f al ka)
                     (ring_add f (ring_1 f) (ring_1 f))` THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier f /\
    ring_mul f (ring_add f (ring_1 f) (ring_1 f)) x = ring_add f al ka`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MATCH_MP_TAC lx THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(?y:A. y IN ring_carrier f /\
            ring_mul f y y =
            ring_sub f (ring_mul f x x)
                       (ring_sub f (ring_mul f al ka) (ring_mul f be ga)))`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "ell" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `ring_add f x y:A` THEN ASM_SIMP_TAC[RING_ADD] THEN
    MATCH_MP_TAC lr THEN ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `dl:A`;
    `ring_sub f (ring_mul f x x)
                (ring_sub f (ring_mul f al ka) (ring_mul f be ga)):A`]
   FIELD_NONSQUARE_RATIO) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ga:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "ell" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `al:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lg THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `t:A = ring_div f (ring_sub f al x) y` THEN
  ABBREV_TAC `dv:A = ring_div f ga y` THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier f /\ dv IN ring_carrier f /\
    ring_mul f t y = ring_sub f al x /\ ring_mul f dv y = ga /\
    ~(dv = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "dv"] THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_sub f al x:A`; `y:A`] ldiv) THEN
    MP_TAC(ISPECL [`f:A ring`; `ga:A`; `y:A`] ldiv) THEN
    ASM_SIMP_TAC[RING_SUB] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`t:A`; `dv:A`; `x:A`; `y:A`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lmat THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The matrices r = (1 t; 0 d) with r c = c0 r for c, c0 in the torus, not   *)
(* scalar: r = 1 and c0 = c, or r = (1 0; 0 -1) and c0 the conjugate of c.   *)
(* ------------------------------------------------------------------------- *)

let GL2_NONSPLIT_TORUS_AFFINE_CONJUGATE = prove
 (`!(f:A ring) dl t d a b a0 b0.
        field f /\ ~(ring_char f = 2) /\
        dl IN ring_carrier f /\ ~(dl = ring_0 f) /\
        t IN ring_carrier f /\ d IN ring_carrier f /\ ~(d = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        a0 IN ring_carrier f /\ b0 IN ring_carrier f /\
        ring_matrix_mul f (ring_mat2 (ring_1 f) t (ring_0 f) d)
                          (ring_mat2 a (ring_mul f dl b) b a) =
        ring_matrix_mul f (ring_mat2 a0 (ring_mul f dl b0) b0 a0)
                          (ring_mat2 (ring_1 f) t (ring_0 f) d)
        ==> t = ring_0 f /\ a0 = a /\
            (d = ring_1 f /\ b0 = b \/
             d = ring_neg f (ring_1 f) /\ b0 = ring_neg f b)`,
  let lk = prove
   (`!(f:A ring) dl t d a b a0 b0.
        field f /\ ~(ring_add f (ring_1 f) (ring_1 f) = ring_0 f) /\
        dl IN ring_carrier f /\ ~(dl = ring_0 f) /\
        t IN ring_carrier f /\ d IN ring_carrier f /\ ~(d = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        a0 IN ring_carrier f /\ b0 IN ring_carrier f
        ==> ring_matrix_mul f (ring_mat2 (ring_1 f) t (ring_0 f) d)
                              (ring_mat2 a (ring_mul f dl b) b a) =
            ring_matrix_mul f (ring_mat2 a0 (ring_mul f dl b0) b0 a0)
                              (ring_mat2 (ring_1 f) t (ring_0 f) d)
            ==> t = ring_0 f /\ a0 = a /\
                ring_mul f d d = ring_1 f /\ b0 = ring_mul f d b`,
    gl2tm_char2_tac THEN STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    FIELD_TAC)
  and ld = prove
   (`!(f:A ring) d b.
        field f /\ d IN ring_carrier f /\ b IN ring_carrier f /\
        ring_mul f d d = ring_1 f /\ ~(d = ring_1 f)
        ==> d = ring_neg f (ring_1 f) /\
            ring_mul f d b = ring_neg f b`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` FIELD_CHAR_NE_2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `dl:A`; `t:A`; `d:A`; `a:A`; `b:A`; `a0:A`;
                 `b0:A`] lk) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `d:A = ring_1 f` THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_LID];
    DISJ2_TAC THEN MATCH_MP_TAC ld THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation and commutation:                                              *)
(* x y x^-1 = z iff x y = z x; if p c0 = g p and r c1 = c0 r then (p r) c1 = *)
(* g (p r); if (p r) c = g (p r) and p c0 = g p then r c = c0 r.             *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONJUGATE_EQ_COMMUTE = prove
 (`!G (x:A) y z.
        x IN group_carrier G /\ y IN group_carrier G /\ z IN group_carrier G
        ==> (group_mul G x (group_mul G y (group_inv G x)) = z <=>
             group_mul G x y = group_mul G z x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                 GROUP_MUL_RINV; GROUP_MUL_RID]]);;

let GROUP_COMMUTE_MUL_RIGHT = prove
 (`!G (p:A) r c0 c1 gg.
        p IN group_carrier G /\ r IN group_carrier G /\
        c0 IN group_carrier G /\ c1 IN group_carrier G /\
        gg IN group_carrier G /\
        group_mul G p c0 = group_mul G gg p /\
        group_mul G r c1 = group_mul G c0 r
        ==> group_mul G (group_mul G p r) c1 =
            group_mul G gg (group_mul G p r)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `group_mul G (p:A) (group_mul G r c1)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    lhand(concl th) = `group_mul G (r:A) c1`)) THEN
  TRANS_TAC EQ_TRANS `group_mul G (group_mul G (p:A) c0) r` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    lhand(concl th) = `group_mul G (p:A) c0`)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_REWRITE_TAC[]);;

let GROUP_COMMUTE_CANCEL_LEFT = prove
 (`!G (p:A) r c c0 gg.
        p IN group_carrier G /\ r IN group_carrier G /\
        c IN group_carrier G /\ c0 IN group_carrier G /\
        gg IN group_carrier G /\
        group_mul G (group_mul G p r) c = group_mul G gg (group_mul G p r) /\
        group_mul G p c0 = group_mul G gg p
        ==> group_mul G r c = group_mul G c0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `p:A`; `group_mul G (r:A) c`;
                 `group_mul G (c0:A) r`] GROUP_MUL_LCANCEL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_MUL) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS `group_mul G (group_mul G (p:A) r) c` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    lhand(concl th) = `group_mul G (group_mul G (p:A) r) c`)) THEN
  TRANS_TAC EQ_TRANS `group_mul G (group_mul G (gg:A) p) r` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    lhand(concl th) = `group_mul G (p:A) c0`)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elliptic matrices are the conjugates p c p^-1 of the elements c = (a, *)
(* dl b; b, a), b <> 0, of the torus by the matrices p = (1 t; 0 d).         *)
(* ------------------------------------------------------------------------- *)

let GL2_AFFINE_IN_GL = prove
 (`!(f:A ring) t d.
        field f /\ t IN ring_carrier f /\ d IN ring_carrier f /\
        ~(d = ring_0 f)
        ==> ring_mat2 (ring_1 f) t (ring_0 f) d IN
            group_carrier(general_linear_group f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
               FIELD_UNIT]);;

let GL2_ELLIPTIC_EQ_CONJUGATE = prove
 (`!(f:A ring) dl gg.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl)
        ==> (gl2_elliptic f gg <=>
             ?t d a b.
                t IN ring_carrier f /\ d IN ring_carrier f /\
                ~(d = ring_0 f) /\
                a IN ring_carrier f /\ b IN ring_carrier f /\
                ~(b = ring_0 f) /\
                gg = group_mul (general_linear_group f)
                      (ring_mat2 (ring_1 f) t (ring_0 f) d)
                      (group_mul (general_linear_group f)
                        (ring_mat2 a (ring_mul f dl b) b a)
                        (group_inv (general_linear_group f)
                          (ring_mat2 (ring_1 f) t (ring_0 f) d))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `dl:A`; `gg:A^2^2`]
      GL2_ELLIPTIC_CONJUGATE_TORUS) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_CONJUGATE_EQ_COMMUTE o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GL2_AFFINE_IN_GL] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[gl2_elliptic]];
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]];
    DISCH_THEN(X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `d:A`
     (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GL2_ELLIPTIC_CONJUGATE THEN
    ASM_SIMP_TAC[GL2_AFFINE_IN_GL] THEN
    MATCH_MP_TAC GL2_NONSPLIT_TORUS_ELLIPTIC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pairs (p,c) with p c p^-1 = p0 c0 p0^-1 are (p0,c0) and (p0 s, s c0   *)
(* s), s = (1 0; 0 -1): the fibres of (p,c) |-> p c p^-1 have two elements.  *)
(* ------------------------------------------------------------------------- *)

let GL2_ELLIPTIC_CONJUGATE_FIBRE = prove
 (`!(f:A ring) dl t0 d0 a0 b0.
        field f /\ ~(ring_char f = 2) /\ dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        t0 IN ring_carrier f /\ d0 IN ring_carrier f /\ ~(d0 = ring_0 f) /\
        a0 IN ring_carrier f /\ b0 IN ring_carrier f /\ ~(b0 = ring_0 f)
        ==> group_mul (general_linear_group f)
             (ring_mat2 (ring_1 f) (ring_neg f t0) (ring_0 f) (ring_neg f d0))
             (group_mul (general_linear_group f)
               (ring_mat2 a0 (ring_mul f dl (ring_neg f b0))
                          (ring_neg f b0) a0)
               (group_inv (general_linear_group f)
                 (ring_mat2 (ring_1 f) (ring_neg f t0) (ring_0 f)
                            (ring_neg f d0)))) =
            group_mul (general_linear_group f)
             (ring_mat2 (ring_1 f) t0 (ring_0 f) d0)
             (group_mul (general_linear_group f)
               (ring_mat2 a0 (ring_mul f dl b0) b0 a0)
               (group_inv (general_linear_group f)
                 (ring_mat2 (ring_1 f) t0 (ring_0 f) d0))) /\
            !t d a b.
                t IN ring_carrier f /\ d IN ring_carrier f /\
                ~(d = ring_0 f) /\
                a IN ring_carrier f /\ b IN ring_carrier f /\
                ~(b = ring_0 f) /\
                group_mul (general_linear_group f)
                 (ring_mat2 (ring_1 f) t (ring_0 f) d)
                 (group_mul (general_linear_group f)
                   (ring_mat2 a (ring_mul f dl b) b a)
                   (group_inv (general_linear_group f)
                     (ring_mat2 (ring_1 f) t (ring_0 f) d))) =
                group_mul (general_linear_group f)
                 (ring_mat2 (ring_1 f) t0 (ring_0 f) d0)
                 (group_mul (general_linear_group f)
                   (ring_mat2 a0 (ring_mul f dl b0) b0 a0)
                   (group_inv (general_linear_group f)
                     (ring_mat2 (ring_1 f) t0 (ring_0 f) d0)))
                ==> t = t0 /\ d = d0 /\ a = a0 /\ b = b0 \/
                    t = ring_neg f t0 /\ d = ring_neg f d0 /\ a = a0 /\
                    b = ring_neg f b0`,
  let lm1 = prove
   (`!(r:A ring) t0 d0.
        t0 IN ring_carrier r /\ d0 IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 (ring_1 r) t0 (ring_0 r) d0)
              (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r)
                         (ring_neg r (ring_1 r))) =
            ring_mat2 (ring_1 r) (ring_neg r t0) (ring_0 r) (ring_neg r d0)`,
    REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC)
  and lm2 = prove
   (`!(r:A ring) dl a0 b0.
        dl IN ring_carrier r /\ a0 IN ring_carrier r /\ b0 IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r)
                         (ring_neg r (ring_1 r)))
              (ring_mat2 a0 (ring_mul r dl (ring_neg r b0))
                         (ring_neg r b0) a0) =
            ring_matrix_mul r (ring_mat2 a0 (ring_mul r dl b0) b0 a0)
              (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r)
                         (ring_neg r (ring_1 r)))`,
    REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC)
  and lm3 = prove
   (`!(f:A ring) t d t0 d0.
        field f /\ t IN ring_carrier f /\ d IN ring_carrier f /\
        t0 IN ring_carrier f /\ d0 IN ring_carrier f /\ ~(d0 = ring_0 f)
        ==> ring_matrix_mul f (ring_mat2 (ring_1 f) t0 (ring_0 f) d0)
              (ring_mat2 (ring_1 f)
                (ring_sub f t (ring_mul f t0 (ring_div f d d0)))
                (ring_0 f) (ring_div f d d0)) =
            ring_mat2 (ring_1 f) t (ring_0 f) d`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN FIELD_TAC)
  and lq = prove
   (`!(f:A ring) t d t0 d0 b b0.
        field f /\ t IN ring_carrier f /\ d IN ring_carrier f /\
        t0 IN ring_carrier f /\ d0 IN ring_carrier f /\
        b IN ring_carrier f /\ b0 IN ring_carrier f /\ ~(d0 = ring_0 f) /\
        ring_sub f t (ring_mul f t0 (ring_div f d d0)) = ring_0 f
        ==> (ring_div f d d0 = ring_1 f ==> t = t0 /\ d = d0) /\
            (ring_div f d d0 = ring_neg f (ring_1 f) /\ b0 = ring_neg f b
             ==> t = ring_neg f t0 /\ d = ring_neg f d0 /\
                 b = ring_neg f b0)`,
    FIELD_TAC)
  and ln = prove
   (`!(f:A ring) d d0.
        field f /\ d IN ring_carrier f /\ d0 IN ring_carrier f /\
        ~(d = ring_0 f) /\ ~(d0 = ring_0 f)
        ==> ~(ring_div f d d0 = ring_0 f) /\
            ~(ring_neg f d0 = ring_0 f) /\
            ~(ring_neg f (ring_1 f) = ring_0 f)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(dl:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 f:A` o
      GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    SIMP_TAC[RING_0; RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 f) t0 (ring_0 f) d0 IN
    group_carrier(general_linear_group f:(A^2^2)group) /\
    ring_mat2 a0 (ring_mul f dl b0) b0 a0 IN
    group_carrier(general_linear_group f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GL2_AFFINE_IN_GL] THEN
    MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `p0:A^2^2 = ring_mat2 (ring_1 f) t0 (ring_0 f) d0` THEN
  ABBREV_TAC `c0:A^2^2 = ring_mat2 a0 (ring_mul f dl b0) b0 a0` THEN
  ABBREV_TAC
   `gg:A^2^2 = group_mul (general_linear_group f) p0
                (group_mul (general_linear_group f) c0
                  (group_inv (general_linear_group f) p0))` THEN
  SUBGOAL_THEN `(gg:A^2^2) IN group_carrier(general_linear_group f)`
  ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul f (p0:A^2^2) c0 = ring_matrix_mul f gg p0`
  (LABEL_TAC "e0") THENL
   [MP_TAC(ISPECL [`general_linear_group f:(A^2^2)group`; `p0:A^2^2`;
                   `c0:A^2^2`; `gg:A^2^2`] GROUP_CONJUGATE_EQ_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_neg f (ring_1 f)) IN
      group_carrier(general_linear_group f:(A^2^2)group) /\
      ring_mat2 (ring_1 f) (ring_neg f t0) (ring_0 f) (ring_neg f d0) IN
      group_carrier(general_linear_group f) /\
      ring_mat2 a0 (ring_mul f dl (ring_neg f b0)) (ring_neg f b0) a0 IN
      group_carrier(general_linear_group f)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `d0:A`; `d0:A`] ln) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GL2_AFFINE_IN_GL; RING_NEG; RING_0; RING_1] THEN
      MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN
      ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_CONJUGATE_EQ_COMMUTE o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    MP_TAC(ISPECL [`f:A ring`; `t0:A`; `d0:A`] lm1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`general_linear_group f:(A^2^2)group`; `p0:A^2^2`;
      `ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f)
                 (ring_neg f (ring_1 f)):A^2^2`;
      `c0:A^2^2`;
      `ring_mat2 a0 (ring_mul f dl (ring_neg f b0))
                 (ring_neg f b0) a0:A^2^2`;
      `gg:A^2^2`] GROUP_COMMUTE_MUL_RIGHT) THEN
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a0:A`; `b0:A`] lm2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `d:A`; `a:A`; `b:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 f) t (ring_0 f) d IN
    group_carrier(general_linear_group f:(A^2^2)group) /\
    ring_mat2 a (ring_mul f dl b) b a IN
    group_carrier(general_linear_group f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GL2_AFFINE_IN_GL] THEN
    MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_CONJUGATE_EQ_COMMUTE o
    lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(LABEL_TAC "e1") THEN
  SUBGOAL_THEN
   `ring_div f d d0 IN ring_carrier f /\ ~(ring_div f d d0:A = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN
    MP_TAC(ISPECL [`f:A ring`; `d:A`; `d0:A`] ln) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `t:A`; `d:A`; `t0:A`; `d0:A`] lm3) THEN
  MP_TAC(ISPECL [`f:A ring`; `t:A`; `d:A`; `t0:A`; `d0:A`; `b:A`; `b0:A`]
    lq) THEN
  ABBREV_TAC `dq:A = ring_div f d d0` THEN
  SUBGOAL_THEN `ring_sub f t (ring_mul f t0 dq):A IN ring_carrier f`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `tq:A = ring_sub f t (ring_mul f t0 dq)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lq") THEN
  DISCH_THEN(LABEL_TAC "m3") THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 f) tq (ring_0 f) dq IN
    group_carrier(general_linear_group f:(A^2^2)group)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GL2_AFFINE_IN_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group f:(A^2^2)group`; `p0:A^2^2`;
    `ring_mat2 (ring_1 f) tq (ring_0 f) dq:A^2^2`;
    `ring_mat2 a (ring_mul f dl b) b a:A^2^2`;
    `c0:A^2^2`; `gg:A^2^2`] GROUP_COMMUTE_CANCEL_LEFT) THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `dl:A`; `tq:A`; `dq:A`; `a:A`; `b:A`; `a0:A`;
                 `b0:A`] GL2_NONSPLIT_TORUS_AFFINE_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) MP_TAC)) THEN
  REMOVE_THEN "lq" MP_TAC THEN ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SUM FORMULA. For a class function phi on GL2(f), f a finite field of  *)
(* q elements, q odd, that vanishes at the matrices with an eigenvalue:      *)
(*   2 SUM_(g in G) phi(g) = q (q - 1) SUM_(c in C - Z) phi(c),              *)
(* C - Z the elements (a, dl b; b, a), b <> 0, of the non-split torus. (The  *)
(* map (p,c) |-> p c p^-1 from the pairs p = (1 t; 0 d), c in C - Z onto the *)
(* elliptic matrices has fibres of two elements.)                            *)
(* ------------------------------------------------------------------------- *)

let GL2_ELLIPTIC_SUM = prove
 (`!(k:B ring) (f:A ring) dl (cf:A^2^2->B).
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        (!gg. gg IN group_carrier(general_linear_group f)
             ==> cf gg IN ring_carrier k) /\
        (!gg h. gg IN group_carrier(general_linear_group f) /\
               h IN group_carrier(general_linear_group f)
               ==> cf(group_mul (general_linear_group f) h
                        (group_mul (general_linear_group f) gg
                          (group_inv (general_linear_group f) h))) =
                   cf gg) /\
        (!gg. gg IN group_carrier(general_linear_group f) /\
             ~gl2_elliptic f gg
             ==> cf gg = ring_0 k)
        ==> ring_mul k (ring_of_num k 2)
              (ring_sum k (group_carrier(general_linear_group f)) cf) =
            ring_mul k
              (ring_of_num k
                (CARD(ring_carrier f) * (CARD(ring_carrier f) - 1)))
              (ring_sum k
                {ring_mat2 a (ring_mul f dl b) b a | a,b |
                 a IN ring_carrier f /\ b IN ring_carrier f /\
                 ~(b = ring_0 f)} cf)`,
  let lneg = prove
   (`!(f:A ring) b.
        field f /\ ~(ring_add f (ring_1 f) (ring_1 f) = ring_0 f) /\
        b IN ring_carrier f /\ ~(b = ring_0 f)
        ==> ~(b = ring_neg f b)`,
    gl2tm_field2_tac) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 (LABEL_TAC "car")
   (CONJUNCTS_THEN2 (LABEL_TAC "cls") (LABEL_TAC "zero")))))))) THEN
  ABBREV_TAC
   `Q = ring_carrier f CROSS (ring_carrier f DELETE ring_0 (f:A ring))` THEN
  ABBREV_TAC
   `pm = \y:A#A. ring_mat2 (ring_1 f) (FST y) (ring_0 f) (SND y):A^2^2` THEN
  ABBREV_TAC
   `tm = \y:A#A. ring_mat2 (FST y) (ring_mul f dl (SND y)) (SND y)
                           (FST y):A^2^2` THEN
  SUBGOAL_THEN
   `(!t d:A. (t,d) IN Q <=>
             t IN ring_carrier f /\ d IN ring_carrier f /\
             ~(d = ring_0 f)) /\
    (!t d:A. pm (t,d) = ring_mat2 (ring_1 f) t (ring_0 f) d:A^2^2) /\
    (!a b:A. tm (a,b) = ring_mat2 a (ring_mul f dl b) b a:A^2^2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "inq")
    (CONJUNCTS_THEN2 (LABEL_TAC "pmv") (LABEL_TAC "tmv"))) THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "pm"; "tm"] THEN
    REWRITE_TAC[IN_CROSS; IN_DELETE; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(Q:A#A->bool) /\
    CARD Q = CARD(ring_carrier(f:A ring)) * (CARD(ring_carrier f) - 1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_DELETE; CARD_CROSS; CARD_DELETE;
                 RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_mat2 a (ring_mul f dl b) b a:A^2^2 | a,b |
     a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)} =
    IMAGE tm (Q:A#A->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y y':A#A. y IN Q /\ y' IN Q /\ (tm y:A^2^2) = tm y' ==> y = y') /\
    (!y:A#A. y IN Q
             ==> (pm y:A^2^2) IN group_carrier(general_linear_group f)) /\
    (!y:A#A. y IN Q ==> gl2_elliptic f (tm y:A^2^2))`
  (CONJUNCTS_THEN2 (LABEL_TAC "tminj")
    (CONJUNCTS_THEN2 (LABEL_TAC "pmg") (LABEL_TAC "tme"))) THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    ASM_REWRITE_TAC[RING_MAT2_EQ; PAIR_EQ] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC GL2_AFFINE_IN_GL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GL2_NONSPLIT_TORUS_ELLIPTIC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg:A^2^2.
        gl2_elliptic f gg <=>
        ?x:(A#A)#(A#A).
            x IN Q CROSS Q /\
            gg = group_mul (general_linear_group f) (pm (FST x))
                 (group_mul (general_linear_group f) (tm (SND x))
                   (group_inv (general_linear_group f) (pm (FST x))))`
  (LABEL_TAC "img") THENL
   [X_GEN_TAC `gg:A^2^2` THEN
    MP_TAC(ISPECL [`f:A ring`; `dl:A`; `gg:A^2^2`]
      GL2_ELLIPTIC_EQ_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` FIELD_CHAR_NE_2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x0:(A#A)#(A#A).
        x0 IN Q CROSS Q
        ==> CARD {x | x IN Q CROSS Q /\
                      group_mul (general_linear_group f) (pm (FST x))
                       (group_mul (general_linear_group f) (tm (SND x))
                         (group_inv (general_linear_group f) (pm (FST x)))) =
                      group_mul (general_linear_group f) (pm (FST x0))
                       (group_mul (general_linear_group f) (tm (SND x0))
                         (group_inv (general_linear_group f)
                           (pm (FST x0):A^2^2)))} = 2`
  (LABEL_TAC "fib") THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`t0:A`; `d0:A`; `a0:A`; `b0:A`] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `dl:A`; `t0:A`; `d0:A`; `a0:A`; `b0:A`]
      GL2_ELLIPTIC_CONJUGATE_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")) THEN
    SUBGOAL_THEN
     `{x:(A#A)#(A#A) |
        x IN Q CROSS Q /\
        group_mul (general_linear_group f) (pm (FST x))
         (group_mul (general_linear_group f) (tm (SND x))
           (group_inv (general_linear_group f) (pm (FST x)))) =
        group_mul (general_linear_group f)
         (ring_mat2 (ring_1 f) t0 (ring_0 f) d0)
         (group_mul (general_linear_group f)
           (ring_mat2 a0 (ring_mul f dl b0) b0 a0)
           (group_inv (general_linear_group f)
             (ring_mat2 (ring_1 f) t0 (ring_0 f) d0:A^2^2)))} =
      {((t0,d0),(a0,b0)),
       ((ring_neg f t0,ring_neg f d0),(a0,ring_neg f b0))}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                  IN_INSERT; NOT_IN_EMPTY; PAIR_EQ; FST; SND] THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`t:A`; `d:A`; `a:A`; `b:A`] THEN EQ_TAC THENL
       [STRIP_TAC THEN
        REMOVE_THEN "p2" (MP_TAC o SPECL [`t:A`; `d:A`; `a:A`; `b:A`]) THEN
        ASM_REWRITE_TAC[] THEN SMT_TAC[];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0]];
      ALL_TAC] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; PAIR_EQ] THEN
    MP_TAC(ISPECL [`f:A ring`; `b0:A`] lneg) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (group_carrier(general_linear_group f)) (cf:A^2^2->B) =
    ring_sum k {gg | gl2_elliptic f gg} cf`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [SIMP_TAC[gl2_elliptic]; USE_THEN "zero" (fun th -> MESON_TAC[th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `\x:(A#A)#(A#A).
        group_mul (general_linear_group f) (pm (FST x):A^2^2)
         (group_mul (general_linear_group f) (tm (SND x))
           (group_inv (general_linear_group f) (pm (FST x))))`;
    `cf:A^2^2->B`; `(Q:A#A->bool) CROSS (Q:A#A->bool)`; `2`]
   RING_SUM_IMAGE_FIBRES) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (\x:(A#A)#(A#A).
        group_mul (general_linear_group f) (pm (FST x):A^2^2)
         (group_mul (general_linear_group f) (tm (SND x))
           (group_inv (general_linear_group f) (pm (FST x)))))
      (Q CROSS Q) =
    {gg | gl2_elliptic f gg}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    USE_THEN "img" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS];
      REWRITE_TAC[IN_ELIM_THM; gl2_elliptic] THEN
      USE_THEN "car" (fun th -> MESON_TAC[th]);
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `gg:A^2^2` THEN
      USE_THEN "img" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `x0:(A#A)#(A#A)`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "fib" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (Q CROSS Q)
      (\x:(A#A)#(A#A). (cf:A^2^2->B) (tm (SND x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_CROSS; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`y1:A#A`; `y2:A#A`] THEN STRIP_TAC THEN
    USE_THEN "cls" MATCH_MP_TAC THEN
    USE_THEN "pmg" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "tme" (fun th ->
      ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[gl2_elliptic]
        (MATCH_MP th (ASSUME `(y2:A#A) IN Q`)))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A#A. y IN Q ==> (cf:A^2^2->B) (tm y) IN ring_carrier k`
  (LABEL_TAC "phic") THENL
   [X_GEN_TAC `y:A#A` THEN DISCH_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN
    USE_THEN "tme" (fun th ->
      ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[gl2_elliptic]
        (MATCH_MP th (ASSUME `(y:A#A) IN Q`)))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (Q CROSS Q) (\x:(A#A)#(A#A). (cf:A^2^2->B) (tm (SND x))) =
    ring_sum k Q (\y1:A#A. ring_sum k Q (\y2:A#A. cf (tm y2)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `Q:A#A->bool`; `\y1:A#A. (Q:A#A->bool)`;
      `\(y1:A#A) (y2:A#A). (cf:A^2^2->B) (tm y2)`]
     RING_SUM_SUM_PRODUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "phic" (fun th -> MESON_TAC[th]);
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM CROSS] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[FORALL_IN_CROSS; SND];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CONST; RING_SUM] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `tm:A#A->A^2^2`; `cf:A^2^2->B`;
                 `Q:A#A->bool`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [USE_THEN "tminj" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* ========================================================================= *)
(* MODULES WITHOUT A VECTOR FIXED BY THE UNIPOTENT MATRICES. Let f be a      *)
(* finite field with q elements and M a module of GL2(f) with a finite       *)
(* basis, over an integral domain of characteristic 0, without nonzero       *)
(* vector fixed by all (1 t; 0 1). Then the matrices (a t; 0 1), a <> 1,     *)
(* have trace 0 on M (as in GROUP_MODULE_AFFINE_TRACE_NO_UNIPOTENT_FIXED of  *)
(* gl2_projective_line.ml, without its hypothesis on the rank), and over a   *)
(* field the dimension of M is q - 1 times the dimension of the vectors      *)
(* fixed by the matrices (a 0; 0 1).                                         *)
(* ========================================================================= *)

let GROUP_MODULE_AFFINE_TRACE_ZERO = prove
 (`!(b:A ring) (f:B ring) (M:C group#(A->C->C)) act (bs:C->bool).
        integral_domain b /\ ring_char b = 0 /\
        field f /\ FINITE(ring_carrier f) /\
        group_module b (general_linear_group f) M act /\
        FINITE bs /\ module_basis b M bs /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M))
        ==> !a t. ring_unit f a /\ ~(a = ring_1 f) /\ t IN ring_carrier f
                  ==> module_trace b M
                        (act (ring_mat2 a t (ring_0 f) (ring_1 f))) =
                      ring_0 b`,
  let fl1 = prove
   (`!(f:A ring) a t.
        field f /\ a IN ring_carrier f /\ t IN ring_carrier f /\
        ~(a = ring_1 f)
        ==> ring_add f (ring_mul f (ring_1 f) (ring_0 f))
                       (ring_mul f (ring_div f t (ring_sub f (ring_1 f) a))
                                   (ring_sub f (ring_1 f) a)) = t`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (LABEL_TAC "ch0" o GEN_REWRITE_RULE I [RING_CHAR_EQ_0])
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
  FIRST_ASSUM(LABEL_TAC "ahom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  DISCH_THEN(fun nofix ->
    MP_TAC(ISPECL
     [`b:A ring`; `f:B ring`; `M:C group#(A->C->C)`; `act:B^2^2->C->C`;
      `bs:C->bool`] GROUP_MODULE_UNIPOTENT_TRACE_SUM) THEN
    ASM_REWRITE_TAC[nofix]) THEN
  DISCH_THEN(LABEL_TAC "star") THEN
  SUBGOAL_THEN
   `!gm h. gm IN group_carrier(general_linear_group (f:B ring)) /\
          h IN group_carrier(general_linear_group f)
          ==> module_trace b (M:C group#(A->C->C))
               ((act:B^2^2->C->C)
                 (group_mul (general_linear_group f) h
                   (group_mul (general_linear_group f) gm
                     (group_inv (general_linear_group f) h)))) =
              module_trace b M (act gm)`
  (LABEL_TAC "conj") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`b:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
      `M:C group#(A->C->C)`; `act:B^2^2->C->C`; `bs:C->bool`;
      `gm:B^2^2`; `h:B^2^2`] GROUP_CHARACTER_CONJ) THEN
    ASM_REWRITE_TAC[group_character];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group (f:B ring))
        ==> module_trace b (M:C group#(A->C->C)) ((act:B^2^2->C->C) gm) IN
            ring_carrier b`
  (LABEL_TAC "tcar") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_TRACE THEN
    EXISTS_TAC `bs:C->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[group_module];
      USE_THEN "ahom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a t. ring_unit f a /\ t IN ring_carrier f
          ==> ring_mat2 a t (ring_0 f) (ring_1 f) IN
              group_carrier(general_linear_group (f:B ring))`
  (LABEL_TAC "ain") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `t:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `module_trace b (M:C group#(A->C->C))
     ((act:B^2^2->C->C)
       (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:B ring)))) IN
    ring_carrier b`
  ASSUME_TAC THENL
   [USE_THEN "tcar" MATCH_MP_TAC THEN USE_THEN "ain" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = module_trace b (M:C group#(A->C->C))
         ((act:B^2^2->C->C)
           (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:B ring))))` THEN
  SUBGOAL_THEN
   `!s. s IN ring_carrier f
        ==> module_trace b (M:C group#(A->C->C))
             ((act:B^2^2->C->C)
               (ring_mat2 a s (ring_0 f) (ring_1 (f:B ring)))) = e`
  (LABEL_TAC "same") THENL
   [X_GEN_TAC `s:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:B ring`; `a:B`; `ring_0 f:B`; `ring_1 f:B`;
      `ring_div f s (ring_sub f (ring_1 f) a):B`]
     RING_MAT2_AFFINE_CONJUGATE) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_0; RING_DIV; RING_SUB; RING_1; fl1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "e" THEN
    USE_THEN "conj" MATCH_MP_TAC THEN
    CONJ_TAC THEN USE_THEN "ain" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_0; RING_DIV; RING_SUB; RING_1];
    ALL_TAC] THEN
  USE_THEN "star" (MP_TAC o SPEC
   `ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:B ring))`) THEN
  ANTS_TAC THENL
   [USE_THEN "ain" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum b (ring_carrier f)
     (\t. module_trace b (M:C group#(A->C->C))
           ((act:B^2^2->C->C)
             (ring_matrix_mul f
               (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))
               (ring_mat2 a (ring_0 f) (ring_0 f)
                          (ring_1 (f:B ring)))))) =
    ring_sum b (ring_carrier f) (\t:B. e:A)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_1; RING_0;
                 RING_MUL_LID; RING_ADD_LZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CONST] THEN
  MP_TAC(ISPECL
   [`b:A ring`; `ring_of_num b (CARD(ring_carrier (f:B ring))):A`;
    `e:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ch0" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY] THEN DISCH_TAC THEN
  USE_THEN "same" (fun th -> ASM_SIMP_TAC[th]));;

(* The multiplicative group of f acts on M through the matrices (a 0; 0 1).  *)

let GL2_DIAGONAL_GROUP_MODULE = prove
 (`!(k:A ring) (f:B ring) (M:C group#(A->C->C)) act.
        group_module k (general_linear_group f) M act
        ==> group_module k (unit_group f) M
             (\a. act (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group f:(B^2^2)group`; `unit_group(f:B ring)`;
    `M:C group#(A->C->C)`; `act:B^2^2->C->C`;
    `\a:B. ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f):B^2^2`]
   GROUP_MODULE_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  CONJ_TAC THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP RING_UNIT_IN_CARRIER (ASSUME t)))
     [`ring_unit f (x:B)`; `ring_unit f (y:B)`] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_0; RING_MUL_RZERO;
                 RING_ADD_RZERO]]);;

let GL2_NO_UNIPOTENT_FIXED_DIMENSION = prove
 (`!(k:A ring) (f:B ring) (M:C group#(A->C->C)) act.
        field k /\ ring_char k = 0 /\ field f /\ FINITE(ring_carrier f) /\
        group_module k (general_linear_group f) M act /\
        finitely_generated_module k M /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M))
        ==> module_dimension k M =
            (CARD(ring_carrier f) - 1) *
            module_dimension k
             (subgroup_generated (FST M)
               {x | x IN group_carrier(FST M) /\
                    !a. ring_unit f a
                        ==> act (ring_mat2 a (ring_0 f) (ring_0 f)
                                           (ring_1 f)) x = x},
              SND M)`,
  let fl = prove
   (`!(f:A ring) n x y.
        field f /\ n IN ring_carrier f /\ x IN ring_carrier f /\
        y IN ring_carrier f /\ ~(n = ring_0 f)
        ==> y = ring_mul f (ring_inv f n) x
            ==> x = ring_mul f n y`,
    FIELD_TAC) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:B ring`; `vg:C group`; `sm:A->C->C`; `act:B^2^2->C->C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "nofix"))))))) THEN
  SUBGOAL_THEN `module k (vg:C group,sm:A->C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    check (fun th -> concl th = `field(k:A ring)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `(vg:C group,sm:A->C->C)`;
                 `act:B^2^2->C->C`] GL2_DIAGONAL_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `u = {x:C | x IN group_carrier vg /\
               !a. ring_unit f a
                   ==> (act:B^2^2->C->C)
                         (ring_mat2 a (ring_0 f) (ring_0 f)
                                    (ring_1 (f:B ring))) x = x}` THEN
  SUBGOAL_THEN
   `group_invariants (unit_group(f:B ring)) (vg:C group,sm:A->C->C)
      (\a. (act:B^2^2->C->C)
             (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))) = u`
  (LABEL_TAC "uinv") THENL
   [EXPAND_TAC "u" THEN
    REWRITE_TAC[group_invariants; UNIT_GROUP; IN_ELIM_THM; FST] THEN
    TRY REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule k (vg:C group,sm:A->C->C) u` ASSUME_TAC THENL
   [USE_THEN "uinv" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`; `u:C->bool`]
    SUBMODULE_FINITE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:C->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_basis k (subgroup_generated vg u,sm:A->C->C) (b0:C->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_BASIS_SUBMODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k (vg:C group,sm:A->C->C) = CARD(bs:C->bool) /\
    module_dimension k (subgroup_generated vg u,sm) = CARD(b0:C->bool)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_DIMENSION_FINITE_BASIS THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(unit_group(f:B ring)) = ring_carrier f DELETE ring_0 f`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; EXTENSION; IN_ELIM_THM; IN_DELETE] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier f DELETE ring_0 (f:B ring)) /\
    CARD(ring_carrier f DELETE ring_0 (f:B ring)) =
    CARD(ring_carrier f) - 1 /\
    ~(CARD(ring_carrier (f:B ring)) - 1 = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; RING_0] THEN
    MP_TAC(ISPEC `f:B ring` FINITE_FIELD_CARD_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k (CARD(ring_carrier(f:B ring)) - 1):A = ring_0 k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `unit_group(f:B ring)`; `(vg:C group,sm:A->C->C)`;
    `\a:B. (act:B^2^2->C->C)
             (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))`;
    `bs:C->bool`; `b0:C->bool`] GROUP_INVARIANTS_DIMENSION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  SUBGOAL_THEN
   `ring_sum k (ring_carrier f DELETE ring_0 f)
      (group_character k (unit_group(f:B ring)) (vg:C group,sm:A->C->C)
        (\a. (act:B^2^2->C->C)
               (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)))) =
    ring_of_num k (CARD(bs:C->bool))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k (ring_carrier f DELETE ring_0 f)
        (\a:B. if a = ring_1 f then ring_of_num k (CARD(bs:C->bool))
               else ring_0 k:A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:B` THEN
      REWRITE_TAC[IN_DELETE; group_character] THEN STRIP_TAC THEN
      COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS
         `module_trace k (vg:C group,sm:A->C->C) (\x:C. x)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_TRACE_EQ THEN
          REWRITE_TAC[GSYM RING_MATRIX_1_MAT2; FST;
                      GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
          MP_TAC(ISPECL
           [`k:A ring`; `general_linear_group f:(B^2^2)group`;
            `(vg:C group,sm:A->C->C)`; `act:B^2^2->C->C`]
           GROUP_MODULE_ACTION) THEN
          ASM_REWRITE_TAC[FST] THEN SIMP_TAC[];
          MATCH_MP_TAC MODULE_TRACE_ID THEN ASM_REWRITE_TAC[]];
        MP_TAC(ISPECL
         [`k:A ring`; `f:B ring`; `(vg:C group,sm:A->C->C)`;
          `act:B^2^2->C->C`; `bs:C->bool`]
         GROUP_MODULE_AFFINE_TRACE_ZERO) THEN
        REWRITE_TAC[FST] THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
          DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FIELD_UNIT; RING_0]]];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_DELETE; RING_1; RING_OF_NUM;
                   FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_num k (CARD(ring_carrier(f:B ring)) - 1):A`;
    `ring_of_num k (CARD(bs:C->bool)):A`;
    `ring_of_num k (CARD(b0:C->bool)):A`] fl) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  MATCH_MP_TAC(TAUT `(x ==> gg) ==> (p ==> x) ==> (p ==> gg)`) THEN
  REWRITE_TAC[GSYM RING_OF_NUM_MUL; RING_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[CONG_MOD_0]);;

(* ------------------------------------------------------------------------- *)
(* With the scalar matrices acting trivially and the vectors fixed by the    *)
(* diagonal matrices forming a line k v, the rank is q - 1.                  *)
(* ------------------------------------------------------------------------- *)

let GL2_NO_UNIPOTENT_FIXED_RANK = prove
 (`!(k:A ring) (f:B ring) (M:C group#(A->C->C)) act (bs:C->bool) v.
        field k /\ ring_char k = 0 /\ field f /\ FINITE(ring_carrier f) /\
        group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M)) /\
        v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
        (!a d. ring_unit f a /\ ring_unit f d
               ==> act (ring_mat2 a (ring_0 f) (ring_0 f) d) v = v) /\
        (!x. x IN group_carrier(FST M) /\
             (!a d. ring_unit f a /\ ring_unit f d
                    ==> act (ring_mat2 a (ring_0 f) (ring_0 f) d) x = x)
             ==> ?c. c IN ring_carrier k /\ x = SND M c v)
        ==> CARD bs + 1 = CARD(ring_carrier f)`,
  let lz = prove
   (`!(f:A ring) a d.
        field f /\ a IN ring_carrier f /\ d IN ring_carrier f /\
        ~(d = ring_0 f)
        ==> ring_matrix_mul f (ring_mat2 d (ring_0 f) (ring_0 f) d)
              (ring_mat2 (ring_div f a d) (ring_0 f) (ring_0 f) (ring_1 f)) =
            ring_mat2 a (ring_0 f) (ring_0 f) d`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN FIELD_TAC)
  and lu = prove
   (`!(f:A ring) a d.
        field f /\ ring_unit f a /\ ring_unit f d
        ==> ring_unit f (ring_div f a d) /\ a IN ring_carrier f /\
            d IN ring_carrier f /\ ~(d = ring_0 f)`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:B ring`; `vg:C group`; `sm:A->C->C`; `act:B^2^2->C->C`;
    `bs:C->bool`; `v:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "centre")
   (CONJUNCTS_THEN2 (LABEL_TAC "nofix" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "vfix")
     (LABEL_TAC "line"))))))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `general_linear_group f:(B^2^2)group`;
                 `(vg:C group,sm:A->C->C)`; `act:B^2^2->C->C`]
    GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN gl2tm_action_tac THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    check (fun th -> concl th = `field(k:A ring)`)) THEN
  SUBGOAL_THEN `finitely_generated_module k (vg:C group,sm:A->C->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_FINITE_BASIS] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:C | x IN group_carrier vg /\
           !a. ring_unit f a
               ==> (act:B^2^2->C->C)
                     (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:B ring)))
                     x = x} =
    module_span k (vg,sm:A->C->C) {v}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_SING] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN
       `?c. c IN ring_carrier (k:A ring) /\ (x:C) = (sm:A->C->C) c v`
      MP_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      USE_THEN "line" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`a:B`; `d:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:B ring`; `a:B`; `d:B`] lu) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:B ring`; `a:B`; `d:B`] lz) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
      THEN
      SUBGOAL_THEN
       `(act:B^2^2->C->C)
          (ring_mat2 (ring_div f a d) (ring_0 f) (ring_0 f)
                     (ring_1 (f:B ring))) x = x`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "amul" (fun th ->
        MP_TAC(ISPECL
         [`ring_mat2 d (ring_0 f) (ring_0 f) d:B^2^2`;
          `ring_mat2 (ring_div f a d) (ring_0 f) (ring_0 f)
                     (ring_1 (f:B ring)):B^2^2`; `x:C`] th)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0;
                        GSYM RING_MATRIX_SCALAR_EQ_MAT2;
                        IN_GENERAL_LINEAR_GROUP_SCALAR];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "centre" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(act:B^2^2->C->C)
          (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:B ring))) v = v`
      ASSUME_TAC THENL
       [USE_THEN "vfix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_UNIT_1];
        ALL_TAC] THEN
      REMOVE_THEN "asmul" (fun th ->
        MP_TAC(ISPECL
         [`ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:B ring)):B^2^2`;
          `c:A`; `v:C`] th)) THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `(vg:C group,sm:A->C->C)`;
                 `act:B^2^2->C->C`] GL2_NO_UNIPOTENT_FIXED_DIMENSION) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC); ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`; `v:C`]
    MODULE_DIMENSION_SPAN_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(vg:C group,sm:A->C->C)`; `bs:C->bool`]
    MODULE_DIMENSION_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `f:B ring` FINITE_FIELD_CARD_GE_2) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The character at the matrices with a fixed line: trace + 2 is the number  *)
(* of fixed lines (rank q - 1, scalar matrices trivial, no vector fixed by   *)
(* the unipotent matrices). This is the first half of the proof of           *)
(* GL2_LATTICE_CHARACTER_LINES of gl2_projective_line.ml, for a module with  *)
(* a finite basis and without the hypothesis on the other matrices.          *)
(* ------------------------------------------------------------------------- *)

let GL2_NO_UNIPOTENT_FIXED_CHARACTER_LINES = prove
 (`!(k:A ring) (f:B ring) (M:C group#(A->C->C)) act (bs:C->bool).
        integral_domain k /\ ring_char k = 0 /\
        field f /\ FINITE(ring_carrier f) /\
        group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        CARD bs + 1 = CARD(ring_carrier f) /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M))
        ==> !gm. gm IN group_carrier(general_linear_group f) /\
                 (?x. x IN ring_lines f /\
                      IMAGE (ring_matrix_vector_mul f gm) x = x)
                 ==> ring_add k (module_trace k M (act gm))
                       (ring_add k (ring_1 k) (ring_1 k)) =
                     ring_sum k (ring_lines f)
                       (\x:B^2->bool.
                            if IMAGE (ring_matrix_vector_mul f gm) x = x
                            then ring_1 k else ring_0 k)`,
  let rl1 = prove
   (`!r (n:A). n IN ring_carrier r
        ==> ring_add r n (ring_add r (ring_1 r) (ring_1 r)) =
            ring_add r (ring_add r n (ring_1 r)) (ring_1 r)`,
    RING_TAC)
  and rl2 = prove
   (`!r:A ring. ring_add r (ring_neg r (ring_1 r))
                          (ring_add r (ring_1 r) (ring_1 r)) = ring_1 r`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "card")
   (CONJUNCTS_THEN2 (LABEL_TAC "centre") (LABEL_TAC "nofix")))))))))) THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC `integral_domain (k:A ring)` THEN SIMP_TAC[integral_domain];
    ALL_TAC] THEN
  ABBREV_TAC
   `pact = \(gm:B^2^2) (h:(B^2->bool)->A).
             RESTRICTION (ring_lines (f:B ring))
              (\x:B^2->bool.
                   h (IMAGE (ring_matrix_vector_mul f
                              (ring_matrix_inv f gm)) x))` THEN
  SUBGOAL_THEN
   `!gm h. gm IN group_carrier(general_linear_group f)
           ==> (pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)) gm h =
               RESTRICTION (ring_lines f)
                (\x:B^2->bool.
                     h (IMAGE (ring_matrix_vector_mul f
                                (ring_matrix_inv f gm)) x))`
  (LABEL_TAC "actf") THENL
   [EXPAND_TAC "pact" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:B ring`; `M:C group#(A->C->C)`; `act:B^2^2->C->C`;
    `bs:C->bool`] GROUP_MODULE_AFFINE_TRACE_NO_UNIPOTENT_FIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "taff")] THEN
  REMOVE_THEN "nofix" (K ALL_TAC) THEN
  MP_TAC(ISPEC `f:B ring` HAS_SIZE_RING_LINES_2) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group f)
         ==> module_trace k
               (product_module (ring_lines f) (\x:B^2->bool. ring_module k))
               ((pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)) gm) =
             ring_sum k (ring_lines f)
               (\x. if IMAGE (ring_matrix_vector_mul f gm) x = x
                    then ring_1 k else ring_0 (k:A ring))`
  (LABEL_TAC "psi") THENL
   [X_GEN_TAC `gm:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
      `ring_lines (f:B ring):(B^2->bool)->bool`;
      `\m:B^2^2. IMAGE (ring_matrix_vector_mul (f:B ring) m)`;
      `pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`; `gm:B^2^2`]
     PERMUTATION_MODULE_TRACE) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                    el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k (general_linear_group f)
      (product_module (ring_lines f) (\x:B^2->bool. ring_module (k:A ring)))
      (pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
      `ring_lines (f:B ring):(B^2->bool)->bool`;
      `\m:B^2^2. IMAGE (ring_matrix_vector_mul (f:B ring) m)`;
      `pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`]
     GROUP_MODULE_PERMUTATION_FUNCTIONS) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                    el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?bp. FINITE bp /\
         module_basis k
          (product_module (ring_lines f)
                          (\x:B^2->bool. ring_module (k:A ring))) bp`
  (X_CHOOSE_THEN `bp:((B^2->bool)->A)->bool` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `IMAGE (free_module_basis (k:A ring) (ring_lines (f:B ring)))
            (ring_lines f:(B^2->bool)->bool)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; PERMUTATION_MODULE_FREE;
                 MODULE_BASIS_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!gm h. gm IN group_carrier(general_linear_group f) /\
            h IN group_carrier(general_linear_group f)
            ==> module_trace k (M:C group#(A->C->C))
                 ((act:B^2^2->C->C)
                   (group_mul (general_linear_group f) h
                     (group_mul (general_linear_group f) gm
                       (group_inv (general_linear_group f) h)))) =
                module_trace k M (act gm)) /\
    (!gm h. gm IN group_carrier(general_linear_group f) /\
            h IN group_carrier(general_linear_group f)
            ==> module_trace k
                 (product_module (ring_lines f)
                                 (\x:B^2->bool. ring_module (k:A ring)))
                 ((pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A))
                   (group_mul (general_linear_group f) h
                     (group_mul (general_linear_group f) gm
                       (group_inv (general_linear_group f) h)))) =
                module_trace k
                 (product_module (ring_lines f) (\x. ring_module k))
                 (pact gm))`
  (CONJUNCTS_THEN2 (LABEL_TAC "lconj") (LABEL_TAC "pconj")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
        `M:C group#(A->C->C)`; `act:B^2^2->C->C`; `bs:C->bool`;
        `gm:B^2^2`; `h:B^2^2`] GROUP_CHARACTER_CONJ);
      MP_TAC(ISPECL
       [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
        `product_module (ring_lines f)
                        (\x:B^2->bool. ring_module (k:A ring))`;
        `pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`;
        `bp:((B^2->bool)->A)->bool`;
        `gm:B^2^2`; `h:B^2^2`] GROUP_CHARACTER_CONJ)] THEN
    ASM_REWRITE_TAC[group_character];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d gm. ring_unit f d /\ gm IN group_carrier(general_linear_group f)
           ==> module_trace k (M:C group#(A->C->C))
                ((act:B^2^2->C->C)
                  (ring_matrix_mul f (ring_matrix_scalar f d) gm)) =
               module_trace k M (act gm)`
  (LABEL_TAC "lscal") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_TRACE_EQ THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP GROUP_MODULE_ACTION (ASSUME
     `group_module k (general_linear_group f) (M:C group#(A->C->C))
                   (act:B^2^2->C->C)`)) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`ring_matrix_scalar f (d:B):B^2^2`; `gm:B^2^2`;
                    `x:C`] (el 3 (CONJUNCTS th))) THEN
      MP_TAC(SPECL [`gm:B^2^2`; `x:C`] (el 1 (CONJUNCTS th)))) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR;
                    CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
    USE_THEN "centre" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d gm. ring_unit f d /\ gm IN group_carrier(general_linear_group f)
           ==> module_trace k
                (product_module (ring_lines f)
                                (\x:B^2->bool. ring_module (k:A ring)))
                ((pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A))
                  (ring_matrix_mul f (ring_matrix_scalar f d) gm)) =
               module_trace k
                (product_module (ring_lines f) (\x. ring_module k))
                (pact gm)`
  (LABEL_TAC "pscal") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul f (ring_matrix_scalar f d) (gm:B^2^2) IN
      group_carrier(general_linear_group (f:B ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
      ALL_TAC] THEN
    USE_THEN "psi" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B^2->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul f
              (ring_matrix_mul f (ring_matrix_scalar f d) (gm:B^2^2))) x =
      IMAGE (ring_matrix_vector_mul f gm) (x:B^2->bool)`
     (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`general_linear_group (f:B ring):(B^2^2)group`;
      `ring_lines (f:B ring):(B^2->bool)->bool`;
      `\m:B^2^2. IMAGE (ring_matrix_vector_mul (f:B ring) m)`;
      `ring_matrix_scalar f (d:B):B^2^2`; `gm:B^2^2`; `x:B^2->bool`]
     GROUP_ACTION_MUL) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                    IN_GENERAL_LINEAR_GROUP_SCALAR;
                    CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_FIXES_LINES THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group (f:B ring):(B^2^2)group`;
      `ring_lines (f:B ring):(B^2->bool)->bool`;
      `\m:B^2^2. IMAGE (ring_matrix_vector_mul (f:B ring) m)`;
      `gm:B^2^2`] GROUP_ACTION_CLOSED) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES; SUBSET;
                    FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group f) /\
         (?x. x IN ring_lines f /\
              IMAGE (ring_matrix_vector_mul f gm) x = x)
         ==> ring_add k
               (module_trace k (M:C group#(A->C->C))
                 ((act:B^2^2->C->C) gm))
               (ring_add k (ring_1 k) (ring_1 k)) =
             module_trace k
               (product_module (ring_lines f) (\x:B^2->bool. ring_module k))
               ((pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)) gm)`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN X_GEN_TAC `gm:B^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `gm:B^2^2`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "psi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`f:B ring`;
    `\gm:B^2^2.
        ring_add k
          (module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) gm))
          (ring_add k (ring_1 k) (ring_1 k)) =
        module_trace k
          (product_module (ring_lines f) (\x:B^2->bool. ring_module k))
          ((pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)) gm)`]
   GENERAL_LINEAR_GROUP_2_FIXED_LINE_INDUCT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:B`; `t:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE;
                 RING_LINES_2_AFFINE_FIXED_SUM] THEN
    ASM_CASES_TAC `a:B = ring_1 f` THEN ASM_REWRITE_TAC[] THENL
     [ASM_CASES_TAC `t:B = ring_0 f` THEN ASM_REWRITE_TAC[] THENL
       [USE_THEN "card" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        MATCH_MP_TAC rl1 THEN REWRITE_TAC[RING_OF_NUM];
        REWRITE_TAC[rl2]];
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD; RING_1]]]);;

(* ========================================================================= *)
(* Two finite families e (on                                                 *)
(* S) and e' (on S') of multiplicative functions from a finite group H to a  *)
(* field k. The sum over H of (SUM_S e t h) (SUM_S' e' t' h^-1) is |H| times *)
(* the number of pairs (t,t') with e t = e' t' on H.                         *)
(* ========================================================================= *)

let GROUP_CHARACTER_FAMILIES_SUM = prove
 (`!(k:A ring) (H:K group) (sa:P->bool) (sb:Q->bool) (e:P->K->A)
    (e':Q->K->A).
        field k /\ FINITE(group_carrier H) /\ FINITE sa /\ FINITE sb /\
        (!t h. t IN sa /\ h IN group_carrier H ==> e t h IN ring_carrier k) /\
        (!t. t IN sa ==> e t (group_id H) = ring_1 k) /\
        (!t gg h. t IN sa /\ gg IN group_carrier H /\ h IN group_carrier H
                 ==> e t (group_mul H gg h) = ring_mul k (e t gg) (e t h)) /\
        (!t h. t IN sb /\ h IN group_carrier H
               ==> e' t h IN ring_carrier k) /\
        (!t. t IN sb ==> e' t (group_id H) = ring_1 k) /\
        (!t gg h. t IN sb /\ gg IN group_carrier H /\ h IN group_carrier H
                 ==> e' t (group_mul H gg h) = ring_mul k (e' t gg) (e' t h))
        ==> ring_sum k (group_carrier H)
              (\h. ring_mul k (ring_sum k sa (\t. e t h))
                              (ring_sum k sb (\t. e' t (group_inv H h)))) =
            ring_mul k
             (ring_of_num k
               (CARD {(t,t') | t IN sa /\ t' IN sb /\
                               !h. h IN group_carrier H
                                   ==> e t h = e' t' h}))
             (ring_of_num k (CARD(group_carrier H)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "i1")
   (CONJUNCTS_THEN2 (LABEL_TAC "m1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
   (CONJUNCTS_THEN2 (LABEL_TAC "i2") (LABEL_TAC "m2")))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `group_carrier(H:K group)`; `sa:P->bool`; `sb:Q->bool`;
    `ring_1 k:A`; `\(h:K) (t:P). (e:P->K->A) t h`;
    `\(h:K) (t:Q). (e':Q->K->A) t (group_inv H h)`]
   RING_SUM_MUL_SUM_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
     [USE_THEN "c1" (fun th -> MESON_TAC[th]);
      USE_THEN "c2" (fun th -> MESON_TAC[th; GROUP_INV])];
    DISCH_THEN(MP_TAC o SYM)] THEN
  SIMP_TAC[RING_MUL_LID; RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) sa (\j:P. ring_sum k sb
      (\l:Q. if !h. h IN group_carrier H ==> (e:P->K->A) j h = (e':Q->K->A) l h
             then ring_of_num k (CARD(group_carrier(H:K group)))
             else ring_0 k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:Q` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `H:K group`; `(e:P->K->A) j`;
                   `(e':Q->K->A) l`] GROUP_CHARACTER_SUM_ORTHOGONAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sa:P->bool`; `\j:P. (sb:Q->bool)`;
    `\(j:P) (l:Q).
        if !h. h IN group_carrier H ==> (e:P->K->A) j h = (e':Q->K->A) l h
        then ring_of_num k (CARD(group_carrier(H:K group)))
        else ring_0 k:A`] RING_SUM_SUM_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_OF_NUM; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k {i,j | i IN sa /\ j IN sb}
      (\(i:P,j:Q).
          if !h. h IN group_carrier H ==> (e:P->K->A) i h = (e':Q->K->A) j h
          then ring_of_num k (CARD(group_carrier(H:K group)))
          else ring_0 k:A) =
    ring_sum k
      {x | x IN {i,j | i IN sa /\ j IN sb} /\
           (\(i:P,j:Q). !h. h IN group_carrier H ==> e i h = e' j h) x}
      (\x:P#Q. ring_of_num k (CARD(group_carrier(H:K group))):A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_SUM_RESTRICT_SET] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN {i,j | i IN sa /\ j IN sb} /\
         (\(i:P,j:Q). !h. h IN group_carrier H
                          ==> (e:P->K->A) i h = (e':Q->K->A) j h) x} =
    {(t,t') | t IN sa /\ t' IN sb /\
              !h. h IN group_carrier (H:K group) ==> e t h = e' t' h}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM] THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_ELIM_PAIR_THM; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_CONST THEN REWRITE_TAC[RING_OF_NUM] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(t:P,t':Q) | t IN sa /\ t' IN sb}` THEN
  ASM_SIMP_TAC[FINITE_PRODUCT] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A matching from three counts: R on S and R' on S' reflexive relations     *)
(* with as many related pairs as elements (so they are equality), T between  *)
(* S and S' with |S| related pairs and compatible with R, R': then T is the  *)
(* graph of an injective map m from S to S'.                                 *)
(* ------------------------------------------------------------------------- *)

let CARD_PAIRS_MATCHING = prove
 (`!(sa:P->bool) (sb:Q->bool) (R:P->P->bool) (R':Q->Q->bool) (rel:P->Q->bool).
        FINITE sa /\ FINITE sb /\
        (!t. t IN sa ==> R t t) /\ (!t. t IN sb ==> R' t t) /\
        (!t t1 t2. t IN sa /\ t1 IN sb /\ t2 IN sb /\ rel t t1 /\ rel t t2
                   ==> R' t1 t2) /\
        (!t1 t2 t'. t1 IN sa /\ t2 IN sa /\ t' IN sb /\ rel t1 t' /\ rel t2 t'
                    ==> R t1 t2) /\
        CARD {(t1,t2) | t1 IN sa /\ t2 IN sa /\ R t1 t2} = CARD sa /\
        CARD {(t,t') | t IN sa /\ t' IN sb /\ rel t t'} = CARD sa /\
        CARD {(t1,t2) | t1 IN sb /\ t2 IN sb /\ R' t1 t2} = CARD sb
        ==> ?m. (!t. t IN sa ==> m t IN sb /\ rel t (m t)) /\
                (!t1 t2. t1 IN sa /\ t2 IN sa /\ m t1 = m t2 ==> t1 = t2) /\
                (!t t'. t IN sa /\ t' IN sb /\ rel t t' ==> t' = m t) /\
                (!t1 t2. t1 IN sb /\ t2 IN sb /\ R' t1 t2 ==> t1 = t2)`,
  let ldiag = prove
   (`!(s:X->bool) (r:X->X->bool).
        FINITE s /\ (!t. t IN s ==> r t t) /\
        CARD {(t1,t2) | t1 IN s /\ t2 IN s /\ r t1 t2} = CARD s
        ==> !t1 t2. t1 IN s /\ t2 IN s /\ r t1 t2 ==> t1 = t2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`IMAGE (\t:X. (t,t)) s`;
      `{(t1:X,t2:X) | t1 IN s /\ t2 IN s /\ r t1 t2}`] CARD_SUBSET_EQ) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{(t1:X,t2:X) | t1 IN s /\ t2 IN s}` THEN
        ASM_SIMP_TAC[FINITE_PRODUCT] THEN
        REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
        SIMP_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_PAIR_THM] THEN
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
        ASM_REWRITE_TAC[PAIR_EQ] THEN SIMP_TAC[]];
      DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_IMAGE; IN_ELIM_PAIR_THM; PAIR_EQ] THEN
      MESON_TAC[]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "r1") (CONJUNCTS_THEN2 (LABEL_TAC "r2")
   (CONJUNCTS_THEN2 (LABEL_TAC "t1") (CONJUNCTS_THEN2 (LABEL_TAC "t2")
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
     (LABEL_TAC "c3"))))))))) THEN
  MP_TAC(ISPECL [`sa:P->bool`; `R:P->P->bool`] ldiag) THEN
  MP_TAC(ISPECL [`sb:Q->bool`; `R':Q->Q->bool`] ldiag) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inj'") THEN
  DISCH_THEN(LABEL_TAC "inj") THEN
  SUBGOAL_THEN `!t:P. t IN sa ==> ?t':Q. t' IN sb /\ rel t t'`
  (LABEL_TAC "ex") THENL
   [MP_TAC(ISPECL
     [`IMAGE FST {(t:P,t':Q) | t IN sa /\ t' IN sb /\ rel t t'}`;
      `sa:P->bool`] CARD_SUBSET_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                    IN_ELIM_PAIR_THM; FST] THEN
        SIMP_TAC[];
        TRANS_TAC EQ_TRANS
         `CARD {(t:P,t':Q) | t IN sa /\ t' IN sb /\ rel t t'}` THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
        MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
         [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; FST; PAIR_EQ] THEN
          MAP_EVERY X_GEN_TAC [`a1:P`; `b1:Q`; `a2:P`; `b2:Q`] THEN
          STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "inj'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "t1" MATCH_MP_TAC THEN EXISTS_TAC `a1:P` THEN
          ASM_SMT_TAC[];
          MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `{(t:P,t':Q) | t IN sa /\ t' IN sb}` THEN
          ASM_SIMP_TAC[FINITE_PRODUCT] THEN
          REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
          SIMP_TAC[]]];
      DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM; FST] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `m = \t:P. @t':Q. t' IN sb /\ rel t t'` THEN
  SUBGOAL_THEN `!t:P. t IN sa ==> (m t:Q) IN sb /\ rel t (m t)`
  (LABEL_TAC "mf") THENL
   [X_GEN_TAC `t:P` THEN DISCH_TAC THEN EXPAND_TAC "m" THEN
    CONV_TAC SELECT_CONV THEN USE_THEN "ex" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `m:P->Q` THEN REPEAT CONJ_TAC THENL
   [USE_THEN "mf" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`u1:P`; `u2:P`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "t2" MATCH_MP_TAC THEN EXISTS_TAC `(m:P->Q) u1` THEN
    REMOVE_THEN "mf" (fun th ->
      MP_TAC(SPEC `u1:P` th) THEN MP_TAC(SPEC `u2:P` th)) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`u:P`; `u':Q`] THEN STRIP_TAC THEN
    USE_THEN "inj'" MATCH_MP_TAC THEN
    REMOVE_THEN "mf" (MP_TAC o SPEC `u:P`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "t1" MATCH_MP_TAC THEN EXISTS_TAC `u:P` THEN
    ASM_REWRITE_TAC[];
    USE_THEN "inj'" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The trivial module k is irreducible; the orthogonality relations as       *)
(* sums; modules with different character values are not isomorphic.         *)
(* ------------------------------------------------------------------------- *)

let IRREDUCIBLE_GROUP_MODULE_RING_MODULE = prove
 (`!(k:A ring) (G:K group).
        field k
        ==> irreducible_group_module k G (ring_module k) (\(gg:K) (c:A). c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[irreducible_group_module] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN REWRITE_TAC[MODULE_RING_MODULE];
    REWRITE_TAC[trivial_group; ring_module; FST; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
     `s = {a:A} ==> !x. x IN s ==> x = a`)) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    X_GEN_TAC `s:A->bool` THEN
    REWRITE_TAC[group_submodule; SUBMODULE_GEN; ring_module; FST; SND;
                subgroup_of; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `s = {ring_0 k:A}` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?x:A. x IN s /\ ~(x = ring_0 k)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `y:A = ring_mul k (ring_mul k y (ring_inv k x)) x`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      UNDISCH_TAC
       `!a x:A. a IN ring_carrier k /\ x IN s ==> ring_mul k a x IN s` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_INV]]]);;

let GROUP_CHARACTER_ORTHOGONALITY_SUM = prove
 (`!k G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act'.
        algebraically_closed_field k /\ FINITE(group_carrier G) /\
        ~(ring_of_num k (CARD(group_carrier G)) = ring_0 k) /\
        irreducible_group_module k G M act /\ finitely_generated_module k M /\
        irreducible_group_module k G N act' /\ finitely_generated_module k N
        ==> ring_sum k (group_carrier G)
              (\gg. ring_mul k (group_character k G M act (group_inv G gg))
                               (group_character k G N act' gg)) =
            if ?f. group_module_homomorphism k G (M,N) (act,act') f /\
                   module_isomorphism k (M,N) f
            then ring_of_num k (CARD(group_carrier G)) else ring_0 k`,
  let fl = prove
   (`!(f:A ring) n s.
        field f /\ n IN ring_carrier f /\ s IN ring_carrier f /\
        ~(n = ring_0 f)
        ==> (ring_mul f (ring_inv f n) s = ring_1 f ==> s = n) /\
            (ring_mul f (ring_inv f n) s = ring_0 f ==> s = ring_0 f)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_CHARACTER_ORTHOGONALITY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_num k (CARD(group_carrier(G:K group))):A`;
    `ring_sum k (group_carrier G)
      (\gg:K. ring_mul k
         (group_character k G (M:B group#(A->B->B)) act (group_inv G gg))
         (group_character k G (N:C group#(A->C->C)) act' gg))`] fl) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; RING_SUM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Three functions u1, u2, u3 on a finite group with                         *)
(* SUM u_i(g^-1) u_j(g) = n if i = j and 0 otherwise: the sums for d = u1 -  *)
(* u2 + u3 against itself and against u3.                                    *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_ORTHONORMAL_TRIPLE = prove
 (`!(k:A ring) (G:K group) (u1:K->A) u2 u3 n.
        FINITE(group_carrier G) /\ n IN ring_carrier k /\
        (!gg. gg IN group_carrier G
              ==> u1 gg IN ring_carrier k /\ u2 gg IN ring_carrier k /\
                  u3 gg IN ring_carrier k) /\
        ring_sum k (group_carrier G)
          (\gg. ring_mul k (u1(group_inv G gg)) (u1 gg)) = n /\
        ring_sum k (group_carrier G)
          (\gg. ring_mul k (u1(group_inv G gg)) (u2 gg)) = ring_0 k /\
        ring_sum k (group_carrier G)
          (\gg. ring_mul k (u1(group_inv G gg)) (u3 gg)) = ring_0 k /\
        ring_sum k (group_carrier G)
          (\gg. ring_mul k (u2(group_inv G gg)) (u1 gg)) = ring_0 k /\
        ring_sum k (group_carrier G)
          (\gg. ring_mul k (u2(group_inv G gg)) (u2 gg)) = n /\
        ring_sum k (group_carrier G)
          (\gg. ring_mul k (u2(group_inv G gg)) (u3 gg)) = ring_0 k /\
        ring_sum k (group_carrier G)
          (\gg. ring_mul k (u3(group_inv G gg)) (u1 gg)) = ring_0 k /\
        ring_sum k (group_carrier G)
          (\gg. ring_mul k (u3(group_inv G gg)) (u2 gg)) = ring_0 k /\
        ring_sum k (group_carrier G)
          (\gg. ring_mul k (u3(group_inv G gg)) (u3 gg)) = n
        ==> ring_sum k (group_carrier G)
              (\gg. ring_mul k
                 (ring_add k (ring_sub k (u1(group_inv G gg))
                                         (u2(group_inv G gg)))
                             (u3(group_inv G gg)))
                 (ring_add k (ring_sub k (u1 gg) (u2 gg)) (u3 gg))) =
            ring_add k (ring_add k n n) n /\
            ring_sum k (group_carrier G)
              (\gg. ring_mul k (u3(group_inv G gg))
                 (ring_add k (ring_sub k (u1 gg) (u2 gg)) (u3 gg))) = n`,
  let rl9 = prove
   (`!(r:A ring) a1 a2 a3 b1 b2 b3.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        a3 IN ring_carrier r /\ b1 IN ring_carrier r /\
        b2 IN ring_carrier r /\ b3 IN ring_carrier r
        ==> ring_mul r (ring_add r (ring_sub r a1 a2) a3)
                       (ring_add r (ring_sub r b1 b2) b3) =
            ring_add r
             (ring_sub r
               (ring_add r (ring_sub r (ring_mul r a1 b1) (ring_mul r a1 b2))
                           (ring_mul r a1 b3))
               (ring_add r (ring_sub r (ring_mul r a2 b1) (ring_mul r a2 b2))
                           (ring_mul r a2 b3)))
             (ring_add r (ring_sub r (ring_mul r a3 b1) (ring_mul r a3 b2))
                         (ring_mul r a3 b3)) /\
            ring_mul r a3 (ring_add r (ring_sub r b1 b2) b3) =
            ring_add r (ring_sub r (ring_mul r a3 b1) (ring_mul r a3 b2))
                       (ring_mul r a3 b3)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and rlf = prove
   (`!(r:A ring) n.
        n IN ring_carrier r
        ==> ring_add r
             (ring_sub r
               (ring_add r (ring_sub r n (ring_0 r)) (ring_0 r))
               (ring_add r (ring_sub r (ring_0 r) n) (ring_0 r)))
             (ring_add r (ring_sub r (ring_0 r) (ring_0 r)) n) =
            ring_add r (ring_add r n n) n /\
            ring_add r (ring_sub r (ring_0 r) (ring_0 r)) n = n`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let split_tac =
    let step th =
      W(fun (asl,w) ->
        let t = find_term (can (PART_MATCH (lhand o rand) th)) (lhand w) in
        MP_TAC(PART_MATCH (lhand o rand) th t) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          X_GEN_TAC `gg:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          USE_THEN "car" (fun c -> STRIP_ASSUME_TAC
            (MATCH_MP c (ASSUME `(gg:K) IN group_carrier G`))) THEN
          USE_THEN "cari" (fun c -> STRIP_ASSUME_TAC
            (MATCH_MP c (ASSUME `(gg:K) IN group_carrier G`))) THEN
          CONJ_TAC THEN RING_CARRIER_TAC;
          REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC]) in
    REPEAT(step RING_SUM_ADD ORELSE step RING_SUM_SUB) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "car") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!gg:K. gg IN group_carrier G
           ==> (u1:K->A)(group_inv G gg) IN ring_carrier k /\
               (u2:K->A)(group_inv G gg) IN ring_carrier k /\
               (u3:K->A)(group_inv G gg) IN ring_carrier k`
  (LABEL_TAC "cari") THENL
   [USE_THEN "car" (fun th -> MESON_TAC[th; GROUP_INV]); ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k (group_carrier G)
       (\gg:K. ring_add k
         (ring_sub k
           (ring_add k
             (ring_sub k (ring_mul k (u1(group_inv G gg)) (u1 gg))
                         (ring_mul k (u1(group_inv G gg)) (u2 gg)))
             (ring_mul k (u1(group_inv G gg)) (u3 gg)))
           (ring_add k
             (ring_sub k (ring_mul k (u2(group_inv G gg)) (u1 gg))
                         (ring_mul k (u2(group_inv G gg)) (u2 gg)))
             (ring_mul k (u2(group_inv G gg)) (u3 gg))))
         (ring_add k
           (ring_sub k (ring_mul k (u3(group_inv G gg)) (u1 gg))
                       (ring_mul k (u3(group_inv G gg)) (u2 gg)))
           (ring_mul k ((u3:K->A)(group_inv G gg)) (u3 gg))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `gg:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(GEN_ALL(MATCH_MP (TAUT `(p ==> q /\ r) ==> (p ==> q)`)
        (SPEC_ALL rl9))) THEN
      ASM_SIMP_TAC[];
      split_tac THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `n:A`] rlf) THEN ASM_SIMP_TAC[]];
    TRANS_TAC EQ_TRANS
     `ring_sum k (group_carrier G)
       (\gg:K. ring_add k
           (ring_sub k (ring_mul k (u3(group_inv G gg)) (u1 gg))
                       (ring_mul k (u3(group_inv G gg)) (u2 gg)))
           (ring_mul k ((u3:K->A)(group_inv G gg)) (u3 gg)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `gg:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(GEN_ALL(MATCH_MP (TAUT `(p ==> q /\ r) ==> (p ==> r)`)
        (SPEC_ALL rl9))) THEN
      MAP_EVERY EXISTS_TAC
       [`(u3:K->A)(group_inv G gg)`; `(u3:K->A)(group_inv G gg)`] THEN
      ASM_SIMP_TAC[];
      split_tac THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `n:A`] rlf) THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The functions on the lines of f^2 and the functions of sum 0, as modules  *)
(* of GL2(f): finite bases, and the traces: the number of fixed lines, and   *)
(* one less on the functions of sum 0 (collected from the theorems           *)
(* PERMUTATION_... of gl2_projective_line.ml).                               *)
(* ------------------------------------------------------------------------- *)

let GL2_LINES_MODULES = prove
 (`!(k:A ring) (f:B ring) pact.
        field k /\ field f /\ FINITE(ring_carrier f) /\
        (!gm h. gm IN group_carrier(general_linear_group f)
                ==> pact gm h =
                    RESTRICTION (ring_lines f)
                     (\x:B^2->bool.
                        h (IMAGE (ring_matrix_vector_mul f
                                   (ring_matrix_inv f gm)) x)))
        ==> group_module k (general_linear_group f)
              (product_module (ring_lines f) (\x:B^2->bool. ring_module k))
              pact /\
            group_module k (general_linear_group f)
              (permutation_augmentation_module (ring_lines f) k) pact /\
            (?b. FINITE b /\
                 module_basis k
                  (product_module (ring_lines f)
                                  (\x:B^2->bool. ring_module k)) b) /\
            (?b. FINITE b /\
                 module_basis k
                  (permutation_augmentation_module
                    (ring_lines f:(B^2->bool)->bool) k) b) /\
            (!gm. gm IN group_carrier(general_linear_group f)
                  ==> module_trace k
                       (product_module (ring_lines f)
                                       (\x:B^2->bool. ring_module k))
                       (pact gm) =
                      ring_sum k (ring_lines f)
                       (\x. if IMAGE (ring_matrix_vector_mul f gm) x = x
                            then ring_1 k else ring_0 k)) /\
            (!gm. gm IN group_carrier(general_linear_group f)
                  ==> module_trace k
                       (permutation_augmentation_module (ring_lines f) k)
                       (pact gm) =
                      ring_sub k
                       (ring_sum k (ring_lines f)
                         (\x. if IMAGE (ring_matrix_vector_mul f gm) x = x
                              then ring_1 k else ring_0 k))
                       (ring_1 k))`,
  let rl = prove
   (`!(r:A ring) x y.
        y IN ring_carrier r /\ x = ring_add r y (ring_1 r)
        ==> y = ring_sub r x (ring_1 r)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    check (fun th -> concl th = `field(k:A ring)`)) THEN
  MP_TAC(ISPEC `f:B ring` HAS_SIZE_RING_LINES_2) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_lines (f:B ring):(B^2->bool)->bool = {})`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `CARD:((B^2->bool)->bool)->num`) THEN
    ASM_REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
    `ring_lines (f:B ring):(B^2->bool)->bool`;
    `\m:B^2^2. IMAGE (ring_matrix_vector_mul (f:B ring) m)`;
    `pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`]
   PERMUTATION_AUGMENTATION_SEQUENCE) THEN
  ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                  el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN STRIP_ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group f)
         ==> module_trace k
               (product_module (ring_lines f) (\x:B^2->bool. ring_module k))
               ((pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)) gm) =
             ring_sum k (ring_lines f)
               (\x. if IMAGE (ring_matrix_vector_mul f gm) x = x
                    then ring_1 k else ring_0 (k:A ring))`
  (LABEL_TAC "psi") THENL
   [X_GEN_TAC `gm:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
      `ring_lines (f:B ring):(B^2->bool)->bool`;
      `\m:B^2^2. IMAGE (ring_matrix_vector_mul (f:B ring) m)`;
      `pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`; `gm:B^2^2`]
     PERMUTATION_MODULE_TRACE) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                    el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "psi" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `gm:B^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
    `ring_lines (f:B ring):(B^2->bool)->bool`;
    `\m:B^2^2. IMAGE (ring_matrix_vector_mul (f:B ring) m)`;
    `pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`; `gm:B^2^2`]
   PERMUTATION_AUGMENTATION_TRACE) THEN
  ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES;
                  el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  USE_THEN "psi" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
  MATCH_MP_TAC rl THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_TRACE THEN
  EXISTS_TAC `b:((B^2->bool)->A)->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[group_module]);;

let GROUP_MODULE_NOT_ISOMORPHIC_CHARACTER = prove
 (`!k G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act'
    b gg.
        group_module k G M act /\ group_module k G N act' /\
        FINITE b /\ module_basis k M b /\ gg IN group_carrier G /\
        ~(group_character k G N act' gg = group_character k G M act gg)
        ==> ~(?f. group_module_homomorphism k G (M,N) (act,act') f /\
                  module_isomorphism k (M,N) f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->C` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC GROUP_CHARACTER_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC [`f:B->C`; `b:B->bool`] THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE TORUS LEMMA. Let k be algebraically closed of characteristic 0, f a   *)
(* finite field with q elements, q odd, and W an irreducible module of       *)
(* GL2(f) of rank q - 1, trivial on the scalar matrices, without vector      *)
(* fixed by the unipotent matrices. Step 1 (GL2_CUSPIDAL_DELTA): the class   *)
(* function d = chi_W - chi_St + 1 (St the functions of sum 0 on the lines)  *)
(* vanishes at the matrices with an eigenvalue, and by the orthogonality of  *)
(* the three irreducible modules W, St, 1 (pairwise not isomorphic: their    *)
(* characters at (1 1; 0 1) are -1, 0, 1):                                   *)
(*      SUM_G d = |G|,       SUM_G d(g^-1) d(g) = 3 |G|.                     *)
(* ========================================================================= *)

let GL2_CUSPIDAL_DELTA = prove
 (`!(k:A ring) (f:B ring) (M:C group#(A->C->C)) act (bs:C->bool).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field f /\ FINITE(ring_carrier f) /\
        irreducible_group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        CARD bs + 1 = CARD(ring_carrier f) /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M))
        ==> ?d. (!gm. gm IN group_carrier(general_linear_group f)
                      ==> d gm IN ring_carrier k /\
                          d gm =
                          ring_add k
                           (ring_sub k (module_trace k M (act gm))
                             (ring_sub k
                               (ring_sum k (ring_lines f)
                                 (\x:B^2->bool.
                                    if IMAGE (ring_matrix_vector_mul f gm) x =
                                       x
                                    then ring_1 k else ring_0 k))
                               (ring_1 k)))
                           (ring_1 k)) /\
                (!gm h. gm IN group_carrier(general_linear_group f) /\
                        h IN group_carrier(general_linear_group f)
                        ==> d(group_mul (general_linear_group f) h
                               (group_mul (general_linear_group f) gm
                                 (group_inv (general_linear_group f) h))) =
                            d gm) /\
                (!gm. gm IN group_carrier(general_linear_group f) /\
                      ~gl2_elliptic f gm
                      ==> d gm = ring_0 k) /\
                ring_sum k (group_carrier(general_linear_group f)) d =
                ring_of_num k
                 (CARD(group_carrier(general_linear_group f:(B^2^2)group))) /\
                ring_sum k (group_carrier(general_linear_group f))
                  (\gm. ring_mul k
                         (d(group_inv (general_linear_group f) gm)) (d gm)) =
                ring_add k
                 (ring_add k
                   (ring_of_num k
                     (CARD(group_carrier
                            (general_linear_group f:(B^2^2)group))))
                   (ring_of_num k
                     (CARD(group_carrier
                            (general_linear_group f:(B^2^2)group)))))
                 (ring_of_num k
                   (CARD(group_carrier
                          (general_linear_group f:(B^2^2)group))))`,
  let lv = prove
   (`!(f:A ring).
        field f /\ ~(ring_add f (ring_1 f) (ring_1 f) = ring_0 f)
        ==> ~(ring_sub f (ring_1 f) (ring_1 f) = ring_neg f (ring_1 f)) /\
            ~(ring_neg f (ring_1 f) = ring_sub f (ring_1 f) (ring_1 f)) /\
            ~(ring_1 f = ring_neg f (ring_1 f)) /\
            ~(ring_neg f (ring_1 f) = ring_1 f) /\
            ~(ring_1 f = ring_sub f (ring_1 f) (ring_1 f)) /\
            ~(ring_sub f (ring_1 f) (ring_1 f) = ring_1 f)`,
    gl2tm_field2_tac)
  and lz = prove
   (`!(r:A ring) tr fx.
        tr IN ring_carrier r /\ fx IN ring_carrier r /\
        ring_add r tr (ring_add r (ring_1 r) (ring_1 r)) = fx
        ==> ring_add r (ring_sub r tr (ring_sub r fx (ring_1 r))) (ring_1 r) =
            ring_0 r`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (SUBST1_TAC o SYM))) THEN
    RING_TAC) in
  let gt = `general_linear_group (f:B ring):(B^2^2)group`
  and wm = `(vg:C group,sm:A->C->C)` and wa = `act:B^2^2->C->C`
  and sm' = `permutation_augmentation_module
              (ring_lines (f:B ring):(B^2->bool)->bool) (k:A ring)`
  and sa' = `pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`
  and tm' = `ring_module (k:A ring)` and ta' = `\(gg:B^2^2) (c:A). c`
  and u1 = `ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f)
                      (ring_1 (f:B ring)):B^2^2` in
  let orth_tac m1 a1 m2 a2 =
    MP_TAC(ISPECL [`k:A ring`; gt; m1; m2; a1; a2]
      GROUP_CHARACTER_ORTHOGONALITY_SUM) THEN
    ASM_REWRITE_TAC[]
  and niso_tac m1 a1 m2 a2 b =
    MATCH_MP_TAC(ISPECL [`k:A ring`; gt; m1; m2; a1; a2; b; u1]
      GROUP_MODULE_NOT_ISOMORPHIC_CHARACTER) THEN
    ASM_REWRITE_TAC[]
  and conj_tac m a b =
    MP_TAC(ISPECL [`k:A ring`; gt; m; a; b; `gm:B^2^2`; `h:B^2^2`]
      GROUP_CHARACTER_CONJ) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:B ring`; `vg:C group`; `sm:A->C->C`; `act:B^2^2->C->C`;
    `bs:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "card")
   (CONJUNCTS_THEN2 (LABEL_TAC "centre") (LABEL_TAC "nofix")))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    check (fun th -> concl th = `field(k:A ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    check (fun th -> concl th = `field(f:B ring)`)) THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:B^2^2->C->C)`
  ASSUME_TAC THENL [ASM_SMT_TAC[irreducible_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `module k (vg:C group,sm:A->C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_module k (vg:C group,sm:A->C->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_FINITE_BASIS] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_num k n:A = ring_0 k <=> n = 0`
  (LABEL_TAC "ch0") THENL
   [ASM_REWRITE_TAC[GSYM RING_CHAR_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(general_linear_group f:(B^2^2)group)) /\
    ~(ring_of_num k
       (CARD(group_carrier(general_linear_group f:(B^2^2)group))):A =
      ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP; CARD_EQ_0;
                 GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  ABBREV_TAC
   `pact = \(gm:B^2^2) (h:(B^2->bool)->A).
             RESTRICTION (ring_lines (f:B ring))
              (\x:B^2->bool.
                   h (IMAGE (ring_matrix_vector_mul f
                              (ring_matrix_inv f gm)) x))` THEN
  SUBGOAL_THEN
   `!gm h. gm IN group_carrier(general_linear_group f)
           ==> (pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)) gm h =
               RESTRICTION (ring_lines f)
                (\x:B^2->bool.
                     h (IMAGE (ring_matrix_vector_mul f
                                (ring_matrix_inv f gm)) x))`
  (LABEL_TAC "actf") THENL
   [EXPAND_TAC "pact" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; sa'] GL2_LINES_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `bp:((B^2->bool)->A)->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `ba:((B^2->bool)->A)->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "psi") (LABEL_TAC "aug")))))) THEN
  MP_TAC(ISPEC `f:B ring` HAS_SIZE_RING_LINES_2) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `irreducible_group_module k (general_linear_group f)
     (permutation_augmentation_module
       (ring_lines (f:B ring):(B^2->bool)->bool) (k:A ring))
     (pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)) /\
    finitely_generated_module k
     (permutation_augmentation_module
       (ring_lines (f:B ring):(B^2->bool)->bool) (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_lines (f:B ring):(B^2->bool)->bool`; `k:A ring`]
        PERMUTATION_AUGMENTATION_DIMENSION) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `CARD:((B^2->bool)->bool)->num`) THEN
      ASM_REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC;
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:B ring`; sa']
      RING_LINES_AUGMENTATION_ABSOLUTELY_IRREDUCIBLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "ch0" (fun th -> REWRITE_TAC[th]) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; gt;
      `FST(permutation_augmentation_module
            (ring_lines (f:B ring):(B^2->bool)->bool) (k:A ring))`;
      `SND(permutation_augmentation_module
            (ring_lines (f:B ring):(B^2->bool)->bool) (k:A ring))`;
      sa'] ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE_GROUP_MODULE) THEN
    ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `irreducible_group_module k (general_linear_group f:(B^2^2)group)
      (ring_module k) (\(gg:B^2^2) (c:A). c) /\
    group_module k (general_linear_group f:(B^2^2)group)
      (ring_module k) (\(gg:B^2^2) (c:A). c) /\
    finitely_generated_module k (ring_module (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IRREDUCIBLE_GROUP_MODULE_RING_MODULE;
                 FINITELY_GENERATED_RING_MODULE] THEN
    MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_module (k:A ring)`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `bt:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f) (ring_1 (f:B ring)):B^2^2 IN
    group_carrier(general_linear_group f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_character k (general_linear_group f) (vg:C group,sm:A->C->C)
      (act:B^2^2->C->C)
      (ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f) (ring_1 (f:B ring))) =
    ring_neg k (ring_1 k) /\
    group_character k (general_linear_group f)
      (permutation_augmentation_module
        (ring_lines (f:B ring):(B^2->bool)->bool) (k:A ring))
      (pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A))
      (ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f) (ring_1 (f:B ring))) =
    ring_sub k (ring_1 k) (ring_1 k) /\
    group_character k (general_linear_group f:(B^2^2)group)
      (ring_module k) (\(gg:B^2^2) (c:A). c)
      (ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f) (ring_1 (f:B ring))) =
    ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_character] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `f:B ring`; wm; wa; `bs:C->bool`]
        GROUP_MODULE_AFFINE_TRACE_NO_UNIPOTENT_FIXED) THEN
      REWRITE_TAC[FST] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`ring_1 f:B`; `ring_1 f:B`]) THEN
      ASM_REWRITE_TAC[RING_UNIT_1; RING_1];
      USE_THEN "aug" (fun th -> ASM_SIMP_TAC[th]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `ring_1 f:B`; `ring_1 f:B`]
        RING_LINES_2_AFFINE_FIXED_SUM) THEN
      ASM_REWRITE_TAC[RING_UNIT_1; RING_1];
      ASM_SIMP_TAC[MODULE_TRACE_RING_MODULE_ID]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` lv) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_CHAR_NE_2 THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(?fi. group_module_homomorphism k (general_linear_group f)
            ((vg:C group,sm:A->C->C),(vg,sm))
            ((act:B^2^2->C->C),act) fi /\
          module_isomorphism k ((vg,sm),(vg,sm)) fi) /\
    (?fi. group_module_homomorphism k (general_linear_group f)
            (permutation_augmentation_module
              (ring_lines (f:B ring):(B^2->bool)->bool) (k:A ring),
             permutation_augmentation_module (ring_lines f) k)
            ((pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)),pact) fi /\
          module_isomorphism k
            (permutation_augmentation_module (ring_lines f) k,
             permutation_augmentation_module (ring_lines f) k) fi) /\
    (?fi. group_module_homomorphism k (general_linear_group f:(B^2^2)group)
            (ring_module (k:A ring),ring_module k)
            ((\(gg:B^2^2) (c:A). c),(\(gg:B^2^2) (c:A). c)) fi /\
          module_isomorphism k (ring_module k,ring_module k) fi)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `\x:C. x`; EXISTS_TAC `\x:(B^2->bool)->A. x`;
      EXISTS_TAC `\x:A. x`] THEN
    REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID; MODULE_ISOMORPHISM_ID];
    ALL_TAC] THEN
  MAP_EVERY (fun (m1,a1,m2,a2,b) ->
    MP_TAC(ISPECL [`k:A ring`; gt; m1; m2; a1; a2; b; u1]
      GROUP_MODULE_NOT_ISOMORPHIC_CHARACTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC])
   [wm,wa,sm',sa',`bs:C->bool`;
    sm',sa',wm,wa,`ba:((B^2->bool)->A)->bool`] THEN
  MAP_EVERY (fun (m1,a1,m2,a2,b) ->
    MP_TAC(ISPECL [`k:A ring`; gt; m1; m2; a1; a2; b; u1]
      GROUP_MODULE_NOT_ISOMORPHIC_CHARACTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC])
   [wm,wa,tm',ta',`bs:C->bool`; sm',sa',tm',ta',`ba:((B^2->bool)->A)->bool`]
  THEN
  MAP_EVERY (fun (m1,a1,m2,a2,b) ->
    MP_TAC(ISPECL [`k:A ring`; gt; m1; m2; a1; a2; b; u1]
      GROUP_MODULE_NOT_ISOMORPHIC_CHARACTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC])
   [tm',ta',wm,wa,`bt:A->bool`; tm',ta',sm',sa',`bt:A->bool`] THEN
  MAP_EVERY (fun (m1,a1,m2,a2) -> orth_tac m1 a1 m2 a2 THEN DISCH_TAC)
   [wm,wa,wm,wa; wm,wa,sm',sa'; wm,wa,tm',ta';
    sm',sa',wm,wa; sm',sa',sm',sa'; sm',sa',tm',ta';
    tm',ta',wm,wa; tm',ta',sm',sa'; tm',ta',tm',ta'] THEN
  MP_TAC(ISPECL
   [`k:A ring`; gt;
    `group_character k (general_linear_group f) (vg:C group,sm:A->C->C)
       (act:B^2^2->C->C)`;
    `group_character k (general_linear_group f)
       (permutation_augmentation_module
         (ring_lines (f:B ring):(B^2->bool)->bool) (k:A ring))
       (pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A))`;
    `group_character k (general_linear_group f:(B^2^2)group)
       (ring_module (k:A ring)) (\(gg:B^2^2) (c:A). c)`;
    `ring_of_num k
      (CARD(group_carrier(general_linear_group f:(B^2^2)group))):A`]
   RING_SUM_ORTHONORMAL_TRIPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN X_GEN_TAC `gg:B^2^2` THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC GROUP_CHARACTER_IN_CARRIER THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t9") (LABEL_TAC "t3"))] THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group f)
         ==> module_trace k (vg:C group,sm:A->C->C)
               ((act:B^2^2->C->C) gm) IN ring_carrier k`
  (LABEL_TAC "tcar") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_TRACE THEN
    EXISTS_TAC `bs:C->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B^2^2. group_character k (general_linear_group f:(B^2^2)group)
               (ring_module (k:A ring)) (\(gg:B^2^2) (c:A). c) x = ring_1 k`
  (LABEL_TAC "chT") THENL
   [REWRITE_TAC[group_character] THEN
    ASM_SIMP_TAC[MODULE_TRACE_RING_MODULE_ID];
    ALL_TAC] THEN
  EXISTS_TAC
   `\gm:B^2^2.
      ring_add k
       (ring_sub k
         (group_character k (general_linear_group f) (vg:C group,sm:A->C->C)
            (act:B^2^2->C->C) gm)
         (group_character k (general_linear_group f)
            (permutation_augmentation_module
              (ring_lines (f:B ring):(B^2->bool)->bool) (k:A ring))
            (pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)) gm))
       (group_character k (general_linear_group f:(B^2^2)group)
          (ring_module (k:A ring)) (\(gg:B^2^2) (c:A). c) gm)` THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `gm:B^2^2` THEN DISCH_TAC THEN REWRITE_TAC[group_character] THEN
    ASM_SIMP_TAC[MODULE_TRACE_RING_MODULE_ID; RING_ADD; RING_SUB; RING_1;
                 RING_SUM];
    MAP_EVERY X_GEN_TAC [`gm:B^2^2`; `h:B^2^2`] THEN STRIP_TAC THEN
    MAP_EVERY (fun (m,a,b) -> conj_tac m a b)
     [wm,wa,`bs:C->bool`; sm',sa',`ba:((B^2->bool)->A)->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
    X_GEN_TAC `gm:B^2^2` THEN REWRITE_TAC[gl2_elliptic] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:B ring`; `gm:B^2^2`; `c:B`]
      GENERAL_LINEAR_GROUP_2_EIGENVALUE_FIXED_LINE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:B ring`; wm; wa; `bs:C->bool`]
      GL2_NO_UNIPOTENT_FIXED_CHARACTER_LINES) THEN
    REWRITE_TAC[FST] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `gm:B^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REWRITE_TAC[group_character] THEN
    ASM_SIMP_TAC[MODULE_TRACE_RING_MODULE_ID] THEN
    MATCH_MP_TAC lz THEN ASM_SIMP_TAC[RING_SUM];
    USE_THEN "t3" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `gm:B^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "chT" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_1; GROUP_CHARACTER_IN_CARRIER];
    USE_THEN "t9" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Characters of square 1 of the non-split torus that are trivial on the     *)
(* scalars (Hilbert's theorem 90 by hand). If the norm a^2 - dl b^2 of       *)
(* c = (a, dl b; b, a) is a square z^2, then (z + c)^2 = 2 (a + z) c, so     *)
(* such a character is 1 at c; if it is not trivial it is -1 at the          *)
(* elements whose norm is not a square. So the torus modulo the scalars has  *)
(* exactly one nontrivial character of square 1: the quadratic character of  *)
(* the determinant.                                                          *)
(* ------------------------------------------------------------------------- *)

let GL2_NONSPLIT_TORUS_QUADRATIC_SQUARE = prove
 (`!(k:B ring) (f:A ring) dl (nu:A^2^2->B).
        field f /\ ~(ring_char f = 2) /\ dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        (!c. c IN gl2_nonsplit_torus f dl ==> nu c IN ring_carrier k) /\
        (!c c'. c IN gl2_nonsplit_torus f dl /\
                c' IN gl2_nonsplit_torus f dl
                ==> nu(ring_matrix_mul f c c') = ring_mul k (nu c) (nu c')) /\
        (!z. z IN ring_carrier f /\ ~(z = ring_0 f)
             ==> nu(ring_mat2 z (ring_0 f) (ring_0 f) z) = ring_1 k) /\
        (!c. c IN gl2_nonsplit_torus f dl
             ==> ring_mul k (nu c) (nu c) = ring_1 k)
        ==> !a b z. a IN ring_carrier f /\ b IN ring_carrier f /\
                    z IN ring_carrier f /\ ~(z = ring_0 f) /\
                    ring_sub f (ring_mul f a a)
                               (ring_mul f (ring_mul f dl b) b) =
                    ring_mul f z z
                    ==> nu(ring_mat2 a (ring_mul f dl b) b a) = ring_1 k`,
  let lb = prove
   (`!(f:A ring) dl a b z.
        field f /\ dl IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ z IN ring_carrier f /\
        ~(dl = ring_0 f) /\ ~(z = ring_0 f) /\
        ring_add f a z = ring_0 f /\
        ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b) =
        ring_mul f z z
        ==> b = ring_0 f /\ ~(a = ring_0 f)`,
    FIELD_TAC)
  and lc = prove
   (`!(f:A ring) dl a b z.
        field f /\ dl IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ z IN ring_carrier f /\ ~(z = ring_0 f) /\
        ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b) =
        ring_mul f z z
        ==> ~(a = ring_0 f /\ b = ring_0 f)`,
    FIELD_TAC)
  and ls = prove
   (`!(f:A ring) a z.
        field f /\ a IN ring_carrier f /\ z IN ring_carrier f /\
        ~(ring_add f (ring_1 f) (ring_1 f) = ring_0 f) /\
        ~(ring_add f a z = ring_0 f)
        ==> ~(ring_mul f (ring_add f (ring_1 f) (ring_1 f))
                         (ring_add f a z) = ring_0 f)`,
    gl2tm_field2_tac)
  and lm = prove
   (`!(f:A ring) dl a b z.
        field f /\ dl IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ z IN ring_carrier f /\
        ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b) =
        ring_mul f z z
        ==> ring_matrix_mul f
              (ring_mat2 (ring_add f a z) (ring_mul f dl b) b
                         (ring_add f a z))
              (ring_mat2 (ring_add f a z) (ring_mul f dl b) b
                         (ring_add f a z)) =
            ring_matrix_mul f
              (ring_mat2
                (ring_mul f (ring_add f (ring_1 f) (ring_1 f))
                            (ring_add f a z))
                (ring_0 f) (ring_0 f)
                (ring_mul f (ring_add f (ring_1 f) (ring_1 f))
                            (ring_add f a z)))
              (ring_mat2 a (ring_mul f dl b) b a)`,
    REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC) in
  let stm = `ring_mul (f:A ring) (ring_add f (ring_1 f) (ring_1 f))
                      (ring_add f a z)`
  and ctm = `ring_mat2 a (ring_mul (f:A ring) dl b) b a`
  and wtm = `ring_mat2 (ring_add (f:A ring) a z) (ring_mul f dl b) b
                       (ring_add f a z)` in
  let sitm = mk_comb(mk_comb(mk_comb(mk_comb
              (`ring_mat2:A->A->A->A->A^2^2`,stm),`ring_0 (f:A ring)`),
              `ring_0 (f:A ring)`),stm) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nsq")
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "sc") (LABEL_TAC "sq")))))))) THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `z:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(dl:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `ring_0 f:A` THEN ASM_SIMP_TAC[RING_0; RING_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` FIELD_CHAR_NE_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_CASES_TAC `ring_add f a z:A = ring_0 f` THENL
   [MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a:A`; `b:A`; `z:A`] lb) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `z:A`] ls) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a:A`; `b:A`; `z:A`] lc) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A^2^2->(A^2^2->bool)->bool`,ctm),
                        `gl2_nonsplit_torus (f:A ring) dl`))
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A^2^2->(A^2^2->bool)->bool`,wtm),
                        `gl2_nonsplit_torus (f:A ring) dl`))
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
    MAP_EVERY EXISTS_TAC [`ring_add f a z:A`; `b:A`] THEN
    ASM_SIMP_TAC[RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A^2^2->(A^2^2->bool)->bool`,sitm),
                        `gl2_nonsplit_torus (f:A ring) dl`))
  ASSUME_TAC THENL
   [MATCH_MP_TAC GL2_NONSPLIT_TORUS_SCALAR THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1];
    ALL_TAC] THEN
  USE_THEN "sc" (MP_TAC o SPEC stm) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1]; DISCH_TAC] THEN
  USE_THEN "car" (MP_TAC o SPEC ctm) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  USE_THEN "mul" (MP_TAC o SPECL [sitm; ctm]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN (mk_eq(mk_comb(`nu:A^2^2->B`,ctm),lhs(concl th)))
    SUBST1_TAC THENL
     [REWRITE_TAC[th] THEN ASM_SIMP_TAC[RING_MUL_LID]; ALL_TAC]) THEN
  MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a:A`; `b:A`; `z:A`] lm) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "mul" (MP_TAC o SPECL [wtm; wtm]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "sq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let GL2_NONSPLIT_TORUS_QUADRATIC = prove
 (`!(k:B ring) (f:A ring) dl (nu:A^2^2->B).
        field k /\ field f /\ FINITE(ring_carrier f) /\
        ~(ring_char f = 2) /\ dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        (!c. c IN gl2_nonsplit_torus f dl ==> nu c IN ring_carrier k) /\
        (!c c'. c IN gl2_nonsplit_torus f dl /\
                c' IN gl2_nonsplit_torus f dl
                ==> nu(ring_matrix_mul f c c') = ring_mul k (nu c) (nu c')) /\
        (!z. z IN ring_carrier f /\ ~(z = ring_0 f)
             ==> nu(ring_mat2 z (ring_0 f) (ring_0 f) z) = ring_1 k) /\
        (!c. c IN gl2_nonsplit_torus f dl
             ==> ring_mul k (nu c) (nu c) = ring_1 k) /\
        (?c. c IN gl2_nonsplit_torus f dl /\ ~(nu c = ring_1 k))
        ==> !a b. a IN ring_carrier f /\ b IN ring_carrier f /\
                  ~(a = ring_0 f /\ b = ring_0 f)
                  ==> nu(ring_mat2 a (ring_mul f dl b) b a) =
                      if ?z. z IN ring_carrier f /\
                             ring_mul f z z =
                             ring_sub f (ring_mul f a a)
                                        (ring_mul f (ring_mul f dl b) b)
                      then ring_1 k else ring_neg k (ring_1 k)`,
  let lk = prove
   (`!(f:A ring) x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_mul f x y = ring_1 f /\ ring_mul f y y = ring_1 f /\
        ~(y = ring_1 f)
        ==> x = ring_neg f (ring_1 f)`,
    FIELD_TAC)
  and lnz = prove
   (`!(f:A ring) x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(x = ring_0 f) /\ ~(y = ring_0 f)
        ==> ~(ring_mul f x y = ring_0 f)`,
    FIELD_TAC)
  and lz0 = prove
   (`!(f:A ring) z n.
        field f /\ z IN ring_carrier f /\ ring_mul f z z = n /\
        ~(n = ring_0 f)
        ==> ~(z = ring_0 f)`,
    FIELD_TAC)
  and ln = prove
   (`!(f:A ring) dl a b c d y.
        field f /\ dl IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ c IN ring_carrier f /\
        d IN ring_carrier f /\ y IN ring_carrier f /\
        ring_mul f
         (ring_sub f (ring_mul f c c) (ring_mul f (ring_mul f dl d) d))
         (ring_mul f y y) =
        ring_sub f (ring_mul f a a) (ring_mul f (ring_mul f dl b) b)
        ==> ring_sub f
             (ring_mul f
               (ring_add f (ring_mul f a c) (ring_mul f dl (ring_mul f b d)))
               (ring_add f (ring_mul f a c) (ring_mul f dl (ring_mul f b d))))
             (ring_mul f
               (ring_mul f dl
                 (ring_add f (ring_mul f a d) (ring_mul f b c)))
               (ring_add f (ring_mul f a d) (ring_mul f b c))) =
            ring_mul f
             (ring_mul f
               (ring_sub f (ring_mul f c c) (ring_mul f (ring_mul f dl d) d))
               y)
             (ring_mul f
               (ring_sub f (ring_mul f c c) (ring_mul f (ring_mul f dl d) d))
               y)`,
    FIELD_TAC) in
  let n0tm = `ring_sub (f:A ring) (ring_mul f a0 a0)
                       (ring_mul f (ring_mul f dl b0) b0)`
  and ntm = `ring_sub (f:A ring) (ring_mul f a a)
                      (ring_mul f (ring_mul f dl b) b)`
  and atm = `ring_add (f:A ring) (ring_mul f a a0)
                      (ring_mul f dl (ring_mul f b b0))`
  and btm = `ring_add (f:A ring) (ring_mul f a b0) (ring_mul f b a0)`
  and ztm = `ring_mul (f:A ring)
              (ring_sub f (ring_mul f a0 a0)
                          (ring_mul f (ring_mul f dl b0) b0)) y`
  and ctm = `ring_mat2 a (ring_mul (f:A ring) dl b) b a`
  and c0tm = `ring_mat2 a0 (ring_mul (f:A ring) dl b0) b0 a0` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nsq")
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "sc") (CONJUNCTS_THEN2 (LABEL_TAC "sq")
     MP_TAC)))))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A^2^2`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `b0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nz0") SUBST_ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `f:A ring`; `dl:A`; `nu:A^2^2->B`]
    GL2_NONSPLIT_TORUS_QUADRATIC_SQUARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "h90")] THEN
  MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a0:A`; `b0:A`]
    GL2_NONSPLIT_NORM_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `~(?z. z IN ring_carrier f /\
          ring_mul f z z:A =
          ring_sub f (ring_mul f a0 a0) (ring_mul f (ring_mul f dl b0) b0))`
  (LABEL_TAC "n0") THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~((nu:A^2^2->B) (ring_mat2 a0 (ring_mul f dl b0) b0 a0) =
        ring_1 k)` THEN
    REWRITE_TAC[] THEN USE_THEN "h90" MATCH_MP_TAC THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lz0 THEN EXISTS_TAC n0tm THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A^2^2->(A^2^2->bool)->bool`,c0tm),
                        `gl2_nonsplit_torus (f:A ring) dl`))
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
    MAP_EVERY EXISTS_TAC [`a0:A`; `b0:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a:A`; `b:A`]
    GL2_NONSPLIT_NORM_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A^2^2->(A^2^2->bool)->bool`,ctm),
                        `gl2_nonsplit_torus (f:A ring) dl`))
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "h90" MATCH_MP_TAC THEN EXISTS_TAC `z:A` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lz0 THEN EXISTS_TAC ntm THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; n0tm; ntm] FIELD_NONSQUARE_RATIO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  USE_THEN "h90" (MP_TAC o SPECL [atm; btm; ztm]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      RING_CARRIER_TAC;
      RING_CARRIER_TAC;
      MATCH_MP_TAC lnz THEN ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC;
      MATCH_MP_TAC ln THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `dl:A`; `a:A`; `b:A`; `a0:A`; `b0:A`]
    GL2_NONSPLIT_TORUS_MUL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "mul" (MP_TAC o SPECL [ctm; c0tm]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC lk THEN
  EXISTS_TAC (mk_comb(`nu:A^2^2->B`,c0tm)) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* On a module on which the scalar matrices act trivially an element of the  *)
(* torus and its inverse have the same trace: the inverse of c is a scalar   *)
(* multiple of the conjugate of c by diag(1,-1).                             *)
(* ------------------------------------------------------------------------- *)

let GL2_NONSPLIT_TORUS_TRACE_INV = prove
 (`!(k:A ring) (f:B ring) dl (M:C group#(A->C->C)) act (bs:C->bool) c.
        field f /\ dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        (!z x. ring_unit f z /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 z (ring_0 f) (ring_0 f) z) x = x) /\
        c IN gl2_nonsplit_torus f dl
        ==> module_trace k M (act (group_inv (general_linear_group f) c)) =
            module_trace k M (act c)`,
  let lconj = prove
   (`!(f:A ring) dl a b m.
        dl IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ m IN ring_carrier f
        ==> ring_mat2 (ring_mul f m a)
                      (ring_mul f dl (ring_mul f m (ring_neg f b)))
                      (ring_mul f m (ring_neg f b)) (ring_mul f m a) =
            ring_matrix_mul f (ring_mat2 m (ring_0 f) (ring_0 f) m)
             (ring_matrix_mul f
               (ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f)
                          (ring_neg f (ring_1 f)))
               (ring_matrix_mul f (ring_mat2 a (ring_mul f dl b) b a)
                 (ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f)
                            (ring_neg f (ring_1 f)))))`,
    REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC)
  and lss = prove
   (`!f:A ring.
        ring_matrix_mul f
         (ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_neg f (ring_1 f)))
         (ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f)
                    (ring_neg f (ring_1 f))) =
        ring_matrix_1 f`,
    GEN_TAC THEN RING_MAT2_EQ_TAC)
  and glmul = prove
   (`!f:A ring. ring_matrix_mul f:A^2^2->A^2^2->A^2^2 =
                group_mul(general_linear_group f)`,
    REWRITE_TAC[GENERAL_LINEAR_GROUP]) in
  let stm = `ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f)
                       (ring_neg f (ring_1 (f:B ring)))`
  and ctm = `ring_mat2 a (ring_mul (f:B ring) dl b) b a`
  and zitm = `ring_mat2 m (ring_0 f) (ring_0 (f:B ring)) m`
  and dtm = `ring_matrix_mul f
              (ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f)
                         (ring_neg f (ring_1 (f:B ring))))
              (ring_matrix_mul f (ring_mat2 a (ring_mul f dl b) b a)
                (ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f)
                           (ring_neg f (ring_1 f))))` in
  let gin t = mk_comb(mk_comb(`(IN):B^2^2->(B^2^2->bool)->bool`,t),
                `group_carrier(general_linear_group (f:B ring):(B^2^2)group)`)
  in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "centre") MP_TAC))))))) THEN
  REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
  MP_TAC(ISPECL [`f:B ring`; `dl:B`; `a:B`; `b:B`]
    GL2_NONSPLIT_TORUS_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:B ring`; `dl:B`; `a:B`; `b:B`]
    GL2_NONSPLIT_NORM_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_unit f
     (ring_inv f (ring_sub f (ring_mul f a a)
                             (ring_mul f (ring_mul f dl b) b)):B)`
  MP_TAC THENL
   [MATCH_MP_TAC RING_UNIT_INV THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN (gin ctm) ASSUME_TAC THENL
   [MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC
   (`ring_inv f (ring_sub f (ring_mul f a a)
                            (ring_mul f (ring_mul f dl b) b)):B`,`m:B`) THEN
  X_GEN_TAC `m:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(ISPECL [`f:B ring`; `dl:B`; `a:B`; `b:B`; `m:B`] lconj) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN (mk_conj(gin stm,gin zitm)) STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1;
                 RING_UNIT_NEG; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(`group_inv (general_linear_group (f:B ring)):
                   B^2^2->B^2^2`,stm),stm))
  (LABEL_TAC "sinv") THENL
   [MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    MATCH_ACCEPT_TAC lss;
    ALL_TAC] THEN
  SUBGOAL_THEN (gin dtm) ASSUME_TAC THENL
   [REWRITE_TAC[glmul] THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
    `M:C group#(A->C->C)`; `act:B^2^2->C->C`; `bs:C->bool`; ctm; stm]
   GROUP_CHARACTER_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "sinv" (fun th ->
    REWRITE_TAC[th; group_character; CONJUNCT2 GENERAL_LINEAR_GROUP]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MODULE_TRACE_EQ THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP GROUP_MODULE_ACTION (ASSUME
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:B^2^2->C->C)`)) THEN
  gl2tm_action_tac THEN
  USE_THEN "amul" (MP_TAC o SPECL [zitm; dtm; `x:C`]) THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "centre" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A matrix and its inverse fix the same lines.                              *)
(* ------------------------------------------------------------------------- *)

let GL2_FIXED_LINES_INV = prove
 (`!(k:B ring) (f:A ring) gm.
        gm IN group_carrier(general_linear_group f)
        ==> ring_sum k (ring_lines f)
              (\x:A^2->bool.
                 if IMAGE (ring_matrix_vector_mul f
                            (group_inv (general_linear_group f) gm)) x = x
                 then ring_1 k else ring_0 k) =
            ring_sum k (ring_lines f)
              (\x. if IMAGE (ring_matrix_vector_mul f gm) x = x
                   then ring_1 k else ring_0 k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `x:A^2->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`general_linear_group (f:A ring):(A^2^2)group`;
    `ring_lines (f:A ring):(A^2->bool)->bool`;
    `\m:A^2^2. IMAGE (ring_matrix_vector_mul (f:A ring) m:A^2->A^2)`;
    `gm:A^2^2`; `x:A^2->bool`; `x:A^2->bool`] GROUP_ACTION_INV_EQ) THEN
  ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The torus is the disjoint union of the scalar matrices and of the         *)
(* elements (a, dl b; b, a) with b <> 0; the sizes are q - 1 and q (q - 1).  *)
(* ------------------------------------------------------------------------- *)

let GL2_NONSPLIT_TORUS_SPLIT = prove
 (`!(f:A ring) dl.
        field f /\ FINITE(ring_carrier f) /\ dl IN ring_carrier f
        ==> gl2_nonsplit_torus f dl =
            {ring_mat2 z (ring_0 f) (ring_0 f) z | z |
             z IN ring_carrier f /\ ~(z = ring_0 f)} UNION
            {ring_mat2 a (ring_mul f dl b) b a | a,b |
             a IN ring_carrier f /\ b IN ring_carrier f /\
             ~(b = ring_0 f)} /\
            DISJOINT
             {ring_mat2 z (ring_0 f) (ring_0 f) z | z |
              z IN ring_carrier f /\ ~(z = ring_0 f)}
             {ring_mat2 a (ring_mul f dl b) b a | a,b |
              a IN ring_carrier f /\ b IN ring_carrier f /\
              ~(b = ring_0 f)} /\
            {ring_mat2 z (ring_0 f) (ring_0 f) z | z |
             z IN ring_carrier f /\ ~(z = ring_0 f)} HAS_SIZE
            (CARD(ring_carrier f) - 1) /\
            {ring_mat2 a (ring_mul f dl b) b a | a,b |
             a IN ring_carrier f /\ b IN ring_carrier f /\
             ~(b = ring_0 f)} HAS_SIZE
            (CARD(ring_carrier f) * (CARD(ring_carrier f) - 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_GL2_NONSPLIT_TORUS; IN_ELIM_THM] THEN
    X_GEN_TAC `c:A^2^2` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
        STRIP_ASSUME_TAC)) THEN
      ASM_CASES_TAC `b:A = ring_0 f` THENL
       [DISJ1_TAC THEN EXISTS_TAC `a:A` THEN
        ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_MESON_TAC[];
        DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(DISJ_CASES_THEN2
       (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THENL
       [MAP_EVERY EXISTS_TAC [`z:A`; `ring_0 f:A`] THEN
        ASM_SIMP_TAC[RING_0; RING_MUL_RZERO];
        MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[]]];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    SMT_TAC[RING_MAT2_EQ];
    SUBGOAL_THEN
     `{ring_mat2 z (ring_0 f) (ring_0 f) z | z |
       z IN ring_carrier f /\ ~(z = ring_0 f)} =
      IMAGE (\z:A. ring_mat2 z (ring_0 f) (ring_0 f) z:A^2^2)
            (ring_carrier f DELETE ring_0 f)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_DELETE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE; RING_0] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN MESON_TAC[];
    SUBGOAL_THEN
     `{ring_mat2 a (ring_mul f dl b) b a | a,b |
       a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)} =
      IMAGE (\p:A#A. ring_mat2 (FST p) (ring_mul f dl (SND p)) (SND p)
                               (FST p):A^2^2)
            (ring_carrier f CROSS (ring_carrier f DELETE ring_0 f))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                  IN_CROSS; IN_DELETE; FST; SND] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND; RING_MAT2_EQ;
                  PAIR_EQ] THEN
      MESON_TAC[];
      MATCH_MP_TAC HAS_SIZE_CROSS THEN
      ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE; RING_0]]]);;

(* ------------------------------------------------------------------------- *)
(* Two general lemmas: the inverse of a conjugate, and the sums of fu - t    *)
(* and of (fu - t)^2 over a finite set.                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_INV_CONJUGATE = prove
 (`!(G:K group) gg h.
        gg IN group_carrier G /\ h IN group_carrier G
        ==> group_inv G (group_mul G h (group_mul G gg (group_inv G h))) =
            group_mul G h (group_mul G (group_inv G gg) (group_inv G h))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL; GROUP_INV; GROUP_INV_INV;
               GROUP_MUL_ASSOC]);;

let RING_SUM_SHIFT_SQUARE = prove
 (`!(k:A ring) (s:X->bool) (fu:X->A) t.
        FINITE s /\ (!x. x IN s ==> fu x IN ring_carrier k) /\
        t IN ring_carrier k
        ==> ring_sum k s (\x. ring_sub k (fu x) t) =
            ring_sub k (ring_sum k s fu)
                       (ring_mul k (ring_of_num k (CARD s)) t) /\
            ring_sum k s
              (\x. ring_mul k (ring_sub k (fu x) t) (ring_sub k (fu x) t)) =
            ring_add k
             (ring_sub k (ring_sum k s (\x. ring_mul k (fu x) (fu x)))
                         (ring_mul k (ring_add k t t) (ring_sum k s fu)))
             (ring_mul k (ring_of_num k (CARD s)) (ring_mul k t t))`,
  let lpt = prove
   (`!(r:A ring) a t.
        a IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_mul r (ring_sub r a t) (ring_sub r a t) =
            ring_add r
             (ring_sub r (ring_mul r a a) (ring_mul r (ring_add r t t) a))
             (ring_mul r t t)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `fu:X->A`; `\x:X. (t:A)`; `s:X->bool`]
      RING_SUM_SUB) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_SUM_CONST];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k s
     (\x:X. ring_add k
             (ring_sub k (ring_mul k (fu x) (fu x))
                         (ring_mul k (ring_add k t t) (fu x)))
             (ring_mul k t t):A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC lpt THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\x:X. ring_sub k (ring_mul k (fu x) (fu x))
                      (ring_mul k (ring_add k t t) (fu x)):A`;
    `\x:X. ring_mul k t t:A`; `s:X->bool`] RING_SUM_ADD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_ADD]; REWRITE_TAC[]] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\x:X. ring_mul k (fu x) (fu x):A`;
    `\x:X. ring_mul k (ring_add k t t) (fu x):A`; `s:X->bool`]
   RING_SUM_SUB) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_ADD]; REWRITE_TAC[]] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fu:X->A`; `ring_add k t t:A`; `s:X->bool`]
    RING_SUM_LMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k t t:A`; `s:X->bool`]
    RING_SUM_CONST) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The module W of GL2_CUSPIDAL_DELTA on the non-scalar elements of the      *)
(* torus: with r = dim W = q - 1, the trace sums to 2 r and its square to    *)
(* 2 r^2 (from the two sums of GL2_CUSPIDAL_DELTA by GL2_ELLIPTIC_SUM).      *)
(* ------------------------------------------------------------------------- *)

let GL2_CUSPIDAL_TORUS_SUMS = prove
 (`!(k:A ring) (f:B ring) dl (M:C group#(A->C->C)) act (bs:C->bool).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        irreducible_group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        CARD bs + 1 = CARD(ring_carrier f) /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M))
        ==> ring_sum k
             {ring_mat2 a (ring_mul f dl b) b a | a,b |
              a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)}
             (\c. module_trace k M (act c)) =
            ring_of_num k (2 * CARD bs) /\
            ring_sum k
             {ring_mat2 a (ring_mul f dl b) b a | a,b |
              a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)}
             (\c. ring_mul k (module_trace k M (act c))
                             (module_trace k M (act c))) =
            ring_of_num k (2 * (CARD bs * CARD bs))`,
  let larith = prove
   (`!r. ((r + 1) EXP 2 - 1) * ((r + 1) EXP 2 - (r + 1)) =
         ((r + 1) * r) * (r * (r + 2))`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `(r + 1) EXP 2 - 1 = r * (r + 2) /\
      (r + 1) EXP 2 - (r + 1) = (r + 1) * r`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[NUM_RING `(r + 1) EXP 2 = r * (r + 2) + 1`; ADD_SUB];
        REWRITE_TAC[NUM_RING `(r + 1) EXP 2 = (r + 1) * r + (r + 1)`;
                    ADD_SUB]];
      REWRITE_TAC[MULT_AC]])
  and lchi = prove
   (`!(r:A ring) x dv.
        x IN ring_carrier r /\
        dv = ring_add r (ring_sub r x (ring_sub r (ring_0 r) (ring_1 r)))
                        (ring_1 r)
        ==> x = ring_sub r dv (ring_of_num r 2)`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
    RING_TAC)
  and lsub1 = prove
   (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r (ring_add r x y) x = y`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lsub2 = prove
   (`!(r:A ring) x y z w.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        z IN ring_carrier r /\ w IN ring_carrier r /\
        ring_add r x w = ring_add r y z
        ==> ring_add r (ring_sub r x y) w = z`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lcancel = prove
   (`!(k:A ring) n gn e m x.
        integral_domain k /\ x IN ring_carrier k /\
        ~(ring_of_num k e = ring_0 k) /\ n * gn = e * m /\
        ring_mul k (ring_of_num k n) (ring_of_num k gn) =
        ring_mul k (ring_of_num k e) x
        ==> x = ring_of_num k m`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "nat") (LABEL_TAC "eq"))))) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num (k:A ring) e`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    USE_THEN "eq" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN AP_TERM_TAC THEN
    USE_THEN "nat" (ACCEPT_TAC o SYM)) in
  let lnum1 = prove
   (`!(k:A ring) a b c.
        a = b + c
        ==> ring_sub k (ring_of_num k a) (ring_of_num k b) =
            ring_of_num k c`,
    REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_OF_NUM_ADD] THEN MATCH_MP_TAC lsub1 THEN
    REWRITE_TAC[RING_OF_NUM])
  and lnum2 = prove
   (`!(k:A ring) a b c d.
        a + d = b + c
        ==> ring_add k (ring_sub k (ring_of_num k a) (ring_of_num k b))
                       (ring_of_num k d) =
            ring_of_num k c`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `ring_of_num (k:A ring)`) THEN
    REWRITE_TAC[RING_OF_NUM_ADD] THEN DISCH_TAC THEN
    MATCH_MP_TAC lsub2 THEN ASM_REWRITE_TAC[RING_OF_NUM]) in
  let gt = `general_linear_group (f:B ring):(B^2^2)group`
  and estm =
   `{ring_mat2 a (ring_mul (f:B ring) dl b) b a | a,b |
     a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)}` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "card") (CONJUNCTS_THEN2 (LABEL_TAC "centre")
     (LABEL_TAC "nofix"))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    check (fun th -> concl th = `field(f:B ring)`)) THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:B^2^2->C->C)`
  ASSUME_TAC THENL [ASM_SMT_TAC[irreducible_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_num k n:A = ring_0 k <=> n = 0`
  (LABEL_TAC "ch0") THENL
   [ASM_REWRITE_TAC[GSYM RING_CHAR_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:B ring`; `M:C group#(A->C->C)`; `act:B^2^2->C->C`;
    `bs:C->bool`] GL2_CUSPIDAL_DELTA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B^2^2->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "d1") (CONJUNCTS_THEN2 (LABEL_TAC "dcl")
   (CONJUNCTS_THEN2 (LABEL_TAC "dz")
   (CONJUNCTS_THEN2 (LABEL_TAC "ds") (LABEL_TAC "dss")))))) THEN
  REMOVE_THEN "card" (LABEL_TAC "card" o SYM) THEN
  SUBGOAL_THEN `~(CARD(bs:C->bool) = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPEC `f:B ring` TRIVIAL_RING_HAS_SIZE_1) THEN
    ASM_REWRITE_TAC[HAS_SIZE; TRIVIAL_RING_10; ADD_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:B ring` HAS_SIZE_GENERAL_LINEAR_GROUP_2) THEN
  ASM_REWRITE_TAC[HAS_SIZE; larith] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B ring`; `dl:B`] GL2_NONSPLIT_TORUS_SPLIT) THEN
  ASM_REWRITE_TAC[HAS_SIZE; ADD_SUB] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "csplit")
   (CONJUNCTS_THEN2 (LABEL_TAC "cdisj")
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group f)
         ==> (d:B^2^2->A) gm IN ring_carrier k`
  (LABEL_TAC "dk") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "d1" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th (ASSUME
     `(gm:B^2^2) IN group_carrier(general_linear_group f)`))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN {ring_mat2 a (ring_mul (f:B ring) dl b) b a | a,b |
              a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)}
        ==> c IN group_carrier(general_linear_group f) /\
            (d:B^2^2->A) c IN ring_carrier k /\
            module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) c) =
            ring_sub k (d c) (ring_of_num k 2) /\
            d(group_inv (general_linear_group f) c) = d c`
  (LABEL_TAC "es") THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:B ring`; `dl:B`; `a:B`; `b:B`]
      GL2_NONSPLIT_TORUS_IN_GL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`f:B ring`; `dl:B`; `a:B`; `b:B`]
      GL2_NONSPLIT_TORUS_ELLIPTIC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 a (ring_mul (f:B ring) dl b) b a IN gl2_nonsplit_torus f dl`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
      MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum k (ring_lines f)
       (\x:B^2->bool.
          if IMAGE (ring_matrix_vector_mul f
                     (ring_mat2 a (ring_mul (f:B ring) dl b) b a)) x = x
          then ring_1 k else ring_0 k):A = ring_0 k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `x:B^2->bool` THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`f:B ring`; `ring_mat2 a (ring_mul (f:B ring) dl b) b a`;
        `x:B^2->bool`] GL2_ELLIPTIC_NO_FIXED_LINE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_trace k (M:C group#(A->C->C))
        ((act:B^2^2->C->C) (ring_mat2 a (ring_mul (f:B ring) dl b) b a)) IN
      ring_carrier k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE THEN EXISTS_TAC `bs:C->bool` THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[group_module];
      ALL_TAC] THEN
    USE_THEN "d1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `ring_mat2 a (ring_mul (f:B ring) dl b) b a IN
      group_carrier(general_linear_group f)`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      MP_TAC(ISPECL
       [`k:A ring`;
        `module_trace k (M:C group#(A->C->C))
          ((act:B^2^2->C->C) (ring_mat2 a (ring_mul (f:B ring) dl b) b a))`;
        `(d:B^2^2->A) (ring_mat2 a (ring_mul (f:B ring) dl b) b a)`]
       lchi) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC th];
        DISCH_TAC])) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "d1" (MP_TAC o SPEC
     `group_inv (general_linear_group f)
        (ring_mat2 a (ring_mul (f:B ring) dl b) b a)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "d1" (MP_TAC o SPEC
     `ring_mat2 a (ring_mul (f:B ring) dl b) b a`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:B ring`; `dl:B`; `M:C group#(A->C->C)`;
      `act:B^2^2->C->C`; `bs:C->bool`;
      `ring_mat2 a (ring_mul (f:B ring) dl b) b a`]
     GL2_NONSPLIT_TORUS_TRACE_INV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:B ring`; `ring_mat2 a (ring_mul (f:B ring) dl b) b a`]
     GL2_FIXED_LINES_INV) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN {ring_mat2 a (ring_mul (f:B ring) dl b) b a | a,b |
              a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)}
        ==> (d:B^2^2->A) c IN ring_carrier k`
  (LABEL_TAC "esk") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "es" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `(c:B^2^2) IN
      {ring_mat2 a (ring_mul (f:B ring) dl b) b a | a,b |
       a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)}`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `dl:B`; `d:B^2^2->A`]
    GL2_ELLIPTIC_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_SUB] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`k:A ring`; `2`;
      `((CARD(bs:C->bool) + 1) * CARD bs) * (CARD bs * (CARD bs + 2))`;
      `(CARD(bs:C->bool) + 1) * CARD bs`;
      `2 * (CARD(bs:C->bool) * (CARD bs + 2))`;
      mk_comb(mk_comb(`ring_sum (k:A ring):(B^2^2->bool)->(B^2^2->A)->A`,
                      estm),`d:B^2^2->A`)] lcancel) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[RING_SUM];
        ASM_REWRITE_TAC[MULT_EQ_0; ADD_EQ_0];
        CONV_TAC NUM_RING;
        ACCEPT_TAC th];
      DISCH_THEN(LABEL_TAC "s1")]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:B ring`; `dl:B`;
    `\gm:B^2^2. ring_mul k (d(group_inv (general_linear_group f) gm))
                           ((d:B^2^2->A) gm)`] GL2_ELLIPTIC_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `gm:B^2^2` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[GROUP_INV];
      MAP_EVERY X_GEN_TAC [`gm:B^2^2`; `h:B^2^2`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV_CONJUGATE; GROUP_INV];
      X_GEN_TAC `gm:B^2^2` THEN STRIP_TAC THEN
      USE_THEN "dz" (MP_TAC o SPEC `gm:B^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[GROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k
     {ring_mat2 a (ring_mul (f:B ring) dl b) b a | a,b |
      a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)}
     (\gm. ring_mul k (d(group_inv (general_linear_group f) gm))
                      ((d:B^2^2->A) gm)) =
    ring_sum k
     {ring_mat2 a (ring_mul (f:B ring) dl b) b a | a,b |
      a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)}
     (\c. ring_mul k (d c) (d c))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:B^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "es" (MP_TAC o SPEC `c:B^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_SUB; GSYM RING_OF_NUM_ADD] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`k:A ring`; `2`;
      `(((CARD(bs:C->bool) + 1) * CARD bs) * (CARD bs * (CARD bs + 2)) +
        ((CARD bs + 1) * CARD bs) * (CARD bs * (CARD bs + 2))) +
       ((CARD bs + 1) * CARD bs) * (CARD bs * (CARD bs + 2))`;
      `(CARD(bs:C->bool) + 1) * CARD bs`;
      `6 * (CARD(bs:C->bool) * (CARD bs + 2))`;
      mk_comb(mk_comb(`ring_sum (k:A ring):(B^2^2->bool)->(B^2^2->A)->A`,
                      estm),`\c:B^2^2. ring_mul k ((d:B^2^2->A) c) (d c)`)]
     lcancel) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[RING_SUM];
        ASM_REWRITE_TAC[MULT_EQ_0; ADD_EQ_0];
        CONV_TAC NUM_RING;
        ACCEPT_TAC th];
      DISCH_THEN(LABEL_TAC "s2")]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; estm; `d:B^2^2->A`; `ring_of_num (k:A ring) 2`]
   RING_SUM_SHIFT_SQUARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sh1") (LABEL_TAC "sh2")) THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     (mk_comb(mk_comb(`ring_sum (k:A ring):(B^2^2->bool)->(B^2^2->A)->A`,
                      estm),
       `\x:B^2^2. ring_sub k ((d:B^2^2->A) x) (ring_of_num k 2)`)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:B^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "es" (MP_TAC o SPEC `c:B^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "sh1" SUBST1_TAC THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN
    MATCH_MP_TAC lnum1 THEN CONV_TAC NUM_RING;
    TRANS_TAC EQ_TRANS
     (mk_comb(mk_comb(`ring_sum (k:A ring):(B^2^2->bool)->(B^2^2->A)->A`,
                      estm),
       `\x:B^2^2. ring_mul k
                   (ring_sub k ((d:B^2^2->A) x) (ring_of_num k 2))
                   (ring_sub k (d x) (ring_of_num k 2))`)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:B^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "es" (MP_TAC o SPEC `c:B^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "sh2" SUBST1_TAC THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_MUL; GSYM RING_OF_NUM_ADD] THEN
    MATCH_MP_TAC lnum2 THEN CONV_TAC NUM_RING]);;

(* ------------------------------------------------------------------------- *)
(* The same module on the whole torus (r = dim W = q - 1): the size of the   *)
(* torus, the values of the trace and of the number of fixed lines on the    *)
(* scalar matrices, no fixed line elsewhere, and five sums over the torus    *)
(* (chi the trace on W, psi the number of fixed lines): chi^2, chi psi,      *)
(* psi^2, chi and psi.                                                       *)
(* ------------------------------------------------------------------------- *)

let GL2_CUSPIDAL_TORUS_VALUES = prove
 (`!(k:A ring) (f:B ring) dl (M:C group#(A->C->C)) act (bs:C->bool).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        irreducible_group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        CARD bs + 1 = CARD(ring_carrier f) /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M))
        ==> FINITE(gl2_nonsplit_torus f dl) /\
            CARD(gl2_nonsplit_torus f dl) = CARD bs * (CARD bs + 2) /\
            (!z. z IN ring_carrier f /\ ~(z = ring_0 f)
                 ==> module_trace k M
                       (act (ring_mat2 z (ring_0 f) (ring_0 f) z)) =
                     ring_of_num k (CARD bs) /\
                     ring_sum k (ring_lines f)
                      (\x:B^2->bool.
                         if IMAGE (ring_matrix_vector_mul f
                              (ring_mat2 z (ring_0 f) (ring_0 f) z)) x = x
                         then ring_1 k else ring_0 k) =
                     ring_of_num k (CARD bs + 2)) /\
            (!a b. a IN ring_carrier f /\ b IN ring_carrier f /\
                   ~(b = ring_0 f)
                   ==> ring_sum k (ring_lines f)
                        (\x:B^2->bool.
                           if IMAGE (ring_matrix_vector_mul f
                                (ring_mat2 a (ring_mul f dl b) b a)) x = x
                           then ring_1 k else ring_0 k) =
                       ring_0 k) /\
            ring_sum k (gl2_nonsplit_torus f dl)
             (\c. ring_mul k (module_trace k M (act c))
                             (module_trace k M (act c))) =
            ring_of_num k (CARD bs * (CARD bs * (CARD bs + 2))) /\
            ring_sum k (gl2_nonsplit_torus f dl)
             (\c. ring_mul k (module_trace k M (act c))
                   (ring_sum k (ring_lines f)
                     (\x:B^2->bool.
                        if IMAGE (ring_matrix_vector_mul f c) x = x
                        then ring_1 k else ring_0 k))) =
            ring_of_num k (CARD bs * (CARD bs * (CARD bs + 2))) /\
            ring_sum k (gl2_nonsplit_torus f dl)
             (\c. ring_mul k
                   (ring_sum k (ring_lines f)
                     (\x:B^2->bool.
                        if IMAGE (ring_matrix_vector_mul f c) x = x
                        then ring_1 k else ring_0 k))
                   (ring_sum k (ring_lines f)
                     (\x:B^2->bool.
                        if IMAGE (ring_matrix_vector_mul f c) x = x
                        then ring_1 k else ring_0 k))) =
            ring_of_num k ((CARD bs + 2) * (CARD bs * (CARD bs + 2))) /\
            ring_sum k (gl2_nonsplit_torus f dl)
             (\c. module_trace k M (act c)) =
            ring_of_num k (CARD bs * (CARD bs + 2)) /\
            ring_sum k (gl2_nonsplit_torus f dl)
             (\c. ring_sum k (ring_lines f)
                   (\x:B^2->bool.
                      if IMAGE (ring_matrix_vector_mul f c) x = x
                      then ring_1 k else ring_0 k)) =
            ring_of_num k (CARD bs * (CARD bs + 2))`,
  let lsplit = prove
   (`!(k:A ring) (zs:X->bool) es (fz:X->A) n cz ne.
        FINITE zs /\ FINITE es /\ DISJOINT zs es /\ CARD zs = n /\
        (!x. x IN zs ==> fz x = ring_of_num k cz) /\
        ring_sum k es fz = ring_of_num k ne
        ==> ring_sum k (zs UNION es) fz = ring_of_num k (n * cz + ne)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_UNION] THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS `ring_sum k zs (\x:X. ring_of_num k cz):A` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_SUM_CONST; RING_OF_NUM]]) in
  let ztm =
   `{ring_mat2 z (ring_0 f) (ring_0 (f:B ring)) z | z |
     z IN ring_carrier f /\ ~(z = ring_0 f)}`
  and estm =
   `{ring_mat2 a (ring_mul (f:B ring) dl b) b a | a,b |
     a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)}` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN MP_TAC(MATCH_MP GL2_CUSPIDAL_TORUS_SUMS th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "card") (CONJUNCTS_THEN2 (LABEL_TAC "centre")
     (LABEL_TAC "nofix"))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:B^2^2->C->C)`
  ASSUME_TAC THENL [ASM_SMT_TAC[irreducible_group_module]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  gl2tm_action_tac THEN
  REMOVE_THEN "card" (LABEL_TAC "card" o SYM) THEN
  MP_TAC(ISPECL [`f:B ring`; `dl:B`] GL2_NONSPLIT_TORUS_SPLIT) THEN
  ASM_REWRITE_TAC[HAS_SIZE; ADD_SUB] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "csplit")
   (CONJUNCTS_THEN2 (LABEL_TAC "cdisj")
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPEC `f:B ring` HAS_SIZE_RING_LINES_2) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group f)
         ==> module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) gm) IN
             ring_carrier k`
  (LABEL_TAC "tcar") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_TRACE THEN
    EXISTS_TAC `bs:C->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier f /\ ~(z = ring_0 f)
        ==> module_trace k (M:C group#(A->C->C))
              ((act:B^2^2->C->C) (ring_mat2 z (ring_0 f) (ring_0 f) z)) =
            ring_of_num k (CARD(bs:C->bool)) /\
            ring_sum k (ring_lines f)
             (\x:B^2->bool.
                if IMAGE (ring_matrix_vector_mul f
                     (ring_mat2 z (ring_0 f) (ring_0 (f:B ring)) z)) x = x
                then ring_1 k else ring_0 k):A =
            ring_of_num k (CARD bs + 2)`
  (LABEL_TAC "zv") THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit f (z:B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
        `M:C group#(A->C->C)`; `act:B^2^2->C->C`; `bs:C->bool`]
       GROUP_CHARACTER_ID) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[group_character]] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC MODULE_TRACE_EQ THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      USE_THEN "centre" (MP_TAC o SPECL [`z:B`; `x:C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "aid" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      TRANS_TAC EQ_TRANS
       `ring_sum k (ring_lines (f:B ring)) (\x:B^2->bool. ring_1 k):A` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B^2->bool` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`f:B ring`; `z:B`; `x:B^2->bool`]
          RING_MATRIX_SCALAR_FIXES_LINES) THEN
        ASM_REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]);
        ASM_SIMP_TAC[RING_SUM_CONST; RING_1; RING_MUL_RID; RING_OF_NUM] THEN
        AP_TERM_TAC THEN ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)
          ==> module_trace k (M:C group#(A->C->C))
                ((act:B^2^2->C->C) (ring_mat2 a (ring_mul f dl b) b a)) IN
              ring_carrier k /\
              ring_sum k (ring_lines f)
               (\x:B^2->bool.
                  if IMAGE (ring_matrix_vector_mul f
                       (ring_mat2 a (ring_mul (f:B ring) dl b) b a)) x = x
                  then ring_1 k else ring_0 k):A =
              ring_0 k`
  (LABEL_TAC "ev") THENL
   [MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "tcar" MATCH_MP_TAC THEN
      MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`f:B ring`; `dl:B`; `a:B`; `b:B`]
        GL2_NONSPLIT_TORUS_ELLIPTIC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `x:B^2->bool` THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`f:B ring`; `ring_mat2 a (ring_mul (f:B ring) dl b) b a`;
        `x:B^2->bool`] GL2_ELLIPTIC_NO_FIXED_LINE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  let chi = `module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) c)`
  and psi =
   `ring_sum k (ring_lines f)
     (\x:B^2->bool. if IMAGE (ring_matrix_vector_mul (f:B ring) c) x = x
                    then ring_1 k else ring_0 (k:A ring))` in
  let mul a b = mk_comb(mk_comb(`ring_mul (k:A ring)`,a),b)
  and lam t = mk_abs(`c:B^2^2`,t)
  and sumk = `ring_sum (k:A ring):(B^2^2->bool)->(B^2^2->A)->A` in
  let zero_tac =
    TRANS_TAC EQ_TRANS
     (mk_comb(mk_comb(sumk,estm),`\c:B^2^2. ring_0 (k:A ring)`)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
      USE_THEN "ev" (MP_TAC o SPECL [`a:B`; `b:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_0];
      REWRITE_TAC[RING_SUM_0; RING_OF_NUM_0]] in
  let sum_tac fn cz ne etac =
    USE_THEN "csplit" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; ztm; estm; fn; `CARD(bs:C->bool)`; cz; ne] lsplit) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
        USE_THEN "zv" (MP_TAC o SPEC `z:B`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th; GSYM RING_OF_NUM_MUL]);
        etac];
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING] in
  REPEAT CONJ_TAC THENL
   [USE_THEN "csplit" SUBST1_TAC THEN ASM_REWRITE_TAC[FINITE_UNION];
    USE_THEN "csplit" SUBST1_TAC THEN
    MP_TAC(ISPECL [ztm; estm] CARD_UNION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM DISJOINT]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING;
    USE_THEN "zv" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN DISCH_TAC THEN
    USE_THEN "ev" (MP_TAC o SPECL [`a:B`; `b:B`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    sum_tac (lam(mul chi chi)) `CARD(bs:C->bool) * CARD bs`
      `2 * (CARD(bs:C->bool) * CARD bs)` (USE_THEN "e2" ACCEPT_TAC);
    sum_tac (lam(mul chi psi)) `CARD(bs:C->bool) * (CARD bs + 2)` `0`
      zero_tac;
    sum_tac (lam(mul psi psi)) `(CARD(bs:C->bool) + 2) * (CARD bs + 2)` `0`
      zero_tac;
    sum_tac (lam chi) `CARD(bs:C->bool)` `2 * CARD(bs:C->bool)`
      (USE_THEN "e1" ACCEPT_TAC);
    sum_tac (lam psi) `CARD(bs:C->bool) + 2` `0` zero_tac]);;

(* ------------------------------------------------------------------------- *)
(* Characters u, v of a finite commutative group with values in a field: h   *)
(* |-> u(1/h) is a character; if u + v is invariant under inversion and u    *)
(* <> v, then v = 1/u, or both u and v are invariant under inversion (of     *)
(* square 1).                                                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_INVERSE = prove
 (`!(k:A ring) (H:K group) (u:K->A).
        abelian_group H /\
        (!h. h IN group_carrier H ==> u h IN ring_carrier k) /\
        (!gg h. gg IN group_carrier H /\ h IN group_carrier H
               ==> u(group_mul H gg h) = ring_mul k (u gg) (u h)) /\
        u(group_id H) = ring_1 k
        ==> (!h. h IN group_carrier H
                 ==> u(group_inv H h) IN ring_carrier k) /\
            (!gg h. gg IN group_carrier H /\ h IN group_carrier H
                   ==> u(group_inv H (group_mul H gg h)) =
                       ring_mul k (u(group_inv H gg)) (u(group_inv H h))) /\
            u(group_inv H (group_id H)) = ring_1 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abelian_group] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ab") (CONJUNCTS_THEN2
   (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "mul") ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[GROUP_INV_ID] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV];
    MAP_EVERY X_GEN_TAC [`gg:K`; `h:K`] THEN STRIP_TAC THEN
    USE_THEN "ab" (MP_TAC o SPECL [`gg:K`; `h:K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`H:K group`; `h:K`; `gg:K`] GROUP_INV_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "mul" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]]);;

let GROUP_CHARACTER_SUM_INVERSE_PAIR = prove
 (`!(k:A ring) (H:K group) (u:K->A) (v:K->A) (w:K->A).
        field k /\ FINITE(group_carrier H) /\ abelian_group H /\
        (!h. h IN group_carrier H
             ==> u h IN ring_carrier k /\ v h IN ring_carrier k /\
                 w h IN ring_carrier k) /\
        (!gg h. gg IN group_carrier H /\ h IN group_carrier H
               ==> u(group_mul H gg h) = ring_mul k (u gg) (u h) /\
                   v(group_mul H gg h) = ring_mul k (v gg) (v h) /\
                   w(group_mul H gg h) = ring_mul k (w gg) (w h)) /\
        u(group_id H) = ring_1 k /\ v(group_id H) = ring_1 k /\
        w(group_id H) = ring_1 k /\
        (!h. h IN group_carrier H
             ==> ring_add k (u h) (v h) =
                 ring_add k (u(group_inv H h)) (v(group_inv H h)))
        ==> ring_add k
             (if !h. h IN group_carrier H ==> u h = w h
              then ring_of_num k (CARD(group_carrier H)) else ring_0 k)
             (if !h. h IN group_carrier H ==> v h = w h
              then ring_of_num k (CARD(group_carrier H)) else ring_0 k) =
            ring_add k
             (if !h. h IN group_carrier H ==> u(group_inv H h) = w h
              then ring_of_num k (CARD(group_carrier H)) else ring_0 k)
             (if !h. h IN group_carrier H ==> v(group_inv H h) = w h
              then ring_of_num k (CARD(group_carrier H)) else ring_0 k)`,
  let lsum2 = prove
   (`!(k:A ring) (s:X->bool) u v w.
        FINITE s /\
        (!x. x IN s
             ==> u x IN ring_carrier k /\ v x IN ring_carrier k /\
                 w x IN ring_carrier k)
        ==> ring_sum k s (\x. ring_mul k (ring_add k (u x) (v x)) (w x)) =
            ring_add k (ring_sum k s (\x. ring_mul k (u x) (w x)))
                       (ring_sum k s (\x. ring_mul k (v x) (w x)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `\x:X. ring_mul k (u x) (w x):A`;
      `\x:X. ring_mul k (v x) (w x):A`; `s:X->bool`] RING_SUM_ADD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; REWRITE_TAC[]] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "car")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "symm"))))))))) THEN
  SUBGOAL_THEN
   `(!h. h IN group_carrier H ==> (u:K->A) h IN ring_carrier k) /\
    (!h. h IN group_carrier H ==> (v:K->A) h IN ring_carrier k) /\
    (!h. h IN group_carrier H ==> (w:K->A) h IN ring_carrier k) /\
    (!gg h. gg IN group_carrier H /\ h IN group_carrier H
            ==> (u:K->A)(group_mul H gg h) = ring_mul k (u gg) (u h)) /\
    (!gg h. gg IN group_carrier H /\ h IN group_carrier H
            ==> (v:K->A)(group_mul H gg h) = ring_mul k (v gg) (v h)) /\
    (!gg h. gg IN group_carrier H /\ h IN group_carrier H
            ==> (w:K->A)(group_mul H gg h) = ring_mul k (w gg) (w h))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "car" (fun c -> USE_THEN "mul" (fun m -> MESON_TAC[c; m]));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:K group`; `u:K->A`]
    GROUP_CHARACTER_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:K group`; `v:K->A`]
    GROUP_CHARACTER_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MAP_EVERY (fun ea ->
    MP_TAC(ISPECL [`k:A ring`; `H:K group`; ea; `w:K->A`]
      GROUP_CHARACTER_SUM_ORTHOGONAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)])
   [`u:K->A`; `v:K->A`; `\h:K. (u:K->A) (group_inv H h)`;
    `\h:K. (v:K->A) (group_inv H h)`] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `group_carrier(H:K group)`; `u:K->A`; `v:K->A`;
    `\h:K. (w:K->A) (group_inv H h)`] lsum2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV];
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `group_carrier(H:K group)`;
    `\h:K. (u:K->A) (group_inv H h)`; `\h:K. (v:K->A) (group_inv H h)`;
    `\h:K. (w:K->A) (group_inv H h)`] lsum2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV];
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "symm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let GROUP_CHARACTER_PAIR_INVERSE = prove
 (`!(k:A ring) (H:K group) (u:K->A) (v:K->A).
        field k /\ FINITE(group_carrier H) /\ abelian_group H /\
        ~(ring_of_num k (CARD(group_carrier H)) = ring_0 k) /\
        (!h. h IN group_carrier H
             ==> u h IN ring_carrier k /\ v h IN ring_carrier k) /\
        (!gg h. gg IN group_carrier H /\ h IN group_carrier H
               ==> u(group_mul H gg h) = ring_mul k (u gg) (u h) /\
                   v(group_mul H gg h) = ring_mul k (v gg) (v h)) /\
        u(group_id H) = ring_1 k /\ v(group_id H) = ring_1 k /\
        ~(!h. h IN group_carrier H ==> u h = v h) /\
        (!h. h IN group_carrier H
             ==> ring_add k (u h) (v h) =
                 ring_add k (u(group_inv H h)) (v(group_inv H h)))
        ==> (!h. h IN group_carrier H ==> v h = u(group_inv H h)) \/
            (!h. h IN group_carrier H ==> u(group_inv H h) = u h) /\
            (!h. h IN group_carrier H ==> v(group_inv H h) = v h)`,
  let a1tm = `!h. h IN group_carrier H ==> (u:K->A)(group_inv H h) = u h`
  and b1tm = `!h. h IN group_carrier H ==> (v:K->A)(group_inv H h) = u h`
  and a2tm = `!h. h IN group_carrier H ==> (u:K->A)(group_inv H h) = v h`
  and b2tm = `!h. h IN group_carrier H ==> (v:K->A)(group_inv H h) = v h` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nz")
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ne") (LABEL_TAC "symm")))))))))) THEN
  SUBGOAL_THEN `~(!h. h IN group_carrier H ==> (v:K->A) h = u h)`
  ASSUME_TAC THENL
   [USE_THEN "ne" MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:K group`; `u:K->A`; `v:K->A`; `u:K->A`]
    GROUP_CHARACTER_SUM_INVERSE_PAIR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "eu")] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:K group`; `u:K->A`; `v:K->A`; `v:K->A`]
    GROUP_CHARACTER_SUM_INVERSE_PAIR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ev")] THEN
  ASM_CASES_TAC a2tm THENL
   [DISJ1_TAC THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC(ASSUME a2tm) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC b1tm THENL
   [DISJ1_TAC THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    MP_TAC(SPEC `group_inv H (h:K)` (ASSUME b1tm)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`H:K group`; `h:K`] GROUP_INV_INV) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  DISJ2_TAC THEN CONJ_TAC THENL
   [REMOVE_THEN "eu" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC a1tm THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD_LZERO; RING_0; RING_OF_NUM];
    REMOVE_THEN "ev" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC b2tm THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD_LZERO; RING_0; RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The two missing characters. Restricted to the torus, W is a sum of r and  *)
(* the functions on the lines a sum of r + 2 characters (r = q - 1); by the  *)
(* sums above the r + 2 are distinct and contain the r of W, so two of them, *)
(* tha and thb, are missing in W: the number of fixed lines is the trace on  *)
(* W plus tha + thb. They are distinct and neither is trivial.               *)
(* ------------------------------------------------------------------------- *)

let GL2_CUSPIDAL_TORUS_MISSING = prove
 (`!(k:A ring) (f:B ring) dl (M:C group#(A->C->C)) act (bs:C->bool).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        irreducible_group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        CARD bs + 1 = CARD(ring_carrier f) /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M))
        ==> ?tha thb.
              (!c. c IN gl2_nonsplit_torus f dl
                   ==> tha c IN ring_carrier k /\ thb c IN ring_carrier k) /\
              (!c c'. c IN gl2_nonsplit_torus f dl /\
                      c' IN gl2_nonsplit_torus f dl
                      ==> tha(ring_matrix_mul f c c') =
                          ring_mul k (tha c) (tha c') /\
                          thb(ring_matrix_mul f c c') =
                          ring_mul k (thb c) (thb c')) /\
              tha(ring_matrix_1 f) = ring_1 k /\
              thb(ring_matrix_1 f) = ring_1 k /\
              ~(!c. c IN gl2_nonsplit_torus f dl ==> tha c = thb c) /\
              ~(!c. c IN gl2_nonsplit_torus f dl ==> tha c = ring_1 k) /\
              ~(!c. c IN gl2_nonsplit_torus f dl ==> thb c = ring_1 k) /\
              (!c. c IN gl2_nonsplit_torus f dl
                   ==> ring_sum k (ring_lines f)
                        (\x:B^2->bool.
                           if IMAGE (ring_matrix_vector_mul f c) x = x
                           then ring_1 k else ring_0 k) =
                       ring_add k (module_trace k M (act c))
                                  (ring_add k (tha c) (thb c)))`,
  let lcnt = prove
   (`!(k:A ring) (s:X->bool) (fa:X->A) fb n m cn.
        ring_char k = 0 /\ ~(cn = 0) /\
        (!x. x IN s ==> fa x = fb x) /\
        ring_sum k s fa =
        ring_mul k (ring_of_num k n) (ring_of_num k cn) /\
        ring_sum k s fb = ring_of_num k (m * cn)
        ==> n = m`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (LABEL_TAC "se" o MATCH_MP
         (ISPECL [`k:A ring`; `fa:X->A`; `fb:X->A`; `s:X->bool`]
            RING_SUM_EQ))
       MP_TAC))) THEN
    USE_THEN "se" SUBST1_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_MUL; RING_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[CONG_MOD_0; EQ_MULT_RCANCEL] THEN MESON_TAC[]) in
  let htm = `subgroup_generated (general_linear_group (f:B ring))
               (gl2_nonsplit_torus f dl):(B^2^2)group`
  and hin = `(h:B^2^2) IN gl2_nonsplit_torus (f:B ring) dl`
  and ptm = `product_module (ring_lines (f:B ring))
               (\x:B^2->bool. ring_module (k:A ring))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN MP_TAC(MATCH_MP GL2_CUSPIDAL_TORUS_VALUES th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cfin")
   (CONJUNCTS_THEN2 (LABEL_TAC "ccard") (CONJUNCTS_THEN2 (LABEL_TAC "zv")
   (CONJUNCTS_THEN2 (LABEL_TAC "ev") (CONJUNCTS_THEN2 (LABEL_TAC "s1")
   (CONJUNCTS_THEN2 (LABEL_TAC "s2") (CONJUNCTS_THEN2 (LABEL_TAC "s3")
   (CONJUNCTS_THEN2 (LABEL_TAC "s4") (LABEL_TAC "s5"))))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "centre")
     (K ALL_TAC))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    check (fun th -> concl th = `field(f:B ring)`)) THEN
  SUBGOAL_THEN
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:B^2^2->C->C)`
  ASSUME_TAC THENL [ASM_SMT_TAC[irreducible_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A).
        !gm h. gm IN group_carrier(general_linear_group f)
               ==> pact gm h =
                   RESTRICTION (ring_lines f)
                    (\x:B^2->bool.
                       h (IMAGE (ring_matrix_vector_mul f
                                  (ring_matrix_inv f gm)) x))`
  (X_CHOOSE_THEN `pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`
    (LABEL_TAC "actf")) THENL
   [EXISTS_TAC
     `\(gm:B^2^2) (h:(B^2->bool)->A).
        RESTRICTION (ring_lines (f:B ring))
         (\x:B^2->bool.
            h (IMAGE (ring_matrix_vector_mul f
                       (ring_matrix_inv f gm)) x))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:B ring`;
    `pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`]
   GL2_LINES_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `bp:((B^2->bool)->A)->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "psi") (K ALL_TAC)))))) THEN
  MP_TAC(ISPECL [`f:B ring`; `dl:B`] GL2_NONSPLIT_TORUS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hcar")
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!c. c IN gl2_nonsplit_torus f dl
        ==> c IN group_carrier(general_linear_group (f:B ring))`
  (LABEL_TAC "csub") THENL
   [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC htm GROUP_INV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cinv") THEN
  MP_TAC(ISPEC htm GROUP_ID) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (f:B ring):B^2^2->B^2^2->B^2^2 =
    group_mul (subgroup_generated (general_linear_group f)
                 (gl2_nonsplit_torus f dl)) /\
    ring_matrix_1 (f:B ring):B^2^2 =
    group_id (subgroup_generated (general_linear_group f)
                (gl2_nonsplit_torus f dl)) /\
    ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_1 (f:B ring)) =
    group_id (subgroup_generated (general_linear_group f)
                (gl2_nonsplit_torus f dl))`
  (CONJUNCTS_THEN2 (LABEL_TAC "hmul")
    (CONJUNCTS_THEN2 (LABEL_TAC "hid1") (LABEL_TAC "hid2"))) THENL
   [REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2 GENERAL_LINEAR_GROUP;
                RING_MATRIX_1_MAT2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; htm; `M:C group#(A->C->C)`; `act:B^2^2->C->C`]
    ABELIAN_GROUP_MODULE_CHARACTER_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC MODULE_BASIS_IMP_FINITELY_GENERATED THEN
      EXISTS_TAC `bs:C->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_character] THEN
  DISCH_THEN(X_CHOOSE_THEN `sa:(C->bool)->bool`
   (X_CHOOSE_THEN `e:(C->bool)->B^2^2->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ea")
   (CONJUNCTS_THEN2 (LABEL_TAC "eid") (CONJUNCTS_THEN2 (LABEL_TAC "emul")
   (CONJUNCTS_THEN2 (LABEL_TAC "esum") (K ALL_TAC)))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; htm; ptm;
    `pact:B^2^2->((B^2->bool)->A)->((B^2->bool)->A)`]
   ABELIAN_GROUP_MODULE_CHARACTER_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC MODULE_BASIS_IMP_FINITELY_GENERATED THEN
      EXISTS_TAC `bp:((B^2->bool)->A)->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_character] THEN
  DISCH_THEN(X_CHOOSE_THEN `sb:(((B^2->bool)->A)->bool)->bool`
   (X_CHOOSE_THEN `e':(((B^2->bool)->A)->bool)->B^2^2->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fa")
   (CONJUNCTS_THEN2 (LABEL_TAC "fid") (CONJUNCTS_THEN2 (LABEL_TAC "fmul")
   (CONJUNCTS_THEN2 (LABEL_TAC "fsum") (K ALL_TAC)))))))) THEN
  let hsub t = vsubst [htm,`hg:(B^2^2)group`] t in
  let hinv = hsub `group_inv (hg:(B^2^2)group) h`
  and hidt = hsub `group_id (hg:(B^2^2)group)` in
  let idin = mk_comb(mk_comb(`(IN):B^2^2->(B^2^2->bool)->bool`,hidt),
                     `gl2_nonsplit_torus (f:B ring) dl`) in
  SUBGOAL_THEN (hsub
   `!h. h IN gl2_nonsplit_torus f dl
        ==> ring_sum k sa (\t:C->bool. (e:(C->bool)->B^2^2->A) t h) =
            module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) h) /\
            ring_sum k sa (\t. e t (group_inv (hg:(B^2^2)group) h)) =
            module_trace k M (act h)`)
  (LABEL_TAC "chs") THENL
   [X_GEN_TAC `h:B^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "esum" (MP_TAC o SPEC `h:B^2^2`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o SYM)];
      USE_THEN "esum" (MP_TAC o SPEC hinv) THEN
      ANTS_TAC THENL
       [USE_THEN "cinv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `f:B ring`; `dl:B`; `M:C group#(A->C->C)`;
        `act:B^2^2->C->C`; `bs:C->bool`; `h:B^2^2`]
       GL2_NONSPLIT_TORUS_TRACE_INV) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN (hsub
   `!h. h IN gl2_nonsplit_torus f dl
        ==> ring_sum k sb
             (\t. (e':(((B^2->bool)->A)->bool)->B^2^2->A) t h) =
            ring_sum k (ring_lines f)
             (\x:B^2->bool.
                if IMAGE (ring_matrix_vector_mul (f:B ring) h) x = x
                then ring_1 k else ring_0 (k:A ring)) /\
            ring_sum k sb (\t. e' t (group_inv (hg:(B^2^2)group) h)) =
            ring_sum k (ring_lines f)
             (\x:B^2->bool.
                if IMAGE (ring_matrix_vector_mul f h) x = x
                then ring_1 k else ring_0 k)`)
  (LABEL_TAC "phs") THENL
   [X_GEN_TAC `h:B^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "fsum" (MP_TAC o SPEC `h:B^2^2`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "psi" MATCH_MP_TAC THEN USE_THEN "csub" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fsum" (MP_TAC o SPEC hinv) THEN
      ANTS_TAC THENL
       [USE_THEN "cinv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "psi" (MP_TAC o SPEC hinv) THEN
      ANTS_TAC THENL
       [USE_THEN "csub" MATCH_MP_TAC THEN USE_THEN "cinv" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      MATCH_MP_TAC GL2_FIXED_LINES_INV THEN USE_THEN "csub" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "esum" (K ALL_TAC) THEN REMOVE_THEN "fsum" (K ALL_TAC) THEN
  let linj = prove
   (`!(k:A ring) m n.
        ring_char k = 0 /\ ring_of_num k m = ring_of_num k n ==> m = n`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ; CONG_MOD_0]) in
  let zv1_tac =
    USE_THEN "zv" (MP_TAC o SPEC `ring_1 f:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
    USE_THEN "hid2" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[] in
  SUBGOAL_THEN `CARD(sa:(C->bool)->bool) = CARD(bs:C->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC linj THEN EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS (hsub
     `ring_sum k sa
       (\t:C->bool. (e:(C->bool)->B^2^2->A) t
                      (group_id (hg:(B^2^2)group))):A`) THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS `ring_sum k sa (\t:C->bool. ring_1 k):A` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:C->bool` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN USE_THEN "eid" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ASM_SIMP_TAC[RING_SUM_CONST; RING_1; RING_MUL_RID; RING_OF_NUM]];
      USE_THEN "chs" (fun th ->
        REWRITE_TAC[CONJUNCT1(MATCH_MP th (ASSUME idin))]) THEN
      zv1_tac];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(sb:(((B^2->bool)->A)->bool)->bool) = CARD(bs:C->bool) + 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC linj THEN EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS (hsub
     `ring_sum k sb
       (\t. (e':(((B^2->bool)->A)->bool)->B^2^2->A) t
              (group_id (hg:(B^2^2)group))):A`) THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `ring_sum k sb (\t:((B^2->bool)->A)->bool. ring_1 k):A` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN
        X_GEN_TAC `t:((B^2->bool)->A)->bool` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN USE_THEN "fid" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ASM_SIMP_TAC[RING_SUM_CONST; RING_1; RING_MUL_RID; RING_OF_NUM]];
      USE_THEN "phs" (fun th ->
        REWRITE_TAC[CONJUNCT1(MATCH_MP th (ASSUME idin))]) THEN
      zv1_tac];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(bs:C->bool) * (CARD bs + 2) = 0)`
  (LABEL_TAC "cn0") THENL
   [USE_THEN "ccard" (SUBST1_TAC o SYM) THEN
    USE_THEN "cfin" (fun th -> SIMP_TAC[CARD_EQ_0; th]) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC hidt THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  let chic = `module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) c)`
  and psic =
   `ring_sum k (ring_lines f)
     (\x:B^2->bool. if IMAGE (ring_matrix_vector_mul (f:B ring) c) x = x
                    then ring_1 k else ring_0 (k:A ring))` in
  let mulk a b = mk_comb(mk_comb(`ring_mul (k:A ring)`,a),b)
  and lamc t = mk_abs(`c:B^2^2`,t) in
  let count_tac s1 s2 e1 e2 fb mtm slab lab =
    MP_TAC(ISPECL [`k:A ring`; htm; s1; s2; e1; e2]
      GROUP_CHARACTER_FAMILIES_SUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(fun th ->
      let ftm = rand(lhs(concl th))
      and ntm = rand(lhand(rhs(concl th)))
      and cntm = rand(rand(rhs(concl th))) in
      MP_TAC(ISPECL
       [`k:A ring`; `gl2_nonsplit_torus (f:B ring) dl`; ftm; fb; ntm; mtm;
        cntm] lcnt) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "cn0" ACCEPT_TAC;
          X_GEN_TAC `h:B^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          USE_THEN "chs" (fun c -> REWRITE_TAC[MATCH_MP c (ASSUME hin)]) THEN
          USE_THEN "phs" (fun c -> REWRITE_TAC[MATCH_MP c (ASSUME hin)]);
          ACCEPT_TAC th;
          USE_THEN slab ACCEPT_TAC];
        DISCH_THEN(LABEL_TAC lab)]) in
  count_tac `sa:(C->bool)->bool` `sa:(C->bool)->bool`
    `e:(C->bool)->B^2^2->A` `e:(C->bool)->B^2^2->A`
    (lamc(mulk chic chic)) `CARD(bs:C->bool)` "s1" "nww" THEN
  count_tac `sa:(C->bool)->bool` `sb:(((B^2->bool)->A)->bool)->bool`
    `e:(C->bool)->B^2^2->A` `e':(((B^2->bool)->A)->bool)->B^2^2->A`
    (lamc(mulk chic psic)) `CARD(bs:C->bool)` "s2" "nwp" THEN
  count_tac `sb:(((B^2->bool)->A)->bool)->bool`
    `sb:(((B^2->bool)->A)->bool)->bool`
    `e':(((B^2->bool)->A)->bool)->B^2^2->A`
    `e':(((B^2->bool)->A)->bool)->B^2^2->A`
    (lamc(mulk psic psic)) `CARD(bs:C->bool) + 2` "s3" "npp" THEN
  MP_TAC(ISPECL
   [`sa:(C->bool)->bool`; `sb:(((B^2->bool)->A)->bool)->bool`;
    `\(t1:C->bool) (t2:C->bool).
        !h. h IN gl2_nonsplit_torus (f:B ring) dl
            ==> (e:(C->bool)->B^2^2->A) t1 h = e t2 h`;
    `\(t1:((B^2->bool)->A)->bool) (t2:((B^2->bool)->A)->bool).
        !h. h IN gl2_nonsplit_torus (f:B ring) dl
            ==> (e':(((B^2->bool)->A)->bool)->B^2^2->A) t1 h = e' t2 h`;
    `\(t:C->bool) (t':((B^2->bool)->A)->bool).
        !h. h IN gl2_nonsplit_torus (f:B ring) dl
            ==> (e:(C->bool)->B^2^2->A) t h =
                (e':(((B^2->bool)->A)->bool)->B^2^2->A) t' h`]
   CARD_PAIRS_MATCHING) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:(C->bool)->((B^2->bool)->A)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "m1") (CONJUNCTS_THEN2 (LABEL_TAC "m2")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "m4"))))) THEN
  SUBGOAL_THEN
   `IMAGE (m:(C->bool)->((B^2->bool)->A)->bool) sa SUBSET sb`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "m1" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sb DIFF IMAGE (m:(C->bool)->((B^2->bool)->A)->bool) sa) HAS_SIZE 2`
  MP_TAC THENL
   [ASM_SIMP_TAC[HAS_SIZE; FINITE_DIFF; CARD_DIFF] THEN
    MP_TAC(ISPECL
     [`m:(C->bool)->((B^2->bool)->A)->bool`; `sa:(C->bool)->bool`]
     CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[ADD_SUB2];
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:((B^2->bool)->A)->bool`
   (X_CHOOSE_THEN `tb:((B^2->bool)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "diff")))) THEN
  SUBGOAL_THEN
   `(ta:((B^2->bool)->A)->bool) IN sb /\ tb IN sb /\
    IMAGE (m:(C->bool)->((B^2->bool)->A)->bool) sa UNION {ta,tb} = sb /\
    DISJOINT (IMAGE m sa) {ta,tb}`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (m:(C->bool)->((B^2->bool)->A)->bool) sa SUBSET sb` THEN
    USE_THEN "diff" MP_TAC THEN
    SPEC_TAC(`IMAGE (m:(C->bool)->((B^2->bool)->A)->bool) sa`,
             `u:(((B^2->bool)->A)->bool)->bool`) THEN
    SET_TAC[];
    ALL_TAC] THEN
  let tatm = `ta:((B^2->bool)->A)->bool`
  and tbtm = `tb:((B^2->bool)->A)->bool`
  and e'tm = `e':(((B^2->bool)->A)->bool)->B^2^2->A` in
  let lamt = `\t:((B^2->bool)->A)->bool.
                (e':(((B^2->bool)->A)->bool)->B^2^2->A) t (h:B^2^2)` in
  SUBGOAL_THEN
   `!h. h IN gl2_nonsplit_torus f dl
        ==> ring_sum k (ring_lines f)
             (\x:B^2->bool.
                if IMAGE (ring_matrix_vector_mul (f:B ring) h) x = x
                then ring_1 k else ring_0 (k:A ring)) =
            ring_add k
             (module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) h))
             (ring_add k
               ((e':(((B^2->bool)->A)->bool)->B^2^2->A) ta h) (e' tb h))`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `h:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "phs" (fun th ->
      REWRITE_TAC[GSYM(CONJUNCT1(MATCH_MP th (ASSUME hin)))]) THEN
    USE_THEN "chs" (fun th ->
      REWRITE_TAC[GSYM(CONJUNCT1(MATCH_MP th (ASSUME hin)))]) THEN
    SUBGOAL_THEN
     `ring_sum k sb
       (\t. (e':(((B^2->bool)->A)->bool)->B^2^2->A) t (h:B^2^2)):A =
      ring_sum k
       (IMAGE (m:(C->bool)->((B^2->bool)->A)->bool) sa UNION {ta,tb})
       (\t. e' t h)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; lamt;
      `IMAGE (m:(C->bool)->((B^2->bool)->A)->bool) sa`;
      `{ta:((B^2->bool)->A)->bool,tb}`] RING_SUM_UNION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INSERT; FINITE_EMPTY];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `m:(C->bool)->((B^2->bool)->A)->bool`; lamt;
        `sa:(C->bool)->bool`] RING_SUM_IMAGE) THEN
      ANTS_TAC THENL [USE_THEN "m2" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:C->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "m1" (fun th ->
        MATCH_MP_TAC(CONJUNCT2(MATCH_MP th
          (ASSUME `(t:C->bool) IN sa`)))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; lamt; tatm; tbtm] RING_SUM_2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THEN USE_THEN "fa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!h. h IN gl2_nonsplit_torus (f:B ring) dl
          ==> (e':(((B^2->bool)->A)->bool)->B^2^2->A) ta h = e' tb h)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "m4" (MP_TAC o SPECL [tatm; tbtm]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN gl2_nonsplit_torus f dl
        ==> module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) c) IN
            ring_carrier k`
  (LABEL_TAC "tcc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_TRACE THEN
    EXISTS_TAC `bs:C->bool` THEN
    UNDISCH_TAC
     `group_module k (general_linear_group f) (M:C group#(A->C->C))
                   (act:B^2^2->C->C)` THEN
    REWRITE_TAC[group_module] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "csub" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  let onetm = `\h:B^2^2. ring_1 (k:A ring)`
  and ctm = `gl2_nonsplit_torus (f:B ring) dl`
  and sumk = `ring_sum (k:A ring):(B^2^2->bool)->(B^2^2->A)->A`
  and chil = `\c:B^2^2. module_trace k (M:C group#(A->C->C))
                          ((act:B^2^2->C->C) c)`
  and tal = `\h:B^2^2. ring_mul k
              ((e':(((B^2->bool)->A)->bool)->B^2^2->A) ta h) (ring_1 k)`
  and tbl = `\h:B^2^2. ring_mul k
              ((e':(((B^2->bool)->A)->bool)->B^2^2->A) tb h) (ring_1 k)`
  and tabl =
   `\h:B^2^2. ring_add k
      (ring_mul k ((e':(((B^2->bool)->A)->bool)->B^2^2->A) ta h) (ring_1 k))
      (ring_mul k (e' tb h) (ring_1 k))` in
  let sm t = mk_comb(mk_comb(sumk,ctm),t)
  and addk a b = mk_comb(mk_comb(`ring_add (k:A ring)`,a),b)
  and tain = `(ta:((B^2->bool)->A)->bool) IN sb`
  and tbin = `(tb:((B^2->bool)->A)->bool) IN sb` in
  let mem_tac =
    CONJ_TAC THENL [USE_THEN "cfin" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `h:B^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY(USE_THEN "tcc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC RING_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_1] THEN
    USE_THEN "fa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] in
  MAP_EVERY (fun tt ->
    MP_TAC(ISPECL [`k:A ring`; htm; mk_comb(e'tm,tt); onetm]
      GROUP_CHARACTER_SUM_ORTHOGONAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_1; RING_MUL_LID];
      ASM_REWRITE_TAC[] THEN DISCH_TAC]) [tatm; tbtm] THEN
  SUBGOAL_THEN
   (mk_eq(sm (mk_abs(`c:B^2^2`,psic)),
          addk (sm chil) (addk (sm tal) (sm tbl))))
  (LABEL_TAC "sk") THENL
   [TRANS_TAC EQ_TRANS
     (sm `\h:B^2^2. ring_add k
            (module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) h))
            (ring_add k
              (ring_mul k
                ((e':(((B^2->bool)->A)->bool)->B^2^2->A) ta h) (ring_1 k))
              (ring_mul k (e' tb h) (ring_1 k)))`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `h:B^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "key" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME hin)]) THEN
      USE_THEN "fa" (fun th -> SIMP_TAC[RING_MUL_RID;
        MATCH_MP th (CONJ (ASSUME tain) (ASSUME hin));
        MATCH_MP th (CONJ (ASSUME tbin) (ASSUME hin))]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; chil; tabl; ctm] RING_SUM_ADD) THEN
    ANTS_TAC THENL [mem_tac; REWRITE_TAC[]] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; tal; tbl; ctm] RING_SUM_ADD) THEN
    ANTS_TAC THENL [mem_tac; REWRITE_TAC[]] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!h. h IN gl2_nonsplit_torus (f:B ring) dl
          ==> (e':(((B^2->bool)->A)->bool)->B^2^2->A) ta h = ring_1 k) /\
    ~(!h. h IN gl2_nonsplit_torus (f:B ring) dl
          ==> (e':(((B^2->bool)->A)->bool)->B^2^2->A) tb h = ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "s5" MP_TAC THEN USE_THEN "sk" SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `!h. h IN gl2_nonsplit_torus (f:B ring) dl
          ==> (e':(((B^2->bool)->A)->bool)->B^2^2->A) ta h = ring_1 k` THEN
    ASM_CASES_TAC
     `!h. h IN gl2_nonsplit_torus (f:B ring) dl
          ==> (e':(((B^2->bool)->A)->bool)->B^2^2->A) tb h = ring_1 k` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_0; GSYM RING_OF_NUM_ADD; RING_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[CONG_MOD_0] THEN USE_THEN "cn0" MP_TAC THEN
    SPEC_TAC(`CARD(bs:C->bool) * (CARD bs + 2)`,`n:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [mk_comb(e'tm,tatm); mk_comb(e'tm,tbtm)] THEN
  USE_THEN "hmul" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "hid1" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:B^2^2` THEN DISCH_TAC THEN CONJ_TAC THEN
    USE_THEN "fa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c:B^2^2`; `c':B^2^2`] THEN STRIP_TAC THEN
    CONJ_TAC THEN USE_THEN "fmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "fid" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "fid" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "key" ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE TORUS LEMMA. Let k be algebraically closed of characteristic 0, f a   *)
(* finite field of odd order q, dl a non-square of f, and W a simple module  *)
(* of GL2(f) over k of dimension q - 1 on which the scalar matrices act      *)
(* trivially and which has no vector fixed by all (1 t; 0 1). Then there is  *)
(* a character theta of the non-split torus, trivial on the scalars, with    *)
(* theta^2 <> 1, such that the trace of c = (a, dl b; b, a), b <> 0, on W    *)
(* is -(theta(c) + 1/theta(c)).                                              *)
(* ========================================================================= *)

let GL2_NONSPLIT_TORUS_CHARACTER = prove
 (`!(k:A ring) (f:B ring) dl (M:C group#(A->C->C)) act (bs:C->bool).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        irreducible_group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        CARD bs + 1 = CARD(ring_carrier f) /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M))
        ==> ?theta.
              (!c. c IN gl2_nonsplit_torus f dl
                   ==> theta c IN ring_carrier k) /\
              (!c c'. c IN gl2_nonsplit_torus f dl /\
                      c' IN gl2_nonsplit_torus f dl
                      ==> theta(ring_matrix_mul f c c') =
                          ring_mul k (theta c) (theta c')) /\
              (!z. z IN ring_carrier f /\ ~(z = ring_0 f)
                   ==> theta(ring_mat2 z (ring_0 f) (ring_0 f) z) =
                       ring_1 k) /\
              (?c. c IN gl2_nonsplit_torus f dl /\
                   ~(ring_mul k (theta c) (theta c) = ring_1 k)) /\
              (!a b. a IN ring_carrier f /\ b IN ring_carrier f /\
                     ~(b = ring_0 f)
                     ==> module_trace k M
                           (act (ring_mat2 a (ring_mul f dl b) b a)) =
                         ring_neg k
                          (ring_add k
                            (theta (ring_mat2 a (ring_mul f dl b) b a))
                            (ring_inv k
                              (theta (ring_mat2 a (ring_mul f dl b) b a)))))`,
  let lcan = prove
   (`!(r:A ring) x y z.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        z IN ring_carrier r /\ ring_add r x y = ring_add r x z
        ==> y = z`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lxy = prove
   (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r x y = ring_1 r /\ ring_mul r x x = ring_1 r
        ==> y = x`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lneg = prove
   (`!(r:A ring) x s.
        x IN ring_carrier r /\ s IN ring_carrier r /\
        ring_0 r = ring_add r x s
        ==> x = ring_neg r s`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lone = prove
   (`!(f:A ring) x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(ring_add f (ring_1 f) (ring_1 f) = ring_0 f) /\
        ring_add f (ring_1 f) (ring_1 f) = ring_add f x y /\
        ring_add f (ring_1 f) (ring_1 f) =
        ring_add f (ring_mul f x x) (ring_mul f y y)
        ==> x = ring_1 f /\ y = ring_1 f`,
    gl2tm_field2_tac)
  and linv = prove
   (`!(f:A ring) x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_mul f x y = ring_1 f
        ==> y = ring_inv f x`,
    FIELD_TAC) in
  let lzz = prove
   (`!(f:A ring) z.
        z IN ring_carrier f
        ==> ring_matrix_mul f (ring_mat2 z (ring_0 f) (ring_0 f) z)
                              (ring_mat2 z (ring_0 f) (ring_0 f) z) =
            ring_mat2 (ring_mul f z z) (ring_0 f) (ring_0 f)
                      (ring_mul f z z)`,
    REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC)
  and lnz = prove
   (`!(f:A ring) z.
        field f /\ z IN ring_carrier f /\ ~(z = ring_0 f)
        ==> ~(ring_mul f z z = ring_0 f)`,
    FIELD_TAC)
  and l2 = prove
   (`!r:A ring. ring_of_num r 2 = ring_add r (ring_1 r) (ring_1 r)`,
    REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD; RING_OF_NUM_1]) in
  let htm = `subgroup_generated (general_linear_group (f:B ring))
               (gl2_nonsplit_torus f dl):(B^2^2)group`
  and hin = `(h:B^2^2) IN gl2_nonsplit_torus (f:B ring) dl`
  and nrm = [CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2 GENERAL_LINEAR_GROUP] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN MP_TAC(MATCH_MP GL2_CUSPIDAL_TORUS_VALUES th) THEN
    MP_TAC(MATCH_MP GL2_CUSPIDAL_TORUS_MISSING th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `tha:B^2^2->A` (X_CHOOSE_THEN `thb:B^2^2->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "ida") (CONJUNCTS_THEN2 (LABEL_TAC "idb")
   (CONJUNCTS_THEN2 (LABEL_TAC "ne") (CONJUNCTS_THEN2 (LABEL_TAC "nta")
   (CONJUNCTS_THEN2 (LABEL_TAC "ntb") (LABEL_TAC "key")))))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cfin")
   (CONJUNCTS_THEN2 (LABEL_TAC "ccard") (CONJUNCTS_THEN2 (LABEL_TAC "zv")
   (CONJUNCTS_THEN2 (LABEL_TAC "ev") (K ALL_TAC))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "centre")
     (K ALL_TAC))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:B^2^2->C->C)`
  ASSUME_TAC THENL [ASM_SMT_TAC[irreducible_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_add k (ring_1 k) (ring_1 k):A = ring_0 k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_CHAR_NE_2 THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN gl2_nonsplit_torus (f:B ring) dl
         ==> (tha:B^2^2->A) c IN ring_carrier k) /\
    (!c. c IN gl2_nonsplit_torus (f:B ring) dl
         ==> (thb:B^2^2->A) c IN ring_carrier k) /\
    (!c c'. c IN gl2_nonsplit_torus (f:B ring) dl /\
            c' IN gl2_nonsplit_torus f dl
            ==> (tha:B^2^2->A)(ring_matrix_mul f c c') =
                ring_mul k (tha c) (tha c')) /\
    (!c c'. c IN gl2_nonsplit_torus (f:B ring) dl /\
            c' IN gl2_nonsplit_torus f dl
            ==> (thb:B^2^2->A)(ring_matrix_mul f c c') =
                ring_mul k (thb c) (thb c'))`
  (CONJUNCTS_THEN2 (LABEL_TAC "cara") (CONJUNCTS_THEN2 (LABEL_TAC "carb")
    (CONJUNCTS_THEN2 (LABEL_TAC "mula") (LABEL_TAC "mulb")))) THENL
   [USE_THEN "car" (fun c -> USE_THEN "mul" (fun m -> MESON_TAC[c; m]));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `dl:B`] GL2_NONSPLIT_TORUS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hcar")
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!c. c IN gl2_nonsplit_torus f dl
        ==> c IN group_carrier(general_linear_group (f:B ring))`
  (LABEL_TAC "csub") THENL
   [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC htm GROUP_INV) THEN ASM_REWRITE_TAC nrm THEN
  DISCH_THEN(LABEL_TAC "cinv") THEN
  MP_TAC(ISPEC htm GROUP_MUL_RINV) THEN ASM_REWRITE_TAC nrm THEN
  DISCH_THEN(LABEL_TAC "rinv") THEN
  MP_TAC(ISPEC htm GROUP_ID) THEN ASM_REWRITE_TAC nrm THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. c IN gl2_nonsplit_torus f dl
        ==> module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) c) IN
            ring_carrier k`
  (LABEL_TAC "tcc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_TRACE THEN
    EXISTS_TAC `bs:C->bool` THEN
    UNDISCH_TAC
     `group_module k (general_linear_group f) (M:C group#(A->C->C))
                   (act:B^2^2->C->C)` THEN
    REWRITE_TAC[group_module] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "csub" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k (CARD(bs:C->bool) * (CARD bs + 2)):A = ring_0 k)`
  (LABEL_TAC "cn0k") THENL
   [MP_TAC(ASSUME `ring_char(k:A ring) = 0`) THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ccard" (SUBST1_TAC o SYM) THEN
    USE_THEN "cfin" (fun th -> SIMP_TAC[CARD_EQ_0; th]) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `ring_matrix_1 (f:B ring):B^2^2` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h. h IN gl2_nonsplit_torus (f:B ring) dl
         ==> ring_mul k ((tha:B^2^2->A) h) (tha (ring_matrix_inv f h)) =
             ring_1 k) /\
    (!h. h IN gl2_nonsplit_torus (f:B ring) dl
         ==> ring_mul k ((thb:B^2^2->A) h) (thb (ring_matrix_inv f h)) =
             ring_1 k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "tia") (LABEL_TAC "tib")) THENL
   [CONJ_TAC THEN X_GEN_TAC `h:B^2^2` THEN DISCH_TAC THENL
     [USE_THEN "mula" (MP_TAC o SPECL
       [`h:B^2^2`; `ring_matrix_inv (f:B ring) (h:B^2^2):B^2^2`]);
      USE_THEN "mulb" (MP_TAC o SPECL
       [`h:B^2^2`; `ring_matrix_inv (f:B ring) (h:B^2^2):B^2^2`])] THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN USE_THEN "cinv" MATCH_MP_TAC THEN
       FIRST_ASSUM ACCEPT_TAC;
       DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    USE_THEN "rinv" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME hin)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  let scal t = mk_comb(mk_comb(mk_comb(mk_comb
        (`ring_mat2:B->B->B->B->B^2^2`,t),`ring_0 (f:B ring)`),
        `ring_0 (f:B ring)`),t) in
  let zi = scal `z:B` and wi = scal `w:B`
  and zzi = scal `ring_mul (f:B ring) z z`
  and tin t = mk_comb(mk_comb(`(IN):B^2^2->(B^2^2->bool)->bool`,t),
                      `gl2_nonsplit_torus (f:B ring) dl`)
  and ap g t = mk_comb(g,t) in
  let tha = `tha:B^2^2->A` and thb = `thb:B^2^2->A` in
  SUBGOAL_THEN
   (list_mk_forall([`w:B`],
     mk_imp(list_mk_conj
             [`(w:B) IN ring_carrier f`; `~(w:B = ring_0 f)`; tin wi],
            mk_eq(`ring_add k (ring_1 k) (ring_1 k):A`,
                  mk_comb(mk_comb(`ring_add (k:A ring)`,ap tha wi),
                          ap thb wi)))))
  (LABEL_TAC "two") THENL
   [X_GEN_TAC `w:B` THEN STRIP_TAC THEN MATCH_MP_TAC lcan THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `ring_of_num k (CARD(bs:C->bool)):A`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_OF_NUM];
      SIMP_TAC[RING_ADD; RING_1];
      MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
       [USE_THEN "cara" MATCH_MP_TAC; USE_THEN "carb" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM l2; GSYM RING_OF_NUM_ADD] THEN
      USE_THEN "zv" (MP_TAC o SPEC `w:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
      USE_THEN "key" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_forall([`z:B`],
     mk_imp(`(z:B) IN ring_carrier f /\ ~(z = ring_0 f)`,
            mk_conj(mk_eq(ap tha zi,`ring_1 (k:A ring)`),
                    mk_eq(ap thb zi,`ring_1 (k:A ring)`)))))
  (LABEL_TAC "sc") THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN (tin zi) ASSUME_TAC THENL
     [MATCH_MP_TAC GL2_NONSPLIT_TORUS_SCALAR THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:B ring`; `z:B`] lnz) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN (tin zzi) ASSUME_TAC THENL
     [MATCH_MP_TAC GL2_NONSPLIT_TORUS_SCALAR THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:B ring`; `z:B`] lzz) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; ap tha zi; ap thb zi] lone) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cara" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "carb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "two" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "mula" (MP_TAC o SPECL [zi; zi]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
        USE_THEN "mulb" (MP_TAC o SPECL [zi; zi]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
        USE_THEN "two" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  let chih = `module_trace k (M:C group#(A->C->C)) ((act:B^2^2->C->C) h)`
  and psih =
   `ring_sum k (ring_lines f)
     (\x:B^2->bool. if IMAGE (ring_matrix_vector_mul (f:B ring) h) x = x
                    then ring_1 k else ring_0 (k:A ring))`
  and hi = `ring_matrix_inv (f:B ring) (h:B^2^2):B^2^2` in
  SUBGOAL_THEN
   `!h. h IN gl2_nonsplit_torus (f:B ring) dl
        ==> ring_add k ((tha:B^2^2->A) h) ((thb:B^2^2->A) h) =
            ring_add k (tha (ring_matrix_inv f h))
                       (thb (ring_matrix_inv f h))`
  (LABEL_TAC "symm") THENL
   [X_GEN_TAC `h:B^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN (tin hi) ASSUME_TAC THENL
     [USE_THEN "cinv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC lcan THEN MAP_EVERY EXISTS_TAC [`k:A ring`; chih] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "tcc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
       [USE_THEN "cara" MATCH_MP_TAC; USE_THEN "carb" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
       [USE_THEN "cara" MATCH_MP_TAC; USE_THEN "carb" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      TRANS_TAC EQ_TRANS psih THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "key" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "key" (MP_TAC o SPEC hi) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MP_TAC(ISPECL
         [`k:A ring`; `f:B ring`; `dl:B`; `M:C group#(A->C->C)`;
          `act:B^2^2->C->C`; `bs:C->bool`; `h:B^2^2`]
         GL2_NONSPLIT_TORUS_TRACE_INV) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; REWRITE_TAC nrm THEN DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `h:B^2^2`]
          GL2_FIXED_LINES_INV) THEN
        ANTS_TAC THENL
         [USE_THEN "csub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC nrm THEN DISCH_THEN SUBST1_TAC] THEN
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN gl2_nonsplit_torus (f:B ring) dl
        ==> (thb:B^2^2->A) h = (tha:B^2^2->A) (ring_matrix_inv f h)`
  (LABEL_TAC "inv") THENL
   [MP_TAC(ISPECL [`k:A ring`; htm; tha; thb]
      GROUP_CHARACTER_PAIR_INVERSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC nrm; ASM_REWRITE_TAC nrm] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "qa") (LABEL_TAC "qb"))) THEN
    SUBGOAL_THEN
     `(!c. c IN gl2_nonsplit_torus (f:B ring) dl
           ==> ring_mul k ((tha:B^2^2->A) c) (tha c) = ring_1 k) /\
      (!c. c IN gl2_nonsplit_torus (f:B ring) dl
           ==> ring_mul k ((thb:B^2^2->A) c) (thb c) = ring_1 k)`
    (CONJUNCTS_THEN2 (LABEL_TAC "sqa") (LABEL_TAC "sqb")) THENL
     [CONJ_TAC THEN X_GEN_TAC `h:B^2^2` THEN DISCH_TAC THENL
       [USE_THEN "tia" (fun th -> MP_TAC(MATCH_MP th (ASSUME hin))) THEN
        USE_THEN "qa" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME hin)]);
        USE_THEN "tib" (fun th -> MP_TAC(MATCH_MP th (ASSUME hin))) THEN
        USE_THEN "qb" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME hin)])];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `dl:B`; thb]
      GL2_NONSPLIT_TORUS_QUADRATIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "sc" (fun th -> MESON_TAC[th]);
        USE_THEN "ntb" MP_TAC THEN MESON_TAC[]];
      DISCH_THEN(LABEL_TAC "vb")] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `dl:B`; tha]
      GL2_NONSPLIT_TORUS_QUADRATIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "sc" (fun th -> MESON_TAC[th]);
        USE_THEN "nta" MP_TAC THEN MESON_TAC[]];
      DISCH_THEN(LABEL_TAC "va")] THEN
    REMOVE_THEN "ne" MP_TAC THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "va" (MP_TAC o SPECL [`a:B`; `b:B`]) THEN
    REMOVE_THEN "vb" (MP_TAC o SPECL [`a:B`; `b:B`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  let ctm = `ring_mat2 a (ring_mul (f:B ring) dl b) b a` in
  EXISTS_TAC tha THEN REPEAT CONJ_TAC THENL
   [USE_THEN "cara" ACCEPT_TAC;
    USE_THEN "mula" ACCEPT_TAC;
    USE_THEN "sc" (fun th -> MESON_TAC[th]);
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
    PURE_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> (a ==> b)`] THEN
    DISCH_THEN(LABEL_TAC "sq1") THEN
    REMOVE_THEN "ne" MP_TAC THEN REWRITE_TAC[] THEN
    X_GEN_TAC `h:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "inv" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME hin)]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC lxy THEN EXISTS_TAC `k:A ring` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "cara" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cara" MATCH_MP_TAC THEN USE_THEN "cinv" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "tia" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "sq1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN (tin ctm) ASSUME_TAC THENL
     [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
      MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_eq(mk_comb(`ring_inv (k:A ring)`,ap tha ctm),ap thb ctm))
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      USE_THEN "inv" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME (tin ctm))]) THEN
      MATCH_MP_TAC linv THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cara" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cara" MATCH_MP_TAC THEN USE_THEN "cinv" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "tia" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC lneg THEN REPEAT CONJ_TAC THENL
     [USE_THEN "tcc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
       [USE_THEN "cara" MATCH_MP_TAC; USE_THEN "carb" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ev" (MP_TAC o SPECL [`a:B`; `b:B`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "key" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := gl2_torus_modules_saved_interface;;
type_invention_error := gl2_torus_modules_saved_invention;;
