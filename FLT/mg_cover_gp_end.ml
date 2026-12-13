(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS OVER AN ALGEBRAIC CLOSURE OF *)
(* Q: THE CLASSES KILLED BY p WHOSE FIELD IS LITTLE RAMIFIED AT p.           *)
(*                                                                           *)
(* Setting: k an algebraic closure of Q (qbar_setting), (v,mm) a place of k  *)
(* over a prime p <> 2, a covering with two components of a function field  *)
(* l over k at v (FLT/mg_cover_defs.ml) whose residue curve has genus        *)
(* 0, with a coordinate datum (t,ys,ts) and the group K0 of the good classes *)
(* with trivial specialization (FLT/mg_cover_k0.ml). The decomposition       *)
(* group D of the place acts on l by automorphisms gal g over g that fix the *)
(* coordinate functions and map the fibres of the datum into themselves; the *)
(* elements of the inertia group I keep the integers of the first chart and  *)
(* their residues. I1 is the group of the elements of I that fix the p-th    *)
(* roots of 1, G_f the group of the local layer f (FLT/mg_loc_defs.ml).      *)
(*                                                                           *)
(* THE MAIN THEOREM, CURVE_COVER_GP_END. Let x be a class of Pic0 l killed   *)
(* by p, and u i (i < n) units of v fixed by I1 with p-th roots b i, such    *)
(* that every element of I that fixes the p-th roots of 1 and the b i fixes  *)
(* x. Suppose that the Kummer map of K0 is onto over every layer: for every  *)
(* f >= 1 such that G_f fixes the classes of K0 killed by p, every system io *)
(* of coordinates of these classes in the p-th roots of 1 and all bt j       *)
(* (j < t) whose p-th powers are units of the layer there is w in K0 with    *)
(* p w fixed by G_f and io_j (g w - w) = g (bt j) / bt j on G_f. THEN x - y  *)
(* is a good class for a class y that I fixes.                               *)
(*                                                                           *)
(* The proof. For s in I the class c(s) = s x - x lies in K0 and is killed   *)
(* by p (CURVE_COVER_K0_AUTOMORPHISM_ROOT). I1 fixes these classes           *)
(* (CURVE_COVER_K0_TORSION_FIXED), so c is a homomorphism on I1, and with    *)
(* coordinates io (there are p^t such classes: CURVE_COVER_K0_TORSION_CARD)  *)
(* the io_j o c are characters of I1 with values in the p-th roots of 1,     *)
(* trivial on the common kernel of the characters s |-> s (b i) / b i: so    *)
(* each is a product of powers of these (GROUP_CHARACTER_SPAN), io_j (c s) = *)
(* s (bt j) / bt j with bt j a product of powers of the b i. A layer f fixes *)
(* the classes of K0 killed by p and the u i (LOCAL_LAYER_INERTIA_FIXED_     *)
(* FINITE on their coordinates), and the hypothesis gives w. Then y = x - w  *)
(* is fixed by I1. The orbit of y under I has fewer than p elements (I / I1  *)
(* embeds into the automorphisms of the p-th roots of 1) and s y - y lies in *)
(* K0 for s in I, so a multiple of the sum of the orbit is fixed by I and    *)
(* differs from y by a class of K0 (GROUP_ACTION_AVERAGE_PRIME).             *)
(*                                                                           *)
(* SECTIONS: GENERAL LEMMAS;                                                 *)
(* 1 the prime p and lam = z - 1; 2 the groups of the place;                 *)
(* 3 the action on the classes; 4 the classes of K0 killed by p; 5 the end.  *)
(*                                                                           *)
(* The needs lines are read as in fresh loads of the first and of the last   *)
(* of them (the comment at the lines). The text is priority-robust (num on   *)
(* top, then real, then int); the interface and type_invention_error are     *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_cover_gp_end_saved_tie = !type_invention_error;;
(* The needs lines. The first is read as in a fresh load of that file. The   *)
(* last brings FLT/mg_cover_div.ml; the four lines before it name the        *)
(* first files that a fresh load of it reads beyond the first line, and the  *)
(* call puts the files after them into the numeral priorities of that load   *)
(* (num on top).                                                             *)
type_invention_error := false;;
needs "FLT/mg_loc_field.ml";;
type_invention_error := false;;
needs "FLT/riemannsurface.ml";;
type_invention_error := false;;
needs "FLT/complexresidues.ml";;
type_invention_error := false;;
needs "FLT/laurentfield.ml";;
type_invention_error := false;;
needs "FLT/curverestrict.ml";;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_cover_div.ml";;
type_invention_error := true;;

let mg_cover_gp_end_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas (none of them uses a covering).                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In an integral domain every p-th root of 1, p prime, is a power of any    *)
(* p-th root of 1 other than 1.                                              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_DOMAIN_PRIME_ROOT_OF_UNITY_POWER = prove
 (`!(k:A ring) p z w.
        integral_domain k /\ prime p /\
        z IN ring_carrier k /\ ~(z = ring_1 k) /\
        ring_pow k z p = ring_1 k /\
        w IN ring_carrier k /\ ring_pow k w p = ring_1 k
        ==> ?a. a < p /\ w = ring_pow k z a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `w:A`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In a field an n-th root of 1 (n <> 0) that is idempotent is 1.            *)
(* ------------------------------------------------------------------------- *)

let FIELD_ROOT_OF_UNITY_IDEMPOTENT = prove
 (`!(f:A ring) n e.
        field f /\ ~(n = 0) /\ e IN ring_carrier f /\
        ring_pow f e n = ring_1 f /\ ring_mul f e e = e
        ==> e = ring_1 f`,
  let idem = prove
   (`!(f:A ring) e.
        field f /\ e IN ring_carrier f /\ ~(e = ring_0 f) /\
        ring_mul f e e = e
        ==> e = ring_1 f`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC idem THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ring_pow f (ring_0 f:A) n = ring_1 f` THEN
  ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* A character of a group G with values in the n-th roots of 1 of a field    *)
(* (n <> 0): a map psi of G into the field with psi (g g') = psi g * psi g'  *)
(* and (psi g)^n = 1. It maps the neutral element to 1 and powers to powers. *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_POW = prove
 (`!(k:A ring) n (G:X group) psi.
        field k /\ ~(n = 0) /\
        (!g. g IN group_carrier G
             ==> psi g IN ring_carrier k /\
                 ring_pow k (psi g) n = ring_1 k) /\
        (!g g'. g IN group_carrier G /\ g' IN group_carrier G
                ==> psi (group_mul G g g') = ring_mul k (psi g) (psi g'))
        ==> psi (group_id G) = ring_1 k /\
            !g m. g IN group_carrier G
                  ==> psi (group_pow G g m) = ring_pow k (psi g) m`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk n0 pc pm" THEN
  SUBGOAL_THEN `(psi:X->A) (group_id G) = ring_1 k` (LABEL_TAC "p1") THENL
   [MATCH_MP_TAC FIELD_ROOT_OF_UNITY_IDEMPOTENT THEN EXISTS_TAC `n:num` THEN
    USE_THEN "pc" (MP_TAC o SPEC `group_id G:X`) THEN
    USE_THEN "pm" (MP_TAC o SPECL [`group_id G:X`; `group_id G:X`]) THEN
    SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN
    DISCH_THEN(LABEL_TAC "ee" o SYM) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ek") (LABEL_TAC "en")) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:X` THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ring_pow] THEN
  USE_THEN "pm" (MP_TAC o SPECL [`g:X`; `group_pow G (g:X) m`]) THEN
  ASM_SIMP_TAC[GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* Characters th 0, .., th (n - 1) and chi of a group with values in the     *)
(* p-th roots of 1 of a field, p prime: if chi is trivial on the common      *)
(* kernel of the th i, then chi is a product of powers of the th i (the      *)
(* characters with values in the p-th roots of 1 are a vector space over the *)
(* field of p elements; induction on n).                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_SPAN = prove
 (`!(k:A ring) p (G:X group) (th:num->X->A) n chi.
        field k /\ prime p /\
        (!i g. i < n /\ g IN group_carrier G
               ==> th i g IN ring_carrier k /\
                   ring_pow k (th i g) p = ring_1 k) /\
        (!i g g'. i < n /\ g IN group_carrier G /\ g' IN group_carrier G
                  ==> th i (group_mul G g g') =
                      ring_mul k (th i g) (th i g')) /\
        (!g. g IN group_carrier G
             ==> chi g IN ring_carrier k /\
                 ring_pow k (chi g) p = ring_1 k) /\
        (!g g'. g IN group_carrier G /\ g' IN group_carrier G
                ==> chi (group_mul G g g') = ring_mul k (chi g) (chi g')) /\
        (!g. g IN group_carrier G /\ (!i. i < n ==> th i g = ring_1 k)
             ==> chi g = ring_1 k)
        ==> ?e. !g. g IN group_carrier G
                    ==> chi g =
                        ring_product k {i | i < n}
                          (\i. ring_pow k (th i g) (e i))`,
  let swap = RING_RULE
   `!(f:A ring) a b c d.
        a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f
        ==> ring_mul f (ring_mul f a b) (ring_mul f c d) =
            ring_mul f (ring_mul f a c) (ring_mul f b d)`
  and arith = prove
   (`!p c. 1 <= p
           ==> (p - 1) * c + c = p * c /\ c + (p - 1) * c = p * c`,
    INDUCT_TAC THEN REWRITE_TAC[ARITH; SUC_SUB1; MULT_CLAUSES] THEN
    ARITH_TAC) in
  let rootpow = prove
   (`!(f:A ring) x p m.
        x IN ring_carrier f /\ ring_pow f x p = ring_1 f
        ==> ring_pow f (ring_pow f x m) p = ring_1 f`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE])
  and invpow = prove
   (`!(f:A ring) x p c.
        x IN ring_carrier f /\ 1 <= p /\ ring_pow f x p = ring_1 f
        ==> ring_mul f (ring_pow f x c) (ring_pow f x ((p - 1) * c)) =
            ring_1 f`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RING_POW_ADD; arith] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE])
  and cancel = prove
   (`!(f:A ring) y x p c.
        y IN ring_carrier f /\ x IN ring_carrier f /\ 1 <= p /\
        ring_pow f x p = ring_1 f
        ==> ring_mul f (ring_mul f y (ring_pow f x ((p - 1) * c)))
                       (ring_pow f x c) = y`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; GSYM RING_POW_ADD; arith] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE; RING_MUL_RID]) in
  MAP_EVERY X_GEN_TAC [`k:A ring`; `p:num`; `G:X group`; `th:num->X->A`] THEN
  ASM_CASES_TAC `field (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[CONJUNCT1 RING_PRODUCT_CLAUSES_NUMSEG_LT; LT] THEN
    MESON_TAC[];
    POP_ASSUM(LABEL_TAC "ih")] THEN
  X_GEN_TAC `chi:X->A` THEN INTRO_TAC "thc thm chc chm van" THEN
  SUBGOAL_THEN
   `(!i g. i < n /\ g IN group_carrier G
           ==> (th:num->X->A) i g IN ring_carrier k /\
               ring_pow k (th i g) p = ring_1 k) /\
    (!i g g'. i < n /\ g IN group_carrier G /\ g' IN group_carrier G
              ==> (th:num->X->A) i (group_mul G g g') =
                  ring_mul k (th i g) (th i g')) /\
    (!g. g IN group_carrier G
         ==> (th:num->X->A) n g IN ring_carrier k /\
             ring_pow k (th n g) p = ring_1 k) /\
    (!g g'. g IN group_carrier G /\ g' IN group_carrier G
            ==> (th:num->X->A) n (group_mul G g g') =
                ring_mul k (th n g) (th n g'))`
  (CONJUNCTS_THEN2 (LABEL_TAC "thc'") (CONJUNCTS_THEN2 (LABEL_TAC "thm'")
    (CONJUNCTS_THEN2 (LABEL_TAC "tnc") (LABEL_TAC "tnm")))) THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [USE_THEN "thc" MATCH_MP_TAC; USE_THEN "thm" MATCH_MP_TAC;
      USE_THEN "thc" MATCH_MP_TAC; USE_THEN "thm" MATCH_MP_TAC] THEN
    ASM_SIMP_TAC[LT_SUC_LE; LT_IMP_LE; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i g m. i < n /\ g IN group_carrier G
            ==> (th:num->X->A) i (group_pow G g m) = ring_pow k (th i g) m`
  (LABEL_TAC "thp") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `G:X group`; `(th:num->X->A) i`]
      GROUP_CHARACTER_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `g1:X` THEN DISCH_TAC THEN
        USE_THEN "thc'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`g1:X`; `g2:X`] THEN STRIP_TAC THEN
        USE_THEN "thm'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `G:X group`; `(th:num->X->A) n`]
    GROUP_CHARACTER_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tnp" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `G:X group`; `chi:X->A`]
    GROUP_CHARACTER_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "chp" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `?a chi'.
        (!g. g IN group_carrier G
             ==> (chi':X->A) g IN ring_carrier k /\
                 ring_pow k (chi' g) p = ring_1 k) /\
        (!g g'. g IN group_carrier G /\ g' IN group_carrier G
                ==> chi' (group_mul G g g') =
                    ring_mul k (chi' g) (chi' g')) /\
        (!g. g IN group_carrier G /\
             (!i. i < n ==> (th:num->X->A) i g = ring_1 k)
             ==> chi' g = ring_1 k) /\
        (!g. g IN group_carrier G
             ==> (chi:X->A) g =
                 ring_mul k (chi' g) (ring_pow k (th n g) a))`
  (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `chi':X->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
      (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4")))))) THENL
   [ALL_TAC;
    REMOVE_THEN "ih" (MP_TAC o SPEC `chi':X->A`) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num->num` (LABEL_TAC "he")) THEN
    EXISTS_TAC `\i. if i = n then a else (e:num->num) i` THEN
    X_GEN_TAC `g:X` THEN DISCH_THEN(LABEL_TAC "gG") THEN
    USE_THEN "gG" (fun gG ->
      USE_THEN "c4" (fun th -> SUBST1_TAC(MATCH_MP th gG)) THEN
      USE_THEN "he" (fun th -> SUBST1_TAC(MATCH_MP th gG)) THEN
      USE_THEN "tnc" (fun th -> ASSUME_TAC(CONJUNCT1(MATCH_MP th gG)))) THEN
    REWRITE_TAC[CONJUNCT2 RING_PRODUCT_CLAUSES_NUMSEG_LT] THEN
    SUBGOAL_THEN `ring_pow k ((th:num->X->A) n g) a IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `i < n ==> ~(i:num = n)`]] THEN
  ASM_CASES_TAC
   `!g:X. g IN group_carrier G /\
          (!i. i < n ==> (th:num->X->A) i g = ring_1 k)
          ==> th n g = ring_1 k`
  THENL
   [POP_ASSUM(LABEL_TAC "cs") THEN
    MAP_EVERY EXISTS_TAC [`0`; `chi:X->A`] THEN REWRITE_TAC[ring_pow] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "chc" ACCEPT_TAC;
      USE_THEN "chm" ACCEPT_TAC;
      X_GEN_TAC `g:X` THEN STRIP_TAC THEN
      USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT] THEN
      X_GEN_TAC `i:num` THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
       [USE_THEN "cs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      X_GEN_TAC `g:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL_RID]];
    ALL_TAC] THEN
  POP_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:X` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "g0G") (LABEL_TAC "g0k"))
   (LABEL_TAC "g0n"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `(th:num->X->A) n g0`; `(chi:X->A) g0`]
    INTEGRAL_DOMAIN_PRIME_ROOT_OF_UNITY_POWER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ca0"))) THEN
  MAP_EVERY EXISTS_TAC
   [`a0:num`;
    `\g:X. ring_mul k ((chi:X->A) g)
             (ring_pow k ((th:num->X->A) n g) ((p - 1) * a0))`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:X` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW];
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; rootpow; RING_MUL_LID; RING_1]];
    MAP_EVERY X_GEN_TAC [`g:X`; `g':X`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN MATCH_MP_TAC swap THEN
    ASM_SIMP_TAC[RING_POW];
    X_GEN_TAC `g:X` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gG") (LABEL_TAC "gk")) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `(th:num->X->A) n g0`;
                   `(th:num->X->A) n g`]
      INTEGRAL_DOMAIN_PRIME_ROOT_OF_UNITY_POWER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tc"))) THEN
    USE_THEN "van" (MP_TAC o SPEC
     `group_mul G (g:X) (group_pow G g0 ((p - 1) * c))`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[LT] THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
       [USE_THEN "gG" (fun a -> USE_THEN "g0G" (fun b ->
          USE_THEN "tnm" (fun th -> REWRITE_TAC
           [MATCH_MP th (CONJ a (SPEC `(p - 1) * c`
              (MATCH_MP GROUP_POW b)))]) THEN
          USE_THEN "tnp" (fun th -> REWRITE_TAC[MATCH_MP th b]))) THEN
        USE_THEN "tc" (fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC invpow THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[GROUP_POW; RING_POW_ONE; RING_MUL_LID; RING_1]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW; RING_POW_POW] THEN
    SUBGOAL_THEN `c * (p - 1) * a0 = a0 * (p - 1) * c` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; REWRITE_TAC[]];
    X_GEN_TAC `g:X` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC cancel THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A finite subgroup H of exponent p, p prime, of an abelian group, with p^t *)
(* elements, has coordinates in the p-th roots of 1 of an integral domain    *)
(* that has a root z of order p: a map io of H to the t-tuples of p-th roots *)
(* of 1, multiplicative in each coordinate and bijective. (H is a vector     *)
(* space over the field of p elements, so it is isomorphic to a free module  *)
(* of some rank d over it, FINITE_MODULE_ISOMORPHIC_FREE_MODULE; d = t by    *)
(* the number of elements; io u j is z to the j-th coordinate of u.)         *)
(* ------------------------------------------------------------------------- *)

let PRIME_EXPONENT_SUBGROUP_ROOT_COORDINATES = prove
 (`!(G:B group) H (k:A ring) p t z.
        abelian_group G /\ H subgroup_of G /\ prime p /\
        H HAS_SIZE p EXP t /\
        (!x. x IN H ==> group_pow G x p = group_id G) /\
        integral_domain k /\ z IN ring_carrier k /\ ring_order k z = p
        ==> ?io. (!u j. u IN H /\ j < t
                        ==> io u j IN ring_carrier k /\
                            ring_pow k (io u j) p = ring_1 k) /\
                 (!u u' j. u IN H /\ u' IN H /\ j < t
                           ==> io (group_mul G u u') j =
                               ring_mul k (io u j) (io u' j)) /\
                 (!c. (!j. j < t ==> c j IN ring_carrier k /\
                                     ring_pow k (c j) p = ring_1 k)
                      ==> ?!u. u IN H /\ !j. j < t ==> io u j = c j)`,
  let ext = prove
   (`!s (f:K->Z). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
    REWRITE_TAC[GSYM IN_EXTENSIONAL] THEN REWRITE_TAC[IN])
  and numrem = prove
   (`!p (a:int) b.
        &0 <= a /\ &0 <= b
        ==> num_of_int ((a + b) rem &p) =
            (num_of_int a + num_of_int b) MOD p`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `a:int` INT_OF_NUM_OF_INT) THEN
    MP_TAC(SPEC `b:int` INT_OF_NUM_OF_INT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun thb -> DISCH_THEN(fun tha ->
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM tha] THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM thb])) THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM]) in
  REPEAT GEN_TAC THEN INTRO_TAC "ab sub pp hs kil dom zk zo" THEN
  SUBGOAL_THEN `~(p = 0) /\ 0 < p /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [USE_THEN "pp" (MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z1") (LABEL_TAC "zp")) THEN
  SUBGOAL_THEN `!x. ring_pow k (z:A) (x MOD p) = ring_pow k z x`
  (LABEL_TAC "zmod") THENL
   [X_GEN_TAC `x:num` THEN
    MP_TAC(SPECL [`x:num`; `p:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [CONJUNCT1 th]) THEN
    ASM_SIMP_TAC[RING_POW_ADD] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE; RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (G:B group) H) = H`
  (LABEL_TAC "car") THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`;
    `(subgroup_generated (G:B group) H,
      (\n x. group_zpow (subgroup_generated G H) x n))`]
   FINITE_MODULE_ISOMORPHIC_FREE_MODULE) THEN
  REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_INTEGER_MOD_RING_KILLED THEN
      REWRITE_TAC[FST; SND] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
        ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED];
        ASM_REWRITE_TAC[GROUP_NPOW; GROUP_POW_SUBGROUP_GENERATED;
                        CONJUNCT2 SUBGROUP_GENERATED]];
      USE_THEN "hs" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE])];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_MODULE; isomorphic_module; module_isomorphism] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `ph:B->num->int`
    (MP_TAC o CONJUNCT2))) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 (LABEL_TAC "img") (LABEL_TAC "inj"))) THEN
  SUBGOAL_THEN
   `!f:num->int.
        f IN group_carrier
              (sum_group {i | i < d}
                (\i. ring_additive_group (integer_mod_ring p))) <=>
        EXTENSIONAL {i | i < d} f /\
        (!i. i < d ==> &0 <= f i /\ f i < &p)`
  (LABEL_TAC "sgc") THENL
   [GEN_TAC THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `q ==> (p /\ q <=> p)`) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < d}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `d:num = t` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`; `{i:num | i < d}`]
      CARD_FREE_MODULE) THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING; FINITE_NUMSEG_LT;
                    CARD_NUMSEG_LT; FREE_MODULE; FST] THEN
    ASM_SIMP_TAC[CARD_INTEGER_MOD_RING] THEN
    USE_THEN "img" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`ph:B->num->int`; `H:B->bool`] CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "inj" ACCEPT_TAC;
        USE_THEN "hs" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE])];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "hs" (SUBST1_TAC o CONJUNCT2 o REWRITE_RULE[HAS_SIZE]) THEN
    REWRITE_TAC[EQ_EXP] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:B. u IN H
          ==> EXTENSIONAL {i | i < t} ((ph:B->num->int) u) /\
              (!i. i < t ==> &0 <= ph u i /\ ph u i < &p)`
  (LABEL_TAC "phc") THENL
   [X_GEN_TAC `u:B` THEN DISCH_TAC THEN
    USE_THEN "sgc" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "img" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\(u:B) (j:num). ring_pow k (z:A) (num_of_int ((ph:B->num->int) u j))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    MAP_EVERY X_GEN_TAC [`u:B`; `u':B`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "hom" (MP_TAC o SPECL [`u:B`; `u':B`] o
      MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
                INTEGER_MOD_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    USE_THEN "phc" (fun th ->
      MP_TAC(SPEC `j:num` (CONJUNCT2(MATCH_MP th (ASSUME `(u:B) IN H`)))) THEN
      MP_TAC(SPEC `j:num`
       (CONJUNCT2(MATCH_MP th (ASSUME `(u':B) IN H`))))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[numrem] THEN
    USE_THEN "zmod" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_POW_ADD];
    ALL_TAC] THEN
  X_GEN_TAC `c:num->A` THEN DISCH_THEN(LABEL_TAC "cc") THEN
  SUBGOAL_THEN
   `?nn. !j. j < t ==> nn j < p /\ (c:num->A) j = ring_pow k z (nn j)`
  (X_CHOOSE_THEN `nn:num->num` (LABEL_TAC "nn")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `j < t` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_PRIME_ROOT_OF_UNITY_POWER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u:B. u IN H /\
          (ph:B->num->int) u =
          RESTRICTION {i | i < t} (\i. &((nn:num->num) i):int)`
  (X_CHOOSE_THEN `u0:B`
    (CONJUNCTS_THEN2 (LABEL_TAC "u0H") (LABEL_TAC "u0p"))) THENL
   [SUBGOAL_THEN
     `RESTRICTION {i | i < t} (\i. &((nn:num->num) i):int) IN
      IMAGE (ph:B->num->int) H`
    MP_TAC THENL
     [USE_THEN "img" SUBST1_TAC THEN
      USE_THEN "sgc" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[ext; RESTRICTION; IN_ELIM_THM] THEN SIMP_TAC[] THEN
      ASM_SIMP_TAC[INT_POS; INT_OF_NUM_LT];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t ==> num_of_int((ph:B->num->int) u0 j) = (nn:num->num) j`
  (LABEL_TAC "u0j") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "u0p" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE] THEN EXISTS_TAC `u0:B` THEN CONJ_TAC THENL
   [USE_THEN "u0H" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u1:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1H") (LABEL_TAC "u1c")) THEN
  USE_THEN "inj" MATCH_MP_TAC THEN
  USE_THEN "u1H" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "u0H" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `{i:num | i < t}` THEN
  USE_THEN "phc" (fun th ->
    USE_THEN "u1H" (fun a -> USE_THEN "u0H" (fun b ->
      MP_TAC(CONJUNCT1(MATCH_MP th a)) THEN
      MP_TAC(CONJUNCT1(MATCH_MP th b))))) THEN
  REWRITE_TAC[IN_EXTENSIONAL; ext] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jt") THEN
  USE_THEN "u0p" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "jt" (fun th -> REWRITE_TAC[RESTRICTION; IN_ELIM_THM; th]) THEN
  USE_THEN "phc" (fun th -> USE_THEN "u1H" (fun a ->
    MP_TAC(SPEC `j:num` (CONJUNCT2(MATCH_MP th a))))) THEN
  USE_THEN "jt" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
  MP_TAC(SPEC `(ph:B->num->int) u1 j` INT_OF_NUM_OF_INT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th] THEN ASSUME_TAC th) THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN MATCH_MP_TAC RING_POW_EQ_LT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `z:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An instance of a labelled assumption, with its antecedents discharged by  *)
(* the other assumptions (the assumption itself would rewrite its own        *)
(* instance to true).                                                        *)
(* ------------------------------------------------------------------------- *)

let MG_GP_INST_TAC lab tms =
  REMOVE_THEN lab (fun th ->
    MP_TAC(SPECL tms th) THEN ASM_REWRITE_TAC[] THEN LABEL_TAC lab th);;

(* The assumptions with the given labels, in that order, for a theorem       *)
(* tactic on the list.                                                       *)

let MG_GP_USE_TAC labs (ttac:thm list->tactic) : tactic =
  fun (asl,w) -> ttac (map (fun l -> assoc l asl) labs) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The average over a finite orbit. A group G acts by homomorphisms on an    *)
(* abelian group J; N is a subgroup of J and p a prime. Let y in J have      *)
(* y^p in N and act g y / y in N for every g, and let the orbit of y have    *)
(* fewer than p elements (the map f of G into a set W of fewer than p        *)
(* elements determines act g y). Then some y' fixed by G has y / y' in N:    *)
(* y' is the a-th power of the product of the orbit, with a r = 1 + b p for  *)
(* the size r of the orbit.                                                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_AVERAGE_PRIME = prove
 (`!(G:X group) (J:B group) N (act:X->B->B) y p (f:X->C) W.
        abelian_group J /\ N subgroup_of J /\ prime p /\
        (!g. g IN group_carrier G ==> group_homomorphism (J,J) (act g)) /\
        (!g g' x. g IN group_carrier G /\ g' IN group_carrier G /\
                  x IN group_carrier J
                  ==> act (group_mul G g g') x = act g (act g' x)) /\
        (!x. x IN group_carrier J ==> act (group_id G) x = x) /\
        y IN group_carrier J /\ group_pow J y p IN N /\
        (!g. g IN group_carrier G ==> group_div J (act g y) y IN N) /\
        FINITE W /\ CARD W < p /\
        (!g. g IN group_carrier G ==> f g IN W) /\
        (!g g'. g IN group_carrier G /\ g' IN group_carrier G /\ f g = f g'
                ==> act g y = act g' y)
        ==> ?y'. y' IN group_carrier J /\
                 (!g. g IN group_carrier G ==> act g y' = y') /\
                 group_div J y y' IN N`,
  let grp = GROUP_RULE
   `!G (g:X) g1.
        g IN group_carrier G /\ g1 IN group_carrier G
        ==> group_mul G g (group_mul G (group_inv G g) g1) = g1`
  and gdm = GROUP_RULE
   `!G (x:B) y.
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_div G x y) y = x`
  and gdiv3 = GROUP_RULE
   `!G (y:B) u w.
        y IN group_carrier G /\ u IN group_carrier G /\ w IN group_carrier G
        ==> group_div G y (group_mul G u (group_mul G w y)) =
            group_inv G (group_mul G u w)` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab sub pp hom mul id yJ ypN divN fin card fV feq" THEN
  SUBGOAL_THEN
   `?orb. !c:B. c IN orb <=>
                ?g:X. g IN group_carrier G /\ c = (act:X->B->B) g y`
  (X_CHOOSE_THEN `orb:B->bool` (LABEL_TAC "orb")) THENL
   [EXISTS_TAC `IMAGE (\g:X. (act:X->B->B) g y) (group_carrier G)` THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\ x IN group_carrier J
          ==> (act:X->B->B) g x IN group_carrier J`
  (LABEL_TAC "actJ") THENL
   [REPEAT STRIP_TAC THEN MG_GP_INST_TAC "hom" [`g:X`] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g'. g IN group_carrier G /\ g' IN group_carrier G
           ==> (act:X->B->B) (group_mul G g g') y = act g (act g' y)`
  (LABEL_TAC "muly") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "mul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:B. c IN orb ==> c IN group_carrier J`
  (LABEL_TAC "orbJ") THENL
   [X_GEN_TAC `c:B` THEN USE_THEN "orb" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:X`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "actJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(orb:B->bool) <=_c (W:C->bool)` (LABEL_TAC "le") THENL
   [MATCH_MP_TAC CARD_LE_RELATIONAL_FULL THEN
    EXISTS_TAC
     `\(c:C) (b:B). ?g:X. g IN group_carrier G /\ f g = c /\
                          b = (act:X->B->B) g y` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `b:B` THEN USE_THEN "orb" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `g:X` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(f:X->C) g` THEN CONJ_TAC THENL
       [USE_THEN "fV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `g:X` THEN ASM_REWRITE_TAC[]];
      REPEAT GEN_TAC THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `g1:X` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `g2:X` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "feq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (orb:B->bool)` (LABEL_TAC "ofin") THENL
   [MATCH_MP_TAC(ISPECL [`orb:B->bool`; `W:C->bool`] CARD_LE_FINITE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD (orb:B->bool) < p` (LABEL_TAC "olt") THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `CARD (W:C->bool)` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM CARD_LE_CARD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD (orb:B->bool) = 0)` (LABEL_TAC "or0") THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    MATCH_MP_TAC(SET_RULE `!s (x:B). x IN s ==> ~(s = {})`) THEN
    EXISTS_TAC `y:B` THEN USE_THEN "orb" (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC `group_id G:X` THEN REWRITE_TAC[GROUP_ID] THEN
    USE_THEN "yJ" (fun yJ -> USE_THEN "id" (fun th ->
      REWRITE_TAC[MATCH_MP th yJ]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x x'. g IN group_carrier G /\ x IN group_carrier J /\
             x' IN group_carrier J /\ (act:X->B->B) g x = act g x'
             ==> x = x'`
  (LABEL_TAC "oinj") THENL
   [REPEAT GEN_TAC THEN INTRO_TAC "gG xJ xJ' eq" THEN
    SUBGOAL_THEN
     `!z:B. z IN group_carrier J
            ==> (act:X->B->B) (group_inv G g) (act g z) = z`
    (LABEL_TAC "back") THENL
     [X_GEN_TAC `z:B` THEN DISCH_THEN(LABEL_TAC "zJ") THEN
      USE_THEN "gG" (fun gG -> USE_THEN "zJ" (fun zJ ->
        USE_THEN "mul" (fun th -> REWRITE_TAC
         [GSYM(MATCH_MP th (CONJ (MATCH_MP GROUP_INV gG) (CONJ gG zJ)))]) THEN
        REWRITE_TAC[MATCH_MP GROUP_MUL_LINV gG] THEN
        USE_THEN "id" (fun th -> REWRITE_TAC[MATCH_MP th zJ])));
      ALL_TAC] THEN
    USE_THEN "back" (fun th -> USE_THEN "xJ" (fun a ->
      USE_THEN "xJ'" (fun b -> USE_THEN "eq" (fun e -> ACCEPT_TAC
       (TRANS (TRANS (SYM(MATCH_MP th a))
                     (AP_TERM `(act:X->B->B) (group_inv G g)` e))
              (MATCH_MP th b))))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:X. g IN group_carrier G ==> IMAGE ((act:X->B->B) g) orb = orb`
  (LABEL_TAC "oimg") THENL
   [X_GEN_TAC `g:X` THEN DISCH_THEN(LABEL_TAC "gG") THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `c:B` THEN
    USE_THEN "orb" (fun th -> REWRITE_TAC[th]) THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `b:B` (CONJUNCTS_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `g1:X`
         (CONJUNCTS_THEN2 (LABEL_TAC "g1G") SUBST1_TAC)))) THEN
      EXISTS_TAC `group_mul G (g:X) g1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN USE_THEN "muly" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `g1:X`
       (CONJUNCTS_THEN2 (LABEL_TAC "g1G") SUBST1_TAC)) THEN
      EXISTS_TAC
       `(act:X->B->B) (group_mul G (group_inv G g) g1) y` THEN
      CONJ_TAC THENL
       [USE_THEN "gG" (fun a -> USE_THEN "g1G" (fun b ->
          USE_THEN "muly" (fun th -> REWRITE_TAC
           [GSYM(MATCH_MP th (CONJ a
              (MATCH_MP GROUP_MUL (CONJ (MATCH_MP GROUP_INV a) b))))]) THEN
          REWRITE_TAC[MATCH_MP grp (CONJ a b)]));
        EXISTS_TAC `group_mul G (group_inv G (g:X)) g1` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:X. g IN group_carrier G
          ==> (act:X->B->B) g (group_sum J orb (\c:B. c)) =
              group_sum J orb (\c:B. c)`
  (LABEL_TAC "yfix") THENL
   [X_GEN_TAC `g:X` THEN DISCH_THEN(LABEL_TAC "gG") THEN
    MP_TAC(ISPECL
     [`J:B group`; `J:B group`; `(act:X->B->B) g`; `orb:B->bool`;
      `\c:B. c`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`J:B group`; `(act:X->B->B) g`; `\c:B. c`; `orb:B->bool`]
     GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [USE_THEN "ab" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY X_GEN_TAC [`c1:B`; `c2:B`] THEN STRIP_TAC THEN
      USE_THEN "oinj" MATCH_MP_TAC THEN EXISTS_TAC `g:X` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "oimg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_sum J orb (\c:B. group_div J c y) IN N`
  (LABEL_TAC "kapN") THENL
   [MATCH_MP_TAC(REWRITE_RULE[]
     (ISPEC `\x:B. x IN (N:B->bool)` GROUP_SUM_CLOSED)) THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `c:B` THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      USE_THEN "orb" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `g:X`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "divN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum J orb (\c:B. c) =
    group_mul J (group_sum J orb (\c:B. group_div J c y))
                (group_pow J y (CARD orb))`
  (LABEL_TAC "ydec") THENL
   [TRANS_TAC EQ_TRANS
     `group_sum J orb (\c:B. group_mul J (group_div J c y) y)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC gdm THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`J:B group`; `orb:B->bool`; `\c:B. group_div J c (y:B)`;
        `\c:B. (y:B)`] ABELIAN_GROUP_SUM_MUL) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_DIV];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC GROUP_SUM_CONST THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`CARD (orb:B->bool)`; `p:num`] BEZOUT_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_REWRITE_TAC[NOT_LE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (LABEL_TAC "bez"))) THEN
  EXISTS_TAC `group_pow J (group_sum J orb (\c:B. c)) a` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_POW THEN REWRITE_TAC[GROUP_SUM];
    X_GEN_TAC `g:X` THEN DISCH_THEN(LABEL_TAC "gG") THEN
    USE_THEN "gG" (fun gG ->
      USE_THEN "hom" (fun th -> REWRITE_TAC
       [MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW (MATCH_MP th gG))
          (ISPECL [`J:B group`; `orb:B->bool`; `\c:B. c`] GROUP_SUM)]) THEN
      USE_THEN "yfix" (fun th -> REWRITE_TAC[MATCH_MP th gG]));
    USE_THEN "ydec" SUBST1_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_SUM; GROUP_POW;
                 GROUP_POW_POW] THEN
    USE_THEN "bez" SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_MUL; GROUP_POW_1] THEN
    MP_TAC(ISPECL
     [`J:B group`; `y:B`;
      `group_pow J (group_sum J orb (\c:B. group_div J c y)) a`;
      `group_pow J (group_pow J (y:B) p) b`] gdiv3) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW; GROUP_SUM]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two identities in an abelian group, and the classes of a subgroup killed  *)
(* by n as a subgroup.                                                       *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_DIV_MUL_LCANCEL = prove
 (`!(G:A group) a b c.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G
        ==> group_div G (group_mul G c a) (group_mul G c b) =
            group_div G a b`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_mul G c (group_div G (group_div G a b) c):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `!G (a:A) b c.
        a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G
        ==> group_div G (group_mul G c a) (group_mul G c b) =
            group_mul G c (group_div G (group_div G a b) c)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G c (group_div G (group_div G a b) c):A =
    group_mul G (group_div G (group_div G a b) c) c`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_SIMP_TAC[GROUP_DIV];
    MATCH_MP_TAC(GROUP_RULE
     `!G (d:A) c.
        d IN group_carrier G /\ c IN group_carrier G
        ==> group_mul G (group_div G d c) c = d`) THEN
    ASM_SIMP_TAC[GROUP_DIV]]);;

let ABELIAN_GROUP_MUL_DIV_SWAP = prove
 (`!(G:A group) a b c.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G
        ==> group_div G (group_mul G a b) c =
            group_mul G b (group_div G a c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_mul G a b:A = group_mul G b a` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(GROUP_RULE
     `!G (a:A) b c.
        a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G
        ==> group_div G (group_mul G b a) c =
            group_mul G b (group_div G a c)`) THEN
    ASM_REWRITE_TAC[]]);;

let SUBGROUP_OF_POWER_KERNEL = prove
 (`!(G:A group) H n.
        abelian_group G /\ H subgroup_of G
        ==> {x | x IN H /\ group_pow G x n = group_id G} subgroup_of G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN H ==> x IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_POW_ID] THEN ASM_MESON_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_INV];
      ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_INV_ID]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_MUL];
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_ID]]]);;

(* ------------------------------------------------------------------------- *)
(* Kummer quotients. For a ring endomorphism s of a field k and b <> 0: if s *)
(* fixes b^p then s b / b is a p-th root of 1; if s fixes s' b / b then      *)
(* (s o s') b / b = (s b / b) (s' b / b); and for B the product of the       *)
(* (b i)^(e i), i < n, the quotient s B / B is the product of the            *)
(* (s (b i) / b i)^(e i).                                                    *)
(* ------------------------------------------------------------------------- *)

let FIELD_KUMMER_QUOTIENT_ROOT = prove
 (`!(k:A ring) p s b.
        field k /\ ring_homomorphism (k,k) s /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        s (ring_pow k b p) = ring_pow k b p
        ==> ring_div k (s b) b IN ring_carrier k /\
            ring_pow k (ring_div k (s b) b) p = ring_1 k`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk hs bk b0 fx" THEN
  SUBGOAL_THEN `(s:A->A) b IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DIV] THEN
  SUBGOAL_THEN `ring_pow k ((s:A->A) b) p = ring_pow k b p` ASSUME_TAC THENL
   [USE_THEN "hs" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; RING_MUL_POW; RING_INV] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ONE]);;

let FIELD_KUMMER_QUOTIENT_COMPOSE = prove
 (`!(k:A ring) s s' b.
        field k /\ ring_homomorphism (k,k) s /\ ring_homomorphism (k,k) s' /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        s (ring_div k (s' b) b) = ring_div k (s' b) b
        ==> ring_div k ((s o s') b) b =
            ring_mul k (ring_div k (s b) b) (ring_div k (s' b) b)`,
  let fl = prove
   (`!(f:A ring) x y c.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        c IN ring_carrier f /\ ~(y = ring_0 f)
        ==> ring_mul f (ring_div f c y) y = c /\
            ring_div f (ring_mul f (ring_div f c y) x) y =
            ring_mul f (ring_div f x y) (ring_div f c y)`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "fk hs hs' bk b0 fx" THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `(s:A->A) b IN ring_carrier k /\ (s':A->A) b IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(s:A->A) b`; `b:A`; `(s':A->A) b`] fl) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (SUBST1_TAC o SYM)) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REMOVE_THEN "f1" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  USE_THEN "hs" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_DIV]));;

let FIELD_KUMMER_QUOTIENT_PRODUCT = prove
 (`!(k:A ring) s n (b:num->A) e.
        field k /\ ring_homomorphism (k,k) s /\
        (!i. i < n ==> b i IN ring_carrier k /\ ~(b i = ring_0 k))
        ==> ring_div k
              (s (ring_product k {i | i < n} (\i. ring_pow k (b i) (e i))))
              (ring_product k {i | i < n} (\i. ring_pow k (b i) (e i))) =
            ring_product k {i | i < n}
              (\i. ring_pow k (ring_div k (s (b i)) (b i)) (e i))`,
  let fl1 = prove
   (`!(f:A ring) x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(y = ring_0 f)
        ==> ring_mul f (ring_div f x y) y = x`,
    REPEAT STRIP_TAC THEN FIELD_TAC)
  and fl2 = prove
   (`!(f:A ring) x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(y = ring_0 f)
        ==> ring_div f (ring_mul f x y) y = x`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "fk hs bb" THEN
  SUBGOAL_THEN `!i. i < n ==> (s:A->A) (b i) IN ring_carrier k`
  (LABEL_TAC "sb") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A->A) (ring_product k {i | i < n} (\i. ring_pow k (b i) (e i))) =
    ring_mul k
     (ring_product k {i | i < n}
       (\i. ring_pow k (ring_div k (s (b i)) (b i)) (e i)))
     (ring_product k {i | i < n} (\i. ring_pow k (b i) (e i)))`
  SUBST1_TAC THENL
   [USE_THEN "hs" (fun th -> MP_TAC(ISPECL
     [`\i:num. ring_pow k ((b:num->A) i) (e i)`; `{i:num | i < n}`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT th))) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\i:num. ring_pow k (ring_div k ((s:A->A) (b i)) (b i)) (e i)`;
      `\i:num. ring_pow k ((b:num->A) i) (e i)`; `{i:num | i < n}`]
     RING_PRODUCT_MUL) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POW THEN
      ASM_SIMP_TAC[RING_DIV];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "hs" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_DIV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC fl1 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC fl2 THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN
  SUBGOAL_THEN
   `ring_unit k
     (ring_product k {i | i < n} (\i. ring_pow k ((b:num->A) i) (e i)))`
  MP_TAC THENL
   [SIMP_TAC[RING_UNIT_PRODUCT; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT];
    ASM_SIMP_TAC[FIELD_UNIT]]);;

(* ========================================================================= *)
(* 1. THE PRIME p AND lam = z - 1.                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A covering over an algebraic closure k of Q at a place (v,mm) over the    *)
(* prime p, and z in k of order p. Then 0 < |p| < 1, the element lam = z - 1 *)
(* has |lam|^(p-1) = |p|, the residue of p / lam^(p-1) is -1, and the        *)
(* residue curve has characteristic p: the antecedents of the theorems on    *)
(* the levels of K0. The residue map s is a ring homomorphism of v that      *)
(* vanishes on mm, so elements of v congruent modulo mm have one residue.    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_QBAR_PRIME_FACTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt p mm z.
     qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     z IN ring_carrier k /\ ring_order k z = p
     ==> &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
         ring_sub k z (ring_1 k) IN ring_carrier k /\
         abv (ring_sub k z (ring_1 k)) pow (p - 1) =
         abv (ring_of_num k p) /\
         s (ring_div k (ring_of_num k p)
                       (ring_pow k (ring_sub k z (ring_1 k)) (p - 1))) =
         ring_neg fb (ring_1 fb) /\
         ring_char fb = p /\
         ring_homomorphism (subring_generated k v,fb) s /\
         (!x. x IN mm ==> s x = ring_0 fb) /\
         (!x y. x IN v /\ y IN v /\ ring_sub k x y IN mm ==> s x = s y)`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pp vlo cov zk zo" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    (let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
     ASSUME_TAC(el 0 f) THEN ASSUME_TAC(el 5 f))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`]
    LOCAL_PLACE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN mm
           ==> x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))) /\
    (!x:A. x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v)) ==> x IN mm)`
  (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "m2")) THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "one") (CONJUNCTS_THEN2 (LABEL_TAC "hom")
     (LABEL_TAC "ker")))) THEN
  SUBGOAL_THEN `!x:A. x IN mm ==> (s:A->C) x = ring_0 fb`
  (LABEL_TAC "smm") THENL
   [X_GEN_TAC `x:A` THEN
    DISCH_THEN(fun xm -> USE_THEN "m1" (fun th -> MP_TAC(MATCH_MP th xm))) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun xv -> USE_THEN "ker" (fun th -> REWRITE_TAC[MATCH_MP th xv]))
     ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN v /\ y IN v /\ ring_sub k x y IN mm ==> (s:A->C) x = s y`
  (LABEL_TAC "scong") THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xv")
     (CONJUNCTS_THEN2 (LABEL_TAC "yv") (LABEL_TAC "dm"))) THEN
    MG_GP_USE_TAC ["xv"; "yv"; "car"; "hom"; "dm"; "smm"]
     (function
        [xv; yv; car; hom; dm; smm] ->
          MP_TAC(MATCH_MP smm dm) THEN
          REWRITE_TAC[CONJUNCT1(MATCH_MP hom (CONJ xv yv))] THEN
          MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
          REWRITE_TAC[CONJUNCT2(MATCH_MP car xv);
                      CONJUNCT2(MATCH_MP car yv)]
      | _ -> NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated k (v:A->bool),fb) (s:A->C)`
  (LABEL_TAC "shom") THENL
   [SUBGOAL_THEN `(s:A->C) (ring_0 k) = ring_0 fb` ASSUME_TAC THENL
     [USE_THEN "smm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 k IN (v:A->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN v ==> (s:A->C) (ring_neg k x) = ring_neg fb (s x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MG_GP_INST_TAC "car" [`x:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_neg k x:A = ring_sub k (ring_0 k) x`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `xa IN ring_carrier r
          ==> ring_neg r xa:A = ring_sub r (ring_0 r) xa`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MG_GP_INST_TAC "hom" [`ring_0 k:A`; `x:A`] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(RING_RULE
       `ya IN ring_carrier r
        ==> ring_sub r (ring_0 r) ya:C = ring_neg r ya`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k z (ring_1 k):A IN ring_carrier k`
  (LABEL_TAC "lamk") THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k p:A = ring_0 k)` (LABEL_TAC "pn0") THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `ring_of_num k p:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pc1")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "pp0"))) THEN
  SUBGOAL_THEN `(abv:A->real) (ring_of_num k p) < &1` (LABEL_TAC "pp1") THENL
   [USE_THEN "pc1" (fun th -> REWRITE_TAC[GSYM th]) THEN
    FIRST_ASSUM(fun pm -> USE_THEN "m1" (fun th ->
      MP_TAC(MATCH_MP th
       (check (fun t -> concl t = `ring_of_num k p:A IN mm`) pm)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `z:A`]
    QBAR_PRIME_UNIT_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lm") (CONJUNCTS_THEN2
   (LABEL_TAC "l0") (X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2
     (LABEL_TAC "uu") (LABEL_TAC "pu" o SYM))))) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (abv:A->real) u = &1`
  (CONJUNCTS_THEN2 (LABEL_TAC "uk") (LABEL_TAC "u1")) THENL
   [REMOVE_THEN "uu" MP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `u:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abv:A->real) (ring_sub k z (ring_1 k)) pow (p - 1) =
    abv (ring_of_num k p)`
  (LABEL_TAC "lamp") THENL
   [REMOVE_THEN "pu" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_POW] THEN
    REWRITE_TAC[REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC QBAR_PRIME_LAMBDA_POW_RESIDUE_MAP THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `mm:A->bool`] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "cov" (fun c -> USE_THEN "pp" (fun pth -> REWRITE_TAC
     [MATCH_MP CURVE_COVER_RESIDUE_CHAR (CONJ c pth)])) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 2. THE GROUPS OF THE PLACE.                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The decomposition group D and the inertia group I of the place (v,mm) in  *)
(* the Galois group of k over its prime subfield, the group I1 of the        *)
(* elements of I that fix the p-th roots of 1, and the groups G_f of the     *)
(* local layers: I lies in D, I1 in I and in every G_f (f >= 1), G_f in D;   *)
(* every element of D keeps v, and every element of I is the identity        *)
(* modulo mm.                                                                *)
(* ------------------------------------------------------------------------- *)

let LOCAL_PLACE_GROUPS = prove
 (`!(k:A ring) v mm p.
     qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p
     ==> (!g. g IN group_carrier
                (decomposition_group (subfield_generated k {},k) I mm)
              ==> g IN group_carrier
                        (galois_group (subfield_generated k {},k) I) /\
                  (!x. x IN ring_carrier k ==> (g x IN v <=> x IN v))) /\
         (!g. g IN group_carrier
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) mm)
              ==> g IN group_carrier
                        (decomposition_group (subfield_generated k {},k) I
                           mm) /\
                  (!x. x IN v ==> ring_sub k (g x) x IN mm)) /\
         (!g. g IN group_carrier (local_layer_inertia k v mm p) <=>
              g IN group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) mm) /\
              (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                   ==> g z = z)) /\
         (!f g. g IN group_carrier (local_layer_group k mm p f)
                ==> g IN group_carrier
                          (decomposition_group (subfield_generated k {},k) I
                             mm)) /\
         (!f g. 1 <= f /\ g IN group_carrier (local_layer_inertia k v mm p)
                ==> g IN group_carrier (local_layer_group k mm p f))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pp vlo" THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`]
    LOCAL_PLACE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "vs" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "mi" (el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier
              (decomposition_group (subfield_generated k {},k) I mm) <=>
         g IN group_carrier
               (galois_group (subfield_generated (k:A ring) {},k) I) /\
         IMAGE g v = v) /\
    (!g. g IN group_carrier
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) mm) <=>
         g IN group_carrier
               (galois_group (subfield_generated (k:A ring) {},k) I) /\
         IMAGE g v = v /\
         (!x:A. x IN v ==> ring_sub k (g x) x IN mm))`
  (CONJUNCTS_THEN2 (LABEL_TAC "dd") (LABEL_TAC "ii")) THENL
   [CONJ_TAC THEN GEN_TAC THENL
     [MP_TAC(ISPECL
       [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
        `v:A->bool`; `mm:A->bool`] VALUATION_SUBRING_DECOMPOSITION_GROUP);
      MP_TAC(ISPECL
       [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
        `v:A->bool`; `mm:A->bool`] VALUATION_SUBRING_INERTIA_GROUP)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN USE_THEN "dd" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`I:A->A`; `g:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`]
     GALOIS_GROUP_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INJECTIVE) THEN
    UNDISCH_TAC `IMAGE (g:A->A) v = v` THEN SET_TAC[];
    X_GEN_TAC `g:A->A` THEN
    USE_THEN "dd" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ii" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    X_GEN_TAC `g:A->A` THEN
    USE_THEN "ii" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `g:A->A`]
      LOCAL_LAYER_INERTIA_EXPLICIT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT];
    MAP_EVERY X_GEN_TAC [`f:num`; `g:A->A`] THEN
    USE_THEN "dd" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `g:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`f:num`; `g:A->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
      LOCAL_LAYER_INERTIA_NORMAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
      MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* An algebraic closure of Q has an element of order p.                      *)
(* ------------------------------------------------------------------------- *)

let LOCAL_PLACE_PRIME_ROOT = prove
 (`!(k:A ring) v mm p.
     qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p
     ==> ?z. z IN ring_carrier k /\ ring_order k z = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`]
    LOCAL_PLACE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* ========================================================================= *)
(* 3. THE ACTION ON THE CLASSES.                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The decomposition group acts on the function field by automorphisms gal g *)
(* over g that fix the coordinate functions and map the fibres of the datum  *)
(* into themselves, with gal (g o g') = gal g o gal g', and the elements of  *)
(* the inertia group keep the integers of the first chart and their          *)
(* residues. Then the maps on the classes are homomorphisms that compose,    *)
(* the identity acts as the identity, K0 is mapped into itself, and an       *)
(* element of the inertia group moves a class w with p w in K0 by a class    *)
(* of K0.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GP_ACTION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm gal.
     qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!g. g IN group_carrier
                (decomposition_group (subfield_generated k {},k) I mm)
          ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                (t,ys,ts) (gal g,g)) /\
     (!g g'. g IN group_carrier
                   (decomposition_group (subfield_generated k {},k) I mm) /\
             g' IN group_carrier
                    (decomposition_group (subfield_generated k {},k) I mm)
             ==> gal (g o g') = gal g o gal g') /\
     (!g f. g IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) mm) /\ f IN w1
            ==> gal g f IN w1 /\ r1 (gal g f) = r1 f)
     ==> (!g. g IN group_carrier
                (decomposition_group (subfield_generated k {},k) I mm)
              ==> group_homomorphism
                   (curve_pic0 (k,l) h,curve_pic0 (k,l) h)
                   (IMAGE (frag_extend (frag_of o IMAGE (gal g))))) /\
         (!g g' x.
              g IN group_carrier
                    (decomposition_group (subfield_generated k {},k) I mm) /\
              g' IN group_carrier
                     (decomposition_group (subfield_generated k {},k) I mm)
              ==> IMAGE (frag_extend (frag_of o IMAGE (gal (g o g')))) x =
                  IMAGE (frag_extend (frag_of o IMAGE (gal g)))
                    (IMAGE (frag_extend (frag_of o IMAGE (gal g'))) x)) /\
         (!x. x IN group_carrier (curve_pic0 (k,l) h)
              ==> IMAGE (frag_extend (frag_of o IMAGE (gal I))) x = x) /\
         (!g x. g IN group_carrier
                  (decomposition_group (subfield_generated k {},k) I mm) /\
                x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt))
                ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) x IN
                    curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt))) /\
         (!g w. g IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) mm) /\
                w IN group_carrier (curve_pic0 (k,l) h) /\
                group_pow (curve_pic0 (k,l) h) w p IN
                curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                  (curve_cover_nodes m (xs,xt))
                ==> group_div (curve_pic0 (k,l) h)
                      (IMAGE (frag_extend (frag_of o IMAGE (gal g))) w) w IN
                    curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pp vlo cov g0 dat aut gmul iw" THEN
  USE_THEN "cov" (LABEL_TAC "fe" o CONJUNCT1 o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "qb" (fun a -> USE_THEN "pp" (fun b -> USE_THEN "vlo" (fun c ->
    let ths = CONJUNCTS(MATCH_MP LOCAL_PLACE_GROUPS (CONJ a (CONJ b c))) in
    LABEL_TAC "idec" (el 1 ths) THEN
    X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 (LABEL_TAC "zk") (LABEL_TAC "zo"))
     (MATCH_MP LOCAL_PLACE_PRIME_ROOT (CONJ a (CONJ b c)))))) THEN
  USE_THEN "qb" (fun a -> USE_THEN "pp" (fun b -> USE_THEN "vlo" (fun c ->
    USE_THEN "cov" (fun d -> USE_THEN "zk" (fun e -> USE_THEN "zo" (fun f ->
      LABEL_TAC "chp" (el 5 (CONJUNCTS(MATCH_MP CURVE_COVER_QBAR_PRIME_FACTS
        (CONJ a (CONJ b (CONJ c (CONJ d (CONJ e f)))))))))))))) THEN
  MATCH_MP_TAC(TAUT
   `a /\ b /\ (a /\ b ==> c) /\ d /\ e ==> a /\ b /\ c /\ d /\ e`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN
    DISCH_THEN(fun gD ->
      USE_THEN "aut" (fun th -> MP_TAC(MATCH_MP th gD))) THEN
    REWRITE_TAC[curve_cover_coordinate_automorphism] THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `g:A->A` THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "gmul" (fun gm ->
      REWRITE_TAC[MATCH_MP gm th])) THEN
    REWRITE_TAC[FRAG_EXTEND_IMAGE_COMPOSE; IMAGE_o];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "amul")) THEN
    X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_THEN(LABEL_TAC "xJ") THEN
    SUBGOAL_THEN
     `(I:A->A) IN group_carrier
                   (decomposition_group (subfield_generated k {},k) I mm)`
    (LABEL_TAC "iD") THENL
     [MP_TAC(ISPEC
       `decomposition_group (subfield_generated (k:A ring) {},k) I mm`
       GROUP_ID) THEN
      REWRITE_TAC[DECOMPOSITION_GROUP];
      ALL_TAC] THEN
    USE_THEN "iD" (fun th -> USE_THEN "aut" (fun au ->
      MP_TAC(MATCH_MP au th))) THEN
    REWRITE_TAC[curve_cover_coordinate_automorphism] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `(gal:(A->A)->B->B) I`; `I:A->A`]
     CURVE_PIC0_IMAGE) THEN
    ASM_REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1")
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "inj1"))) THEN
    USE_THEN "inj1" MATCH_MP_TAC THEN
    USE_THEN "xJ" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "h1" (MP_TAC o CONJUNCT1 o
        REWRITE_RULE[group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "xJ" ACCEPT_TAC;
      USE_THEN "iD" (fun th -> USE_THEN "amul" (fun am ->
        REWRITE_TAC[GSYM(MATCH_MP am (CONJ th th))])) THEN
      REWRITE_TAC[I_O_ID]];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `x:(B->bool)frag->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gD") (LABEL_TAC "xk")) THEN
    USE_THEN "gD" (fun gD -> USE_THEN "aut" (fun th ->
      LABEL_TAC "ag" (MATCH_MP th gD))) THEN
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
      USE_THEN "ag" (fun u -> USE_THEN "xk" (fun xk -> ACCEPT_TAC(CONJUNCT1
       (MATCH_MP CURVE_COVER_K0_AUTOMORPHISM
         (CONJ c (CONJ g (CONJ a (CONJ u xk)))))))))));
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `w:(B->bool)frag->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gI")
   (CONJUNCTS_THEN2 (LABEL_TAC "wJ") (LABEL_TAC "wp"))) THEN
  USE_THEN "gI" (fun gI -> USE_THEN "idec" (fun th ->
    USE_THEN "aut" (fun au ->
      LABEL_TAC "ag" (MATCH_MP au (CONJUNCT1(MATCH_MP th gI)))))) THEN
  SUBGOAL_THEN
   `!f. f IN w1
        ==> (gal:(A->A)->B->B) g f IN w1 /\ (r1:B->C) (gal g f) = r1 f`
  (LABEL_TAC "cl") THENL
   [X_GEN_TAC `f:B` THEN DISCH_TAC THEN USE_THEN "iw" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g0 -> USE_THEN "dat" (fun a ->
   USE_THEN "pp" (fun pp -> USE_THEN "chp" (fun ch -> USE_THEN "ag" (fun ag ->
    USE_THEN "cl" (fun cl -> USE_THEN "wJ" (fun wJ -> USE_THEN "wp" (fun wp ->
     ACCEPT_TAC(CONJUNCT2(MATCH_MP CURVE_COVER_K0_AUTOMORPHISM_ROOT
      (CONJ c (CONJ g0 (CONJ a (CONJ pp (CONJ ch (CONJ ag
        (CONJ cl (CONJ wJ wp))))))))))))))))))));;

(* ========================================================================= *)
(* 4. THE CLASSES OF K0 KILLED BY p.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element g of I1 that acts on the function field by a pair (sg,g) of    *)
(* the datum fixes every class of K0 killed by p: g fixes lam = z - 1, keeps *)
(* v and is the identity on the residues (CURVE_COVER_K0_TORSION_FIXED).     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GP_TORSION_FIXED = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm sg g u.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     g IN group_carrier (local_layer_inertia k v mm p) /\
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
       (sg,g) /\
     u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     group_pow (curve_pic0 (k,l) h) u p = group_id (curve_pic0 (k,l) h)
     ==> IMAGE (frag_extend (frag_of o IMAGE sg)) u = u`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pp p2 vlo cov g0 dat gI1 ag uk up" THEN
  USE_THEN "qb" (fun a -> USE_THEN "pp" (fun b -> USE_THEN "vlo" (fun c ->
    let ths = CONJUNCTS(MATCH_MP LOCAL_PLACE_GROUPS (CONJ a (CONJ b c))) in
    USE_THEN "gI1" (fun g1 ->
      let gi,gz = CONJ_PAIR(EQ_MP (SPEC `g:A->A` (el 2 ths)) g1) in
      let gd,gres = CONJ_PAIR(MATCH_MP (el 1 ths) gi) in
      let gg,gv = CONJ_PAIR(MATCH_MP (el 0 ths) gd) in
      LABEL_TAC "gz" gz THEN LABEL_TAC "gres" gres THEN
      LABEL_TAC "gG" gg THEN LABEL_TAC "gv" gv) THEN
    X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 (LABEL_TAC "zk") (LABEL_TAC "zo"))
     (MATCH_MP LOCAL_PLACE_PRIME_ROOT (CONJ a (CONJ b c)))))) THEN
  MG_GP_USE_TAC ["qb"; "pp"; "vlo"; "cov"; "zk"; "zo"] (fun l ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_QBAR_PRIME_FACTS
                (end_itlist CONJ l)) in
    MAP_EVERY (fun (lab,i) -> LABEL_TAC lab (el i ths))
     ["pp0",0; "pp1",1; "lamk",2; "lamp",3; "base",4; "scong",8]) THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "vk" (el 13 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  SUBGOAL_THEN `ring_pow k (z:A) p = ring_1 k` (LABEL_TAC "zp") THENL
   [USE_THEN "zo" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_POW_RING_ORDER THEN USE_THEN "zk" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->A) (ring_sub k z (ring_1 k)) = ring_sub k z (ring_1 k)`
  (LABEL_TAC "tgl") THENL
   [MG_GP_USE_TAC ["gG"; "zk"] (function
      [gG; zk] ->
        let hm = MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM gG in
        REWRITE_TAC
         [MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB hm)
            (CONJ zk (ISPEC `k:A ring` RING_1));
          MATCH_MP RING_HOMOMORPHISM_1 hm]
    | _ -> NO_TAC) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN USE_THEN "gz" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN v ==> (s:A->C) (g c) = s c`
  (LABEL_TAC "tgs") THENL
   [X_GEN_TAC `c:A` THEN DISCH_THEN(LABEL_TAC "cv") THEN
    USE_THEN "scong" MATCH_MP_TAC THEN
    MG_GP_USE_TAC ["cv"; "vk"; "gv"; "gres"] (function
      [cv; vk; gv; gr] ->
        REWRITE_TAC[MATCH_MP gv (MATCH_MP vk cv); cv; MATCH_MP gr cv]
    | _ -> NO_TAC);
    ALL_TAC] THEN
  MG_GP_USE_TAC
   ["cov"; "g0"; "dat"; "pp"; "p2"; "pp0"; "pp1"; "lamk"; "lamp"; "base";
    "ag"; "tgl"; "gv"; "tgs"; "uk"; "up"]
   (fun l -> ACCEPT_TAC(MATCH_MP CURVE_COVER_K0_TORSION_FIXED
                (end_itlist CONJ l))));;

(* ------------------------------------------------------------------------- *)
(* A layer for the classes of K0 killed by p and finitely many units fixed   *)
(* by I1: for some f >= 1 the group G_f fixes every class of K0 killed by p, *)
(* and the units are units of the layer f. (The coordinates of these classes *)
(* and the units are finitely many elements of k fixed by I1, so they lie in *)
(* a layer: LOCAL_LAYER_INERTIA_FIXED_FINITE; a class of K0 is fixed when    *)
(* its coordinates are.)                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GP_LAYER = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm gal n u.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!g. g IN group_carrier
                (decomposition_group (subfield_generated k {},k) I mm)
          ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                (t,ys,ts) (gal g,g)) /\
     (!i. i < n
          ==> ring_unit (subring_generated k v) (u i) /\
              (!g. g IN group_carrier (local_layer_inertia k v mm p)
                   ==> g (u i) = u i))
     ==> ?f. 1 <= f /\
             (!g x. g IN group_carrier (local_layer_group k mm p f) /\
                    x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1)
                           (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
                    group_pow (curve_pic0 (k,l) h) x p =
                    group_id (curve_pic0 (k,l) h)
                    ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) x =
                        x) /\
             (!i. i < n
                  ==> ring_unit (local_layer_ring k v mm p f) (u i))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pp p2 vlo cov g0 dat aut un" THEN
  MG_GP_USE_TAC ["qb"; "pp"; "vlo"] (fun l ->
    let ths = CONJUNCTS(MATCH_MP LOCAL_PLACE_GROUPS (end_itlist CONJ l)) in
    LABEL_TAC "idec" (el 1 ths) THEN LABEL_TAC "i1c" (el 2 ths) THEN
    LABEL_TAC "gfd" (el 3 ths) THEN
    X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 (LABEL_TAC "zk") (LABEL_TAC "zo"))
     (MATCH_MP LOCAL_PLACE_PRIME_ROOT (end_itlist CONJ l))) THEN
  MG_GP_USE_TAC ["qb"; "pp"; "vlo"; "cov"; "zk"; "zo"] (fun l ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_QBAR_PRIME_FACTS
                (end_itlist CONJ l)) in
    MAP_EVERY (fun (lab,i) -> LABEL_TAC lab (el i ths))
     ["pp0",0; "pp1",1; "lamk",2; "lamp",3; "base",4]) THEN
  MG_GP_USE_TAC
   ["cov"; "g0"; "dat"; "pp"; "p2"; "pp0"; "pp1"; "lamk"; "lamp"; "base"]
   (fun l -> LABEL_TAC "hsz" (MATCH_MP CURVE_COVER_K0_TORSION_CARD
                (end_itlist CONJ l))) THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "vk" (el 13 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  SUBGOAL_THEN
   `!g x j. g IN group_carrier
                  (decomposition_group (subfield_generated k {},k) I mm) /\
            x IN curve_cover_k0 (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1)
                   (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
            IMAGE (frag_extend (frag_of o IMAGE ((gal:(A->A)->B->B) g))) x =
            x /\
            j < t
            ==> g (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                     x j) =
                curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x j`
  (LABEL_TAC "fx1") THENL
   [REPEAT GEN_TAC THEN INTRO_TAC "gD xk fx jt" THEN
    USE_THEN "gD" (fun gD -> USE_THEN "aut" (fun th ->
      LABEL_TAC "ag" (MATCH_MP th gD))) THEN
    MG_GP_USE_TAC ["cov"; "g0"; "dat"; "ag"; "xk"] (fun l ->
      MP_TAC(MATCH_MP CURVE_COVER_K0_AUTOMORPHISM_FIXED
        (end_itlist CONJ l))) THEN
    USE_THEN "fx" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "jt" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?sf. FINITE sf /\
         !c:A. c IN sf <=>
               (?x j. x IN curve_cover_k0 (k,l) (h:A->B) v (fb:C ring,s)
                             (dom1,pm1) (dom2,pm2)
                             (curve_cover_nodes m (xs,xt)) /\
                      group_pow (curve_pic0 (k,l) h) x p =
                      group_id (curve_pic0 (k,l) h) /\
                      j < t /\
                      c = curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) x j) \/
               (?i. i < n /\ c = u i)`
  (X_CHOOSE_THEN `sf:A->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "sfin") (LABEL_TAC "sm"))) THENL
   [EXISTS_TAC
     `IMAGE (\(x,j). curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
                       (t,ys:num->C->bool,ts) x j)
            ({x | x IN curve_cover_k0 (k,l) h v (fb:C ring,s) (dom1,pm1)
                         (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
                  group_pow (curve_pic0 (k,l) h) x p =
                  group_id (curve_pic0 (k,l) h)} CROSS {j | j < t}) UNION
      IMAGE (u:num->A) {i | i < n}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
      MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC FINITE_CROSS THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      USE_THEN "hsz" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE]);
      REWRITE_TAC[IN_UNION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                  IN_ELIM_THM] THEN
      GEN_TAC THEN SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `sf:A->bool`]
    LOCAL_LAYER_INERTIA_FIXED_FINITE) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 4 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `c:A` THEN
      USE_THEN "sm" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(DISJ_CASES_THEN2
       (X_CHOOSE_THEN `x:(B->bool)frag->bool` (X_CHOOSE_THEN `j:num`
         (CONJUNCTS_THEN2 (LABEL_TAC "xk") (CONJUNCTS_THEN2 (K ALL_TAC)
           (CONJUNCTS_THEN2 (LABEL_TAC "jt") SUBST1_TAC)))))
       (X_CHOOSE_THEN `i:num`
         (CONJUNCTS_THEN2 (LABEL_TAC "il") SUBST1_TAC))) THENL
       [USE_THEN "vk" MATCH_MP_TAC THEN
        MG_GP_USE_TAC ["cov"; "g0"; "dat"; "xk"; "jt"] (function
          [c; g; a; xk; jt] ->
            ACCEPT_TAC(CONJUNCT1(MATCH_MP (CONJUNCT1(MATCH_MP
              CURVE_COVER_K0_COORDINATES (CONJ c (CONJ g (CONJ a xk)))))
              jt))
        | _ -> NO_TAC);
        MG_GP_USE_TAC ["un"; "il"] (function
          [un; il] ->
            MP_TAC(MATCH_MP RING_UNIT_IN_CARRIER
              (CONJUNCT1(MATCH_MP un il)))
        | _ -> NO_TAC) THEN
        MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
          RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN MESON_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:A->A`; `c:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gI1") MP_TAC) THEN
    USE_THEN "sm" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `x:(B->bool)frag->bool` (X_CHOOSE_THEN `j:num`
       (CONJUNCTS_THEN2 (LABEL_TAC "xk") (CONJUNCTS_THEN2 (LABEL_TAC "xp")
         (CONJUNCTS_THEN2 (LABEL_TAC "jt") SUBST1_TAC)))))
     (X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 (LABEL_TAC "il") SUBST1_TAC))) THENL
     [MG_GP_USE_TAC ["gI1"; "i1c"; "idec"; "aut"] (function
        [g1; i1c; idec; aut] ->
          let gd = CONJUNCT1(MATCH_MP idec
                    (CONJUNCT1(EQ_MP (SPEC `g:A->A` i1c) g1))) in
          LABEL_TAC "gD" gd THEN LABEL_TAC "ag" (MATCH_MP aut gd)
      | _ -> NO_TAC) THEN
      USE_THEN "fx1" MATCH_MP_TAC THEN
      USE_THEN "gD" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "xk" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "jt" (fun th -> REWRITE_TAC[th]) THEN
      MG_GP_USE_TAC
       ["qb"; "pp"; "p2"; "vlo"; "cov"; "g0"; "dat"; "gI1"; "ag"; "xk"; "xp"]
       (fun l -> ACCEPT_TAC(MATCH_MP CURVE_COVER_GP_TORSION_FIXED
                   (end_itlist CONJ l)));
      MG_GP_USE_TAC ["un"; "il"; "gI1"] (function
        [un; il; g1] -> ACCEPT_TAC(MATCH_MP (CONJUNCT2(MATCH_MP un il)) g1)
      | _ -> NO_TAC)];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:num` (CONJUNCTS_THEN2 (LABEL_TAC "f1")
    (MP_TAC o SPEC `f0:num`))) THEN
  USE_THEN "f1" (fun th -> REWRITE_TAC[th; DIVIDES_REFL]) THEN
  REWRITE_TAC[SUBSET; local_layer_field; IN_FIXED_FIELD] THEN
  DISCH_THEN(LABEL_TAC "sl") THEN
  EXISTS_TAC `f0:num` THEN USE_THEN "f1" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `x:(B->bool)frag->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gf")
     (CONJUNCTS_THEN2 (LABEL_TAC "xk") (LABEL_TAC "xp"))) THEN
    MG_GP_USE_TAC ["gf"; "gfd"; "aut"] (function
      [gf; gfd; aut] -> LABEL_TAC "ag" (MATCH_MP aut (MATCH_MP gfd gf))
    | _ -> NO_TAC) THEN
    MG_GP_USE_TAC ["cov"; "g0"; "dat"; "ag"; "xk"] (fun l ->
      REWRITE_TAC[MATCH_MP CURVE_COVER_K0_AUTOMORPHISM_FIXED
        (end_itlist CONJ l)]) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jt") THEN
    USE_THEN "sl" (MP_TAC o SPEC
     `curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
        (t,ys:num->C->bool,ts) x j`) THEN
    ANTS_TAC THENL
     [USE_THEN "sm" (fun th -> REWRITE_TAC[th]) THEN DISJ1_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:(B->bool)frag->bool`; `j:num`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN USE_THEN "gf" ACCEPT_TAC];
    X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "il") THEN
    MG_GP_USE_TAC ["qb"; "pp"; "vlo"] (fun l ->
      REWRITE_TAC[MATCH_MP LOCAL_LAYER_RING_UNIT (end_itlist CONJ l)]) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN
      USE_THEN "sl" MATCH_MP_TAC THEN
      USE_THEN "sm" (fun th -> REWRITE_TAC[th]) THEN DISJ2_TAC THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      MG_GP_USE_TAC ["un"; "il"] (function
        [un; il] -> ACCEPT_TAC(CONJUNCT1(MATCH_MP un il))
      | _ -> NO_TAC)]]);;

(* ========================================================================= *)
(* 5. THE END.                                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Kummer root. In the setting of the main theorem (see the head of the  *)
(* file) there is a class w of K0 such that x - w is fixed by I1. (The       *)
(* classes c(s) = s x - x, s in I1, are killed by p and lie in K0; in        *)
(* coordinates io of these classes the maps s |-> io_j (c s) are characters  *)
(* of I1, trivial where the characters s |-> s (b i) / b i all are, so       *)
(* products of powers of them: io_j (c s) = s (bt j) / bt j with bt j a      *)
(* product of powers of the b i. The Kummer hypothesis over a layer that     *)
(* fixes the classes of K0 killed by p and the u i gives w in K0 with        *)
(* io_j (s w - w) = s (bt j) / bt j, so s w - w = s x - x on I1.)            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GP_KUMMER_ROOT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm gal n u b x.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!g. g IN group_carrier
                (decomposition_group (subfield_generated k {},k) I mm)
          ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                (t,ys,ts) (gal g,g)) /\
     (!g g'. g IN group_carrier
                   (decomposition_group (subfield_generated k {},k) I mm) /\
             g' IN group_carrier
                    (decomposition_group (subfield_generated k {},k) I mm)
             ==> gal (g o g') = gal g o gal g') /\
     (!g f. g IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) mm) /\ f IN w1
            ==> gal g f IN w1 /\ r1 (gal g f) = r1 f) /\
     x IN group_carrier (curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) x p = group_id (curve_pic0 (k,l) h) /\
     (!i. i < n
          ==> ring_unit (subring_generated k v) (u i) /\
              ring_pow k (b i) p = u i /\ b i IN ring_carrier k /\
              !g. g IN group_carrier (local_layer_inertia k v mm p)
                  ==> g (u i) = u i) /\
     (!g. g IN group_carrier
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) mm) /\
          (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k ==> g z = z) /\
          (!i. i < n ==> g (b i) = b i)
          ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) x = x) /\
     (!f io bt.
        1 <= f /\
        (!ga. ga IN group_carrier (local_layer_group k mm p f)
              ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                    (t,ys,ts) (gal ga,ga)) /\
        (!ga ga'. ga IN group_carrier (local_layer_group k mm p f) /\
                  ga' IN group_carrier (local_layer_group k mm p f)
                  ==> gal (ga o ga') = gal ga o gal ga') /\
        (!ga y. ga IN group_carrier (local_layer_group k mm p f) /\
                y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) /\
                group_pow (curve_pic0 (k,l) h) y p =
                group_id (curve_pic0 (k,l) h)
                ==> IMAGE (frag_extend (frag_of o IMAGE (gal ga))) y = y) /\
        (!y j. y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt)) /\
               group_pow (curve_pic0 (k,l) h) y p =
               group_id (curve_pic0 (k,l) h) /\ j < t
               ==> ring_pow k (io y j) p = ring_1 k) /\
        (!y y' j.
               y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt)) /\
               group_pow (curve_pic0 (k,l) h) y p =
               group_id (curve_pic0 (k,l) h) /\
               y' IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) /\
               group_pow (curve_pic0 (k,l) h) y' p =
               group_id (curve_pic0 (k,l) h) /\ j < t
               ==> io (group_mul (curve_pic0 (k,l) h) y y') j =
                   ring_mul k (io y j) (io y' j)) /\
        (!c. (!j. j < t
                  ==> c j IN ring_carrier k /\ ring_pow k (c j) p = ring_1 k)
             ==> ?!y. y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1)
                             (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
                      group_pow (curve_pic0 (k,l) h) y p =
                      group_id (curve_pic0 (k,l) h) /\
                      !j. j < t ==> io y j = c j) /\
        (!j. j < t
             ==> bt j IN ring_carrier k /\
                 ring_unit (local_layer_ring k v mm p f)
                           (ring_pow k (bt j) p))
        ==> ?w. w IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) /\
                (!ga. ga IN group_carrier (local_layer_group k mm p f)
                      ==> IMAGE (frag_extend (frag_of o IMAGE (gal ga)))
                            (group_pow (curve_pic0 (k,l) h) w p) =
                          group_pow (curve_pic0 (k,l) h) w p) /\
                (!ga j. ga IN group_carrier (local_layer_group k mm p f) /\
                        j < t
                        ==> io (group_div (curve_pic0 (k,l) h)
                                 (IMAGE (frag_extend
                                          (frag_of o IMAGE (gal ga))) w) w)
                               j =
                            ring_div k (ga (bt j)) (bt j)))
     ==> ?w. w IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) /\
             !g. g IN group_carrier (local_layer_inertia k v mm p)
                 ==> IMAGE (frag_extend (frag_of o IMAGE (gal g)))
                       (group_div (curve_pic0 (k,l) h) x w) =
                     group_div (curve_pic0 (k,l) h) x w`,
  let gdm = GROUP_RULE
   `!G (a:Y) x.
        a IN group_carrier G /\ x IN group_carrier G
        ==> group_mul G (group_div G a x) x = a`
  and gma = GROUP_RULE
   `!G (c:Y) a x.
        c IN group_carrier G /\ a IN group_carrier G /\ x IN group_carrier G
        ==> group_div G (group_mul G c a) x =
            group_mul G c (group_div G a x)`
  and fleq = prove
   (`!(f:A ring) x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(y = ring_0 f) /\ ring_div f x y = ring_1 f
        ==> x = y`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "qb pp p2 vlo cov g0 dat aut gmul iw xJ xp un fix kum" THEN
  MG_GP_USE_TAC ["qb"; "pp"; "vlo"; "cov"; "g0"; "dat"; "aut"; "gmul"; "iw"]
   (fun l ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_GP_ACTION
                  (end_itlist CONJ l)) in
      MAP_EVERY (fun (lab,i) -> LABEL_TAC lab (el i ths))
       ["hom",0; "amul",1; "aid",2; "k0a",3; "inv",4]) THEN
  MG_GP_USE_TAC ["qb"; "pp"; "vlo"] (fun l ->
    let ths = CONJUNCTS(MATCH_MP LOCAL_PLACE_GROUPS (end_itlist CONJ l)) in
    MAP_EVERY (fun (lab,i) -> LABEL_TAC lab (el i ths))
     ["dgal",0; "idec",1; "i1c",2; "gfd",3; "i1g",4] THEN
    X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 (LABEL_TAC "zk") (LABEL_TAC "zo"))
     (MATCH_MP LOCAL_PLACE_PRIME_ROOT (end_itlist CONJ l))) THEN
  MG_GP_USE_TAC ["qb"; "pp"; "vlo"; "cov"; "zk"; "zo"] (fun l ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_QBAR_PRIME_FACTS
                (end_itlist CONJ l)) in
    MAP_EVERY (fun (lab,i) -> LABEL_TAC lab (el i ths))
     ["pp0",0; "pp1",1; "lamk",2; "lamp",3; "base",4]) THEN
  MG_GP_USE_TAC
   ["cov"; "g0"; "dat"; "pp"; "p2"; "pp0"; "pp1"; "lamk"; "lamp"; "base"]
   (fun l -> LABEL_TAC "hsz" (MATCH_MP CURVE_COVER_K0_TORSION_CARD
                (end_itlist CONJ l))) THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "fk" (el 0 fs) THEN
    LABEL_TAC "ab" (MP (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                         ABELIAN_CURVE_PIC0) (el 1 fs)) THEN
    LABEL_TAC "vsub" (CONJUNCT1(CONJUNCT2(REWRITE_RULE[valuation_subring]
      (el 4 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))))) THEN
    LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  USE_THEN "ksub" (LABEL_TAC "kJ" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "pp" (LABEL_TAC "pn0" o MATCH_MP PRIME_IMP_NZ) THEN
  MG_GP_USE_TAC ["ab"; "ksub"] (fun l ->
    LABEL_TAC "hsub" (SPEC `p:num`
      (MATCH_MP SUBGROUP_OF_POWER_KERNEL (end_itlist CONJ l)))) THEN
  MP_TAC(ISPECL
   [`curve_pic0 (k:A ring,l:B ring) h`;
    `{y | y IN curve_cover_k0 (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1)
                 (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
          group_pow (curve_pic0 (k,l) h) y p =
          group_id (curve_pic0 (k,l) h)}`;
    `k:A ring`; `p:num`; `t:num`; `z:A`]
   PRIME_EXPONENT_SUBGROUP_ROOT_COORDINATES) THEN
  ANTS_TAC THENL
   [MG_GP_USE_TAC ["ab"; "hsub"; "pp"; "hsz"; "fk"; "zk"; "zo"] (function
      [ab; hsub; pp; hsz; fk; zk; zo] ->
        REWRITE_TAC[ab; hsub; pp; hsz; zk; zo;
                    MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN fk]
    | _ -> NO_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `io:((B->bool)frag->bool)->num->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "io1")
     (CONJUNCTS_THEN2 (LABEL_TAC "io2") (LABEL_TAC "io3")))) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_unit (subring_generated k (v:A->bool)) (u i) /\
            (!g. g IN group_carrier (local_layer_inertia k v mm p)
                 ==> g ((u:num->A) i) = u i)`
  (LABEL_TAC "un2") THENL
   [X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun il -> USE_THEN "un" (fun th -> MP_TAC(MATCH_MP th il))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MG_GP_USE_TAC
   ["qb"; "pp"; "p2"; "vlo"; "cov"; "g0"; "dat"; "aut"; "un2"] (fun l ->
    X_CHOOSE_THEN `f:num` (CONJUNCTS_THEN2 (LABEL_TAC "f1")
      (CONJUNCTS_THEN2 (LABEL_TAC "gff") (LABEL_TAC "unf")))
     (MATCH_MP CURVE_COVER_GP_LAYER (end_itlist CONJ l))) THEN
  SUBGOAL_THEN
   `!i. i < n ==> (b:num->A) i IN ring_carrier k /\ ~(b i = ring_0 k)`
  (LABEL_TAC "b0") THENL
   [X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun il -> USE_THEN "un" (fun th -> MP_TAC(MATCH_MP th il))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
      (ASSUME_TAC o CONJUNCT1))) THEN
    USE_THEN "vsub" (fun th ->
      REWRITE_TAC[MATCH_MP RING_UNIT_SUBRING_GENERATED th]) THEN
    USE_THEN "fk" (fun th -> REWRITE_TAC[MATCH_MP FIELD_UNIT th]) THEN
    ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (local_layer_inertia k v mm p)
        ==> g IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) mm) /\
            g IN group_carrier
                  (decomposition_group (subfield_generated k {},k) I mm) /\
            ring_homomorphism (k:A ring,k) g /\
            (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                 ==> g z = z)`
  (LABEL_TAC "i1f") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MG_GP_USE_TAC ["i1c"; "idec"; "dgal"] (function
      [i1c; idec; dgal] ->
        FIRST_ASSUM(fun g1 ->
          let gi,gz = CONJ_PAIR(EQ_MP (SPEC `g:A->A` i1c) g1) in
          let gd = CONJUNCT1(MATCH_MP idec gi) in
          let gg = CONJUNCT1(MATCH_MP dgal gd) in
          REWRITE_TAC[gi; gd; gz;
                      MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM gg])
    | _ -> NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) mm)
        ==> group_div (curve_pic0 (k,l) (h:A->B))
              (IMAGE (frag_extend (frag_of o IMAGE ((gal:(A->A)->B->B) g)))
                     x) x IN
            curve_cover_k0 (k,l) h v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
              (curve_cover_nodes m (xs,xt)) /\
            group_pow (curve_pic0 (k,l) h)
              (group_div (curve_pic0 (k,l) h)
                (IMAGE (frag_extend (frag_of o IMAGE (gal g))) x) x) p =
            group_id (curve_pic0 (k,l) h)`
  (LABEL_TAC "cH") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_THEN(LABEL_TAC "gI") THEN CONJ_TAC THENL
     [USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      MG_GP_USE_TAC ["gI"; "idec"; "hom"; "xJ"; "xp"; "ab"] (function
        [gI; idec; hom; xJ; xp; ab] ->
          let hm = MATCH_MP hom (CONJUNCT1(MATCH_MP idec gI)) in
          let hr = CONJUNCTS(REWRITE_RULE
                    [group_homomorphism; SUBSET; FORALL_IN_IMAGE] hm) in
          let axJ = MATCH_MP (el 0 hr) xJ in
          REWRITE_TAC
           [MATCH_MP ABELIAN_GROUP_DIV_POW (CONJ ab (CONJ axJ xJ));
            GSYM(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW hm) xJ);
            xp; el 1 hr] THEN
          SIMP_TAC[GROUP_DIV_REFL; GROUP_ID]
      | _ -> NO_TAC)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> (io:((B->bool)frag->bool)->num->A)
              (group_id (curve_pic0 (k,l) (h:A->B))) j = ring_1 k`
  (LABEL_TAC "ioid") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jt") THEN
    MATCH_MP_TAC FIELD_ROOT_OF_UNITY_IDEMPOTENT THEN EXISTS_TAC `p:num` THEN
    SUBGOAL_THEN
     `group_id (curve_pic0 (k,l) (h:A->B)) IN
      curve_cover_k0 (k,l) h v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\
      group_pow (curve_pic0 (k,l) h) (group_id (curve_pic0 (k,l) h)) p =
      group_id (curve_pic0 (k,l) h) /\
      j < t`
    (LABEL_TAC "idh") THENL
     [REWRITE_TAC[GROUP_POW_ID] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MG_GP_USE_TAC ["fk"; "io1"; "io2"; "idh"; "pn0"] (function
      [fk; io1; io2; idh; pn0] ->
        let a = MATCH_MP io1 idh in
        let m = MATCH_MP io2
                 (CONJ (CONJUNCT1 idh)
                       (CONJ (CONJUNCT1(CONJUNCT2 idh)) idh)) in
        REWRITE_TAC
         [fk; pn0; a;
          SYM(REWRITE_RULE
               [MATCH_MP GROUP_MUL_LID
                 (ISPEC `curve_pic0 (k:A ring,l:B ring) h` GROUP_ID)] m)]
    | _ -> NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ee. !j. j < t
             ==> !g. g IN group_carrier (local_layer_inertia k v mm p)
                     ==> (io:((B->bool)frag->bool)->num->A)
                           (group_div (curve_pic0 (k,l) (h:A->B))
                             (IMAGE (frag_extend
                               (frag_of o IMAGE ((gal:(A->A)->B->B) g))) x)
                             x) j =
                         ring_product k {i | i < n}
                           (\i. ring_pow k (ring_div k (g ((b:num->A) i))
                                                       (b i))
                                          (ee j i))`
  (X_CHOOSE_THEN `ee:num->num->num` (LABEL_TAC "ee")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `j < t` THENL
     [POP_ASSUM(LABEL_TAC "jt") THEN
      USE_THEN "jt" (fun th -> REWRITE_TAC[th]);
      POP_ASSUM(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `p:num`; `local_layer_inertia (k:A ring) v mm p`;
      `\(i:num) (g:A->A). ring_div k (g ((b:num->A) i)) (b i)`; `n:num`;
      `\g:A->A. (io:((B->bool)frag->bool)->num->A)
                 (group_div (curve_pic0 (k,l) (h:A->B))
                   (IMAGE (frag_extend
                     (frag_of o IMAGE ((gal:(A->A)->B->B) g))) x) x) j`]
     GROUP_CHARACTER_SPAN) THEN
    REWRITE_TAC[LOCAL_LAYER_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "fk" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pp" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `g:A->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "il") (LABEL_TAC "g1")) THEN
      MATCH_MP_TAC FIELD_KUMMER_QUOTIENT_ROOT THEN
      MG_GP_USE_TAC ["fk"; "i1f"; "g1"; "b0"; "il"; "un"] (function
        [fk; i1f; g1; b0; il; un] ->
          let gf = CONJUNCTS(MATCH_MP i1f g1) in
          let u4 = CONJUNCTS(MATCH_MP un il) in
          REWRITE_TAC[fk; el 2 gf; MATCH_MP b0 il; el 1 u4;
                      MATCH_MP (el 3 u4) g1]
      | _ -> NO_TAC);
      MAP_EVERY X_GEN_TAC [`i:num`; `g:A->A`; `g':A->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "il")
       (CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "g2"))) THEN
      MATCH_MP_TAC FIELD_KUMMER_QUOTIENT_COMPOSE THEN
      MG_GP_USE_TAC ["fk"; "i1f"; "g1"; "g2"; "b0"; "il"; "un"] (function
        [fk; i1f; g1; g2; b0; il; un] ->
          let gf = CONJUNCTS(MATCH_MP i1f g1)
          and gf' = CONJUNCTS(MATCH_MP i1f g2) in
          let u4 = CONJUNCTS(MATCH_MP un il) in
          let bb = MATCH_MP b0 il in
          let e1 = el 1 u4 and e2 = MATCH_MP (el 3 u4) g2 in
          let fx' = TRANS (TRANS (AP_TERM `g':A->A` e1) e2) (SYM e1) in
          let rt = MATCH_MP FIELD_KUMMER_QUOTIENT_ROOT
                    (CONJ fk (CONJ (el 2 gf') (CONJ (CONJUNCT1 bb)
                      (CONJ (CONJUNCT2 bb) fx')))) in
          REWRITE_TAC[fk; el 2 gf; el 2 gf'; bb; MATCH_MP (el 3 gf) rt]
      | _ -> NO_TAC);
      X_GEN_TAC `g:A->A` THEN DISCH_THEN(LABEL_TAC "g1") THEN
      USE_THEN "io1" MATCH_MP_TAC THEN
      USE_THEN "jt" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cH" MATCH_MP_TAC THEN
      MG_GP_USE_TAC ["i1f"; "g1"] (function
        [i1f; g1] -> ACCEPT_TAC(CONJUNCT1(MATCH_MP i1f g1))
      | _ -> NO_TAC);
      MAP_EVERY X_GEN_TAC [`g:A->A`; `g':A->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "g2")) THEN
      MG_GP_USE_TAC
       ["i1f"; "g1"; "g2"; "hom"; "amul"; "xJ"; "cH"; "kJ"; "aut"; "io1";
        "io2"; "jt"; "qb"; "pp"; "p2"; "vlo"; "cov"; "g0"; "dat"] (function
        [i1f; g1; g2; hom; amul; xJ; cH; kJ; aut; io1; io2; jt; qb; pp; p2;
         vlo; cov; g0; dat] ->
          let gf = CONJUNCTS(MATCH_MP i1f g1)
          and gf' = CONJUNCTS(MATCH_MP i1f g2) in
          let gD = el 1 gf and gD' = el 1 gf' in
          let hm = MATCH_MP hom gD and hm' = MATCH_MP hom gD' in
          let hr = CONJUNCTS(REWRITE_RULE
                    [group_homomorphism; SUBSET; FORALL_IN_IMAGE] hm)
          and hr' = CONJUNCTS(REWRITE_RULE
                    [group_homomorphism; SUBSET; FORALL_IN_IMAGE] hm') in
          let axJ = MATCH_MP (el 0 hr) xJ
          and axJ' = MATCH_MP (el 0 hr') xJ in
          let cH1 = MATCH_MP cH (el 0 gf)
          and cH2 = MATCH_MP cH (el 0 gf') in
          let cJ' = MATCH_MP kJ (CONJUNCT1 cH2) in
          let e1 = SPEC `x:(B->bool)frag->bool`
                    (MATCH_MP amul (CONJ gD gD')) in
          let e2 = MATCH_MP gdm (CONJ axJ' xJ) in
          let e3 = MATCH_MP (el 3 hr) (CONJ cJ' xJ) in
          let e4 = MATCH_MP CURVE_COVER_GP_TORSION_FIXED
                    (end_itlist CONJ
                      [qb; pp; p2; vlo; cov; g0; dat; g1; MATCH_MP aut gD;
                       CONJUNCT1 cH2; CONJUNCT2 cH2]) in
          let e5 = MATCH_MP gma (CONJ cJ' (CONJ axJ xJ)) in
          let m2 = MATCH_MP io2
                    (CONJ (CONJUNCT1 cH2) (CONJ (CONJUNCT2 cH2)
                      (CONJ (CONJUNCT1 cH1) (CONJ (CONJUNCT2 cH1) jt)))) in
          let k1 = CONJUNCT1(MATCH_MP io1
                    (CONJ (CONJUNCT1 cH1) (CONJ (CONJUNCT2 cH1) jt)))
          and k2 = CONJUNCT1(MATCH_MP io1
                    (CONJ (CONJUNCT1 cH2) (CONJ (CONJUNCT2 cH2) jt))) in
          REWRITE_TAC[e1] THEN
          GEN_REWRITE_TAC
           (LAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV) [SYM e2] THEN
          REWRITE_TAC[e3; e4; e5; m2] THEN
          MATCH_MP_TAC RING_MUL_SYM THEN REWRITE_TAC[k1; k2]
      | _ -> NO_TAC);
      X_GEN_TAC `g:A->A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "tv")) THEN
      SUBGOAL_THEN `!i. i < n ==> (g:A->A) ((b:num->A) i) = b i`
      (LABEL_TAC "gb") THENL
       [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "il") THEN
        MATCH_MP_TAC fleq THEN EXISTS_TAC `k:A ring` THEN
        MG_GP_USE_TAC ["fk"; "i1f"; "g1"; "b0"; "il"; "tv"] (function
          [fk; i1f; g1; b0; il; tv] ->
            let bb = MATCH_MP b0 il in
            REWRITE_TAC
             [fk; bb; MATCH_MP tv il;
              MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
               (CONJ (el 2 (CONJUNCTS(MATCH_MP i1f g1))) (CONJUNCT1 bb))]
        | _ -> NO_TAC);
        ALL_TAC] THEN
      MG_GP_USE_TAC ["i1f"; "g1"; "gb"; "fix"; "xJ"; "ioid"; "jt"] (function
        [i1f; g1; gb; fix; xJ; ioid; jt] ->
          let gf = CONJUNCTS(MATCH_MP i1f g1) in
          REWRITE_TAC
           [MATCH_MP fix (CONJ (el 0 gf) (CONJ (el 3 gf) gb));
            MATCH_MP GROUP_DIV_REFL xJ; MATCH_MP ioid jt]
      | _ -> NO_TAC)];
    ALL_TAC] THEN
  USE_THEN "kum" (MP_TAC o SPECL
   [`f:num`; `io:((B->bool)frag->bool)->num->A`;
    `\j:num. ring_product k {i | i < n}
               (\i. ring_pow k ((b:num->A) i) (ee j i))`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPLICATE_TAC 7 (CONJ_TAC THENL
     [FIRST(map (fun l -> USE_THEN l ACCEPT_TAC) ["f1"; "gff"; "io2"; "io3"])
      ORELSE
      (REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
         MG_GP_USE_TAC ["gfd"; "aut"; "gmul"; "io1"] (function
           [gfd; aut; gmul; io1] ->
             FIRST
              [(fun gl -> ACCEPT_TAC(MATCH_MP aut (MATCH_MP gfd th)) gl);
               (fun gl -> ACCEPT_TAC(MATCH_MP gmul
                  (CONJ (MATCH_MP gfd (CONJUNCT1 th))
                        (MATCH_MP gfd (CONJUNCT2 th)))) gl);
               (fun gl -> ACCEPT_TAC(CONJUNCT2(MATCH_MP io1 th)) gl)]
         | _ -> NO_TAC)));
      ALL_TAC]) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jt") THEN
    REWRITE_TAC[RING_PRODUCT] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `\i:num. ring_pow k ((b:num->A) i) (ee (j:num) i)`;
      `{i:num | i < n}`; `p:num`] RING_PRODUCT_POW) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`k:A ring`; `\y:A. ring_unit (local_layer_ring (k:A ring) v mm p f) y`]
     RING_PRODUCT_CLOSED)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `local_layer_ring (k:A ring) v mm p f` RING_UNIT_1) THEN
      REWRITE_TAC[LOCAL_LAYER_RING];
      MAP_EVERY X_GEN_TAC [`y1:A`; `y2:A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`local_layer_ring (k:A ring) v mm p f`; `y1:A`; `y2:A`]
        RING_UNIT_MUL) THEN
      ASM_REWRITE_TAC[LOCAL_LAYER_RING];
      X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "il") THEN
      SUBGOAL_THEN
       `ring_pow k (ring_pow k ((b:num->A) i) (ee (j:num) i)) p =
        ring_pow k (u i) (ee j i)`
      SUBST1_TAC THENL
       [MG_GP_USE_TAC ["un"; "il"] (function
          [un; il] ->
            let u4 = CONJUNCTS(MATCH_MP un il) in
            REWRITE_TAC[SYM(el 1 u4)] THEN
            SIMP_TAC[RING_POW_POW; el 2 u4] THEN AP_TERM_TAC THEN
            MATCH_ACCEPT_TAC MULT_SYM
        | _ -> NO_TAC);
        MG_GP_USE_TAC ["unf"; "il"] (function
          [unf; il] ->
            MP_TAC(SPEC `(ee:num->num->num) j i`
              (MATCH_MP RING_UNIT_POW (MATCH_MP unf il)))
        | _ -> NO_TAC) THEN
        REWRITE_TAC[LOCAL_LAYER_RING]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(B->bool)frag->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "wK")
     (CONJUNCTS_THEN2 (LABEL_TAC "wfix") (LABEL_TAC "wio")))) THEN
  EXISTS_TAC `w:(B->bool)frag->bool` THEN
  USE_THEN "wK" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `g:A->A` THEN DISCH_THEN(LABEL_TAC "g1") THEN
  MG_GP_USE_TAC
   ["i1f"; "g1"; "i1g"; "f1"; "hom"; "kJ"; "wK"; "xJ"; "k0a"; "ksub"; "cH";
    "ab"; "wfix"; "wio"; "fk"; "b0"; "ee"; "io1"; "io3"] (function
    [i1f; g1; i1g; f1; hom; kJ; wK; xJ; k0a; ksub; cH; ab; wfix; wio; fk; b0;
     ee; io1; io3] ->
      let gf = CONJUNCTS(MATCH_MP i1f g1) in
      let gI = el 0 gf and gD = el 1 gf and ghom = el 2 gf in
      let gGf = MATCH_MP i1g (CONJ f1 g1) in
      let hm = MATCH_MP hom gD in
      let hr = CONJUNCTS(REWRITE_RULE
                [group_homomorphism; SUBSET; FORALL_IN_IMAGE] hm) in
      let wJ = MATCH_MP kJ wK in
      let axJ = MATCH_MP (el 0 hr) xJ and awJ = MATCH_MP (el 0 hr) wJ in
      let awK = MATCH_MP k0a (CONJ gD wK) in
      let cwK = MATCH_MP IN_SUBGROUP_DIV (CONJ ksub (CONJ awK wK)) in
      let cx = MATCH_MP cH gI in
      let cxJ = MATCH_MP kJ (CONJUNCT1 cx) in
      let wpJ = SPEC `p:num` (MATCH_MP GROUP_POW wJ) in
      let cwp =
        let t1 = SPEC `p:num` (MATCH_MP ABELIAN_GROUP_DIV_POW
                   (CONJ ab (CONJ awJ wJ))) in
        let t2 = SPEC `p:num`
                   (MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW hm) wJ) in
        let t3 = MATCH_MP wfix gGf in
        let t4 = MATCH_MP GROUP_DIV_REFL wpJ in
        REWRITE_RULE[SYM t2; t3; t4] t1 in
      let jv = `j:num` in
      let jt = ASSUME `(j:num) < t` in
      let a1 = MATCH_MP wio (CONJ gGf jt) in
      let a2 = SPEC `(ee:num->num->num) j`
                (MATCH_MP FIELD_KUMMER_QUOTIENT_PRODUCT
                  (CONJ fk (CONJ ghom b0))) in
      let a3 = MATCH_MP (MATCH_MP ee jt) g1 in
      let alleq = GEN jv (DISCH `(j:num) < t`
                    (TRANS (TRANS a1 a2) (SYM a3))) in
      let u3 = BETA_RULE(SPEC (mk_abs(jv,lhand(concl a3))) io3) in
      let ante = GEN jv (DISCH `(j:num) < t` (MATCH_MP io1
                   (CONJ (CONJUNCT1 cx) (CONJ (CONJUNCT2 cx) jt)))) in
      let uq = CONJUNCT2(REWRITE_RULE[EXISTS_UNIQUE_THM] (MP u3 ante)) in
      let ceq = MATCH_MP uq
                 (CONJ (CONJ cwK (CONJ cwp alleq))
                       (CONJ (CONJUNCT1 cx) (CONJ (CONJUNCT2 cx)
                         (GEN jv (DISCH `(j:num) < t`
                           (REFL (lhand(concl a3)))))))) in
      let d1 = MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_DIV hm) (CONJ xJ wJ) in
      let d2 = SYM(MATCH_MP gdm (CONJ axJ xJ)) in
      let d3 = SYM(MATCH_MP gdm (CONJ awJ wJ)) in
      let d4 = MATCH_MP ABELIAN_GROUP_DIV_MUL_LCANCEL
                (CONJ ab (CONJ xJ (CONJ wJ cxJ))) in
      REWRITE_TAC[d1] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [d2] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [d3] THEN
      REWRITE_TAC[ceq; d4]
  | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The average over the inertia group. A class y with p y in K0 that I1      *)
(* fixes differs by a class of K0 from a class that I fixes: the orbit of y  *)
(* under I has fewer than p elements (s y depends on s z only, z of order    *)
(* p, and s z is a p-th root of 1 other than 1), and s y - y lies in K0 for  *)
(* s in I (GROUP_ACTION_AVERAGE_PRIME).                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GP_AVERAGE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm gal y.
     qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!g. g IN group_carrier
                (decomposition_group (subfield_generated k {},k) I mm)
          ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                (t,ys,ts) (gal g,g)) /\
     (!g g'. g IN group_carrier
                   (decomposition_group (subfield_generated k {},k) I mm) /\
             g' IN group_carrier
                    (decomposition_group (subfield_generated k {},k) I mm)
             ==> gal (g o g') = gal g o gal g') /\
     (!g f. g IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) mm) /\ f IN w1
            ==> gal g f IN w1 /\ r1 (gal g f) = r1 f) /\
     y IN group_carrier (curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) y p IN
     curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) /\
     (!g. g IN group_carrier (local_layer_inertia k v mm p)
          ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) y = y)
     ==> ?y'. y' IN group_carrier (curve_pic0 (k,l) h) /\
              (!g. g IN group_carrier
                         (inertia_group (subfield_generated k {},k) I
                            (subring_generated k v) mm)
                   ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) y' =
                       y') /\
              group_div (curve_pic0 (k,l) h) y y' IN
              curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                (curve_cover_nodes m (xs,xt))`,
  let grp = GROUP_RULE
   `!G (g:Y) g1.
        g IN group_carrier G /\ g1 IN group_carrier G
        ==> group_mul G g (group_mul G (group_inv G g) g1) = g1` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "qb pp vlo cov g0 dat aut gmul iw yJ ypK yfix" THEN
  MG_GP_USE_TAC ["qb"; "pp"; "vlo"; "cov"; "g0"; "dat"; "aut"; "gmul"; "iw"]
   (fun l ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_GP_ACTION
                  (end_itlist CONJ l)) in
      MAP_EVERY (fun (lab,i) -> LABEL_TAC lab (el i ths))
       ["hom",0; "amul",1; "aid",2; "inv",4]) THEN
  MG_GP_USE_TAC ["qb"; "pp"; "vlo"] (fun l ->
    let ths = CONJUNCTS(MATCH_MP LOCAL_PLACE_GROUPS (end_itlist CONJ l)) in
    MAP_EVERY (fun (lab,i) -> LABEL_TAC lab (el i ths))
     ["dgal",0; "idec",1; "i1c",2] THEN
    X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 (LABEL_TAC "zk") (LABEL_TAC "zo"))
     (MATCH_MP LOCAL_PLACE_PRIME_ROOT (end_itlist CONJ l))) THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "fk" (el 0 fs) THEN
    LABEL_TAC "ab" (MP (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                         ABELIAN_CURVE_PIC0) (el 1 fs)) THEN
    LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  USE_THEN "pp" (fun th ->
    LABEL_TAC "pn0" (MATCH_MP PRIME_IMP_NZ th) THEN
    LABEL_TAC "p2le" (MATCH_MP PRIME_GE_2 th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z1") (LABEL_TAC "zp")) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "fk" (ACCEPT_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN);
    DISCH_THEN(LABEL_TAC "rsz" o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`inertia_group (subfield_generated (k:A ring) {},k) I
       (subring_generated k v) mm`;
    `curve_pic0 (k:A ring,l:B ring) h`;
    `curve_cover_k0 (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt))`;
    `\g:A->A. IMAGE (frag_extend (frag_of o IMAGE ((gal:(A->A)->B->B) g)))`;
    `y:(B->bool)frag->bool`; `p:num`; `\g:A->A. g (z:A)`;
    `{c | c IN ring_carrier k /\ ring_pow k c p = ring_1 k} DELETE
     ring_1 (k:A ring)`]
   GROUP_ACTION_AVERAGE_PRIME) THEN
  REWRITE_TAC[CONJUNCT2 INERTIA_GROUP] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPLICATE_TAC 3 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_THEN(fun gI ->
      MG_GP_USE_TAC ["hom"; "idec"] (function
        [hom; idec] ->
          ACCEPT_TAC(MATCH_MP hom (CONJUNCT1(MATCH_MP idec gI)))
      | _ -> NO_TAC));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`g:A->A`; `g':A->A`; `c:(B->bool)frag->bool`] THEN
    DISCH_THEN(fun th ->
      MG_GP_USE_TAC ["amul"; "idec"] (function
        [amul; idec] ->
          ACCEPT_TAC(SPEC `c:(B->bool)frag->bool` (MATCH_MP amul
           (CONJ (CONJUNCT1(MATCH_MP idec (CONJUNCT1 th)))
                 (CONJUNCT1(MATCH_MP idec (CONJUNCT1(CONJUNCT2 th)))))))
      | _ -> NO_TAC));
    ALL_TAC] THEN
  REPLICATE_TAC 3 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_THEN(fun gI ->
      MG_GP_USE_TAC ["inv"; "yJ"; "ypK"] (function
        [inv; yJ; ypK] ->
          ACCEPT_TAC(MATCH_MP inv (CONJ gI (CONJ yJ ypK)))
      | _ -> NO_TAC));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_DELETE] THEN
    USE_THEN "rsz" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "rsz" (fun th ->
      SIMP_TAC[CARD_DELETE; REWRITE_RULE[HAS_SIZE] th]) THEN
    REWRITE_TAC[IN_ELIM_THM; RING_1; RING_POW_ONE] THEN
    USE_THEN "pn0" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_THEN(LABEL_TAC "gI") THEN
    REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
    MG_GP_USE_TAC ["gI"; "idec"; "dgal"; "zk"; "zp"; "z1"] (function
      [gI; idec; dgal; zk; zp; z1] ->
        let gG = CONJUNCT1(MATCH_MP dgal (CONJUNCT1(MATCH_MP idec gI))) in
        let root = MATCH_MP GALOIS_GROUP_ROOT_OF_UNITY
                    (CONJ gG (CONJ zk zp)) in
        let hom1 = MATCH_MP RING_HOMOMORPHISM_1
                    (MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM gG) in
        let inj = MATCH_MP PERMUTES_INJECTIVE
                   (MATCH_MP GALOIS_GROUP_PERMUTES gG) in
        REWRITE_TAC[root] THEN
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM hom1] THEN
        REWRITE_TAC[inj; z1]
    | _ -> NO_TAC);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `g':A->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gI")
   (CONJUNCTS_THEN2 (LABEL_TAC "gI'") (LABEL_TAC "eq"))) THEN
  MG_GP_USE_TAC ["gI"; "gI'"; "eq"; "idec"; "dgal"] (function
    [gI; gI'; eq; idec; dgal] ->
      let ops = CONJUNCT2 INERTIA_GROUP in
      let iI = REWRITE_RULE[ops]
                (MATCH_MP GROUP_MUL (CONJ (MATCH_MP GROUP_INV gI) gI')) in
      let li = REWRITE_RULE[ops] (MATCH_MP GROUP_MUL_LINV gI) in
      let gi = REWRITE_RULE[ops] (MATCH_MP grp (CONJ gI gI')) in
      let iz = REWRITE_RULE[eq]
                (REWRITE_RULE[o_THM; I_THM] (AP_THM li `z:A`)) in
      let iD = CONJUNCT1(MATCH_MP idec iI) in
      let ih = MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM
                (CONJUNCT1(MATCH_MP dgal iD)) in
      LABEL_TAC "iI" iI THEN LABEL_TAC "gi" gi THEN LABEL_TAC "iz" iz THEN
      LABEL_TAC "iD" iD THEN LABEL_TAC "ih" ih
  | _ -> NO_TAC) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k /\ ring_pow k c p = ring_1 k
        ==> (inverse (g:A->A) o (g':A->A)) c = c`
  (LABEL_TAC "ifix") THENL
   [X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `z:A`; `c:A`]
      INTEGRAL_DOMAIN_PRIME_ROOT_OF_UNITY_POWER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "fk" (ACCEPT_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN);
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (SUBST1_TAC o CONJUNCT2)) THEN
    MG_GP_USE_TAC ["ih"; "zk"; "iz"] (function
      [ih; zk; iz] ->
        REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW ih) zk] THEN
        REWRITE_TAC[o_THM; iz]
    | _ -> NO_TAC);
    ALL_TAC] THEN
  MG_GP_USE_TAC
   ["iI"; "ifix"; "i1c"; "yfix"; "amul"; "idec"; "gI"; "iD"; "gi"] (function
    [iI; ifix; i1c; yfix; amul; idec; gI; iD; gi] ->
      let i1 = EQ_MP (SYM(SPEC `inverse (g:A->A) o (g':A->A)` i1c))
                     (CONJ iI ifix) in
      let fy = MATCH_MP yfix i1 in
      let am = SPEC `y:(B->bool)frag->bool`
                (MATCH_MP amul (CONJ (CONJUNCT1(MATCH_MP idec gI)) iD)) in
      ACCEPT_TAC(SYM(REWRITE_RULE[gi; fy] am))
  | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The end. In the setting of the main theorem, with the Kummer hypothesis   *)
(* as an antecedent: w in K0 with y = x - w fixed by I1 (the Kummer root);   *)
(* p y = - p w lies in K0, so the average over I gives y' fixed by I with    *)
(* y - y' in K0; then x - y' = w + (y - y') lies in K0, so it is a good      *)
(* class.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GP_END = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm gal n u b x.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!g. g IN group_carrier
                (decomposition_group (subfield_generated k {},k) I mm)
          ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                (t,ys,ts) (gal g,g)) /\
     (!g g'. g IN group_carrier
                   (decomposition_group (subfield_generated k {},k) I mm) /\
             g' IN group_carrier
                    (decomposition_group (subfield_generated k {},k) I mm)
             ==> gal (g o g') = gal g o gal g') /\
     (!g f. g IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) mm) /\ f IN w1
            ==> gal g f IN w1 /\ r1 (gal g f) = r1 f) /\
     x IN group_carrier (curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) x p = group_id (curve_pic0 (k,l) h) /\
     (!i. i < n
          ==> ring_unit (subring_generated k v) (u i) /\
              ring_pow k (b i) p = u i /\ b i IN ring_carrier k /\
              !g. g IN group_carrier (local_layer_inertia k v mm p)
                  ==> g (u i) = u i) /\
     (!g. g IN group_carrier
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) mm) /\
          (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k ==> g z = z) /\
          (!i. i < n ==> g (b i) = b i)
          ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) x = x) /\
     (!f io bt.
        1 <= f /\
        (!ga. ga IN group_carrier (local_layer_group k mm p f)
              ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                    (t,ys,ts) (gal ga,ga)) /\
        (!ga ga'. ga IN group_carrier (local_layer_group k mm p f) /\
                  ga' IN group_carrier (local_layer_group k mm p f)
                  ==> gal (ga o ga') = gal ga o gal ga') /\
        (!ga y. ga IN group_carrier (local_layer_group k mm p f) /\
                y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) /\
                group_pow (curve_pic0 (k,l) h) y p =
                group_id (curve_pic0 (k,l) h)
                ==> IMAGE (frag_extend (frag_of o IMAGE (gal ga))) y = y) /\
        (!y j. y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt)) /\
               group_pow (curve_pic0 (k,l) h) y p =
               group_id (curve_pic0 (k,l) h) /\ j < t
               ==> ring_pow k (io y j) p = ring_1 k) /\
        (!y y' j.
               y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt)) /\
               group_pow (curve_pic0 (k,l) h) y p =
               group_id (curve_pic0 (k,l) h) /\
               y' IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) /\
               group_pow (curve_pic0 (k,l) h) y' p =
               group_id (curve_pic0 (k,l) h) /\ j < t
               ==> io (group_mul (curve_pic0 (k,l) h) y y') j =
                   ring_mul k (io y j) (io y' j)) /\
        (!c. (!j. j < t
                  ==> c j IN ring_carrier k /\ ring_pow k (c j) p = ring_1 k)
             ==> ?!y. y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1)
                             (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
                      group_pow (curve_pic0 (k,l) h) y p =
                      group_id (curve_pic0 (k,l) h) /\
                      !j. j < t ==> io y j = c j) /\
        (!j. j < t
             ==> bt j IN ring_carrier k /\
                 ring_unit (local_layer_ring k v mm p f)
                           (ring_pow k (bt j) p))
        ==> ?w. w IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) /\
                (!ga. ga IN group_carrier (local_layer_group k mm p f)
                      ==> IMAGE (frag_extend (frag_of o IMAGE (gal ga)))
                            (group_pow (curve_pic0 (k,l) h) w p) =
                          group_pow (curve_pic0 (k,l) h) w p) /\
                (!ga j. ga IN group_carrier (local_layer_group k mm p f) /\
                        j < t
                        ==> io (group_div (curve_pic0 (k,l) h)
                                 (IMAGE (frag_extend
                                          (frag_of o IMAGE (gal ga))) w) w)
                               j =
                            ring_div k (ga (bt j)) (bt j)))
     ==> ?y. y IN group_carrier (curve_pic0 (k,l) h) /\
             (!g. g IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                           (subring_generated k v) mm)
                  ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) y = y) /\
             curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               (group_div (curve_pic0 (k,l) h) x y)`,
  let gdm = GROUP_RULE
   `!G (a:Y) x.
        a IN group_carrier G /\ x IN group_carrier G
        ==> group_mul G (group_div G a x) x = a`
  and gid = GROUP_RULE
   `!G (a:Y). a IN group_carrier G
              ==> group_div G (group_id G) a = group_inv G a` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "qb pp p2 vlo cov g0 dat aut gmul iw xJ xp un fix kum" THEN
  MG_GP_USE_TAC
   ["qb"; "pp"; "p2"; "vlo"; "cov"; "g0"; "dat"; "aut"; "gmul"; "iw"; "xJ";
    "xp"; "un"; "fix"; "kum"]
   (fun l ->
      X_CHOOSE_THEN `w:(B->bool)frag->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "wK") (LABEL_TAC "wfix"))
       (MATCH_MP CURVE_COVER_GP_KUMMER_ROOT (end_itlist CONJ l))) THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "ab" (MP (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                         ABELIAN_CURVE_PIC0) (el 1 fs)) THEN
    LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  MG_GP_USE_TAC ["ksub"; "wK"] (function
    [ksub; wK] ->
      LABEL_TAC "wJ" (MATCH_MP (REWRITE_RULE[SUBSET]
        (MATCH_MP SUBGROUP_OF_IMP_SUBSET ksub)) wK)
  | _ -> NO_TAC) THEN
  SUBGOAL_THEN
   `group_div (curve_pic0 (k,l) (h:A->B)) x w IN
    group_carrier (curve_pic0 (k,l) h) /\
    group_pow (curve_pic0 (k,l) h) (group_div (curve_pic0 (k,l) h) x w) p IN
    curve_cover_k0 (k,l) h v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt))`
  (CONJUNCTS_THEN2 (LABEL_TAC "yJ") (LABEL_TAC "ypK")) THENL
   [MG_GP_USE_TAC ["ksub"; "wK"; "wJ"; "xJ"; "xp"; "ab"] (function
      [ksub; wK; wJ; xJ; xp; ab] ->
        let wpK = SPEC `p:num` (MATCH_MP IN_SUBGROUP_POW (CONJ ksub wK)) in
        let wpJ = SPEC `p:num` (MATCH_MP GROUP_POW wJ) in
        REWRITE_TAC[MATCH_MP GROUP_DIV (CONJ xJ wJ);
                    MATCH_MP ABELIAN_GROUP_DIV_POW (CONJ ab (CONJ xJ wJ));
                    xp; MATCH_MP gid wpJ] THEN
        ACCEPT_TAC(MATCH_MP IN_SUBGROUP_INV (CONJ ksub wpK))
    | _ -> NO_TAC);
    ALL_TAC] THEN
  MG_GP_USE_TAC
   ["qb"; "pp"; "vlo"; "cov"; "g0"; "dat"; "aut"; "gmul"; "iw"; "yJ"; "ypK";
    "wfix"]
   (fun l ->
      X_CHOOSE_THEN `y':(B->bool)frag->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "zJ")
         (CONJUNCTS_THEN2 (LABEL_TAC "zfix") (LABEL_TAC "zK")))
       (MATCH_MP CURVE_COVER_GP_AVERAGE (end_itlist CONJ l))) THEN
  EXISTS_TAC `y':(B->bool)frag->bool` THEN
  MG_GP_USE_TAC ["zJ"; "zfix"; "zK"; "ksub"; "wK"; "wJ"; "xJ"; "ab"; "yJ"]
   (function
    [zJ; zfix; zK; ksub; wK; wJ; xJ; ab; yJ] ->
      let sw = MATCH_MP ABELIAN_GROUP_MUL_DIV_SWAP
                (CONJ ab (CONJ yJ (CONJ wJ zJ))) in
      let xe = MATCH_MP gdm (CONJ xJ wJ) in
      let mem = MATCH_MP IN_SUBGROUP_MUL (CONJ ksub (CONJ wK zK)) in
      let good = CONJUNCT1(REWRITE_RULE[curve_cover_k0; IN_ELIM_THM]
                  (REWRITE_RULE[xe] (REWRITE_RULE[SYM sw] mem))) in
      ACCEPT_TAC(CONJ zJ (CONJ zfix good))
  | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The interface and type_invention_error as they were.                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_gp_end_saved_interface;;
type_invention_error := mg_cover_gp_end_saved_tie;;
