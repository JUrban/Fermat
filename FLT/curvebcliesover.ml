(* ========================================================================= *)
(* Pullbacks and pushforwards of divisors lying over divisors under a        *)
(* constant field extension, with no new constant.                           *)
(* For k and k' algebraically closed (k of characteristic 0), l' = k'(l), m' *)
(* = k'(m) and phe the base change of ph : l -> m (phe o j = j2 o ph on l),  *)
(* a divisor de of l' (of m') lying over d (the coefficient of d at the      *)
(* place below at the places over places, 0 at the new places) has its       *)
(* pullback along phe (its pushforward) lying over the pullback along ph     *)
(* (the pushforward) of d.                                                   *)
(*                                                                           *)
(* Route (pointwise): the restrictions around the square commute             *)
(* (CURVE_BASE_CHANGE_COMAP_SQUARE), so the restriction v' of a place w' of  *)
(* m' over a place w of m lies over the restriction v of w. Places of l and  *)
(* m extend uniquely to l' and m' with the same orders (curvebcplaces.ml's   *)
(* CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED, here                         *)
(* CURVE_BASE_CHANGE_PLACE_OVER_UNIQUE), so with t of order 1 at v the order *)
(* of phe(j t) = j2(ph t) at w' gives e(w'/v') = e(w/v)                      *)
(* (CURVE_BASE_CHANGE_RAMIFICATION_INDEX_EQ, CURVE_ORD_RESTRICT twice). The  *)
(* restriction of a new place w' of m' to l' is new: were it over a place v  *)
(* of l, the restriction of w' to m would be proper and contain the          *)
(* constants, hence a place (CURVE_PLACE_RESTRICT_NE). For pushforwards      *)
(* (CURVE_DIVISOR_PUSHFORWARD_APPLY) all inertia degrees are 1               *)
(* (CURVE_RESIDUE_DEGREE_ONE_ALGCLOSED), the places in the support of de lie *)
(* over places of m (CURVE_BASE_CHANGE_SUPPORT_LIES_OVER), and restriction   *)
(* to m is a bijection from the support of de onto that of d                 *)
(* (ISUM_EQ_GENERAL) matching the summands, as the place of l' over v is     *)
(* unique.                                                                   *)
(*                                                                           *)
(* Some hypotheses are kept where the proofs do not need them: the pullback  *)
(* theorem uses neither ring_char k = 0, algebraically_closed_field k',      *)
(* curve_over (k',l') h', curve_over (k',m') h2', the two                    *)
(* curve_has_principal_divisors hypotheses nor the memberships of d and de   *)
(* in the divisor groups; the pushforward theorem uses neither               *)
(* finite_extension hypothesis, ring_char k = 0, curve_over (k',l') h' nor   *)
(* the two curve_has_principal_divisors hypotheses.                          *)
(* ========================================================================= *)

needs "FLT/curvebcplaces.ml";;

(* ------------------------------------------------------------------------- *)
(* Places and restrictions around the square                                 *)
(* ------------------------------------------------------------------------- *)

(* The two restrictions of a subset of m' to l around the square             *)
(* phe o j = j2 o ph agree                                                   *)
let CURVE_BASE_CHANGE_COMAP_SQUARE = prove
 (`!(l:B ring) (l':E ring) (m:C ring) (j:B->E) (j2:C->G) (ph:B->C)
    (phe:E->G) w w'.
        (!f. f IN ring_carrier l ==> j f IN ring_carrier l') /\
        (!f. f IN ring_carrier l ==> ph f IN ring_carrier m) /\
        (!f. f IN ring_carrier l ==> phe(j f) = j2(ph f)) /\
        {y | y IN ring_carrier m /\ j2 y IN w'} = w
        ==> {y | y IN ring_carrier l /\
                 j y IN {x | x IN ring_carrier l' /\ phe x IN w'}} =
            {x | x IN ring_carrier l /\ ph x IN w}`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* A place of l' over a place v of l has the orders of v on l, and it is the *)
(* only place over v (from CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED)      *)
let CURVE_BASE_CHANGE_PLACE_OVER_UNIQUE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v w.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        curve_over (k,l) h /\ curve_place (k,l) h v /\
        curve_place (k',l') h' w /\ {y | y IN ring_carrier l /\ j y IN w} = v
        ==> (!f. f IN ring_carrier l
                 ==> curve_ord l' w (j f) = curve_ord l v f) /\
            (!w'. curve_place (k',l') h' w' /\
                  {y | y IN ring_carrier l /\ j y IN w'} = v
                  ==> w' = w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
    CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:D->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "u"))))) THEN
  SUBGOAL_THEN `w:D->bool = w0` SUBST_ALL_TAC THENL
   [REMOVE_THEN "u" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `w':D->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "u" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Over an algebraically closed k, a place of a curve m over k has inertia   *)
(* degree 1 over its restriction to l                                        *)
let CURVE_RESIDUE_DEGREE_ONE_ALGCLOSED = prove
 (`!k l m (h:A->B) (h2:A->C) (ph:B->C) w.
        field_extension (k,l) h /\ field_extension (k,m) h2 /\
        algebraic_extension (l,m) ph /\
        (!c. c IN ring_carrier k ==> ph(h c) = h2 c) /\
        algebraically_closed_field k /\ curve_over (k,m) h2 /\
        curve_place (k,m) h2 w
        ==> residue_degree
             (subring_generated l {x | x IN ring_carrier l /\ ph x IN w},
              subring_generated m w) ph
             {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))} = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(ph:B->C) o (h:A->B)`; `h2:A->C`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `field_extension (l,m) (ph:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,m) ((ph:B->C) o (h:A->B)) w` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `ph:B->C`;
                 `{x | x IN ring_carrier l /\ (ph:B->C) x IN w}`; `w:C->bool`]
    CURVE_INERTIA_DEGREE_RATIONAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `ph:B->C`;
                   `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[IN_ELIM_THM];
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_over (k,m) (h2:A->C)` THEN REWRITE_TAC[curve_over] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

(* Around the square phe o j = j2 o ph, with j and j2 keeping the orders at  *)
(* the places, the ramification indices of w' over v' and of w over v agree *)
let CURVE_BASE_CHANGE_RAMIFICATION_INDEX_EQ = prove
 (`!k l m k' l' m' (h:A->B) (ph:B->C) (h':D->E) (phe:E->G) (j:B->E)
    (j2:C->G) v w v' w'.
        field_extension (k,l) h /\ field_extension (l,m) ph /\
        field_extension (k',l') h' /\ field_extension (l',m') phe /\
        field_extension (l,l') j /\ field_extension (m,m') j2 /\
        (!f. f IN ring_carrier l ==> phe(j f) = j2(ph f)) /\
        curve_place (k,l) h v /\ curve_place (k,m) (ph o h) w /\
        (!y. y IN ring_carrier l ==> (ph y IN w <=> y IN v)) /\
        curve_place (k',l') h' v' /\ curve_place (k',m') (phe o h') w' /\
        (!y. y IN ring_carrier l' ==> (phe y IN w' <=> y IN v')) /\
        (!f. f IN ring_carrier l
             ==> curve_ord l' v' (j f) = curve_ord l v f) /\
        (!g. g IN ring_carrier m
             ==> curve_ord m' w' (j2 g) = curve_ord m w g)
        ==> ramification_index
             (subring_generated l' v',subring_generated m' w') phe
             {y | y IN w' /\ (y = ring_0 m' \/ ~(ring_inv m' y IN w'))} =
            ramification_index
             (subring_generated l v,subring_generated m w) ph
             {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_ORD_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(j:B->E) t IN ring_carrier l' /\ (ph:B->C) t IN ring_carrier m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `l:B ring`; EXISTS_TAC `l:B ring`] THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':D ring`; `l':E ring`; `m':G ring`; `h':D->E`;
                 `phe:E->G`; `v':E->bool`; `w':G->bool`; `(j:B->E) t`]
    CURVE_ORD_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`;
                 `ph:B->C`; `v:B->bool`; `w:C->bool`; `t:B`]
    CURVE_ORD_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_MUL_RID] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN SMT_TAC[]);;

(* A place in the support of a divisor of m' that vanishes at the new places *)
(* lies over a place of m                                                    *)
let CURVE_BASE_CHANGE_SUPPORT_LIES_OVER = prove
 (`!k m k' m' (h2:A->C) (h2':D->G) (j2:C->G) de w'.
        de IN group_carrier
               (free_abelian_group {w | curve_place (k',m') h2' w}) /\
        (!w'. curve_place (k',m') h2' w' /\
              (!w. curve_place (k,m) h2 w
                   ==> ~({y | y IN ring_carrier m /\ j2 y IN w'} = w))
              ==> dest_frag de w' = &0) /\
        w' IN frag_support de
        ==> curve_place (k',m') h2' w' /\
            curve_place (k,m) h2 {y | y IN ring_carrier m /\ j2 y IN w'}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "new") ASSUME_TAC)) THEN
  SUBGOAL_THEN `curve_place (k',m') (h2':D->G) w'` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `(w':G->bool) IN frag_support de` THEN
  REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
  REMOVE_THEN "new" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]);;

let CURVE_BASE_CHANGE_PULLBACK_LIES_OVER = prove
 (`!k l m k' l' m' (h:A->B) (h2:A->C) (ph:B->C) (i:A->D) (h':D->E)
   (h2':D->G) (j:B->E) (j2:C->G) (phe:E->G) d de.
        field_extension (k,l) h /\ field_extension (k,m) h2 /\
        field_extension (k,k') i /\ field_extension (k',l') h' /\
        field_extension (k',m') h2' /\ field_extension (l,l') j /\
        field_extension (m,m') j2 /\
        finite_extension (l,m) ph /\ algebraic_extension (l,m) ph /\
        (!c. c IN ring_carrier k ==> ph(h c) = h2 c) /\
        finite_extension (l',m') phe /\ algebraic_extension (l',m') phe /\
        (!c. c IN ring_carrier k' ==> phe(h' c) = h2' c) /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        (!c. c IN ring_carrier k ==> j2(h2 c) = h2'(i c)) /\
        (!f. f IN ring_carrier l ==> phe(j f) = j2(ph f)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k,m) h2 /\
        curve_over (k',l') h' /\ curve_over (k',m') h2' /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        (?x. transcendental_over (k,m) h2 x /\
             finite_extension
              (subfield_generated m (x INSERT IMAGE h2 (ring_carrier k)),m)
              I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        (?x. transcendental_over (k',m') h2' x /\
             finite_extension
              (subfield_generated m' (x INSERT IMAGE h2' (ring_carrier k')),
               m')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        subfield_generated m'
         (IMAGE h2' (ring_carrier k') UNION IMAGE j2 (ring_carrier m)) = m' /\
        curve_has_principal_divisors (k,m) h2 /\
        curve_has_principal_divisors (k',m') h2' /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v}) /\
        de IN group_carrier
               (free_abelian_group {v | curve_place (k',l') h' v}) /\
        (!v' v. curve_place (k',l') h' v' /\ curve_place (k,l) h v /\
                {y | y IN ring_carrier l /\ j y IN v'} = v
                ==> dest_frag de v' = dest_frag d v) /\
        (!v'. curve_place (k',l') h' v' /\
              (!v. curve_place (k,l) h v
                   ==> ~({y | y IN ring_carrier l /\ j y IN v'} = v))
              ==> dest_frag de v' = &0)
        ==> (!w' w. curve_place (k',m') h2' w' /\ curve_place (k,m) h2 w /\
                    {y | y IN ring_carrier m /\ j2 y IN w'} = w
                    ==> dest_frag (curve_divisor_pullback (k',l',m') h' phe de)
                         w' =
                        dest_frag (curve_divisor_pullback (k,l,m) h ph d) w) /\
            (!w'. curve_place (k',m') h2' w' /\
                  (!w. curve_place (k,m) h2 w
                       ==> ~({y | y IN ring_carrier m /\ j2 y IN w'} = w))
                  ==> dest_frag (curve_divisor_pullback (k',l',m') h' phe de)
                       w' = &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast cs)) THEN
    LABEL_TAC "over" (last(butlast cs)) THEN LABEL_TAC "new" (last cs)) THEN
  SUBGOAL_THEN
   `curve_place (k',m') ((phe:E->G) o (h':D->E)) = curve_place (k',m') h2' /\
    curve_place (k,m) ((ph:B->C) o (h:A->B)) = curve_place (k,m) h2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k':D ring`; `m':G ring`; `(phe:E->G) o (h':D->E)`;
                     `h2':D->G`] CURVE_PLACE_CONG);
      MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(ph:B->C) o (h:A->B)`;
                     `h2:A->C`] CURVE_PLACE_CONG)] THEN
    ANTS_TAC THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (l,m) (ph:B->C) /\ field_extension (l',m') (phe:E->G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f. f IN ring_carrier l ==> (j:B->E) f IN ring_carrier l') /\
    (!f. f IN ring_carrier l ==> (ph:B->C) f IN ring_carrier m) /\
    (!f. f IN ring_carrier m ==> (j2:C->G) f IN ring_carrier m') /\
    (!c. c IN ring_carrier k ==> (i:A->D) c IN ring_carrier k')`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `l:B ring`; EXISTS_TAC `l:B ring`; EXISTS_TAC `m:C ring`;
      EXISTS_TAC `k:A ring`] THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w':G->bool`; `w:C->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':D ring`; `l':E ring`; `m':G ring`; `h':D->E`;
                   `phe:E->G`; `de:(E->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`;
                   `ph:B->C`; `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `curve_place (k',l') (h':D->E)
        {x | x IN ring_carrier l' /\ (phe:E->G) x IN w'} /\
      curve_place (k,l) (h:A->B)
        {x | x IN ring_carrier l /\ (ph:B->C) x IN w}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THENL
       [EXISTS_TAC `m':G ring`; EXISTS_TAC `m:C ring`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':E ring`; `m:C ring`; `j:B->E`; `j2:C->G`;
                   `ph:B->C`; `phe:E->G`; `w:C->bool`; `w':G->bool`]
      CURVE_BASE_CHANGE_COMAP_SQUARE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ABBREV_TAC `u' = {x | x IN ring_carrier l' /\ (phe:E->G) x IN w'}` THEN
    ABBREV_TAC `u = {x | x IN ring_carrier l /\ (ph:B->C) x IN w}` THEN
    SUBGOAL_THEN
     `(!y. y IN ring_carrier l' ==> ((phe:E->G) y IN w' <=> y IN u')) /\
      (!y. y IN ring_carrier l ==> ((ph:B->C) y IN w <=> y IN u))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["u'"; "u"] THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':D ring`; `l':E ring`;
                   `h:A->B`; `h':D->E`; `i:A->D`; `j:B->E`; `u:B->bool`;
                   `u':E->bool`] CURVE_BASE_CHANGE_PLACE_OVER_UNIQUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `k':D ring`; `m':G ring`;
                   `h2:A->C`; `h2':D->G`; `i:A->D`; `j2:C->G`; `w:C->bool`;
                   `w':G->bool`] CURVE_BASE_CHANGE_PLACE_OVER_UNIQUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `k':D ring`;
                   `l':E ring`; `m':G ring`; `h:A->B`; `ph:B->C`;
                   `h':D->E`; `phe:E->G`; `j:B->E`; `j2:C->G`; `u:B->bool`;
                   `w:C->bool`; `u':E->bool`; `w':G->bool`]
      CURVE_BASE_CHANGE_RAMIFICATION_INDEX_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "over" (MP_TAC o SPECL [`u':E->bool`; `u:B->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    X_GEN_TAC `w':G->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nw")) THEN
    MP_TAC(ISPECL [`k':D ring`; `l':E ring`; `m':G ring`; `h':D->E`;
                   `phe:E->G`; `de:(E->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `curve_place (k',l') (h':D->E)
        {x | x IN ring_carrier l' /\ (phe:E->G) x IN w'}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `m':G ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `dest_frag de {x | x IN ring_carrier l' /\ (phe:E->G) x IN w'} = &0`
    (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
    REMOVE_THEN "new" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "nw"
     (MP_TAC o SPEC `{y | y IN ring_carrier m /\ (j2:C->G) y IN w'}`) THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `k':D ring`; `m':G ring`;
                   `h2:A->C`; `h2':D->G`; `j2:C->G`; `w':G->bool`]
      CURVE_PLACE_RESTRICT_NE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(SMT[CURVE_PLACE_IMP]
       `curve_place (k',m') (h2':D->G) w' /\ (i:A->D) c IN ring_carrier k'
        ==> h2' (i c) IN w'`) THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN
      MP_TAC(MATCH_MP CURVE_PLACE_IMP
        (ASSUME `curve_place (k,l) (h:A->B) v`)) THEN
      DISCH_THEN(MP_TAC o el 7 o CONJUNCTS) THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `v:B->bool`)) THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `y:B` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC
       `{x | x IN ring_carrier m /\ (j2:C->G) x IN w'} = ring_carrier m` THEN
      GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `(ph:B->C) y`) THEN ASM_SIMP_TAC[]]]);;

let CURVE_BASE_CHANGE_PUSHFORWARD_LIES_OVER = prove
 (`!k l m k' l' m' (h:A->B) (h2:A->C) (ph:B->C) (i:A->D) (h':D->E)
   (h2':D->G) (j:B->E) (j2:C->G) (phe:E->G) d de.
        field_extension (k,l) h /\ field_extension (k,m) h2 /\
        field_extension (k,k') i /\ field_extension (k',l') h' /\
        field_extension (k',m') h2' /\ field_extension (l,l') j /\
        field_extension (m,m') j2 /\
        finite_extension (l,m) ph /\ algebraic_extension (l,m) ph /\
        (!c. c IN ring_carrier k ==> ph(h c) = h2 c) /\
        finite_extension (l',m') phe /\ algebraic_extension (l',m') phe /\
        (!c. c IN ring_carrier k' ==> phe(h' c) = h2' c) /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        (!c. c IN ring_carrier k ==> j2(h2 c) = h2'(i c)) /\
        (!f. f IN ring_carrier l ==> phe(j f) = j2(ph f)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k,m) h2 /\
        curve_over (k',l') h' /\ curve_over (k',m') h2' /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        (?x. transcendental_over (k,m) h2 x /\
             finite_extension
              (subfield_generated m (x INSERT IMAGE h2 (ring_carrier k)),m)
              I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        (?x. transcendental_over (k',m') h2' x /\
             finite_extension
              (subfield_generated m' (x INSERT IMAGE h2' (ring_carrier k')),
               m')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        subfield_generated m'
         (IMAGE h2' (ring_carrier k') UNION IMAGE j2 (ring_carrier m)) = m' /\
        curve_has_principal_divisors (k,m) h2 /\
        curve_has_principal_divisors (k',m') h2' /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,m) h2 w}) /\
        de IN group_carrier
               (free_abelian_group {w | curve_place (k',m') h2' w}) /\
        (!w' w. curve_place (k',m') h2' w' /\ curve_place (k,m) h2 w /\
                {y | y IN ring_carrier m /\ j2 y IN w'} = w
                ==> dest_frag de w' = dest_frag d w) /\
        (!w'. curve_place (k',m') h2' w' /\
              (!w. curve_place (k,m) h2 w
                   ==> ~({y | y IN ring_carrier m /\ j2 y IN w'} = w))
              ==> dest_frag de w' = &0)
        ==> (!v' v. curve_place (k',l') h' v' /\ curve_place (k,l) h v /\
                    {y | y IN ring_carrier l /\ j y IN v'} = v
                    ==> dest_frag (curve_divisor_pushforward (l',m') phe de)
                         v' =
                        dest_frag (curve_divisor_pushforward (l,m) ph d) v) /\
            (!v'. curve_place (k',l') h' v' /\
                  (!v. curve_place (k,l) h v
                       ==> ~({y | y IN ring_carrier l /\ j y IN v'} = v))
                  ==> dest_frag (curve_divisor_pushforward (l',m') phe de) v' =
                      &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast cs)) THEN
    LABEL_TAC "over" (last(butlast cs)) THEN LABEL_TAC "new" (last cs)) THEN
  SUBGOAL_THEN
   `curve_place (k',m') ((phe:E->G) o (h':D->E)) = curve_place (k',m') h2' /\
    curve_place (k,m) ((ph:B->C) o (h:A->B)) = curve_place (k,m) h2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k':D ring`; `m':G ring`; `(phe:E->G) o (h':D->E)`;
                     `h2':D->G`] CURVE_PLACE_CONG);
      MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(ph:B->C) o (h:A->B)`;
                     `h2:A->C`] CURVE_PLACE_CONG)] THEN
    ANTS_TAC THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f. f IN ring_carrier l ==> (j:B->E) f IN ring_carrier l') /\
    (!f. f IN ring_carrier l ==> (ph:B->C) f IN ring_carrier m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v':E->bool`; `v:B->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_APPLY] THEN
    MATCH_MP_TAC ISUM_EQ_GENERAL THEN
    EXISTS_TAC `\w':G->bool. {y | y IN ring_carrier m /\ (j2:C->G) y IN w'}`
    THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,m) (h2:A->C) w` ASSUME_TAC THENL
       [UNDISCH_TAC
         `d IN group_carrier
                (free_abelian_group {w | curve_place (k,m) (h2:A->C) w})` THEN
        REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `k':D ring`; `m':G ring`;
                     `h2:A->C`; `h2':D->G`; `i:A->D`; `j2:C->G`; `w:C->bool`]
        CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `w0:G->bool` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
          (LABEL_TAC "u"))))) THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `w0:G->bool` THEN ASM_REWRITE_TAC[] THEN
        REMOVE_THEN "over" (MP_TAC o SPECL [`w0:G->bool`; `w:C->bool`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        UNDISCH_TAC `(w:C->bool) IN frag_support d` THEN
        ASM_REWRITE_TAC[frag_support; IN_ELIM_THM];
        MAP_EVERY X_GEN_TAC [`w1:G->bool`; `w2:G->bool`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `curve_place (k',m') (h2':D->G) w1 /\ curve_place (k',m') h2' w2`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC
           `de IN group_carrier
                   (free_abelian_group
                     {w | curve_place (k',m') (h2':D->G) w})` THEN
          REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
          DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN
            ASM_REWRITE_TAC[]);
          ALL_TAC] THEN
        MATCH_MP_TAC(MESON[] `!a b c:G->bool. a = c /\ b = c ==> a = b`) THEN
        EXISTS_TAC `w0:G->bool` THEN CONJ_TAC THEN
        USE_THEN "u" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `w':G->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `k':D ring`; `m':G ring`;
                     `h2:A->C`; `h2':D->G`; `j2:C->G`; `de:(G->bool)frag`;
                     `w':G->bool`] CURVE_BASE_CHANGE_SUPPORT_LIES_OVER) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ABBREV_TAC `w = {y | y IN ring_carrier m /\ (j2:C->G) y IN w'}` THEN
      SUBGOAL_THEN
       `dest_frag (de:(G->bool)frag) w' = dest_frag (d:(C->bool)frag) w`
      ASSUME_TAC THENL
       [REMOVE_THEN "over" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(w':G->bool) IN frag_support de` THEN
        ASM_REWRITE_TAC[frag_support; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`;
                     `h2:A->C`; `ph:B->C`; `w:C->bool`]
        CURVE_RESIDUE_DEGREE_ONE_ALGCLOSED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`k':D ring`; `l':E ring`; `m':G ring`; `h':D->E`;
                     `h2':D->G`; `phe:E->G`; `w':G->bool`]
        CURVE_RESIDUE_DEGREE_ONE_ALGCLOSED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[INT_MUL_RID] THEN
      SUBGOAL_THEN
       `curve_place (k',l') (h':D->E)
          {x | x IN ring_carrier l' /\ (phe:E->G) x IN w'} /\
        curve_place (k,l) (h:A->B)
          {x | x IN ring_carrier l /\ (ph:B->C) x IN w}`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THENL
         [EXISTS_TAC `m':G ring`; EXISTS_TAC `m:C ring`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `l':E ring`; `m:C ring`; `j:B->E`;
                     `j2:C->G`; `ph:B->C`; `phe:E->G`; `w:C->bool`;
                     `w':G->bool`] CURVE_BASE_CHANGE_COMAP_SQUARE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      EQ_TAC THEN DISCH_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':D ring`; `l':E ring`;
                       `h:A->B`; `h':D->E`; `i:A->D`; `j:B->E`; `v:B->bool`;
                       `v':E->bool`] CURVE_BASE_CHANGE_PLACE_OVER_UNIQUE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `{y | y IN ring_carrier l /\
               (j:B->E) y IN {x | x IN ring_carrier l' /\ (phe:E->G) x IN w'}}
                   =
          {x | x IN ring_carrier l /\ (ph:B->C) x IN w}` THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]];
    X_GEN_TAC `v':E->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nv")) THEN
    REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_APPLY] THEN
    MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `w':G->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[INT_ENTIRE] THEN
    DISJ1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `k':D ring`; `m':G ring`;
                   `h2:A->C`; `h2':D->G`; `j2:C->G`; `de:(G->bool)frag`;
                   `w':G->bool`] CURVE_BASE_CHANGE_SUPPORT_LIES_OVER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `w = {y | y IN ring_carrier m /\ (j2:C->G) y IN w'}` THEN
    MP_TAC(ISPECL [`l:B ring`; `l':E ring`; `m:C ring`; `j:B->E`;
                   `j2:C->G`; `ph:B->C`; `phe:E->G`; `w:C->bool`;
                   `w':G->bool`] CURVE_BASE_CHANGE_COMAP_SQUARE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    REMOVE_THEN "nv"
     (MP_TAC o SPEC `{x | x IN ring_carrier l /\ (ph:B->C) x IN w}`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `m:C ring` THEN
    ASM_REWRITE_TAC[]]);;
