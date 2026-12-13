(* ========================================================================= *)
(* Smooth curves over a field: points, stalks and places, sections of affine *)
(* opens, open sets, and proper curves.                                      *)
(*                                                                           *)
(* Here X is an integral scheme, smooth of relative dimension 1 over Spec k  *)
(* for a field k (a perfect field only in the regular-locus block below,     *)
(* through INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL). The proofs rest on       *)
(* STANDARD_SMOOTH_DVR (FLT/smoothdvr.ml): localizations of standard smooth  *)
(* algebras of relative dimension 1 over fields at maximal ideals are DVRs.  *)
(*                                                                           *)
(* Charts with DVR localizations (SMOOTH_CURVE_CHART_DVR) give: points are   *)
(* generic or closed, stalks are valuation rings and DVRs at closed points   *)
(* (SMOOTH_CURVE_POINTS); the stalk image at a closed point is a place of    *)
(* K(X) over k (SMOOTH_CURVE_STALK_PLACE); over a proper curve every place   *)
(* is the stalk image of exactly one closed point (PROPER_CURVE_PLACES, by   *)
(* CENTRE_EXISTS_UNIQUE); no nonempty open set is the generic point alone    *)
(* (SMOOTH_CURVE_OPEN_NONGENERIC, by the Jacobson property of finite type    *)
(* algebras), so sections over a nonempty affine open are the intersection   *)
(* of the stalk images of its closed points (AFFINE_SECTIONS_INTERS); there  *)
(* are infinitely many closed points, and nonempty opens of quasi-compact    *)
(* curves have finite complements (SMOOTH_CURVE_OPENS, by finitely many      *)
(* minimal primes over a nonzero element); proper curves are not affine      *)
(* (PROPER_CURVE_NOT_AFFINE: global sections lie in every valuation subring  *)
(* over k, so are integral over k).                                          *)
(*                                                                           *)
(* Morphisms and places: a morphism of integral schemes sending the generic  *)
(* point to the generic point induces a map of function fields compatible    *)
(* with germs (FUNCTION_FIELD_MAP_GERM); under a dominant universally closed *)
(* morphism Y -> X to a smooth curve, places of K(Y) at closed points        *)
(* restrict to places of closed points of X (PLACES_PREIMAGE_POINT,          *)
(* PLACES_PREIMAGE_SUBSET), and conversely for Y proper and smooth and X     *)
(* separated (PLACES_PREIMAGE_SUPERSET); two proper open sets covering a     *)
(* proper smooth curve share its places (PLACES_OPEN_UNION); places at       *)
(* k-rational points are rational (RATIONAL_POINT_PLACE); and for a          *)
(* two-chart affine cover (two_affine_open_cover) the places not centred in  *)
(* the second chart are those of the points it misses (SECTIONAL_PLACES).    *)
(*                                                                           *)
(* Coordinates and affine covers: every point has a                          *)
(* standard smooth chart over k (SMOOTH_CURVE_CHART_BASE) and K(X) has a     *)
(* coordinate t, transcendental over k with K(X) finite over k(t)            *)
(* (CURVE_TRANSCENDENTAL_COORDINATE); finitely many closed points are        *)
(* regular points of one coordinate (CURVE_TRANSCENDENTAL_REGULAR). On a     *)
(* proper curve the regular locus U(t) = {x | t IN R_x} of a coordinate has  *)
(* the integral closure A_t of k[t] as sections (REGULAR_LOCUS_SECTIONS).    *)
(* Over a perfect field (INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL, through a   *)
(* separating transcendental element) A_t is Dedekind (REGULAR_LOCUS_RING),  *)
(* its primes are the closed points of U(t), sections separate them          *)
(* (REGULAR_LOCUS_SEPARATING_SECTION) and U(t) is affine                     *)
(* (REGULAR_LOCUS_AFFINE); so finite sets of points lie in affine opens and  *)
(* U(t), U(1/t) are a two-chart affine cover (PROPER_CURVE_AFFINES).         *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 48 theorems of this file is kept.    *)

needs "Multivariate/metric.ml";;
needs "Algebra/primes.ml";;
needs "Multivariate/metric_lemmas.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/valuation_ring.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/primary.ml";;
needs "FLT/fibreproducts.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/flatness.ml";;
needs "Algebra/hopf.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/dvr.ml";;
needs "FLT/integralfinite.ml";;
needs "FLT/valuationext.ml";;
needs "Multivariate/metric_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Commutative algebra: valuation rings and DVRs in their fraction fields.   *)
(* ------------------------------------------------------------------------- *)

(* Two proper valuation subrings of K containing a Dedekind subring a with   *)
(* field of fractions K, whose maximal ideals have comparable contractions   *)
(* to a, are equal: both are the valuation ring of the common nonzero prime  *)
(* (VALUATION_SUBRING_DEDEKIND_VALUATION).                                   *)
let DEDEKIND_VALUATION_SUBRINGS_EQ = prove
 (`!(kx:A ring) a b1 b2.
        a subring_of kx /\ dedekind_domain (subring_generated kx a) /\
        field_of_fractions (subring_generated kx a,kx) I /\
        valuation_subring kx b1 /\ valuation_subring kx b2 /\
        a SUBSET b1 /\ a SUBSET b2 /\
        ~(b1 = ring_carrier kx) /\ ~(b2 = ring_carrier kx) /\
        (!x. x IN a /\ ~(x = ring_0 kx) /\ ~(ring_inv kx x IN b1)
             ==> ~(ring_inv kx x IN b2))
        ==> b1 = b2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (kx:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated kx a) = (a:A->bool) /\
    ring_0(subring_generated kx a) = ring_0 kx`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. valuation_subring kx b /\ a SUBSET b /\ ~(b = ring_carrier kx)
        ==> prime_ideal (subring_generated kx a)
              {x:A | x IN a /\ (x = ring_0 kx \/ ~(ring_inv kx x IN b))} /\
            ~({x | x IN a /\ (x = ring_0 kx \/ ~(ring_inv kx x IN b))} =
              {ring_0 kx})`
  (LABEL_TAC "pr") THENL
   [X_GEN_TAC `b:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(b:A->bool) subring_of kx` ASSUME_TAC THENL
     [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated kx (a:A->bool)`;
                     `subring_generated kx (b:A->bool)`; `I:A->A`;
                     `{x:A | x IN b /\
                            (x = ring_0 kx \/ ~(ring_inv kx x IN b))}`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ; IMAGE_I] THEN
          FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
            GEN_REWRITE_RULE I [field_of_fractions]) THEN
          SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
          MATCH_MP_TAC MAXIMAL_IMP_PRIME_IDEAL THEN
          ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]];
        ASM_REWRITE_TAC[I_THM] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
        UNDISCH_TAC `(a:A->bool) SUBSET b` THEN SET_TAC[]];
      DISCH_TAC THEN UNDISCH_TAC `~(b = ring_carrier (kx:A ring))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `w:A` o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [field_of_fractions]) THEN
      ASM_REWRITE_TAC[I_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `ring_inv kx (v:A) IN b` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          rand(concl th) = `{ring_0 (kx:A ring)}`)) THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
        DISCH_THEN(MP_TAC o SPEC `v:A`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(w:A) = ring_mul kx (ring_inv kx v) u` SUBST1_TAC THENL
       [SUBGOAL_THEN `(v:A) IN ring_carrier kx /\ (u:A) IN ring_carrier kx`
        STRIP_ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o check
            (fun th -> concl th = `(a:A->bool) subring_of kx`)) THEN
          REWRITE_TAC[SUBSET] THEN
          DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rand(concl th) = `u:A`)) THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(a:A->bool) SUBSET b` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:A | x IN a /\ (x = ring_0 kx \/ ~(ring_inv kx x IN b1))} =
    {x | x IN a /\ (x = ring_0 kx \/ ~(ring_inv kx x IN b2))}`
  ASSUME_TAC THENL
   [USE_THEN "pr" (MP_TAC o SPEC `b1:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pr" (MP_TAC o SPEC `b2:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`subring_generated kx (a:A->bool)`;
                   `{x:A | x IN a /\
                          (x = ring_0 kx \/ ~(ring_inv kx x IN b2))}`;
                   `{x:A | x IN a /\
                          (x = ring_0 kx \/ ~(ring_inv kx x IN b1))}`]
      DEDEKIND_KRULL_DIMENSION_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
    ASM_CASES_TAC `y:A = ring_0 kx` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = {x:A | x IN a /\ (x = ring_0 kx \/ ~(ring_inv kx x IN b2))}` THEN
  SUBGOAL_THEN
   `prime_ideal (subring_generated kx a) (P:A->bool) /\ ~(P = {ring_0 kx})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN USE_THEN "pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `wv = {x:A | x IN ring_carrier kx /\
               (x = ring_0 kx \/
                &0 <= dedekind_valuation (subring_generated kx a,kx) I P x)}`
  THEN
  SUBGOAL_THEN `valuation_subring kx (wv:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "wv" THEN MATCH_MP_TAC VALUATION_SUBRING_DEDEKIND_VALUATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier kx
          ==> (x IN wv <=>
               ?u v. u IN a /\ v IN a /\ ~(v IN P) /\ ring_mul kx v x = u)`
  (LABEL_TAC "wv") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "wv" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated kx (a:A->bool)`; `kx:A ring`; `I:A->A`;
                   `P:A->bool`; `x:A`] DEDEKIND_VALUATION_POS) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v x:A.
        field kx /\ u IN ring_carrier kx /\ v IN ring_carrier kx /\
        x IN ring_carrier kx /\ ~(x = ring_0 kx) /\ ~(v = ring_0 kx) /\
        ring_mul kx v (ring_inv kx x) = u
        ==> ring_mul kx u x = v /\
            (~(u = ring_0 kx)
             ==> ring_inv kx u = ring_mul kx x (ring_inv kx v))`
  (LABEL_TAC "fid") THENL
   [REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `u:A`)) THEN
    FIELD_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A->bool) SUBSET ring_carrier kx /\ (wv:A->bool) subring_of kx /\
    (!x. x IN ring_carrier kx /\ ~(x = ring_0 kx)
         ==> x IN wv \/ ring_inv kx x IN wv)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "val"))) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `valuation_subring kx (wv:A->bool)` THEN
      SIMP_TAC[valuation_subring]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. valuation_subring kx b /\ a SUBSET b /\
        {x:A | x IN a /\ (x = ring_0 kx \/ ~(ring_inv kx x IN b))} = P
        ==> b = wv`
  (LABEL_TAC "eqW") THENL
   [X_GEN_TAC `b:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(b:A->bool) subring_of kx` ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring kx (b:A->bool)` THEN
      SIMP_TAC[valuation_subring];
      ALL_TAC] THEN
    SUBGOAL_THEN `(b:A->bool) SUBSET ring_carrier kx` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN a ==> (x IN P <=> x = ring_0 kx \/ ~(ring_inv kx x IN b))`
    (LABEL_TAC "Pb") THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `P:A->bool` &&
        vfree_in `b:A->bool` (lhand(concl th)))) THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THENL
     [SUBGOAL_THEN `(x:A) IN ring_carrier kx` ASSUME_TAC THENL
       [UNDISCH_TAC `(b:A->bool) SUBSET ring_carrier kx` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `(x:A) IN wv` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `x:A = ring_0 kx` THENL
       [UNDISCH_TAC `~((x:A) IN wv)` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBRING_0 THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv kx (x:A) IN wv` MP_TAC THENL
       [USE_THEN "val" (MP_TAC o SPEC `x:A`) THEN ANTS_TAC THEN
         ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`kx:A ring`; `x:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      USE_THEN "wv" (MP_TAC o SPEC `ring_inv kx (x:A)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier kx /\ (v:A) IN ring_carrier kx`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(a:A->bool) SUBSET ring_carrier kx` THEN
        REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(v:A = ring_0 kx) /\ ring_inv kx v IN b`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "Pb" (MP_TAC o SPEC `v:A`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[DE_MORGAN_THM];
        ALL_TAC] THEN
      USE_THEN "fid" (MP_TAC o SPECL [`u:A`; `v:A`; `x:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_CASES_TAC `(u:A) IN P` THENL
      [ASM_CASES_TAC `u:A = ring_0 kx` THENL
        [UNDISCH_TAC `~((v:A) = ring_0 kx)` THEN
         FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
           concl th = `ring_mul kx (u:A) x = v`)) THEN
         ASM_SIMP_TAC[RING_MUL_LZERO];
         ALL_TAC] THEN
       SUBGOAL_THEN `~(ring_inv kx (u:A) IN b)` MP_TAC THENL
        [USE_THEN "Pb" (MP_TAC o SPEC `u:A`) THEN
         ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
         ASM_REWRITE_TAC[];
         ALL_TAC] THEN
       FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
       ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
       REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
       ASM_REWRITE_TAC[];
       UNDISCH_TAC `~((x:A) IN wv)` THEN REWRITE_TAC[] THEN
       USE_THEN "wv" (MP_TAC o SPEC `x:A`) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
       MAP_EVERY EXISTS_TAC [`v:A`; `u:A`] THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `(x:A) IN ring_carrier kx` ASSUME_TAC THENL
       [UNDISCH_TAC `(wv:A->bool) subring_of kx` THEN
        DISCH_THEN(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `(x:A) IN wv` THEN
      USE_THEN "wv" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier kx /\ (v:A) IN ring_carrier kx`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(a:A->bool) SUBSET ring_carrier kx` THEN
        REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(v:A = ring_0 kx) /\ ring_inv kx v IN b`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "Pb" (MP_TAC o SPEC `v:A`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[DE_MORGAN_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN `(x:A) = ring_mul kx (ring_inv kx v) u` SUBST1_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          concl th = `ring_mul kx (v:A) x = u`)) THEN
        SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID;
                 ASSUME `field (kx:A ring)`; ASSUME `(v:A) IN ring_carrier kx`;
                 ASSUME `(x:A) IN ring_carrier kx`;
                 ASSUME `~(v:A = ring_0 kx)`];
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(a:A->bool) SUBSET b` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `wv:A->bool` THEN CONJ_TAC THENL
  [USE_THEN "eqW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   CONV_TAC SYM_CONV THEN USE_THEN "eqW" MATCH_MP_TAC THEN
   ASM_REWRITE_TAC[]]);;
