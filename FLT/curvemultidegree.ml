(* ========================================================================= *)
(* Principal divisors from a vanishing multidegree on a semistable covering. *)
(* The places of a curve l over a valued field k (valuation ring v,          *)
(* uniformizer pv) are covered, disjointly, by n chart domains cdom i of     *)
(* places of degree 1 and m annuli adom e (curve_annulus with parameter t e  *)
(* and q e a unit times pv EXP w e). The covering graph has the vertices INL *)
(* i for i < n and the inner points INR (e,j), j < w e - 1, on the edge e of *)
(* width w e from src e to tgt e, with the Laplacians lap of                 *)
(* curvelaplacian.ml. If a homomorphism phm from the divisors to the integer *)
(* functions on the vertices modulo the span N of                            *)
(* the Laplacians sends every chart place to its vertex, every annulus place *)
(* of depth d (0 < d < w e) to INR (e,d - 1) and the other annulus places to *)
(* 0, if every Laplacian combination on the inner points of the annuli is    *)
(* the multidegree of the divisor of a function f (the hypothesis on mu),    *)
(* and if phm D = 0, then there are f and E = div f supported on the chart   *)
(* domains and the lattice places of the annuli such that D - E is a sum     *)
(* over i < n of divisors of degree 0 supported on cdom i                    *)
(* (CURVE_SEMISTABLE_PRINCIPAL_SUPPORT_OF_MULTIDEGREE_ZERO; the annulus data *)
(* q e = unit * pv EXP w e are hypotheses). Route: lift phm D = 0 to a       *)
(* coefficient function c with mu D = the Laplacian combination              *)
(* of c, realize c on the annulus part of D by a function f, and split D -   *)
(* div f over the chart domains; each piece has degree 0 because its         *)
(* multidegree at INL i is the Laplacian combination of c at INL i. No new   *)
(* constants. The second theorem                                             *)
(* (CURVE_SEMISTABLE_COVERING_EXISTS_MULTIDEGREE) builds such a phm: if k is *)
(* algebraically closed with a rank-one absolute value mu whose unit ball is *)
(* v, the chart domains are those of component charts (fibres fb i with      *)
(* principal divisors and places of degree 1), and every annulus e of width  *)
(* w e is attached to the charts src e and tgt e, then there is a            *)
(* homomorphism phm from the divisors to the integer functions on the        *)
(* vertices modulo N with the vertex values above (the identity at the       *)
(* non-lattice annulus places) that kills every principal divisor supported  *)
(* on the chart domains and the lattice places. Route: phm D is the class of *)
(* the pushforward of D along the reduction map of the covering; for a       *)
(* function f that pushforward is a Laplacian combination (annulus two-end   *)
(* sums of orders and chart degree sums), so it lies in N. The helpers used  *)
(* by both theorems are top-level theorems; the lemmas of the second theorem *)
(* are local lets of it.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 21 theorems of this file are kept.   *)

needs "Multivariate/transcendentals.ml";;
needs "Library/isum.ml";;
needs "FLT/curveattached.ml";;
needs "FLT/curvedivisorfilter.ml";;
needs "Library/fieldtheory_lemmas.ml";;

(* places is a variable below; a library file defines a constant places.     *)
let curvemultidegree_places_hidden_1 = is_hidden "places";;
hide_constant "places";;
if not curvemultidegree_places_hidden_1 then unhide_constant "places";;


(* a valuation ring cut out by an absolute value: units and non-units      *)
let ABSOLUTE_VALUE_VALUATION_UNIT_CASES = prove
 (`!(k:A ring) (v:A->bool) (mu:A->real) (x:A).
     field k /\ absolute_value k mu /\
     (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
     x IN ring_carrier k /\ ~(x = ring_0 k)
     ==> ((x IN v /\ ~(ring_inv k x IN v)) <=> mu x < &1) /\
         ((x IN v /\ ring_inv k x IN v) <=> mu x = &1) /\
         &0 < mu x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (mu:A->real) x` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(mu:A->real)(ring_inv k x) = inv(mu x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV] THEN
  SUBGOAL_THEN `inv((mu:A->real) x) <= &1 <=> &1 <= mu x` SUBST1_TAC THENL
   [ASM_MESON_TAC[REAL_INV_LE_1; REAL_INV_1_LE; REAL_INV_INV; REAL_LT_INV;
                  REAL_LT_IMP_LE];
    ASM_REAL_ARITH_TAC]);;

(* a scaled function with nonzero residue on a chart: both factors nonzero  *)
let REGULAR_PROLONGATION_SCALED_NONZERO = prove
 (`!k l (h:A->B) v (fb:C ring) s w r f c.
     field_extension (k,l) h /\ regular_prolongation (k,l) h v (fb,s) (w,r) /\
     f IN ring_carrier l /\ c IN ring_carrier k /\
     ring_mul l (h c) f IN w /\ ~(r (ring_mul l (h c) f) = ring_0 fb)
     ==> ~(c = ring_0 k) /\ ~(f = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) (ring_0 l) = ring_0 fb` ASSUME_TAC THENL
   [UNDISCH_TAC
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s:A->C) (w,r:B->C)`
       THEN
    REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_0 l IN (w:B->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) (ring_0 k) = ring_0 l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~((r:B->C) (ring_mul l (h (c:A)) f) = ring_0 fb)` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]);;

(* the two ends of an annulus attached to charts: sums of orders and logs  *)
let CURVE_ANNULUS_ATTACHED_TWO_END_SUMS =
  let md2_root_nonunit = prove
   (`!(k:A ring) (v:A->bool) (mu:A->real) (q:A) (x:A) (n:num).
       field k /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       q IN ring_carrier k /\ ~(q = ring_0 k) /\ mu q < &1 /\
       x IN ring_carrier k /\ ~(n = 0) /\ ring_pow k x n = q
       ==> x IN v /\ ~(ring_inv k x IN v) /\ ~(x = ring_0 k) /\
           mu q = mu x pow n /\ &0 < mu x /\ mu x < &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow k (ring_0 k) n = (q:A)` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(mu:A->real) q = mu x pow n` ASSUME_TAC THENL
     [SUBGOAL_THEN `(mu:A->real) (ring_pow k x n) = mu x pow n` MP_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`; `x:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(mu:A->real) x < &1` ASSUME_TAC THENL
     [UNDISCH_TAC `(mu:A->real) q < &1` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM REAL_NOT_LE] THEN MESON_TAC[REAL_POW_LE_1];
      ALL_TAC] THEN
    ASM_SMT_TAC[]) in
  let md2_wide = prove
   (`!k l (h:A->B) v (mu:A->real) dom t q.
       field_extension (k,l) h /\ algebraically_closed_field k /\
       valuation_subring k v /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k)
       ==> ?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                   ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2
                     t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[algebraically_closed_field]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_annulus]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(mu:A->real) q < &1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`; `q:A`]
        ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A`; `2`] ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT)
      THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A`; `3`] ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT)
      THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`; `q:A`; `r:A`; `2`]
      md2_root_nonunit) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`; `q:A`; `s:A`; `3`]
      md2_root_nonunit) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(ASSUME `curve_annulus (k,l) (h:A->B) v (dom,t,q)`) THEN
    REWRITE_TAC[curve_annulus] THEN DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `s:A` th) THEN MP_TAC(SPEC `r:A` th)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `r:A` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_POW_2];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q1:B->bool` STRIP_ASSUME_TAC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_pow k (s:A) 2` THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`;
                     `ring_pow k (s:A) 2`]
                         ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
      SUBGOAL_THEN `ring_pow k (s:A) 2 IN ring_carrier k /\
                    ~(ring_pow k s 2 = ring_0 k) /\
                    (mu:A->real)(ring_pow k s 2) < &1`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; ABSOLUTE_VALUE_POW;
                     FIELD_NONTRIVIAL] THEN
        REWRITE_TAC[REAL_POW_2] THEN
        MP_TAC(ISPECL [`(mu:A->real) s`; `&1:real`; `(mu:A->real) s`; `&1:real`]
          REAL_LT_MUL2) THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_pow k (s:A) 3 = q` THEN
      REWRITE_TAC[ARITH_RULE `3 = SUC 2`; ring_pow] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q2:B->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(mu:A->real) r pow 2 = mu r pow 3` MP_TAC THENL
     [UNDISCH_TAC `(mu:A->real) q = mu s pow 3` THEN
      UNDISCH_TAC `(mu:A->real) q = mu r pow 2` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < (mu:A->real) r`; `(mu:A->real) r < &1`] THEN
    SPEC_TAC(`(mu:A->real) r`,`a:real`) THEN GEN_TAC THEN
    MP_TAC(REAL_RING `~((a:real) = &0) /\ a pow 2 = a pow 3 ==> a = &1`) THEN
    REAL_ARITH_TAC) in
  let md2_hnz = prove
   (`!k l (h:A->B) x.
       field_extension (k,l) h /\ x IN ring_carrier k /\ ~(x = ring_0 k)
       ==> h x IN ring_carrier l /\ ~(h x = ring_0 l)`,
    (* Library/fieldtheory.ml *)
    ACCEPT_TAC FIELD_EXTENSION_IMAGE_NONZERO) in
  let md2_field_inv = prove
   (`!(l:B ring) a b f.
       field l /\ a IN ring_carrier l /\ b IN ring_carrier l /\
       f IN ring_carrier l /\ ~(a = ring_0 l) /\ ~(b = ring_0 l)
       ==> ring_mul l (ring_inv l (ring_mul l a (ring_inv l b)))
                      (ring_mul l a f) = ring_mul l b f`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  prove
   (`!k l (h:A->B) v (mu:A->real) dom t t' q
      (fb:C ring) s w r cdom nodes pm x
      (fb':C ring) s' w' r' cdom' nodes' pm' x' f ca cb (Y:(B->bool)->bool).
       field_extension (k,l) h /\ algebraically_closed_field k /\
       valuation_subring k v /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\ t' IN ring_carrier l /\
       ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
       component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
       component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
       curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                              (cdom,nodes,pm) x /\
       curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                              (cdom',nodes',pm') x' /\
       f IN ring_carrier l /\ ca IN ring_carrier k /\ cb IN ring_carrier k /\
       ring_mul l (h ca) f IN w /\ ~(r (ring_mul l (h ca) f) = ring_0 fb) /\
       ring_mul l (h cb) f IN w' /\ ~(r' (ring_mul l (h cb) f) = ring_0 fb') /\
       FINITE Y /\ Y SUBSET dom /\
       (!P. P IN dom /\ ~(P IN Y) ==> curve_ord l P f = &0)
       ==> isum Y (\P. curve_ord l P f) =
           curve_ord fb x (r (ring_mul l (h ca) f)) +
           curve_ord fb' x' (r' (ring_mul l (h cb) f)) /\
           sum Y (\P. real_of_int(curve_ord l P f) *
                      log(mu(curve_eval (k,l) h P t))) =
           (log(mu ca) - log(mu cb)) +
           real_of_int(curve_ord fb' x' (r' (ring_mul l (h cb) f))) *
           log(mu q)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
                   `dom:(B->bool)->bool`; `t:B`; `q:A`] md2_wide) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [curve_annulus]) THEN
    DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [component_chart])) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [curve_annulus_attached])) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`; `ca:A`]
      REGULAR_PROLONGATION_SCALED_NONZERO) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb':C ring`;
                   `s':A->C`; `w':B->bool`; `r':B->C`; `f:B`; `cb:A`]
      REGULAR_PROLONGATION_SCALED_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ca:A`] md2_hnz) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `cb:A`] md2_hnz) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
                   `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `x:C->bool`; `fb':C ring`;
                   `s':A->C`; `w':B->bool`; `r':B->C`; `x':C->bool`]
      CURVE_ANNULUS_SUM_ORD_EQ_ORD_ADD_ORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `Y:(B->bool)->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_mul l ((h:A->B) ca) f`;
                               `ring_mul k (ca:A) (ring_inv k cb)`]) THEN
    SUBGOAL_THEN
     `ring_mul l (ring_inv l ((h:A->B) (ring_mul k ca (ring_inv k cb))))
                (ring_mul l (h ca) f) = ring_mul l (h cb) f`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(h:A->B) (ring_mul k ca (ring_inv k cb)) =
                    ring_mul l (h ca) (ring_inv l (h cb))` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; FIELD_HOMOMORPHISM_INV; RING_INV];
        MATCH_MP_TAC md2_field_inv THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(mu:A->real)(ring_mul k ca (ring_inv k cb)) =
                  mu ca * inv(mu cb) /\ &0 < mu ca /\ &0 < mu cb`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; RING_INV] THEN
      CONJ_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` ABSOLUTE_VALUE_POS_LT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MUL; LOG_INV; REAL_LT_INV] THEN
    SUBGOAL_THEN
     `!P. P IN dom
          ==> curve_ord l P (ring_mul l ((h:A->B) ca) f) = curve_ord l P f`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                           `ca:A`; `f:B`] CURVE_ORD_SMUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `isum Y (\P. curve_ord l P (ring_mul l ((h:A->B) ca) f)) =
      isum Y (\P. curve_ord l P f) /\
      sum Y (\P. real_of_int(curve_ord l P (ring_mul l (h ca) f)) *
                 log((mu:A->real)(curve_eval (k,l) h P t))) =
      sum Y (\P. real_of_int(curve_ord l P f) *
                 log(mu(curve_eval (k,l) h P t)))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL [MATCH_MP_TAC ISUM_EQ; MATCH_MP_TAC SUM_EQ] THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(P:B->bool) IN dom` (fun th -> ASM_SIMP_TAC[th]) THEN
      UNDISCH_TAC `(Y:(B->bool)->bool) SUBSET dom` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(mu:A->real)(ring_0 k) = &0` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `ring_0 k:A`]
          ABSOLUTE_VALUE_EQ_0) THEN ASM_REWRITE_TAC[RING_0];
        ALL_TAC] THEN
      UNDISCH_TAC `(mu:A->real)(ring_mul k ca (ring_inv k cb)) =
                   mu ca * inv(mu cb)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < (x:real) ==> ~(&0 = x)`) THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_INV];
      SIMP_TAC[real_sub]]);;

(* the mass of the divisor of a function on one chart, by its residue      *)
let COMPONENT_CHART_DIVISOR_MASS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm g (e:(B->bool)frag).
     component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
     curve_has_principal_divisors (subfield_generated fb (IMAGE s v),fb) I /\
     (!x. curve_place (subfield_generated fb (IMAGE s v),fb) I x
          ==> curve_place_degree (subfield_generated fb (IMAGE s v),fb)
                                 I x = 1) /\
     g IN w /\ ~(r g = ring_0 fb) /\
     (!P. P IN dom ==> dest_frag e P = curve_ord l P g) /\
     (!P. ~(P IN dom) ==> dest_frag e P = &0)
     ==> isum (frag_support e) (dest_frag e) =
         --(isum nodes (\x. curve_ord fb x (r g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I q /\
        ~(q IN nodes)
        ==> isum {P | P IN frag_support e /\
                      (pm:(B->bool)->(C->bool)) P = q}
                 (dest_frag (e:(B->bool)frag)) =
            curve_ord fb q ((r:B->C) g)`
  (LABEL_TAC "FIB") THENL
   [UNDISCH_TAC
     `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r) (dom,nodes,pm)`
       THEN
    REWRITE_TAC[component_chart] THEN
    DISCH_THEN(MP_TAC o SPEC `g:B` o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r) (dom,nodes,pm)` THEN
  REWRITE_TAC[component_chart; regular_prolongation] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(r:B->C) g IN ring_carrier fb` ASSUME_TAC THENL
   [UNDISCH_THEN `IMAGE (r:B->C) w = ring_carrier fb`
     (fun th -> REWRITE_TAC[SYM th]) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d. d IN group_carrier
          (free_abelian_group
            {x | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb)
                             I x}) /\
        (!x. curve_place (subfield_generated fb (IMAGE s v),fb) I x
             ==> dest_frag d x = curve_ord fb x ((r:B->C) g)) /\
        curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I d =
        &0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `curve_has_principal_divisors
                  (subfield_generated fb (IMAGE (s:A->C) v),fb) I` THEN
    REWRITE_TAC[curve_has_principal_divisors] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `QP = curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I` THEN
  SUBGOAL_THEN `frag_support (e:(B->bool)frag) SUBSET dom` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; frag_support; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN frag_support (d:(C->bool)frag) ==> (QP:(C->bool)->bool) x`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(d:(C->bool)frag) IN
      group_carrier (free_abelian_group {x | (QP:(C->bool)->bool) x})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `X = frag_support (d:(C->bool)frag) UNION nodes UNION
        IMAGE (pm:(B->bool)->(C->bool)) (frag_support (e:(B->bool)frag))` THEN
  SUBGOAL_THEN `FINITE (X:(C->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_FRAG_SUPPORT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN X ==> (QP:(C->bool)->bool) x` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `isum X (dest_frag (d:(C->bool)frag)) = &0`
  (LABEL_TAC "F1") THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `isum (frag_support (d:(C->bool)frag)) (dest_frag d)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_SUPERSET THEN CONJ_TAC THENL
       [EXPAND_TAC "X" THEN SET_TAC[];
        REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[]];
      UNDISCH_TAC `curve_divisor_degree
                    (subfield_generated fb (IMAGE (s:A->C) v),fb) I d = &0`
                      THEN
      REWRITE_TAC[curve_divisor_degree] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[INT_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum X (dest_frag (d:(C->bool)frag)) =
    isum X (\x. curve_ord fb x ((r:B->C) g))`
  (LABEL_TAC "F2") THENL
   [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `isum (X DIFF nodes) (\x. curve_ord fb x ((r:B->C) g)) =
    isum X (\x. curve_ord fb x (r g)) - isum nodes (\x. curve_ord fb x (r g))`
  (LABEL_TAC "F3") THENL
   [MATCH_MP_TAC ISUM_DIFF THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "X" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum (X DIFF nodes) (\x. curve_ord fb x ((r:B->C) g)) =
    isum (X DIFF nodes)
     (\q. isum {P | P IN frag_support e /\
                    (pm:(B->bool)->(C->bool)) P = q}
               (dest_frag (e:(B->bool)frag)))`
  (LABEL_TAC "F4") THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `q:C->bool` THEN
    REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "FIB" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum (X DIFF nodes)
     (\q. isum {P | P IN frag_support e /\
                    (pm:(B->bool)->(C->bool)) P = q}
               (dest_frag (e:(B->bool)frag))) =
    isum (frag_support e) (dest_frag e)`
  (LABEL_TAC "F5") THENL
   [MATCH_MP_TAC ISUM_GROUP THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; FORALL_IN_IMAGE; IN_DIFF] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [EXPAND_TAC "X" THEN REWRITE_TAC[IN_UNION] THEN
      DISJ2_TAC THEN DISJ2_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  REMOVE_THEN "F5" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "F4" (SUBST1_TAC o SYM) THEN REMOVE_THEN "F3" SUBST1_TAC THEN
  REMOVE_THEN "F2" (SUBST1_TAC o SYM) THEN REMOVE_THEN "F1" SUBST1_TAC THEN
  INT_ARITH_TAC);;

(* places is a variable below; a library file defines a constant places.     *)
let curvemultidegree_places_hidden_2 = is_hidden "places";;
hide_constant "places";;
if not curvemultidegree_places_hidden_2 then unhide_constant "places";;
