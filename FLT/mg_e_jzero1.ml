(* ========================================================================= *)
(* Frames in the fraction field of a discrete valuation ring.                *)
(*                                                                           *)
(* General lemmas for the Galois representation of a point of the Hecke      *)
(* algebra of J_0(N) with its map from the Tate module.                      *)
(*                                                                           *)
(* General lemmas (all rings commutative, as everywhere here):               *)
(*                                                                           *)
(*   ABELIAN_GROUP_SUM_DOUBLETON: a sum over a set of two elements.          *)
(*   FINITE_TOTAL_PREORDER_MINIMUM: a finite nonempty set with a total       *)
(*   transitive relation has a least element.                                *)
(*   MODULE_SPAN_CARRIER_INDUCT: induction over a module that is spanned by  *)
(*   a set.                                                                  *)
(*   MODULE_BASIS_DOUBLETON_COORDINATES: the two coordinate functions of a   *)
(*   module with a basis of two elements.                                    *)
(*   DVR_FRACTIONS_DIVIDES_TOTAL: of two elements of the fraction field of a *)
(*   discrete valuation ring one is a multiple of the other by an element    *)
(*   of the ring.                                                            *)
(*   SEMILINEAR_PAIR_FRAME_EXISTS: let T be a finitely generated module over *)
(*   a ring zp, ro a discrete valuation ring with fraction field fK, and     *)
(*   (u,w) : T -> fK^2 additive and semilinear over a homomorphism zp -> ro, *)
(*   with two values that are independent over fK. Then there are t1, t2 in  *)
(*   T with (u,w)(t1), (u,w)(t2) independent such that every (u,w)(y) is a   *)
(*   combination of them with coefficients q1 y, q2 y in ro (the image of T  *)
(*   spans a free ro-module of rank two with a basis in the image). Proof:   *)
(*   among the determinants of pairs of generators take one, not zero, that  *)
(*   divides all others; Cramer's rule.                                      *)
(*   SEMILINEAR_PAIR_FRAME_ACTION, _LINEAR, _REPRESENTATION: the             *)
(*   coefficients are (1,0) at t1 and (0,1) at t2, additive and semilinear   *)
(*   where (u,w) is; an additive map ph of T that acts on (u,w) by a matrix  *)
(*   over fK acts on the coefficients by the matrix with columns             *)
(*   (q1,q2)(ph t1), (q1,q2)(ph t2), which has entries in ro and the same    *)
(*   trace and determinant; a group acting in this way gives a homomorphism  *)
(*   into GL_2(ro).                                                          *)
(*   ADDITIVE_MAP_GROUP_POW: an additive map into a ring takes n-th powers   *)
(*   to multiples by n. RING_MATRIX_MAP_COSET_MAT2_CONGRUENT_1: a matrix     *)
(*   1 + c X with c in an ideal is the identity modulo that ideal.           *)
(* ========================================================================= *)

needs "FLT/galrep.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "Library/dickson.ml";;

let mg_e_jzero1_saved_interface = !the_interface;;
let mg_e_jzero1_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The decision procedure for integral domains as a tactic: the assumptions  *)
(* without type variables in constants named "$" go into the goal.           *)
(* ------------------------------------------------------------------------- *)

let MG_E_DOMAIN_TAC : tactic =
  let has_dollar th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = "$"))
        (concl th) in
  POP_ASSUM_LIST(fun ths ->
    MAP_EVERY MP_TAC (filter (not o has_dollar) ths)) THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  W(fun (asl,w) -> MATCH_ACCEPT_TAC(INTEGRAL_DOMAIN_RULE w));;

(* ------------------------------------------------------------------------- *)
(* Memberships in the carrier of a ring: by the structure of the term, the   *)
(* atoms by the simplifier (whose conditional rewriting is of bounded        *)
(* depth, so that it cannot be left alone with a compound term).             *)
(* ------------------------------------------------------------------------- *)

let MG_E_CARRIER_TAC : tactic =
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_OF_NUM; RING_NEG; RING_ADD; RING_SUB;
               RING_MUL; RING_POW];;

(* ------------------------------------------------------------------------- *)
(* Sums over two elements, least elements, induction over a spanning set.    *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_SUM_DOUBLETON = prove
 (`!(G:A group) (f:K->A) i j.
        abelian_group G /\ ~(i = j) /\
        f i IN group_carrier G /\ f j IN group_carrier G
        ==> group_sum G {i,j} f = group_mul G (f i) (f j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `i:K`; `{j:K}`; `f:K->A`]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{j:K}` THEN REWRITE_TAC[FINITE_SING] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[IN_SING; GROUP_SUM_SING]);;

let FINITE_TOTAL_PREORDER_MINIMUM = prove
 (`!(R:A->A->bool) s.
        FINITE s /\ ~(s = {}) /\
        (!x y. x IN s /\ y IN s ==> R x y \/ R y x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s /\ R x y /\ R y z ==> R x z)
        ==> ?m. m IN s /\ !x. x IN s ==> R m x`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `s:A->bool = {}` THENL
   [DISCH_THEN(K ALL_TAC) THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(fun ih -> REPEAT DISCH_TAC THEN MP_TAC ih) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(R:A->A->bool) a m \/ R m a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];
    EXISTS_TAC `a:A` THEN ASM_MESON_TAC[];
    EXISTS_TAC `m:A` THEN ASM_SMT_TAC[]]);;

let MODULE_SPAN_CARRIER_INDUCT = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) s P.
        module_span r (G,e) s = group_carrier G /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> e a x IN group_carrier G) /\
        (!x. x IN s /\ x IN group_carrier G ==> P x) /\
        P (group_id G) /\
        (!x. x IN group_carrier G /\ P x ==> P (group_inv G x)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ P x /\ P y
               ==> P (group_mul G x y)) /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G /\ P x
               ==> P (e a x))
        ==> !x. x IN group_carrier G ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                 `{x:B | x IN group_carrier G /\ P x}`]
    MODULE_SPAN_MINIMAL) THEN
  ASM_REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_INTER; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN ASM_MESON_TAC[];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates in a basis of two elements: c0 and c1 are linear, x is    *)
(* c0 x . b0 + c1 x . b1, and the coordinates of a . b0 + c . b1 are a, c.   *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_DOUBLETON_COORDINATES = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) b0 b1.
        module r (G,e) /\ ~(b0 = b1) /\ module_basis r (G,e) {b0,b1}
        ==> ?c0 c1.
              (!x. x IN group_carrier G
                   ==> c0 x IN ring_carrier r /\ c1 x IN ring_carrier r /\
                       x = group_mul G (e (c0 x) b0) (e (c1 x) b1)) /\
              (!x y. x IN group_carrier G /\ y IN group_carrier G
                     ==> c0 (group_mul G x y) = ring_add r (c0 x) (c0 y) /\
                         c1 (group_mul G x y) = ring_add r (c1 x) (c1 y)) /\
              (!a x. a IN ring_carrier r /\ x IN group_carrier G
                     ==> c0 (e a x) = ring_mul r a (c0 x) /\
                         c1 (e a x) = ring_mul r a (c1 x)) /\
              (!a c. a IN ring_carrier r /\ c IN ring_carrier r
                     ==> c0 (group_mul G (e a b0) (e c b1)) = a /\
                         c1 (group_mul G (e a b0) (e c b1)) = c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b1:B = b0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:B->A. c b0 IN ring_carrier r /\ c b1 IN ring_carrier r
             ==> group_sum G {b0,b1} (\b. (e:A->B->B) (c b) b) =
                 group_mul G (e (c b0) b0) (e (c b1) b1)`
  (LABEL_TAC "sum") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `\b:B. (e:A->B->B) (c b) b`; `b0:B`; `b1:B`]
      ABELIAN_GROUP_SUM_DOUBLETON) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{b0:B,b1}`; `b0:B`]
    MODULE_BASIS_COORDINATE_FUNCTIONAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{b0:B,b1}`; `b1:B`]
    MODULE_BASIS_COORDINATE_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REWRITE_TAC[FORALL_AND_THM; FORALL_UNWIND_THM2;
              TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:B->A`
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "c1"))) THEN
  REWRITE_TAC[ring_module; module_homomorphism; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:B->A`
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "c0"))) THEN
  REWRITE_TAC[ring_module; module_homomorphism; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a c:A. a IN ring_carrier r /\ c IN ring_carrier r
            ==> (c0:B->A) (group_mul G ((e:A->B->B) a b0) (e c b1)) = a /\
                (c1:B->A) (group_mul G (e a b0) (e c b1)) = c`
  (LABEL_TAC "val") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "c0" (MP_TAC o SPEC `\b:B. if b = b0 then a else c:A`) THEN
    REMOVE_THEN "c1" (MP_TAC o SPEC `\b:B. if b = b0 then a else c:A`) THEN
    REMOVE_THEN "sum" (MP_TAC o SPEC `\b:B. if b = b0 then a else c:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c0:B->A`; `c1:B->A`] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `{b0:B,b1}`; `x:B`]
      MODULE_BASIS_COORDINATES) THEN
    ASM_REWRITE_TAC[FST; SND; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                    NOT_IN_EMPTY] THEN
    REWRITE_TAC[FORALL_AND_THM; FORALL_UNWIND_THM2;
                TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "sum" (MP_TAC o SPEC `c:B->A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility in the fraction field of a discrete valuation ring is total. *)
(* ------------------------------------------------------------------------- *)

let DVR_FRACTIONS_DIVIDES_TOTAL = prove
 (`!(ro:A ring) (fK:B ring) (iota:A->B) x y.
        DVR ro /\ field_of_fractions (ro,fK) iota /\
        x IN ring_carrier fK /\ y IN ring_carrier fK
        ==> (?q. q IN ring_carrier ro /\ y = ring_mul fK (iota q) x) \/
            (?q. q IN ring_carrier ro /\ x = ring_mul fK (iota q) y)`,
  let lemma1 = prove
   (`!(f:B ring) x y va vb vc vd vq.
        integral_domain f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        va IN ring_carrier f /\ vb IN ring_carrier f /\
        vc IN ring_carrier f /\ vd IN ring_carrier f /\
        vq IN ring_carrier f /\
        ring_mul f vd x = vc /\ ring_mul f vb y = va /\
        ring_mul f va vd = ring_mul f (ring_mul f vb vc) vq /\
        ~(vb = ring_0 f) /\ ~(vd = ring_0 f)
        ==> y = ring_mul f vq x`,
    REPEAT STRIP_TAC THEN MG_E_DOMAIN_TAC)
  and lemma2 = prove
   (`!(f:B ring) x y va vb vc vd vq.
        integral_domain f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        va IN ring_carrier f /\ vb IN ring_carrier f /\
        vc IN ring_carrier f /\ vd IN ring_carrier f /\
        vq IN ring_carrier f /\
        ring_mul f vd x = vc /\ ring_mul f vb y = va /\
        ring_mul f vb vc = ring_mul f (ring_mul f va vd) vq /\
        ~(vb = ring_0 f) /\ ~(vd = ring_0 f)
        ==> x = ring_mul f vq y`,
    REPEAT STRIP_TAC THEN MG_E_DOMAIN_TAC) in
  REPEAT GEN_TAC THEN REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier ro ==> (iota:A->B) z IN ring_carrier fK`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `y:B` th) THEN MP_TAC(SPEC `x:B` th)) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `d:A`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:A ring`; `ring_mul ro b c:A`; `ring_mul ro a d:A`]
    DVR_DIVIDES_TOTAL) THEN
  ASM_SIMP_TAC[RING_MUL; ring_divides] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THENL
   [DISJ1_TAC THEN EXISTS_TAC `q:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lemma1;
    DISJ2_TAC THEN EXISTS_TAC `q:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lemma2] THEN
  MAP_EVERY EXISTS_TAC
   [`(iota:A->B) a`; `(iota:A->B) b`; `(iota:A->B) c`; `(iota:A->B) d`] THEN
  ASM_SIMP_TAC[] THEN
  (CONJ_TAC THENL
    [FIRST_ASSUM(fun th ->
       ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_MUL]);
     ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]]));;

(* ------------------------------------------------------------------------- *)
(* A pair (u,w) of semilinear maps of a module T = (tm,sm) over zp into a    *)
(* ring fK (scalars z of zp act on fK through sc z): a property Q of the     *)
(* determinants u x * w y - w x * u y that is closed under 0, sums,          *)
(* negatives and the scalars passes from a spanning set to all of T.         *)
(* ------------------------------------------------------------------------- *)

let SEMILINEAR_PAIR_DET_INDUCT = prove
 (`!(zp:Z ring) (tm:X group) (sm:Z->X->X) (fK:C ring) (sc:Z->C)
    (u:X->C) (w:X->C) s Q.
        module_span zp (tm,sm) s = group_carrier tm /\
        (!z y. z IN ring_carrier zp /\ y IN group_carrier tm
               ==> sm z y IN group_carrier tm) /\
        (!z. z IN ring_carrier zp ==> sc z IN ring_carrier fK) /\
        module_homomorphism zp
         ((tm,sm),(ring_additive_group fK,(\z v. ring_mul fK (sc z) v))) u /\
        module_homomorphism zp
         ((tm,sm),(ring_additive_group fK,(\z v. ring_mul fK (sc z) v))) w /\
        Q (ring_0 fK) /\
        (!v v'. v IN ring_carrier fK /\ v' IN ring_carrier fK /\ Q v /\ Q v'
                ==> Q (ring_add fK v v')) /\
        (!v. v IN ring_carrier fK /\ Q v ==> Q (ring_neg fK v)) /\
        (!z v. z IN ring_carrier zp /\ v IN ring_carrier fK /\ Q v
               ==> Q (ring_mul fK (sc z) v)) /\
        (!a b. a IN s /\ b IN s /\
               a IN group_carrier tm /\ b IN group_carrier tm
               ==> Q (ring_sub fK (ring_mul fK (u a) (w b))
                                  (ring_mul fK (w a) (u b))))
        ==> !x y. x IN group_carrier tm /\ y IN group_carrier tm
                  ==> Q (ring_sub fK (ring_mul fK (u x) (w y))
                                     (ring_mul fK (w x) (u y)))`,
  let rl tm = prove(tm,REPEAT STRIP_TAC THEN RING_TAC) in
  let id1 = rl
   `!(f:C ring) ub wb.
        ub IN ring_carrier f /\ wb IN ring_carrier f
        ==> ring_sub f (ring_mul f (ring_0 f) wb) (ring_mul f (ring_0 f) ub) =
            ring_0 f /\
            ring_sub f (ring_mul f ub (ring_0 f)) (ring_mul f wb (ring_0 f)) =
            ring_0 f`
  and inv1 = rl
   `!(f:C ring) ux wx ub wb.
        ux IN ring_carrier f /\ wx IN ring_carrier f /\
        ub IN ring_carrier f /\ wb IN ring_carrier f
        ==> ring_sub f (ring_mul f (ring_neg f ux) wb)
                       (ring_mul f (ring_neg f wx) ub) =
            ring_neg f (ring_sub f (ring_mul f ux wb) (ring_mul f wx ub)) /\
            ring_sub f (ring_mul f ub (ring_neg f wx))
                       (ring_mul f wb (ring_neg f ux)) =
            ring_neg f (ring_sub f (ring_mul f ub wx) (ring_mul f wb ux))`
  and mul1 = rl
   `!(f:C ring) ux wx uy wy ub wb.
        ux IN ring_carrier f /\ wx IN ring_carrier f /\
        uy IN ring_carrier f /\ wy IN ring_carrier f /\
        ub IN ring_carrier f /\ wb IN ring_carrier f
        ==> ring_sub f (ring_mul f (ring_add f ux uy) wb)
                       (ring_mul f (ring_add f wx wy) ub) =
            ring_add f (ring_sub f (ring_mul f ux wb) (ring_mul f wx ub))
                       (ring_sub f (ring_mul f uy wb) (ring_mul f wy ub)) /\
            ring_sub f (ring_mul f ub (ring_add f wx wy))
                       (ring_mul f wb (ring_add f ux uy)) =
            ring_add f (ring_sub f (ring_mul f ub wx) (ring_mul f wb ux))
                       (ring_sub f (ring_mul f ub wy) (ring_mul f wb uy))`
  and smul1 = rl
   `!(f:C ring) c ux wx ub wb.
        c IN ring_carrier f /\
        ux IN ring_carrier f /\ wx IN ring_carrier f /\
        ub IN ring_carrier f /\ wb IN ring_carrier f
        ==> ring_sub f (ring_mul f (ring_mul f c ux) wb)
                       (ring_mul f (ring_mul f c wx) ub) =
            ring_mul f c (ring_sub f (ring_mul f ux wb) (ring_mul f wx ub)) /\
            ring_sub f (ring_mul f ub (ring_mul f c wx))
                       (ring_mul f wb (ring_mul f c ux)) =
            ring_mul f c (ring_sub f (ring_mul f ub wx) (ring_mul f wb ux))` in
  let case_tac lem =
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[lem] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_MUL] in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; RING_ADDITIVE_GROUP;
              SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. b IN s /\ b IN group_carrier tm
        ==> !x. x IN group_carrier tm
                ==> Q (ring_sub fK (ring_mul fK ((u:X->C) x) ((w:X->C) b))
                                   (ring_mul fK (w x) (u b)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:X` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`zp:Z ring`; `tm:X group`; `sm:Z->X->X`; `s:X->bool`]
      MODULE_SPAN_CARRIER_INDUCT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[id1];
      case_tac inv1;
      case_tac mul1;
      case_tac smul1];
    ALL_TAC] THEN
  X_GEN_TAC `x:X` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`zp:Z ring`; `tm:X group`; `sm:Z->X->X`; `s:X->bool`]
    MODULE_SPAN_CARRIER_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SIMP_TAC[id1];
    case_tac inv1;
    case_tac mul1;
    case_tac smul1]);;

(* ------------------------------------------------------------------------- *)
(* The frame: two elements t1, t2 of T whose images under (u,w) are          *)
(* independent over fK and generate the images of all elements of T over ro. *)
(* ------------------------------------------------------------------------- *)

let SEMILINEAR_PAIR_FRAME_EXISTS = prove
 (`!(zp:Z ring) (tm:X group) (sm:Z->X->X) (ro:R ring) (fK:C ring)
    (iota:R->C) (i0:Z->R) (u:X->C) (w:X->C).
        finitely_generated_module zp (tm,sm) /\
        (!z y. z IN ring_carrier zp /\ y IN group_carrier tm
               ==> sm z y IN group_carrier tm) /\
        DVR ro /\ field_of_fractions (ro,fK) iota /\
        ring_homomorphism (zp,ro) i0 /\
        module_homomorphism zp
         ((tm,sm),
          (ring_additive_group fK,(\z v. ring_mul fK (iota (i0 z)) v))) u /\
        module_homomorphism zp
         ((tm,sm),
          (ring_additive_group fK,(\z v. ring_mul fK (iota (i0 z)) v))) w /\
        (?x y. x IN group_carrier tm /\ y IN group_carrier tm /\
               ~(ring_sub fK (ring_mul fK (u x) (w y))
                             (ring_mul fK (w x) (u y)) = ring_0 fK))
        ==> ?t1 t2 (q1:X->R) (q2:X->R).
              t1 IN group_carrier tm /\ t2 IN group_carrier tm /\
              ~(ring_sub fK (ring_mul fK (u t1) (w t2))
                            (ring_mul fK (w t1) (u t2)) = ring_0 fK) /\
              (!y. y IN group_carrier tm
                   ==> q1 y IN ring_carrier ro /\ q2 y IN ring_carrier ro /\
                       u y = ring_add fK (ring_mul fK (iota (q1 y)) (u t1))
                                         (ring_mul fK (iota (q2 y)) (u t2)) /\
                       w y = ring_add fK (ring_mul fK (iota (q1 y)) (w t1))
                                         (ring_mul fK (iota (q2 y)) (w t2)))`,
  let cramer = prove
   (`!(f:C ring) uy wy u1 w1 u2 w2 j1 j2 dl.
        integral_domain f /\
        uy IN ring_carrier f /\ wy IN ring_carrier f /\
        u1 IN ring_carrier f /\ w1 IN ring_carrier f /\
        u2 IN ring_carrier f /\ w2 IN ring_carrier f /\
        j1 IN ring_carrier f /\ j2 IN ring_carrier f /\
        dl IN ring_carrier f /\
        ring_sub f (ring_mul f uy w2) (ring_mul f wy u2) = ring_mul f j1 dl /\
        ring_sub f (ring_mul f u1 wy) (ring_mul f w1 uy) = ring_mul f j2 dl /\
        ring_sub f (ring_mul f u1 w2) (ring_mul f w1 u2) = dl /\
        ~(dl = ring_0 f)
        ==> uy = ring_add f (ring_mul f j1 u1) (ring_mul f j2 u2) /\
            wy = ring_add f (ring_mul f j1 w1) (ring_mul f j2 w2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN MG_E_DOMAIN_TAC)
  and rl tm = prove(tm,REPEAT STRIP_TAC THEN RING_TAC) in
  let qadd = rl
   `!(f:C ring) a b dl.
        a IN ring_carrier f /\ b IN ring_carrier f /\ dl IN ring_carrier f
        ==> ring_add f (ring_mul f a dl) (ring_mul f b dl) =
            ring_mul f (ring_add f a b) dl`
  and qneg = rl
   `!(f:C ring) a dl.
        a IN ring_carrier f /\ dl IN ring_carrier f
        ==> ring_neg f (ring_mul f a dl) = ring_mul f (ring_neg f a) dl`
  and qsm = rl
   `!(f:C ring) c a dl.
        c IN ring_carrier f /\ a IN ring_carrier f /\ dl IN ring_carrier f
        ==> ring_mul f c (ring_mul f a dl) = ring_mul f (ring_mul f c a) dl` in
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:X->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hu") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hw")
   (X_CHOOSE_THEN `x0:X` (X_CHOOSE_THEN `y0:X` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_NEG) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!q:R. q IN ring_carrier ro ==> (iota:R->C) q IN ring_carrier fK) /\
    (!z:Z. z IN ring_carrier zp ==> (i0:Z->R) z IN ring_carrier ro) /\
    (!z:Z. z IN ring_carrier zp ==> (iota:R->C) (i0 z) IN ring_carrier fK) /\
    (!a:X. a IN s ==> a IN group_carrier tm)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:X. y IN group_carrier tm
          ==> (u:X->C) y IN ring_carrier fK /\ (w:X->C) y IN ring_carrier fK`
  ASSUME_TAC THENL
   [USE_THEN "hu" MP_TAC THEN USE_THEN "hw" MP_TAC THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; RING_ADDITIVE_GROUP;
                SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(GEN `Q:C->bool` (BETA_RULE(ISPECL
   [`zp:Z ring`; `tm:X group`; `sm:Z->X->X`; `fK:C ring`;
    `\z:Z. (iota:R->C) (i0 z)`; `u:X->C`; `w:X->C`; `s:X->bool`;
    `Q:C->bool`] SEMILINEAR_PAIR_DET_INDUCT))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ind") THEN
  SUBGOAL_THEN
   `?a1 b1:X. a1 IN s /\ b1 IN s /\
              ~(ring_sub fK (ring_mul fK ((u:X->C) a1) ((w:X->C) b1))
                            (ring_mul fK (w a1) (u b1)) = ring_0 fK)`
  STRIP_ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC `\v:C. v = ring_0 fK`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_NEG_0];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        ASM_SMT_TAC[]];
      DISCH_THEN(MP_TAC o SPECL [`x0:X`; `y0:X`]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:C. (?a b:X. (a IN s /\ b IN s) /\
                   v = ring_sub fK (ring_mul fK ((u:X->C) a) ((w:X->C) b))
                                   (ring_mul fK (w a) (u b)))
          ==> v IN ring_carrier fK`
  (LABEL_TAC "vsin") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MG_E_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(v:C) (v':C). ?q:R. q IN ring_carrier ro /\
                          v' = ring_mul fK ((iota:R->C) q) v`;
    `{v:C | v IN {ring_sub fK (ring_mul fK ((u:X->C) a) ((w:X->C) b))
                              (ring_mul fK (w a) (u b)) |
                  a IN s /\ b IN s} /\
            ~(v = ring_0 fK)}`]
   FINITE_TOTAL_PREORDER_MINIMUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN
      MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `ring_sub fK (ring_mul fK ((u:X->C) a1) ((w:X->C) b1))
                             (ring_mul fK (w a1) (u b1))` THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`a1:X`; `b1:X`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC DVR_FRACTIONS_DIVIDES_TOTAL THEN ASM_REWRITE_TAC[] THEN
      MG_E_CARRIER_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`; `z:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1)
                                 (MP_TAC o CONJUNCT2 o CONJUNCT2)) THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `q:R` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `q':R` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(x:C) IN ring_carrier fK` ASSUME_TAC THENL
       [USE_THEN "vsin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      EXISTS_TAC `ring_mul ro q' q:R` THEN ASM_SIMP_TAC[RING_MUL; qsm]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:C` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a0:X` (X_CHOOSE_THEN `b0:X`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (ASSUME_TAC o SYM))))
     ASSUME_TAC)
   (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN `(dl:C) IN ring_carrier fK` ASSUME_TAC THENL
   [EXPAND_TAC "dl" THEN MG_E_CARRIER_TAC; ALL_TAC] THEN
  USE_THEN "ind" (MP_TAC o SPEC
   `\v:C. ?q:R. q IN ring_carrier ro /\
                v = ring_mul fK ((iota:R->C) q) dl`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ring_0 ro:R` THEN ASM_SIMP_TAC[RING_0; RING_MUL_LZERO];
      MAP_EVERY X_GEN_TAC [`v:C`; `v':C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `q:R` STRIP_ASSUME_TAC)
                        (X_CHOOSE_THEN `q':R` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `ring_add ro q q':R` THEN ASM_SIMP_TAC[RING_ADD; qadd];
      X_GEN_TAC `v:C` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `q:R` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `ring_neg ro q:R` THEN ASM_SIMP_TAC[RING_NEG; qneg];
      MAP_EVERY X_GEN_TAC [`z:Z`; `v:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `q:R` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `ring_mul ro ((i0:Z->R) z) q:R` THEN
      ASM_SIMP_TAC[RING_MUL; qsm];
      MAP_EVERY X_GEN_TAC [`a:X`; `b:X`] THEN STRIP_TAC THEN
      ASM_CASES_TAC
       `ring_sub fK (ring_mul fK ((u:X->C) a) ((w:X->C) b))
                    (ring_mul fK (w a) (u b)) = ring_0 fK`
      THENL
       [EXISTS_TAC `ring_0 ro:R` THEN
        ASM_SIMP_TAC[RING_0; RING_MUL_LZERO];
        USE_THEN "min" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXISTS_TAC [`a:X`; `b:X`] THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `qf:X->X->R` (LABEL_TAC "qf")) THEN
  MAP_EVERY EXISTS_TAC
   [`a0:X`; `b0:X`; `\y:X. (qf:X->X->R) y b0`; `\y:X. (qf:X->X->R) a0 y`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
  REMOVE_THEN "qf" (fun th ->
    MP_TAC(SPECL [`y:X`; `b0:X`] th) THEN
    MP_TAC(SPECL [`a0:X`; `y:X`] th)) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC cramer THEN EXISTS_TAC `dl:C` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The decision procedure for integral domains on a goal in the ring f, with *)
(* those assumptions that are equations or negated equations between         *)
(* elements, memberships in f, or integral_domain f; memberships that the    *)
(* procedure asks for beyond these are left to the simplifier.               *)
(* ------------------------------------------------------------------------- *)

let MG_E_FIELD_TAC (f:term) : tactic =
  let ety = hd(snd(dest_type(type_of f))) in
  let ok c =
    (is_eq c && type_of (lhs c) = ety) ||
    (is_neg c && is_eq (rand c) && type_of (lhs (rand c)) = ety) ||
    (match c with
       Comb(Comb(Const("IN",_),_),Comb(Const("ring_carrier",_),r)) -> r = f
     | Comb(Const("integral_domain",_),r) -> r = f
     | _ -> false) in
  fun (asl,w) ->
    let ths = filter (ok o concl) (map snd asl) in
    let tm = itlist (fun th t -> mk_imp(concl th,t)) ths w in
    let th = INTEGRAL_DOMAIN_RULE tm in
    let th0 = if aconv (concl th) tm then th else UNDISCH th in
    let thw = rev_itlist (fun a th -> MP th a) ths th0 in
    let extra =
      filter (fun h -> not (exists (fun (_,a) -> aconv (concl a) h) asl))
             (hyp th0) in
    let side =
      POP_ASSUM_LIST(fun ths -> MAP_EVERY ASSUME_TAC
        (rev(filter (not o is_eq o concl) ths))) THEN
      MG_E_CARRIER_TAC in
    let rec close hs th =
      match hs with
        [] -> ACCEPT_TAC th
      | c::rest ->
          SUBGOAL_THEN c (fun cth -> close rest (PROVE_HYP cth th)) in
    (close extra thw THEN side) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* An additive map ph of T that acts on (u,w) by the matrix (al be; ga ep)   *)
(* over fK acts on the coefficients (q1,q2) in a frame t1, t2 by the matrix  *)
(* with columns (q1,q2)(ph t1) and (q1,q2)(ph t2); that matrix has the trace *)
(* al + ep and the determinant al * ep - be * ga.                            *)
(* ------------------------------------------------------------------------- *)

let SEMILINEAR_PAIR_FRAME_ACTION = prove
 (`!(tm:X group) (ro:R ring) (fK:C ring) (iota:R->C) (u:X->C) (w:X->C)
    t1 t2 (q1:X->R) (q2:X->R) (ph:X->X) al be ga ep.
        field fK /\ ring_monomorphism (ro,fK) iota /\
        t1 IN group_carrier tm /\ t2 IN group_carrier tm /\
        (!y. y IN group_carrier tm
             ==> u y IN ring_carrier fK /\ w y IN ring_carrier fK) /\
        ~(ring_sub fK (ring_mul fK (u t1) (w t2))
                      (ring_mul fK (w t1) (u t2)) = ring_0 fK) /\
        (!y. y IN group_carrier tm
             ==> q1 y IN ring_carrier ro /\ q2 y IN ring_carrier ro /\
                 u y = ring_add fK (ring_mul fK (iota (q1 y)) (u t1))
                                   (ring_mul fK (iota (q2 y)) (u t2)) /\
                 w y = ring_add fK (ring_mul fK (iota (q1 y)) (w t1))
                                   (ring_mul fK (iota (q2 y)) (w t2))) /\
        al IN ring_carrier fK /\ be IN ring_carrier fK /\
        ga IN ring_carrier fK /\ ep IN ring_carrier fK /\
        (!y. y IN group_carrier tm
             ==> ph y IN group_carrier tm /\
                 u (ph y) = ring_add fK (ring_mul fK al (u y))
                                        (ring_mul fK be (w y)) /\
                 w (ph y) = ring_add fK (ring_mul fK ga (u y))
                                        (ring_mul fK ep (w y)))
        ==> (!y. y IN group_carrier tm
                 ==> q1 (ph y) =
                     ring_add ro (ring_mul ro (q1 (ph t1)) (q1 y))
                                 (ring_mul ro (q1 (ph t2)) (q2 y)) /\
                     q2 (ph y) =
                     ring_add ro (ring_mul ro (q2 (ph t1)) (q1 y))
                                 (ring_mul ro (q2 (ph t2)) (q2 y))) /\
            iota (ring_add ro (q1 (ph t1)) (q2 (ph t2))) = ring_add fK al ep /\
            iota (ring_sub ro (ring_mul ro (q1 (ph t1)) (q2 (ph t2)))
                              (ring_mul ro (q1 (ph t2)) (q2 (ph t1)))) =
            ring_sub fK (ring_mul fK al ep) (ring_mul fK be ga)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frame") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "act")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!q:R. q IN ring_carrier ro ==> (iota:R->C) q IN ring_carrier fK`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  let at lab tms =
    USE_THEN lab (fun th -> MAP_EVERY (fun t ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME t))) tms) in
  at "car" [`(t1:X) IN group_carrier tm`; `(t2:X) IN group_carrier tm`] THEN
  at "act" [`(t1:X) IN group_carrier tm`; `(t2:X) IN group_carrier tm`] THEN
  at "frame" [`(ph:X->X) t1 IN group_carrier tm`;
              `(ph:X->X) t2 IN group_carrier tm`] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    at "act" [`(y:X) IN group_carrier tm`] THEN
    at "frame" [`(y:X) IN group_carrier tm`;
                `(ph:X->X) y IN group_carrier tm`] THEN
    CONJ_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN MG_E_FIELD_TAC `fK:C ring`;
    ASM_SIMP_TAC[] THEN MG_E_FIELD_TAC `fK:C ring`;
    ASM_SIMP_TAC[RING_MUL] THEN MG_E_FIELD_TAC `fK:C ring`]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients in a frame: (1,0) at t1 and (0,1) at t2; additive where  *)
(* (u,w) is additive; scaled by c in ro where (u,w) is scaled by iota c.     *)
(* ------------------------------------------------------------------------- *)

let SEMILINEAR_PAIR_FRAME_LINEAR = prove
 (`!(tm:X group) (ro:R ring) (fK:C ring) (iota:R->C) (u:X->C) (w:X->C)
    t1 t2 (q1:X->R) (q2:X->R).
        field fK /\ ring_monomorphism (ro,fK) iota /\
        t1 IN group_carrier tm /\ t2 IN group_carrier tm /\
        (!y. y IN group_carrier tm
             ==> u y IN ring_carrier fK /\ w y IN ring_carrier fK) /\
        ~(ring_sub fK (ring_mul fK (u t1) (w t2))
                      (ring_mul fK (w t1) (u t2)) = ring_0 fK) /\
        (!y. y IN group_carrier tm
             ==> q1 y IN ring_carrier ro /\ q2 y IN ring_carrier ro /\
                 u y = ring_add fK (ring_mul fK (iota (q1 y)) (u t1))
                                   (ring_mul fK (iota (q2 y)) (u t2)) /\
                 w y = ring_add fK (ring_mul fK (iota (q1 y)) (w t1))
                                   (ring_mul fK (iota (q2 y)) (w t2)))
        ==> (q1 t1 = ring_1 ro /\ q2 t1 = ring_0 ro /\
             q1 t2 = ring_0 ro /\ q2 t2 = ring_1 ro) /\
            (!x y z. x IN group_carrier tm /\ y IN group_carrier tm /\
                     z IN group_carrier tm /\
                     u z = ring_add fK (u x) (u y) /\
                     w z = ring_add fK (w x) (w y)
                     ==> q1 z = ring_add ro (q1 x) (q1 y) /\
                         q2 z = ring_add ro (q2 x) (q2 y)) /\
            (!c x y. c IN ring_carrier ro /\
                     x IN group_carrier tm /\ y IN group_carrier tm /\
                     u y = ring_mul fK (iota c) (u x) /\
                     w y = ring_mul fK (iota c) (w x)
                     ==> q1 y = ring_mul ro c (q1 x) /\
                         q2 y = ring_mul ro c (q2 x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frame")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`ro:R ring`; `fK:C ring`; `iota:R->C`]
    RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!q:R. q IN ring_carrier ro ==> (iota:R->C) q IN ring_carrier fK`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  let at lab tms =
    USE_THEN lab (fun th -> MAP_EVERY (fun t ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME t))) tms) in
  at "car" [`(t1:X) IN group_carrier tm`; `(t2:X) IN group_carrier tm`] THEN
  REPEAT CONJ_TAC THENL
   [at "frame" [`(t1:X) IN group_carrier tm`] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1] THEN
    MG_E_FIELD_TAC `fK:C ring`;
    at "frame" [`(t1:X) IN group_carrier tm`] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_0] THEN
    MG_E_FIELD_TAC `fK:C ring`;
    at "frame" [`(t2:X) IN group_carrier tm`] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_0] THEN
    MG_E_FIELD_TAC `fK:C ring`;
    at "frame" [`(t2:X) IN group_carrier tm`] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1] THEN
    MG_E_FIELD_TAC `fK:C ring`;
    MAP_EVERY X_GEN_TAC [`x:X`; `y:X`; `z:X`] THEN STRIP_TAC THEN
    at "car" [`(x:X) IN group_carrier tm`; `(y:X) IN group_carrier tm`;
              `(z:X) IN group_carrier tm`] THEN
    at "frame" [`(x:X) IN group_carrier tm`; `(y:X) IN group_carrier tm`;
                `(z:X) IN group_carrier tm`] THEN
    CONJ_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN MG_E_FIELD_TAC `fK:C ring`;
    MAP_EVERY X_GEN_TAC [`c:R`; `x:X`; `y:X`] THEN STRIP_TAC THEN
    at "car" [`(x:X) IN group_carrier tm`; `(y:X) IN group_carrier tm`] THEN
    at "frame" [`(x:X) IN group_carrier tm`; `(y:X) IN group_carrier tm`] THEN
    CONJ_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN MG_E_FIELD_TAC `fK:C ring`]);;

(* ------------------------------------------------------------------------- *)
(* A group G that acts on T such that every element acts on (u,w) by a       *)
(* matrix over fK: the matrices r s with columns (q1,q2)(s t1), (q1,q2)(s t2)*)
(* of the coefficients in a frame form a homomorphism of G into GL_2(ro);    *)
(* the coefficients are equivariant; trace and determinant are those of the  *)
(* matrix over fK.                                                           *)
(* ------------------------------------------------------------------------- *)

let SEMILINEAR_PAIR_FRAME_REPRESENTATION = prove
 (`!(G:Y group) (tm:X group) (act:Y->X->X) (ro:R ring) (fK:C ring)
    (iota:R->C) (u:X->C) (w:X->C) t1 t2 (q1:X->R) (q2:X->R).
        field fK /\ integral_domain ro /\ ring_monomorphism (ro,fK) iota /\
        t1 IN group_carrier tm /\ t2 IN group_carrier tm /\
        (!y. y IN group_carrier tm
             ==> u y IN ring_carrier fK /\ w y IN ring_carrier fK) /\
        ~(ring_sub fK (ring_mul fK (u t1) (w t2))
                      (ring_mul fK (w t1) (u t2)) = ring_0 fK) /\
        (!y. y IN group_carrier tm
             ==> q1 y IN ring_carrier ro /\ q2 y IN ring_carrier ro /\
                 u y = ring_add fK (ring_mul fK (iota (q1 y)) (u t1))
                                   (ring_mul fK (iota (q2 y)) (u t2)) /\
                 w y = ring_add fK (ring_mul fK (iota (q1 y)) (w t1))
                                   (ring_mul fK (iota (q2 y)) (w t2))) /\
        (!s y. s IN group_carrier G /\ y IN group_carrier tm
               ==> act s y IN group_carrier tm) /\
        (!y. y IN group_carrier tm ==> act (group_id G) y = y) /\
        (!s s' y. s IN group_carrier G /\ s' IN group_carrier G /\
                  y IN group_carrier tm
                  ==> act (group_mul G s s') y = act s (act s' y)) /\
        (!s. s IN group_carrier G
             ==> ?al be ga ep.
                   al IN ring_carrier fK /\ be IN ring_carrier fK /\
                   ga IN ring_carrier fK /\ ep IN ring_carrier fK /\
                   !y. y IN group_carrier tm
                       ==> u (act s y) =
                           ring_add fK (ring_mul fK al (u y))
                                       (ring_mul fK be (w y)) /\
                           w (act s y) =
                           ring_add fK (ring_mul fK ga (u y))
                                       (ring_mul fK ep (w y)))
        ==> group_homomorphism (G,general_linear_group ro)
              (\s. ring_mat2 (q1 (act s t1)) (q1 (act s t2))
                             (q2 (act s t1)) (q2 (act s t2))) /\
            (!s y. s IN group_carrier G /\ y IN group_carrier tm
                   ==> q1 (act s y) =
                       ring_add ro (ring_mul ro (q1 (act s t1)) (q1 y))
                                   (ring_mul ro (q1 (act s t2)) (q2 y)) /\
                       q2 (act s y) =
                       ring_add ro (ring_mul ro (q2 (act s t1)) (q1 y))
                                   (ring_mul ro (q2 (act s t2)) (q2 y))) /\
            (!s al be ga ep.
                s IN group_carrier G /\
                al IN ring_carrier fK /\ be IN ring_carrier fK /\
                ga IN ring_carrier fK /\ ep IN ring_carrier fK /\
                (!y. y IN group_carrier tm
                     ==> u (act s y) =
                         ring_add fK (ring_mul fK al (u y))
                                     (ring_mul fK be (w y)) /\
                         w (act s y) =
                         ring_add fK (ring_mul fK ga (u y))
                                     (ring_mul fK ep (w y)))
                ==> iota (ring_add ro (q1 (act s t1)) (q2 (act s t2))) =
                    ring_add fK al ep /\
                    iota (ring_sub ro
                           (ring_mul ro (q1 (act s t1)) (q2 (act s t2)))
                           (ring_mul ro (q1 (act s t2)) (q2 (act s t1)))) =
                    ring_sub fK (ring_mul fK al ep) (ring_mul fK be ga))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frame") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "actc") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "act1") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "actm") (LABEL_TAC "mat")) THEN
  let actl al be ga ep =
    ISPECL
     [`tm:X group`; `ro:R ring`; `fK:C ring`; `iota:R->C`; `u:X->C`;
      `w:X->C`; `t1:X`; `t2:X`; `q1:X->R`; `q2:X->R`; `(act:Y->X->X) s`;
      al; be; ga; ep] SEMILINEAR_PAIR_FRAME_ACTION
  and at lab tms =
    USE_THEN lab (fun th -> MAP_EVERY (fun t ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME t))) tms) in
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (q1:X->R) ((act:Y->X->X) s t1) IN ring_carrier ro /\
            q1 (act s t2) IN ring_carrier ro /\
            (q2:X->R) (act s t1) IN ring_carrier ro /\
            q2 (act s t2) IN ring_carrier ro`
  (LABEL_TAC "ent") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(act:Y->X->X) s t1 IN group_carrier tm /\
      act s t2 IN group_carrier tm`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    at "frame" [`(act:Y->X->X) s t1 IN group_carrier tm`;
                `(act:Y->X->X) s t2 IN group_carrier tm`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(q1:X->R) t1 = ring_1 ro /\ q1 t2 = ring_0 ro /\
    (q2:X->R) t1 = ring_0 ro /\ q2 t2 = ring_1 ro`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`tm:X group`; `ro:R ring`; `fK:C ring`; `iota:R->C`; `u:X->C`;
      `w:X->C`; `t1:X`; `t2:X`; `q1:X->R`; `q2:X->R`]
     SEMILINEAR_PAIR_FRAME_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s y. s IN group_carrier G /\ y IN group_carrier tm
          ==> (q1:X->R) ((act:Y->X->X) s y) =
              ring_add ro (ring_mul ro (q1 (act s t1)) (q1 y))
                          (ring_mul ro (q1 (act s t2)) (q2 y)) /\
              (q2:X->R) (act s y) =
              ring_add ro (ring_mul ro (q2 (act s t1)) (q1 y))
                          (ring_mul ro (q2 (act s t2)) (q2 y))`
  (LABEL_TAC "eqv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "mat" (MP_TAC o SPEC `s:Y`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `al:C` (X_CHOOSE_THEN `be:C`
     (X_CHOOSE_THEN `ga:C` (X_CHOOSE_THEN `ep:C` STRIP_ASSUME_TAC)))) THEN
    MP_TAC(actl `al:C` `be:C` `ga:C` `ep:C`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      DISCH_THEN(MP_TAC o SPEC `y:X` o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "eqv" (fun eqv ->
   SUBGOAL_THEN
    `!s s'. s IN group_carrier G /\ s' IN group_carrier G
            ==> (q1:X->R) ((act:Y->X->X) (group_mul G s s') t1) =
                ring_add ro (ring_mul ro (q1 (act s t1)) (q1 (act s' t1)))
                            (ring_mul ro (q1 (act s t2)) (q2 (act s' t1))) /\
                q1 (act (group_mul G s s') t2) =
                ring_add ro (ring_mul ro (q1 (act s t1)) (q1 (act s' t2)))
                            (ring_mul ro (q1 (act s t2)) (q2 (act s' t2))) /\
                (q2:X->R) (act (group_mul G s s') t1) =
                ring_add ro (ring_mul ro (q2 (act s t1)) (q1 (act s' t1)))
                            (ring_mul ro (q2 (act s t2)) (q2 (act s' t1))) /\
                q2 (act (group_mul G s s') t2) =
                ring_add ro (ring_mul ro (q2 (act s t1)) (q1 (act s' t2)))
                            (ring_mul ro (q2 (act s t2)) (q2 (act s' t2)))`
   (LABEL_TAC "rmul") THENL
    [REPEAT GEN_TAC THEN STRIP_TAC THEN
     SUBGOAL_THEN
      `(act:Y->X->X) s' t1 IN group_carrier tm /\
       act s' t2 IN group_carrier tm`
     STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
     MP_TAC(SPECL [`s:Y`; `(act:Y->X->X) s' t1`] eqv) THEN
     MP_TAC(SPECL [`s:Y`; `(act:Y->X->X) s' t2`] eqv) THEN
     ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   REPEAT CONJ_TAC THENL
    [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                 IN_GENERAL_LINEAR_GROUP_MAT2] THEN
     REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN CONJ_TAC THENL
      [X_GEN_TAC `s:Y` THEN DISCH_TAC THEN
       SUBGOAL_THEN `group_inv G (s:Y) IN group_carrier G` ASSUME_TAC THENL
        [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
       at "ent" [`(s:Y) IN group_carrier G`;
                 `group_inv G (s:Y) IN group_carrier G`] THEN
       ASM_REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
        [MG_E_CARRIER_TAC; ALL_TAC] THEN
       EXISTS_TAC
        `ring_sub ro
          (ring_mul ro ((q1:X->R) ((act:Y->X->X) (group_inv G s) t1))
                       ((q2:X->R) (act (group_inv G s) t2)))
          (ring_mul ro (q1 (act (group_inv G s) t2))
                       (q2 (act (group_inv G s) t1)))` THEN
       CONJ_TAC THENL [MG_E_CARRIER_TAC; ALL_TAC] THEN
       REMOVE_THEN "rmul" (MP_TAC o SPECL [`s:Y`; `group_inv G (s:Y)`]) THEN
       SUBGOAL_THEN `group_mul G s (group_inv G (s:Y)) = group_id G`
       SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_RINV]; ALL_TAC] THEN
       ASM_SIMP_TAC[] THEN STRIP_TAC THEN
       MG_E_FIELD_TAC `ro:R ring`;
       MAP_EVERY X_GEN_TAC [`s:Y`; `s':Y`] THEN STRIP_TAC THEN
       at "ent" [`(s:Y) IN group_carrier G`; `(s':Y) IN group_carrier G`] THEN
       ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ]];
     ACCEPT_TAC eqv;
     REPEAT GEN_TAC THEN STRIP_TAC THEN
     MP_TAC(actl `al:C` `be:C` `ga:C` `ep:C`) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; SIMP_TAC[]]]));;

(* ------------------------------------------------------------------------- *)
(* An additive map q of a group G into a ring r takes n-th powers to         *)
(* multiples by n.                                                           *)
(* ------------------------------------------------------------------------- *)

let ADDITIVE_MAP_GROUP_POW = prove
 (`!(G:X group) (r:R ring) (q:X->R).
        (!x. x IN group_carrier G ==> q x IN ring_carrier r) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> q (group_mul G x y) = ring_add r (q x) (q y))
        ==> !x n. x IN group_carrier G
                  ==> q (group_pow G x n) =
                      ring_mul r (ring_of_num r n) (q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_homomorphism (G,ring_additive_group r) (q:X->R)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th;
                 GROUP_POW_RING_ADDITIVE_GROUP]));;

(* ------------------------------------------------------------------------- *)
(* A matrix 1 + c X with c in an ideal j is the identity modulo j.           *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_COSET_MAT2_CONGRUENT_1 = prove
 (`!(r:A ring) j c x1 x2 x3 x4.
        ring_ideal r j /\ c IN j /\
        x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        x3 IN ring_carrier r /\ x4 IN ring_carrier r
        ==> ring_matrix_map (ring_coset r j)
             (ring_mat2 (ring_add r (ring_1 r) (ring_mul r c x1))
                        (ring_add r (ring_0 r) (ring_mul r c x2))
                        (ring_add r (ring_0 r) (ring_mul r c x3))
                        (ring_add r (ring_1 r) (ring_mul r c x4))) =
            ring_matrix_1 (quotient_ring r j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r c x1 IN j /\ ring_mul r c x2 IN j /\
    ring_mul r c x3 IN j /\ ring_mul r (c:A) x4 IN j`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_RING_IDEAL_RMUL]; ALL_TAC] THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_1; QUOTIENT_RING_0; RING_COSET_EQ;
               RING_COSET_EQ_IDEAL; RING_1; RING_0; RING_ADD; RING_MUL;
               RING_ADD_LZERO; RING_RULE
                `ring_sub r (ring_add r (ring_1 r) y) (ring_1 r) = y:A`]);;

the_interface := mg_e_jzero1_saved_interface;;
type_invention_error := mg_e_jzero1_saved_tie;;
