(* ========================================================================= *)
(* The crossing equation at a node from a unit, by corrections of one        *)
(* coordinate                                                                *)
(*                                                                           *)
(* Let l be a field with two subrings w1, w2 and ring homomorphisms rho1,    *)
(* rho2 into the function field fb of a curve whose kernels are the          *)
(* nonunits (two valuation rings of l with their residue maps), x1, x2 two   *)
(* places of fb, tb a subring of l (the functions regular on the tube of the *)
(* node), kf a subfield of l, c a constant of kf in both kernels that is     *)
(* invertible in tb, and u, u' two functions with u u' = c^m: u a unit of w1 *)
(* whose first residue has the order nu at x1 and at x2, u' in w1, w2 and tb *)
(* with first residue 0 and second residue the first residue of u. Assume:   *)
(* the residues of a function of w1 and w2 in tb have a common value at x1   *)
(* and x2; such a function whose residues have the order 0 there is          *)
(* invertible in tb; a function of kf in w2 with second residue 0 is c times *)
(* such a function; a function of kf in w2 whose second residue is regular   *)
(* at x2 has the second residue of a function of kf in w1, w2 and tb; and    *)
(* some t0 of kf in w1, w2, tb has second residue 0 and a first residue of   *)
(* order 1 at x1. Then 0 < nu, nu divides m, and there are x, y of kf in     *)
(* w1, w2 and tb with x y = c^(m / nu), where the first residue of x and the *)
(* second of y are 0, the second residue of x has the order 1 at x2 and the  *)
(* first residue of y the order 1 at x1 (NODE_CROSSING_OF_UNIT).             *)
(*                                                                           *)
(* How the proof goes. Write t = c^i b with b in w2, starting from t0 = c b  *)
(* (i = 1). While i nu < m (NODE_CROSSING_STEP): if the second residue of b  *)
(* is 0, b = c b'; else t^m / u^i = b^m u'^i is regular on the tube, so its  *)
(* second residue is regular at x2, m o + i nu >= 0 for the order o of the   *)
(* second residue of b, hence o >= 0, that residue lifts to d, and           *)
(* t - c^i d = c^(i+1) b'. When m <= i nu (NODE_CROSSING_END): t^nu / u =    *)
(* c^(i nu - m) b^nu u' is regular on the tube and its first residue has the *)
(* order 0 at x1, so its second residue is not 0: i nu = m; it is a unit on  *)
(* the tube, hence so is t, and x = c^i / t, y = t. The order nu is positive *)
(* because the residues of u' have a common value, which is 0.               *)
(*                                                                           *)
(* General lemmas: CURVE_VALUE_NONZERO, CURVE_VALUE_ORD_ZERO (values at a    *)
(* place of a curve), RESIDUE_UNIT_INV_ORD.                                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_node_unit_crossing_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_width_base.ml";;
type_invention_error := true;;

let mg_node_unit_crossing_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Values at a place of a curve: f has the value a at P when f = h a or      *)
(* f - h a has positive order at P.                                          *)
(* ------------------------------------------------------------------------- *)

(* A value of a function of order 0 that is not 0 is not 0.                  *)
let CURVE_VALUE_NONZERO = prove
 (`!(k:C ring) (l:B ring) (h:C->B) P f a.
     field_extension (k,l) h /\ curve_place (k,l) h P /\
     f IN ring_carrier l /\ a IN ring_carrier k /\
     ~(f = ring_0 l) /\ curve_ord l P f = &0 /\
     (f = h a \/ &0 < curve_ord l P (ring_sub l f (h a)))
     ==> ~(a = ring_0 k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ext pl fc ac fnz of val" THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(h:C->B) (ring_0 k) = ring_0 l` ASSUME_TAC THENL
   [USE_THEN "ext" MP_TAC THEN REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  REMOVE_THEN "val" MP_TAC THEN
  ASM_SIMP_TAC[RING_SUB_RZERO; INT_LT_REFL]);;

(* A function with a value that is not 0 is not 0 and has the order 0.       *)
let CURVE_VALUE_ORD_ZERO = prove
 (`!(k:C ring) (l:B ring) (h:C->B) P f a.
     field_extension (k,l) h /\ curve_place (k,l) h P /\
     f IN ring_carrier l /\ a IN ring_carrier k /\ ~(a = ring_0 k) /\
     (f = h a \/ &0 < curve_ord l P (ring_sub l f (h a)))
     ==> ~(f = ring_0 l) /\ curve_ord l P f = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "ext pl fc ac anz val" THEN
  USE_THEN "ext" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(h:C->B) a IN ring_carrier l /\ ~(h a = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:C ring`; `l:B ring`; `h:C->B`; `P:B->bool`; `a:C`]
    CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "oc") THEN
  REMOVE_THEN "val" (DISJ_CASES_THEN2 SUBST_ALL_TAC (LABEL_TAC "pos")) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `d = ring_sub l (f:B) ((h:C->B) a)` THEN
  SUBGOAL_THEN `(d:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "pos" MP_TAC THEN
    REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `f = ring_add l ((h:C->B) a) (d:B)` SUBST1_TAC THENL
   [EXPAND_TAC "d" THEN RING_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:C ring`; `l:B ring`; `h:C->B`; `P:B->bool`;
                 `(h:C->B) a`; `d:B`] CURVE_ORD_ADD_STRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:C ring`; `l:B ring`; `h:C->B`; `P:B->bool`;
                 `(h:C->B) a`] CURVE_ORD_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "pos" MP_TAC THEN ASM_REWRITE_TAC[INT_LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Identities of a ring and of a field for the functions of the proof.       *)
(* ------------------------------------------------------------------------- *)

let NODE_CROSSING_ID_G = prove
 (`!(l:A ring) p u u' bn iu.
     p IN ring_carrier l /\ u IN ring_carrier l /\ u' IN ring_carrier l /\
     bn IN ring_carrier l /\ iu IN ring_carrier l /\
     ring_mul l u iu = ring_1 l
     ==> ring_mul l (ring_mul l (ring_mul l p (ring_mul l u u')) bn) iu =
         ring_mul l (ring_mul l p bn) u'`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NODE_CROSSING_ID_H = prove
 (`!(l:A ring) a a' e d.
     a IN ring_carrier l /\ a' IN ring_carrier l /\ e IN ring_carrier l /\
     d IN ring_carrier l /\ ring_mul l a d = ring_1 l
     ==> ring_mul l (ring_mul l (ring_mul l a a') e) d = ring_mul l e a'`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NODE_CROSSING_ID_INV = prove
 (`!(l:A ring) t tp iu.
     field l /\ t IN ring_carrier l /\ tp IN ring_carrier l /\
     iu IN ring_carrier l /\ ~(t = ring_0 l) /\ ~(tp = ring_0 l) /\
     ~(iu = ring_0 l)
     ==> ring_inv l t =
         ring_mul l (ring_mul l
           (ring_inv l (ring_mul l (ring_mul l t tp) iu)) tp) iu`,
  FIELD_TAC);;

let NODE_CROSSING_ID_X = prove
 (`!(l:A ring) p b.
     field l /\ p IN ring_carrier l /\ b IN ring_carrier l /\
     ~(p = ring_0 l) /\ ~(b = ring_0 l)
     ==> ring_mul l p (ring_inv l (ring_mul l p b)) = ring_inv l b`,
  FIELD_TAC);;

let NODE_CROSSING_ID_XY = prove
 (`!(l:A ring) p t.
     field l /\ p IN ring_carrier l /\ t IN ring_carrier l /\
     ~(t = ring_0 l)
     ==> ring_mul l (ring_mul l p (ring_inv l t)) t = p`,
  FIELD_TAC);;

let NODE_CROSSING_ID_IU = prove
 (`!(l:A ring) u u' cm.
     field l /\ u IN ring_carrier l /\ u' IN ring_carrier l /\
     cm IN ring_carrier l /\ ~(u = ring_0 l) /\ ~(cm = ring_0 l) /\
     ring_mul l u u' = cm
     ==> ring_inv l u = ring_mul l u' (ring_inv l cm)`,
  FIELD_TAC);;

let NODE_CROSSING_ID_SUB = prove
 (`!(l:A ring) p b d.
     p IN ring_carrier l /\ b IN ring_carrier l /\ d IN ring_carrier l
     ==> ring_sub l (ring_mul l p b) (ring_mul l p d) =
         ring_mul l p (ring_sub l b d)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NODE_CROSSING_ID_SUC = prove
 (`!(l:A ring) c i b.
     c IN ring_carrier l /\ b IN ring_carrier l
     ==> ring_mul l (ring_pow l c i) (ring_mul l c b) =
         ring_mul l (ring_pow l c (i + 1)) b`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_MUL_ASSOC; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* A unit z of a subring w with a homomorphism rho into the field of a       *)
(* curve: the images of z and of 1 / z are not 0 and have opposite orders    *)
(* at every place.                                                           *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_UNIT_INV_ORD = prove
 (`!(l:A ring) w (kc:C ring) (fb:B ring) (hh:C->B) (rho:A->B) P z.
     w subring_of l /\ ring_homomorphism(subring_generated l w,fb) rho /\
     curve_place (kc,fb) hh P /\
     z IN w /\ ring_inv l z IN w /\ ring_mul l z (ring_inv l z) = ring_1 l
     ==> ~(rho z = ring_0 fb) /\ ~(rho(ring_inv l z) = ring_0 fb) /\
         curve_ord fb P (rho(ring_inv l z)) = --(curve_ord fb P (rho z))`,
  REPEAT GEN_TAC THEN INTRO_TAC "sw hom pl zw izw zz" THEN
  MP_TAC(ISPECL [`l:A ring`; `w:A->bool`; `fb:B ring`; `rho:A->B`]
    RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "hc h1 h0 hp hm"] THEN
  USE_THEN "pl" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `ring_mul fb ((rho:A->B) z) (rho(ring_inv l z)) = ring_1 fb`
  (LABEL_TAC "prod") THENL
   [USE_THEN "hm" (MP_TAC o SPECL [`z:A`; `ring_inv l (z:A)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:A->B) z IN ring_carrier fb /\ rho(ring_inv l z) IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((rho:A->B) z = ring_0 fb) /\ ~(rho(ring_inv l z) = ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN REMOVE_THEN "prod" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `P:B->bool`;
                 `(rho:A->B) z`; `(rho:A->B)(ring_inv l z)`]
    CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `P:B->bool`]
    CURVE_ORD_1) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The frame of the two lemmas: a field l with two subrings w1, w2 and ring  *)
(* homomorphisms rho1, rho2 into a field fb whose kernels are the nonunits   *)
(* (as two valuation rings with their residue maps into one residue field),  *)
(* a subring tb (the functions regular on the tube of the node), a subfield  *)
(* kf, a constant c of kf in the kernels, and u, u' with u u' = c^m.         *)
(* The tactic turns the labelled antecedents into the facts that both        *)
(* proofs use; the kernel clauses give way to their unit forms.              *)
(* ------------------------------------------------------------------------- *)

let NODE_CROSSING_PRELIM_TAC =
  SUBGOAL_THEN
   `(w1:A->bool) SUBSET ring_carrier l /\ (w2:A->bool) SUBSET ring_carrier l /\
    (tb:A->bool) SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `field (fb:B ring)` (LABEL_TAC "ffb") THENL
   [USE_THEN "p1" (MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN w1 /\ ~((rho1:A->B) z = ring_0 fb)
         ==> z IN ring_carrier l /\ ~(z = ring_0 l) /\
             ring_inv l z IN w1 /\
             ring_mul l z (ring_inv l z) = ring_1 l) /\
    (!z. z IN w2 /\ ~((rho2:A->B) z = ring_0 fb)
         ==> z IN ring_carrier l /\ ~(z = ring_0 l) /\
             ring_inv l z IN w2 /\
             ring_mul l z (ring_inv l z) = ring_1 l)`
  (CONJUNCTS_THEN2 (LABEL_TAC "un1") (LABEL_TAC "un2")) THENL
   [CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THENL
     [MP_TAC(ISPECL [`l:A ring`; `w1:A->bool`; `fb:B ring`; `rho1:A->B`;
                     `z:A`] RESIDUE_KERNEL_UNIT);
      MP_TAC(ISPECL [`l:A ring`; `w2:A->bool`; `fb:B ring`; `rho2:A->B`;
                     `z:A`] RESIDUE_KERNEL_UNIT)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "k1" (K ALL_TAC) THEN REMOVE_THEN "k2" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`l:A ring`; `w1:A->bool`; `fb:B ring`; `rho1:A->B`]
    RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "a1c a11 a10 a1p a1m"] THEN
  MP_TAC(ISPECL [`l:A ring`; `w2:A->bool`; `fb:B ring`; `rho2:A->B`]
    RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "a2c a21 a20 a2p a2m"] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier l /\ u' IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  USE_THEN "un1" (MP_TAC o SPEC `u:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "uc unz iu1 uiu"] THEN
  SUBGOAL_THEN `ring_inv l (u:A) IN tb` (LABEL_TAC "iuT") THENL
   [SUBGOAL_THEN
     `ring_inv l (u:A) = ring_mul l u' (ring_pow l (ring_inv l c) m)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_INV_POW] THEN
      MATCH_MP_TAC NODE_CROSSING_ID_IU THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
      ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* THE END. If t = c^i b with m <= i nu, then i nu = m and x = c^i / t is    *)
(* the partner of t: the function t^nu / u = c^(i nu - m) b^nu u' is regular *)
(* on the tube with a first residue of order 0 at x1; so its second residue  *)
(* is not 0 (i nu = m) and has the order 0 at x2 (the second residue of b    *)
(* has the order -1), it is a unit on the tube, and so is t.                 *)
(* ------------------------------------------------------------------------- *)

let NODE_CROSSING_END = prove
 (`!(l:A ring) w1 w2 (fb:B ring) (rho1:A->B) (rho2:A->B) (kc:C ring)
    (hh:C->B) x1 x2 tb kf c u u' m nu t i b.
     field l /\ w1 subring_of l /\ w2 subring_of l /\ tb subring_of l /\
     kf subfield_of l /\
     ring_homomorphism(subring_generated l w1,fb) rho1 /\
     ring_homomorphism(subring_generated l w2,fb) rho2 /\
     (!z. z IN w1
          ==> (rho1 z = ring_0 fb <=>
               z = ring_0 l \/ ~(ring_inv l z IN w1))) /\
     (!z. z IN w2
          ==> (rho2 z = ring_0 fb <=>
               z = ring_0 l \/ ~(ring_inv l z IN w2))) /\
     curve_place (kc,fb) hh x1 /\ curve_place (kc,fb) hh x2 /\
     c IN kf /\ c IN w1 /\ c IN w2 /\ c IN tb /\ ring_inv l c IN tb /\
     ~(c = ring_0 l) /\ rho1 c = ring_0 fb /\ rho2 c = ring_0 fb /\
     u IN w1 /\ ~(rho1 u = ring_0 fb) /\
     u' IN w2 /\ u' IN tb /\ rho2 u' = rho1 u /\
     ring_mul l u u' = ring_pow l c m /\
     curve_ord fb x1 (rho1 u) = &nu /\ curve_ord fb x2 (rho1 u) = &nu /\
     0 < nu /\
     (!f. f IN w1 /\ f IN w2 /\ f IN tb
          ==> rho2 f IN x2 /\
              (~(rho1 f = ring_0 fb) /\ curve_ord fb x1 (rho1 f) = &0
               ==> ~(rho2 f = ring_0 fb) /\
                   curve_ord fb x2 (rho2 f) = &0)) /\
     (!f. f IN w1 /\ f IN w2 /\ f IN tb /\
          ~(rho1 f = ring_0 fb) /\ curve_ord fb x1 (rho1 f) = &0 /\
          ~(rho2 f = ring_0 fb) /\ curve_ord fb x2 (rho2 f) = &0
          ==> ring_inv l f IN tb) /\
     t IN kf /\ t IN w1 /\ t IN w2 /\ t IN tb /\
     curve_ord fb x1 (rho1 t) = &1 /\
     b IN w2 /\ ring_mul l (ring_pow l c i) b = t /\ 1 <= i /\
     m <= i * nu
     ==> i * nu = m /\
         ?x. x IN kf /\ x IN w1 /\ x IN w2 /\ x IN tb /\
             rho1 x = ring_0 fb /\ curve_ord fb x2 (rho2 x) = &1 /\
             rho2 t = ring_0 fb /\
             ring_mul l x t = ring_pow l c i`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fl s1 s2 sT sK h1 h2 k1 k2 p1 p2 cK c1 c2 cT icT cnz r1c r2c \
             u1 r1u u2 uT r2u uu o1u o2u nupos reg units tK t1 t2 tT o1t \
             b2 teq ige mle" THEN
  NODE_CROSSING_PRELIM_TAC THEN
  SUBGOAL_THEN `~((rho1:A->B) t = ring_0 fb)` (LABEL_TAC "r1t") THENL
   [DISCH_TAC THEN REMOVE_THEN "o1t" MP_TAC THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "un1" (MP_TAC o SPEC `t:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "tc tnz it1 tit"] THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier l` (LABEL_TAC "bc") THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  (* the function t^nu / u: in w1, regular on the tube, first residue *)
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (t:A) nu) (ring_inv l u) IN w1 /\
    ring_mul l (ring_pow l t nu) (ring_inv l u) IN tb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((rho1:A->B) (ring_mul l (ring_pow l t nu) (ring_inv l u)) =
      ring_0 fb) /\
    curve_ord fb x1 (rho1 (ring_mul l (ring_pow l t nu) (ring_inv l u))) =
    &0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(rho1:A->B) (ring_mul l (ring_pow l t nu) (ring_inv l u)) =
      ring_mul fb (ring_pow fb (rho1 t) nu) (rho1 (ring_inv l u))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `w1:A->bool`; `kc:C ring`; `fb:B ring`;
                   `hh:C->B`; `rho1:A->B`; `x1:B->bool`; `u:A`]
      RESIDUE_UNIT_INV_ORD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; FIELD_POW_EQ_0; RING_POW] THEN
    MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x1:B->bool`;
                   `ring_pow fb ((rho1:A->B) t) nu`;
                   `(rho1:A->B) (ring_inv l u)`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x1:B->bool`;
                   `(rho1:A->B) t`; `nu:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* its shape in w2 *)
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (t:A) nu) (ring_inv l u) =
    ring_mul l (ring_mul l (ring_pow l c (i * nu - m)) (ring_pow l b nu)) u'`
  (LABEL_TAC "gsh") THENL
   [SUBGOAL_THEN
     `ring_pow l (t:A) nu =
      ring_mul l (ring_mul l (ring_pow l c (i * nu - m)) (ring_mul l u u'))
                 (ring_pow l b nu)`
    SUBST1_TAC THENL
     [REMOVE_THEN "teq" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM RING_POW_ADD; SUB_ADD];
      MATCH_MP_TAC NODE_CROSSING_ID_G THEN ASM_SIMP_TAC[RING_POW; RING_INV]];
    ALL_TAC] THEN
  ABBREV_TAC `gu = ring_mul l (ring_pow l (t:A) nu) (ring_inv l u)` THEN
  POP_ASSUM(LABEL_TAC "gt") THEN
  REMOVE_THEN "gsh" (LABEL_TAC "gdef" o SYM) THEN
  SUBGOAL_THEN `(gu:A) IN w2` ASSUME_TAC THENL
   [REMOVE_THEN "gdef" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ALL_TAC] THEN
  (* the common value: the second residue of gu is not 0, of order 0 *)
  REMOVE_THEN "reg" (MP_TAC o SPEC `gu:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "r2g") (LABEL_TAC "o2g"))) THEN
  REMOVE_THEN "units" (MP_TAC o SPEC `gu:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "igT")] THEN
  SUBGOAL_THEN
   `(rho2:A->B) gu =
    ring_mul fb (ring_mul fb (ring_pow fb (ring_0 fb) (i * nu - m))
                             (ring_pow fb (rho2 b) nu)) ((rho1:A->B) u)`
  (LABEL_TAC "r2gsh") THENL
   [REMOVE_THEN "gdef" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `i * nu = m` (LABEL_TAC "inu") THENL
   [MATCH_MP_TAC(ARITH_RULE `m <= e /\ ~(m < e) ==> e = m`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REMOVE_THEN "r2g" MP_TAC THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_RULE `m < e ==> ~(e - m = 0)`;
                 RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((rho2:A->B) b = ring_0 fb)` (LABEL_TAC "r2b") THENL
   [DISCH_TAC THEN REMOVE_THEN "r2g" MP_TAC THEN
    ASM_SIMP_TAC[RING_POW_ZERO; SUB_REFL; ARITH_RULE `0 < n ==> ~(n = 0)`;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord fb x2 ((rho2:A->B) b) = -- &1` (LABEL_TAC "o2b")
  THENL
   [REMOVE_THEN "o2g" MP_TAC THEN
    ASM_SIMP_TAC[RING_POW_ZERO; SUB_REFL; RING_MUL_LID; RING_POW] THEN
    MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x2:B->bool`;
                   `ring_pow fb ((rho2:A->B) b) nu`; `(rho1:A->B) u`]
      CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x2:B->bool`;
                   `(rho2:A->B) b`; `nu:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&nu * (curve_ord fb x2 ((rho2:A->B) b) + &1) = &0`
    MP_TAC THENL [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < n ==> ~(n = 0)`] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "r2gsh" (K ALL_TAC) THEN
  USE_THEN "un2" (MP_TAC o SPEC `b:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "bc2 bnz ib2 bib"] THEN
  MP_TAC(ISPECL [`l:A ring`; `w2:A->bool`; `kc:C ring`; `fb:B ring`;
                 `hh:C->B`; `rho2:A->B`; `x2:B->bool`; `b:A`]
    RESIDUE_UNIT_INV_ORD) THEN
  ASM_REWRITE_TAC[INT_NEG_NEG] THEN INTRO_TAC "rib oib" THEN
  (* 1 / t is regular on the tube *)
  SUBGOAL_THEN `ring_inv l (t:A) IN tb` (LABEL_TAC "itT") THENL
   [SUBGOAL_THEN
     `ring_inv l (t:A) =
      ring_mul l (ring_mul l (ring_inv l gu) (ring_pow l t (nu - 1)))
                 (ring_inv l u)`
    SUBST1_TAC THENL
     [REMOVE_THEN "gt" (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ring_pow l (t:A) nu = ring_mul l t (ring_pow l t (nu - 1))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `nu = SUC(nu - 1)`
         (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
        THENL
         [USE_THEN "nupos" MP_TAC THEN ARITH_TAC; REWRITE_TAC[ring_pow]];
        MATCH_MP_TAC NODE_CROSSING_ID_INV THEN
        ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_POW_EQ_0; FIELD_INV_EQ_0]];
      ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]];
    ALL_TAC] THEN
  USE_THEN "inu" (fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC `ring_mul l (ring_pow l (c:A) i) (ring_inv l t)` THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (c:A) i) (ring_inv l t) IN w2 /\
    curve_ord fb x2
      ((rho2:A->B) (ring_mul l (ring_pow l c i) (ring_inv l t))) = &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul l (ring_pow l (c:A) i) (ring_inv l t) = ring_inv l b`
    SUBST1_TAC THENL
     [REMOVE_THEN "teq" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC NODE_CROSSING_ID_X THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_POW; IN_SUBFIELD_INV];
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ASM_SIMP_TAC[IN_SUBRING_POW; RING_POW_ZERO; RING_MUL_LZERO;
                 ARITH_RULE `1 <= i ==> ~(i = 0)`];
    REMOVE_THEN "teq" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_SUBRING_POW; RING_POW_ZERO; RING_MUL_LZERO;
                 ARITH_RULE `1 <= i ==> ~(i = 0)`];
    MATCH_MP_TAC NODE_CROSSING_ID_XY THEN ASM_SIMP_TAC[RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* THE STEP. If t = c^i b with i nu < m, there is t' = c^(i+1) b' of the     *)
(* same kind. If the second residue of b is 0, b is divisible by c. If not,  *)
(* t^m / u^i = b^m u'^i is regular on the tube, so its second residue is     *)
(* regular at x2: m o + i nu >= 0 for the order o of the second residue of   *)
(* b, hence o >= 0; that residue is the second residue of a function d of    *)
(* kf regular on the tube, and b - d is divisible by c: t' = t - c^i d.      *)
(* ------------------------------------------------------------------------- *)

let NODE_CROSSING_STEP = prove
 (`!(l:A ring) w1 w2 (fb:B ring) (rho1:A->B) (rho2:A->B) (kc:C ring)
    (hh:C->B) x1 x2 tb kf c u u' m nu t i b.
     field l /\ w1 subring_of l /\ w2 subring_of l /\ tb subring_of l /\
     kf subfield_of l /\
     ring_homomorphism(subring_generated l w1,fb) rho1 /\
     ring_homomorphism(subring_generated l w2,fb) rho2 /\
     (!z. z IN w1
          ==> (rho1 z = ring_0 fb <=>
               z = ring_0 l \/ ~(ring_inv l z IN w1))) /\
     (!z. z IN w2
          ==> (rho2 z = ring_0 fb <=>
               z = ring_0 l \/ ~(ring_inv l z IN w2))) /\
     curve_place (kc,fb) hh x1 /\ curve_place (kc,fb) hh x2 /\
     c IN kf /\ c IN w1 /\ c IN w2 /\ c IN tb /\ ring_inv l c IN tb /\
     ~(c = ring_0 l) /\ rho1 c = ring_0 fb /\ rho2 c = ring_0 fb /\
     u IN w1 /\ ~(rho1 u = ring_0 fb) /\
     u' IN w2 /\ u' IN tb /\ rho2 u' = rho1 u /\
     ring_mul l u u' = ring_pow l c m /\
     curve_ord fb x1 (rho1 u) = &nu /\ curve_ord fb x2 (rho1 u) = &nu /\
     0 < nu /\
     (!f. f IN w1 /\ f IN w2 /\ f IN tb
          ==> rho2 f IN x2 /\
              (~(rho1 f = ring_0 fb) /\ curve_ord fb x1 (rho1 f) = &0
               ==> ~(rho2 f = ring_0 fb) /\
                   curve_ord fb x2 (rho2 f) = &0)) /\
     (!f. f IN kf /\ f IN w2 /\ rho2 f = ring_0 fb
          ==> ?b. b IN kf /\ b IN w2 /\ f = ring_mul l c b) /\
     (!b. b IN kf /\ b IN w2 /\ rho2 b IN x2
          ==> ?d. d IN kf /\ d IN w1 /\ d IN w2 /\ d IN tb /\
                  rho2 d = rho2 b) /\
     t IN kf /\ t IN w1 /\ t IN w2 /\ t IN tb /\
     curve_ord fb x1 (rho1 t) = &1 /\
     b IN kf /\ b IN w2 /\ ring_mul l (ring_pow l c i) b = t /\ 1 <= i /\
     i * nu < m
     ==> ?t' b'. t' IN kf /\ t' IN w1 /\ t' IN w2 /\ t' IN tb /\
                 curve_ord fb x1 (rho1 t') = &1 /\
                 b' IN kf /\ b' IN w2 /\
                 ring_mul l (ring_pow l c (i + 1)) b' = t'`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fl s1 s2 sT sK h1 h2 k1 k2 p1 p2 cK c1 c2 cT icT cnz r1c r2c \
             u1 r1u u2 uT r2u uu o1u o2u nupos reg div lift tK t1 t2 tT \
             o1t bK b2 teq ige ilt" THEN
  NODE_CROSSING_PRELIM_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier l` (LABEL_TAC "bc") THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(rho2:A->B) b = ring_0 fb` THENL
   [USE_THEN "div" (MP_TAC o SPEC `b:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "beq")))) THEN
    MAP_EVERY EXISTS_TAC [`t:A`; `b1:A`] THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "teq" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "beq" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NODE_CROSSING_ID_SUC THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  (* the function t^m / u^i *)
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (t:A) m) (ring_pow l (ring_inv l u) i) IN w1 /\
    ring_mul l (ring_pow l t m) (ring_pow l (ring_inv l u) i) IN tb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (t:A) m) (ring_pow l (ring_inv l u) i) =
    ring_mul l (ring_pow l b m) (ring_pow l u' i)`
  (LABEL_TAC "hsh") THENL
   [SUBGOAL_THEN
     `ring_pow l (t:A) m =
      ring_mul l (ring_mul l (ring_pow l u i) (ring_pow l u' i))
                 (ring_pow l b m)`
    SUBST1_TAC THENL
     [REMOVE_THEN "teq" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_POW] THEN
      AP_TERM_TAC THEN ARITH_TAC;
      MATCH_MP_TAC NODE_CROSSING_ID_H THEN
      ASM_SIMP_TAC[RING_POW; RING_INV; GSYM RING_MUL_POW; RING_POW_ONE]];
    ALL_TAC] THEN
  ABBREV_TAC
   `hu = ring_mul l (ring_pow l (t:A) m) (ring_pow l (ring_inv l u) i)` THEN
  POP_ASSUM(K ALL_TAC) THEN
  REMOVE_THEN "hsh" (LABEL_TAC "hdef" o SYM) THEN
  SUBGOAL_THEN `(hu:A) IN w2` ASSUME_TAC THENL
   [REMOVE_THEN "hdef" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ALL_TAC] THEN
  (* its second residue is regular at x2: so is the second residue of b *)
  REMOVE_THEN "reg" (MP_TAC o SPEC `hu:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "r2hx" o CONJUNCT1) THEN
  SUBGOAL_THEN `&0 <= curve_ord fb x2 ((rho2:A->B) hu)` (LABEL_TAC "o2h")
  THENL
   [MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x2:B->bool`;
                   `(rho2:A->B) hu`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho2:A->B) hu =
    ring_mul fb (ring_pow fb (rho2 b) m) (ring_pow fb ((rho1:A->B) u) i)`
  (LABEL_TAC "r2h") THENL
   [REMOVE_THEN "hdef" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= curve_ord fb x2 ((rho2:A->B) b)` (LABEL_TAC "o2b")
  THENL
   [REMOVE_THEN "o2h" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x2:B->bool`;
                   `ring_pow fb ((rho2:A->B) b) m`;
                   `ring_pow fb ((rho1:A->B) u) i`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x2:B->bool`;
                   `(rho2:A->B) b`; `m:num`] CURVE_ORD_POW) THEN
    MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x2:B->bool`;
                   `(rho1:A->B) u`; `i:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_OF_NUM_MUL] THEN
    USE_THEN "ilt" (MP_TAC o REWRITE_RULE[GSYM INT_OF_NUM_LT]) THEN
    MP_TAC(ISPECL [`&m:int`; `curve_ord fb x2 ((rho2:A->B) b)`; `-- &1:int`]
      INT_LE_LMUL) THEN
    REWRITE_TAC[INT_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(rho2:A->B) b IN x2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x2:B->bool`;
                   `(rho2:A->B) b`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the lift of that residue, and the corrected function *)
  USE_THEN "lift" (MP_TAC o SPEC `b:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (b:A) d IN kf /\ ring_sub l b d IN w2 /\
    (rho2:A->B) (ring_sub l b d) = ring_0 fb`
  MP_TAC THENL
   [ASM_SIMP_TAC[IN_SUBFIELD_SUB; IN_SUBRING_SUB] THEN
    MP_TAC(ISPECL [`l:A ring`; `w2:A->bool`; `fb:B ring`; `rho2:A->B`]
      RING_HOMOMORPHISM_FROM_SUBRING_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`b:A`; `d:A`] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "div" (MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "beq")))) THEN
  SUBGOAL_THEN `(b1:A) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub l (t:A) (ring_mul l (ring_pow l c i) d)`; `b1:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBFIELD_SUB; IN_SUBFIELD_MUL; IN_SUBFIELD_POW];
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL; IN_SUBRING_POW];
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL; IN_SUBRING_POW];
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL; IN_SUBRING_POW];
    SUBGOAL_THEN
     `(rho1:A->B) (ring_sub l t (ring_mul l (ring_pow l c i) d)) = rho1 t`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:A ring`; `w1:A->bool`; `fb:B ring`; `rho1:A->B`]
        RING_HOMOMORPHISM_FROM_SUBRING_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`t:A`; `ring_mul l (ring_pow l (c:A) i) d`] o CONJUNCT1) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[IN_SUBRING_POW; RING_POW_ZERO; RING_MUL_LZERO;
                   RING_SUB_RZERO; ARITH_RULE `1 <= i ==> ~(i = 0)`];
      USE_THEN "o1t" ACCEPT_TAC];
    CONV_TAC SYM_CONV THEN REMOVE_THEN "teq" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[NODE_CROSSING_ID_SUB; RING_POW] THEN
    MATCH_MP_TAC NODE_CROSSING_ID_SUC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE CROSSING EQUATION FROM A UNIT. In the frame above let the residues    *)
(* of every function of w1 and w2 regular on the tube have a common value    *)
(* at x1 and x2, let such a function whose residues have the order 0 be a    *)
(* unit on the tube, let the first residue of u have the order nu at x1 and  *)
(* at x2, and let kf have division by c in w2, lifts of the second residues  *)
(* regular at x2, and a function t0 regular on the tube with second residue  *)
(* 0 and first residue of order 1 at x1. Then 0 < nu, nu divides m, and      *)
(* there are x, y of kf, regular on the tube, with x y = c^(m / nu), the     *)
(* first residue of x and the second of y are 0, the second residue of x     *)
(* has the order 1 at x2 and the first residue of y the order 1 at x1.       *)
(* By induction on m - i nu from t0 = c b: the step and the end above.       *)
(* ------------------------------------------------------------------------- *)

let NODE_CROSSING_OF_UNIT = prove
 (`!(l:A ring) w1 w2 (fb:B ring) (rho1:A->B) (rho2:A->B) (kc:C ring)
    (hh:C->B) x1 x2 tb kf c u u' m nu.
     field l /\ w1 subring_of l /\ w2 subring_of l /\ tb subring_of l /\
     kf subfield_of l /\
     ring_homomorphism(subring_generated l w1,fb) rho1 /\
     ring_homomorphism(subring_generated l w2,fb) rho2 /\
     (!z. z IN w1
          ==> (rho1 z = ring_0 fb <=>
               z = ring_0 l \/ ~(ring_inv l z IN w1))) /\
     (!z. z IN w2
          ==> (rho2 z = ring_0 fb <=>
               z = ring_0 l \/ ~(ring_inv l z IN w2))) /\
     field_extension (kc,fb) hh /\
     curve_place (kc,fb) hh x1 /\ curve_place (kc,fb) hh x2 /\
     c IN kf /\ c IN w1 /\ c IN w2 /\ c IN tb /\ ring_inv l c IN tb /\
     ~(c = ring_0 l) /\ rho1 c = ring_0 fb /\ rho2 c = ring_0 fb /\
     u IN w1 /\ ~(rho1 u = ring_0 fb) /\
     u' IN w1 /\ u' IN w2 /\ u' IN tb /\
     rho1 u' = ring_0 fb /\ rho2 u' = rho1 u /\
     ring_mul l u u' = ring_pow l c m /\
     curve_ord fb x1 (rho1 u) = &nu /\ curve_ord fb x2 (rho1 u) = &nu /\
     (!f. f IN w1 /\ f IN w2 /\ f IN tb
          ==> ?a. a IN ring_carrier kc /\
                  rho1 f IN x1 /\
                  (rho1 f = hh a \/
                   &0 < curve_ord fb x1 (ring_sub fb (rho1 f) (hh a))) /\
                  rho2 f IN x2 /\
                  (rho2 f = hh a \/
                   &0 < curve_ord fb x2 (ring_sub fb (rho2 f) (hh a)))) /\
     (!f. f IN w1 /\ f IN w2 /\ f IN tb /\
          ~(rho1 f = ring_0 fb) /\ curve_ord fb x1 (rho1 f) = &0 /\
          ~(rho2 f = ring_0 fb) /\ curve_ord fb x2 (rho2 f) = &0
          ==> ring_inv l f IN tb) /\
     (!f. f IN kf /\ f IN w2 /\ rho2 f = ring_0 fb
          ==> ?b. b IN kf /\ b IN w2 /\ f = ring_mul l c b) /\
     (!b. b IN kf /\ b IN w2 /\ rho2 b IN x2
          ==> ?d. d IN kf /\ d IN w1 /\ d IN w2 /\ d IN tb /\
                  rho2 d = rho2 b) /\
     (?t. t IN kf /\ t IN w1 /\ t IN w2 /\ t IN tb /\
          rho2 t = ring_0 fb /\ curve_ord fb x1 (rho1 t) = &1)
     ==> 0 < nu /\
         ?x y i. x IN kf /\ x IN w1 /\ x IN w2 /\ x IN tb /\
                 y IN kf /\ y IN w1 /\ y IN w2 /\ y IN tb /\
                 rho1 x = ring_0 fb /\ curve_ord fb x2 (rho2 x) = &1 /\
                 rho2 y = ring_0 fb /\ curve_ord fb x1 (rho1 y) = &1 /\
                 ring_mul l x y = ring_pow l c i /\ i * nu = m`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fl s1 s2 sT sK h1 h2 k1 k2 ext p1 p2 cK c1 c2 cT icT cnz r1c \
             r2c u1 r1u u1p u2 uT r1up r2u uu o1u o2u val units div lift \
             start" THEN
  SUBGOAL_THEN
   `(!f. f IN w1 ==> (rho1:A->B) f IN ring_carrier fb) /\
    (!f. f IN w2 ==> (rho2:A->B) f IN ring_carrier fb) /\
    (c:A) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:A ring`; `w1:A->bool`; `fb:B ring`; `rho1:A->B`]
      RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
    MP_TAC(ISPECL [`l:A ring`; `w2:A->bool`; `fb:B ring`; `rho2:A->B`]
      RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    USE_THEN "s1" (MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hh:C->B) (ring_0 kc) = ring_0 fb` ASSUME_TAC THENL
   [USE_THEN "ext" MP_TAC THEN REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  (* the order nu is positive: the common value of the residues of u' *)
  SUBGOAL_THEN `0 < nu` (LABEL_TAC "nupos") THENL
   [USE_THEN "val" (MP_TAC o SPEC `u':A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:C` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "v1")
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "v2")))))) THEN
    ASM_CASES_TAC `a:C = ring_0 kc` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC;
      MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x1:B->bool`;
                     `ring_0 fb:B`; `a:C`] CURVE_VALUE_ORD_ZERO) THEN
      ASM_REWRITE_TAC[RING_0]] THEN
    REMOVE_THEN "v2" MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; INT_OF_NUM_LT];
    ALL_TAC] THEN
  (* what the common value gives *)
  SUBGOAL_THEN
   `!f. f IN w1 /\ f IN w2 /\ f IN tb
        ==> (rho2:A->B) f IN x2 /\
            (~((rho1:A->B) f = ring_0 fb) /\ curve_ord fb x1 (rho1 f) = &0
             ==> ~(rho2 f = ring_0 fb) /\ curve_ord fb x2 (rho2 f) = &0)`
  (LABEL_TAC "reg") THENL
   [X_GEN_TAC `f:A` THEN STRIP_TAC THEN
    USE_THEN "val" (MP_TAC o SPEC `f:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:C` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "v1")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "v2")))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x1:B->bool`;
                   `(rho1:A->B) f`; `a:C`] CURVE_VALUE_NONZERO) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`kc:C ring`; `fb:B ring`; `hh:C->B`; `x2:B->bool`;
                   `(rho2:A->B) f`; `a:C`] CURVE_VALUE_ORD_ZERO) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "val" (K ALL_TAC) THEN
  (* the start: t0 = c b0 *)
  REMOVE_THEN "start" (X_CHOOSE_THEN `t0:A` STRIP_ASSUME_TAC) THEN
  USE_THEN "div" (MP_TAC o SPEC `t0:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t0eq" o SYM)))) THEN
  (* the induction on m - i nu *)
  SUBGOAL_THEN
   `!e t i b.
        t IN kf /\ t IN w1 /\ t IN w2 /\ t IN tb /\
        curve_ord fb x1 ((rho1:A->B) t) = &1 /\
        b IN kf /\ b IN w2 /\ ring_mul l (ring_pow l c i) b = t /\
        1 <= i /\ m - i * nu = e
        ==> ?x y j. x IN kf /\ x IN w1 /\ x IN w2 /\ x IN tb /\
                    y IN kf /\ y IN w1 /\ y IN w2 /\ y IN tb /\
                    rho1 x = ring_0 fb /\
                    curve_ord fb x2 ((rho2:A->B) x) = &1 /\
                    rho2 y = ring_0 fb /\ curve_ord fb x1 (rho1 y) = &1 /\
                    ring_mul l x y = ring_pow l c j /\ j * nu = m`
  MP_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `e:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    MAP_EVERY X_GEN_TAC [`t:A`; `i:num`; `b:A`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `m <= i * nu` THENL
     [MP_TAC(ISPECL
       [`l:A ring`; `w1:A->bool`; `w2:A->bool`; `fb:B ring`; `rho1:A->B`;
        `rho2:A->B`; `kc:C ring`; `hh:C->B`; `x1:B->bool`; `x2:B->bool`;
        `tb:A->bool`; `kf:A->bool`; `c:A`; `u:A`; `u':A`; `m:num`; `nu:num`;
        `t:A`; `i:num`; `b:A`] NODE_CROSSING_END) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `t:A`; `i:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `i * nu < m` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM NOT_LE]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:A ring`; `w1:A->bool`; `w2:A->bool`; `fb:B ring`; `rho1:A->B`;
      `rho2:A->B`; `kc:C ring`; `hh:C->B`; `x1:B->bool`; `x2:B->bool`;
      `tb:A->bool`; `kf:A->bool`; `c:A`; `u:A`; `u':A`; `m:num`; `nu:num`;
      `t:A`; `i:num`; `b:A`] NODE_CROSSING_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t':A` (X_CHOOSE_THEN `b':A`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "ih" (MP_TAC o SPEC `m - (i + 1) * nu`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `m - i * nu = e` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
      UNDISCH_TAC `i * nu < m` THEN USE_THEN "nupos" MP_TAC THEN
      ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`t':A`; `i + 1`; `b':A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`m - 1 * nu`; `t0:A`; `1`; `b0:A`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW_1; LE_REFL]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_node_unit_crossing_saved_interface;;
type_invention_error := mg_node_unit_crossing_saved_tie;;
