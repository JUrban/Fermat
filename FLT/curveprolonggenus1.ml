(* ========================================================================= *)
(* The genus does not grow under a regular prolongation of full residue      *)
(* degree (Deuring's inequality for the reduction of a function field).      *)
(*                                                                           *)
(* Setting as in FLT/curveprolong.ml: h: k -> l the function field of a      *)
(* curve over an algebraically closed field k, v a valuation subring of k    *)
(* with residue map s: v -> fb into a field (the kernel of s is the maximal  *)
(* ideal of v), (w,r) a regular prolongation of v to l with residue field    *)
(* fb, a curve over the residue field of v, which is the subfield            *)
(* kb = subfield_generated fb (IMAGE s v) of fb. Let x in w have a residue   *)
(* r x that is transcendental over kb, with fb finite over kb(r x) of the    *)
(* degree of l over k(x). Then                                               *)
(*                                                                           *)
(*        genus of fb over kb <= genus of l over k                           *)
(*                                                                           *)
(* (REGULAR_PROLONGATION_GENUS_LE). Under these hypotheses l is finite over  *)
(* k(x) (REGULAR_PROLONGATION_FULL_DEGREE_FINITE) and both fields are curves *)
(* (REGULAR_PROLONGATION_FULL_DEGREE_CURVE_OVER: the residue field of v is   *)
(* algebraically closed).                                                    *)
(*                                                                           *)
(* Proof. Let d be the divisor of poles of x and db that of r x; both have   *)
(* the degree n = [l : k(x)] = [fb : kb(r x)]. An element u of L(m d) lies   *)
(* in every valuation subring of l over k that holds x, and u / x^m in       *)
(* every one that holds 1 / x (CURVE_LSPACE_POLE_MULTIPLE_VALUATION_SUBRING) *)
(* ; since the degree is full, w is the only valuation subring of l that     *)
(* agrees with w on k(x) (REGULAR_PROLONGATION_EQ_OF_AGREE_ADJOIN), so for   *)
(* u in w the residue r u has no poles outside those of r x, and there of    *)
(* order at most m times that of r x (REGULAR_PROLONGATION_ORD_RESIDUE_LE_   *)
(* OF_VALUATIONS): r maps the part of L(m d) in w into L(m db)               *)
(* (REGULAR_PROLONGATION_RESIDUE_LSPACE_POLE_MULTIPLE). The residues of      *)
(* that part span a space of the dimension of L(m d) (REGULAR_PROLONGATION_  *)
(* RESIDUE_SPAN_DIMENSION), hence dim L(m d) <= dim L(m db) for every m      *)
(* (REGULAR_PROLONGATION_LSPACE_POLE_MULTIPLE_DIMENSION_LE). For large m     *)
(* the two dimensions are m n + 1 - genus by the theorem of Riemann and      *)
(* Roch (CURVE_ELL_POLE_MULTIPLES_ALGCLOSED_EXPLICIT, FLT/curveweil.ml;      *)
(* the residue field of v is algebraically closed), which gives the          *)
(* inequality.                                                               *)
(* ========================================================================= *)

let curveprolonggenus1_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
type_invention_error := false;;
needs "FLT/curveweil.ml";;

let curveprolonggenus1_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Multiples of the divisor of poles and valuation subrings: let l be        *)
(* finite over k(f) and d the divisor of poles of f. An element u of L(n     *)
(* d) lies in every valuation subring of l over k that holds f, and          *)
(* u / f^n lies in every one that holds 1 / f.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_LSPACE_POLE_MULTIPLE_VALUATION_SUBRING = prove
 (`!k l (h:A->B) f d n u vr.
        field_extension (k,l) h /\ f IN ring_carrier l /\
        finite_extension
         (subfield_generated l (f INSERT IMAGE h (ring_carrier k)),l) I /\
        (!q. curve_place (k,l) h q
             ==> dest_frag d q = max (&0) (--curve_ord l q f)) /\
        u IN curve_lspace (k,l) h (frag_cmul (&n) d) /\
        valuation_subring l vr /\ (!c. c IN ring_carrier k ==> h c IN vr)
        ==> (f IN vr ==> u IN vr) /\
            (ring_inv l f IN vr
             ==> ring_mul l u (ring_inv l (ring_pow l f n)) IN vr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[curve_lspace; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(vr:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  ASM_CASES_TAC `vr = ring_carrier(l:B ring)` THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) vr` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[curve_place] THEN
    MATCH_MP_TAC VALUATION_SUBRING_FUNCTION_FIELD_DVR THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `f:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `u = ring_0(l:B ring)` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_POW; IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= curve_ord l vr (u:B) + &n * max (&0) (--curve_ord l vr f)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(u:B) IN curve_lspace (k:A ring,l) h (frag_cmul (&n) d)` THEN
    ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_CMUL; BETA_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `vr:B->bool`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`]
    CURVE_PLACE_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`]
    CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`]
    CURVE_ORD_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`]
    CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `max (&0) (--curve_ord l vr (f:B)) = &0`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; INT_MUL_RZERO;
                                            INT_ADD_RID])) THENL
     [ASM_INT_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_inv l (ring_pow l f n) = ring_0(l:B ring)` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; IN_SUBRING_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_inv l f:B`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `max (&0) (--curve_ord l vr (f:B)) = --curve_ord l vr f`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW; INT_MUL_RNEG] THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Full residue degree makes l finite over k(x): the residue field is finite *)
(* over kb(r x) and the two degrees agree.                                   *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_FULL_DEGREE_FINITE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ field fb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
        ==> x IN ring_carrier l /\
            finite_extension
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation])
  THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` MP_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_IMP_SUBSET THEN
      UNDISCH_TAC `valuation_subring l (w:B->bool)` THEN
      SIMP_TAC[valuation_subring];
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`I:B->B`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`] EXTENSION_DEGREE_EQ_0) THEN
    MP_TAC(ISPECL [`I:C->C`;
      `subfield_generated fb ((r:B->C) x INSERT IMAGE (s:A->C) v)`;
      `fb:C ring`] EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Over an algebraically closed k the two fields are curves: l over k (x is  *)
(* transcendental with its residue, and l is finite over k(x)) and the       *)
(* residue field fb over the residue field of v, which is algebraically      *)
(* closed.                                                                   *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_FULL_DEGREE_CURVE_OVER = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
        ==> curve_over (k,l) h /\
            curve_over (subfield_generated fb (IMAGE s v),fb) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_FULL_DEGREE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC CURVE_OVER_ALGCLOSED_TRANSCENDENTAL THENL
   [EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
      REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `(r:B->C) x` THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
      VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Residues of L-spaces. With d the divisor of poles of x and db that of     *)
(* r x on the residue curve: the residue of an element of w in L(n d) lies   *)
(* in L(n db).                                                               *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_RESIDUE_LSPACE_POLE_MULTIPLE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x d db n u.
        field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        (!q. curve_place (k,l) h q
             ==> dest_frag d q = max (&0) (--curve_ord l q x)) /\
        (!q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
             ==> dest_frag db q = max (&0) (--curve_ord fb q (r x))) /\
        u IN w /\ u IN curve_lspace (k,l) h (frag_cmul (&n) d)
        ==> r u IN
            curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                         (frag_cmul (&n) db)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_FULL_DEGREE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_CMUL] THEN CONJ_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation])
    THEN
    UNDISCH_TAC `IMAGE (r:B->C) w = ring_carrier fb` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ2_TAC THEN X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `u:B`; `n:num`; `wb:C->bool`]
    REGULAR_PROLONGATION_ORD_RESIDUE_LE_OF_VALUATIONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    X_GEN_TAC `vr:B->bool` THEN STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
        `d:(B->bool)frag`; `n:num`; `u:B`; `vr:B->bool`]
        CURVE_LSPACE_POLE_MULTIPLE_VALUATION_SUBRING) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      SUBGOAL_THEN `(vr:B->bool) subring_of l` ASSUME_TAC THENL
       [UNDISCH_TAC `valuation_subring l (vr:B->bool)` THEN
        SIMP_TAC[valuation_subring];
        ALL_TAC] THEN
      ASM_CASES_TAC `x = ring_0 (l:B ring)` THENL
       [UNDISCH_TAC `~((x:B) IN vr)` THEN ASM_SIMP_TAC[IN_SUBRING_0];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
        `d:(B->bool)frag`; `n:num`; `u:B`; `vr:B->bool`]
        CURVE_LSPACE_POLE_MULTIPLE_VALUATION_SUBRING) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
      MP_TAC(SPEC `x:B` (CONJUNCT2(CONJUNCT2(GEN_REWRITE_RULE I
       [valuation_subring] (ASSUME `valuation_subring l (vr:B->bool)`)))))
      THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `vr:B->bool`]
        REGULAR_PROLONGATION_EQ_OF_AGREE_ADJOIN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> SUBST1_TAC(MATCH_MP th (ASSUME
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                (wb:C->bool)`))) THEN
  MATCH_MP_TAC(INT_ARITH
   `!a b c:int. c = --a ==> a <= b ==> &0 <= b + c`) THEN
  REWRITE_TAC[GSYM INT_MUL_RNEG] THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hence L(n d) is at most as large as L(n db): the residues of the part of  *)
(* L(n d) in w span a space of the dimension of L(n d) inside L(n db).       *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_LSPACE_POLE_MULTIPLE_DIMENSION_LE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x d db n.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        d IN group_carrier(free_abelian_group {q | curve_place (k,l) h q}) /\
        (!q. curve_place (k,l) h q
             ==> dest_frag d q = max (&0) (--curve_ord l q x)) /\
        db IN group_carrier
               (free_abelian_group
                {q | curve_place (subfield_generated fb (IMAGE s v),fb) I q})
        /\
        (!q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
             ==> dest_frag db q = max (&0) (--curve_ord fb q (r x)))
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_cmul (&n) d))) <=
            module_dimension (subfield_generated fb (IMAGE s v))
             (submodule_generated (subfield_generated fb (IMAGE s v))
               (algebra_module (subfield_generated fb (IMAGE s v),fb) I)
               (curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                             (frag_cmul (&n) db)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_FULL_DEGREE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (subfield_generated fb (IMAGE (s:A->C) v),fb) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) x IN ring_carrier fb` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `subfield_generated fb (IMAGE (s:A->C) v)`;
      `fb:C ring`; `(r:B->C) x`] TRANSCENDENTAL_OVER_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_cmul (&n) d)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_LSPACE_FINITE THEN EXISTS_TAC `x:B` THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module (subfield_generated fb (IMAGE (s:A->C) v))
     (submodule_generated (subfield_generated fb (IMAGE s v))
       (algebra_module (subfield_generated fb (IMAGE s v),fb) I)
       (curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                     (frag_cmul (&n) db)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_LSPACE_FINITE THEN EXISTS_TAC `(r:B->C) x` THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule k (algebra_module (k,l) (h:A->B))
      (curve_lspace (k,l) h (frag_cmul (&n) d)) /\
    submodule (subfield_generated fb (IMAGE (s:A->C) v))
      (algebra_module (subfield_generated fb (IMAGE s v),fb) I)
      (curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                    (frag_cmul (&n) db))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
    `curve_lspace (k:A ring,l:B ring) h (frag_cmul (&n) d)`]
    REGULAR_PROLONGATION_RESIDUE_SPAN_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`;
    `curve_lspace (k:A ring,l:B ring) h (frag_cmul (&n) d)`]
    REGULAR_PROLONGATION_RESIDUE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`;
    `algebra_module (subfield_generated fb (IMAGE (s:A->C) v),fb) (I:C->C)`;
    `{(r:B->C) f | f |
      f IN w /\ f IN curve_lspace (k:A ring,l:B ring) h (frag_cmul (&n) d)}`;
    `curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  (frag_cmul (&n) db)`]
   SUBMODULE_GENERATED_DIMENSION_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `u:B` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `d:(B->bool)frag`;
    `db:(C->bool)frag`; `n:num`; `u:B`]
    REGULAR_PROLONGATION_RESIDUE_LSPACE_POLE_MULTIPLE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The genus does not grow: for large n both dimensions are                  *)
(* n * degree + 1 - genus, with the same degree.                             *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_GENUS_LE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
        ==> curve_genus (subfield_generated fb (IMAGE s v),fb) I <=
            curve_genus (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_FULL_DEGREE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_extension (subfield_generated fb (IMAGE (s:A->C) v),fb) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_POLE_DIVISOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
    `I:C->C`; `(r:B->C) x`] CURVE_POLE_DIVISOR_EXISTS) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `db:(C->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `d:(B->bool)frag`]
    CURVE_ELL_POLE_MULTIPLES_ALGCLOSED_EXPLICIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `d:(B->bool)frag`]
    CURVE_POLE_DIVISOR_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` (LABEL_TAC "rr1" o CONJUNCT2) o
    CONJUNCT2) THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
    `I:C->C`; `(r:B->C) x`; `db:(C->bool)frag`]
    CURVE_ELL_POLE_MULTIPLES_ALGCLOSED_EXPLICIT) THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
    `I:C->C`; `(r:B->C) x`; `db:(C->bool)frag`]
    CURVE_POLE_DIVISOR_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `m2:num` (LABEL_TAC "rr2" o CONJUNCT2) o
    CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `d:(B->bool)frag`;
    `db:(C->bool)frag`; `m1 + m2:num`]
    REGULAR_PROLONGATION_LSPACE_POLE_MULTIPLE_DIMENSION_LE) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "rr1" (MP_TAC o SPEC `m1 + m2:num`) THEN
  REMOVE_THEN "rr2" (MP_TAC o SPEC `m1 + m2:num`) THEN
  REWRITE_TAC[LE_ADD; LE_ADDR] THEN
  REWRITE_TAC[curve_genus; GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC);;

the_interface := curveprolonggenus1_saved_interface;;
type_invention_error := curveprolonggenus1_saved_tie;;
