(* ========================================================================= *)
(* General lemmas on Gauss rings, residues and vertical valuations of the    *)
(* fields of X_1 over a base with a discrete valuation ring.                 *)
(*                                                                           *)
(* Section 1: a uniformizer of a discrete valuation ring given as a          *)
(* valuation subring; the preimage of a valuation subring under an           *)
(* automorphism, with its nonunits; the residue of an element of the Gauss   *)
(* ring whose Laurent coefficients lie in w, coefficient by coefficient; an  *)
(* endomorphism of a subfield fixes the polynomial expressions in elements   *)
(* that it fixes; if the preimages of a subring w0 under two endomorphisms   *)
(* agree and the residue of sg j is the n-th power of the residue of j, then *)
(* the residue of j is an n-th power.                                        *)
(* Section 2: the Gauss ring of the field of X_1(N) over (k,w) is a vertical *)
(* valuation; the preimage of a vertical valuation under an automorphism     *)
(* that fixes the constants and j is a vertical valuation; the residue of j  *)
(* is j, and the residue of z(q^n) is the residue of z at q^n.               *)
(*                                                                           *)
(* The file needs FLT/mg_g6_gauss.ml and FLT/modcurve_gaussx1.ml.            *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_g6_gauss_cardbase_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss.ml";;
prioritize_num();; prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_gaussx1.ml";;
type_invention_error := mg_g6_gauss_cardbase_saved_tie;;

let mg_g6_gauss_cardbase_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A discrete valuation ring given as a valuation subring has a generator    *)
(* of its nonunits.                                                          *)
(* ------------------------------------------------------------------------- *)

let VALUATION_NONUNITS_DVR_GENERATOR = prove
 (`!(k:A ring) w.
        valuation_subring k w /\ DVR(subring_generated k w)
        ==> ?u. u IN w /\ valuation_nonunits k w = {ring_mul k u x | x IN w}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VALUATION_NONUNITS_MAXIMAL_IDEAL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DVR_UNIFORMIZER_EXISTS) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `valuation_nonunits k w = ideal_generated (subring_generated k w) {u:A}`
  SUBST1_TAC THENL
   [UNDISCH_TAC `DVR(subring_generated k (w:A->bool))` THEN
    REWRITE_TAC[DVR; local_ring; EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[ring_divides; EXTENSION; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_MESON_TAC[IN_SUBRING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The preimage of a valuation subring under an automorphism, with its       *)
(* nonunits.                                                                 *)
(* ------------------------------------------------------------------------- *)

let VALUATION_NONUNITS_AUTOMORPHISM_PREIMAGE = prove
 (`!(l:B ring) f w.
        ring_automorphism l f /\ valuation_subring l w
        ==> valuation_subring l {y | y IN ring_carrier l /\ f y IN w} /\
            valuation_nonunits l {y | y IN ring_carrier l /\ f y IN w} =
            {y | y IN ring_carrier l /\ f y IN valuation_nonunits l w}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B) /\ ring_monomorphism(l,l) f`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                  RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:B->B`; `l:B ring`; `l:B ring`; `w:B->bool`;
                   `valuation_nonunits (l:B ring) w`]
      VALUATION_SUBRING_PREIMAGE) THEN
    ASM_SIMP_TAC[field_extension; VALUATION_NONUNITS_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier l
                    ==> (f:B->B)(ring_inv l x) = ring_inv l (f x)`
  ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_HOMOMORPHISM_INV]; ALL_TAC] THEN
  REWRITE_TAC[valuation_nonunits; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `y:B` THEN
  ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_INV] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`; `y:B`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The residue of a Laurent series with coefficients in w, coefficient by    *)
(* coefficient.                                                              *)
(* ------------------------------------------------------------------------- *)

let LAURENT_GAUSS_RESIDUE_COEFF = prove
 (`!(k:A ring) w (kf:C ring) pr z.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        z IN ring_carrier(laurent_field k) /\
        (!i. laurent_coeff k i z IN w)
        ==> (?x y. laurent_gauss_presentation (k,w) z (x,y)) /\
            laurent_gauss_residue (k,w) (kf,pr) z IN
            ring_carrier(laurent_field kf) /\
            (!i. laurent_coeff kf i (laurent_gauss_residue (k,w) (kf,pr) z) =
                 pr (laurent_coeff k i z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_residue_map]) THEN
  SUBGOAL_THEN
   `(pr:A->C) (ring_0 k) = ring_0 kf /\ pr (ring_1 k) = ring_1 kf /\
    (!a. a IN w ==> pr a IN ring_carrier kf)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->A` (X_CHOOSE_THEN `d:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeq")))) THEN
  SUBGOAL_THEN `!i. i < --(&d) ==> laurent_coeff (k:A ring) i z = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    USE_THEN "zeq" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THEN ASM_SIMP_TAC[LAURENT_COEFF_REP] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "zeq" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`;
                 `z:((1->num)->A)#((1->num)->A)->bool`; `d:num`]
    LAURENT_SERIES_T_POW_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `y0 = \m:1->num. if m one = d then ring_1 k else ring_0 (k:A ring)` THEN
  ABBREV_TAC
   `x0 = \m:1->num. laurent_coeff (k:A ring) (&(m one) - &d) z` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `laurent_gauss_presentation (k:A ring,w) z (x0,y0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[laurent_gauss_presentation] THEN EXISTS_TAC `d:num` THEN
    ASM_REWRITE_TAC[valuation_nonunits; IN_ELIM_THM; RING_INV_1] THEN
    ASM_SIMP_TAC[IN_SUBRING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
                 `z:((1->num)->A)#((1->num)->A)->bool`;
                 `x0:(1->num)->A`; `y0:(1->num)->A`]
    LAURENT_GAUSS_RESIDUE_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(pr:A->C) o (y0:(1->num)->A) =
    \m:1->num. if m one = d then ring_1 kf else ring_0 kf`
  SUBST1_TAC THENL
   [EXPAND_TAC "y0" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pr:A->C) o (x0:(1->num)->A) IN ring_carrier(powser_ring kf (:1)) /\
    (\m:1->num. if m one = d then ring_1 kf else ring_0 kf) IN
    ring_carrier(powser_ring (kf:C ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; o_THM] THEN
    CONJ_TAC THEN GEN_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        free_in `x0:(1->num)->A` (concl th) && is_forall(concl th))) THEN
      REWRITE_TAC[COEFF];
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed (kf:C ring)
      (\m:1->num. if m one = d then ring_1 kf else ring_0 kf) =
    ring_pow (laurent_field kf) (laurent_t kf) d`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPEC `kf:C ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LRF_EMBED; LRF_T_POW; LAURENT_COEFF_EMBED;
                 LAURENT_COEFF_T_POW; COEFF] THEN
    X_GEN_TAC `i:int` THEN ASM_CASES_TAC `&0:int <= i` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[INT_POS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:C ring`; `d:num`] LRF_T_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_DIV; LRF_EMBED]; ALL_TAC] THEN
  X_GEN_TAC `i:int` THEN ASM_SIMP_TAC[LAURENT_COEFF_REP] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[COEFF; o_THM] THEN EXPAND_TAC "x0" THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN INT_ARITH_TAC;
    SUBGOAL_THEN `laurent_coeff (k:A ring) i z = ring_0 k` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism of a subfield fixes the polynomial expressions in         *)
(* elements that it fixes.                                                   *)
(* ------------------------------------------------------------------------- *)

let RING_ENDOMORPHISM_FIXES_POLY_EXTEND = prove
 (`!(r:A ring) (l:B ring) s c (x:V->B) f p.
        ring_homomorphism (subfield_generated l s,subfield_generated l s) f /\
        (!m. c (p m) IN ring_carrier(subfield_generated l s) /\
             f (c (p m)) = c (p m)) /\
        (!i. x i IN ring_carrier(subfield_generated l s) /\ f (x i) = x i)
        ==> poly_extend (r,l) c x p IN
            ring_carrier(subfield_generated l s) /\
            f (poly_extend (r,l) c x p) = poly_extend (r,l) c x p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{z:B | z IN ring_carrier(subfield_generated l s) /\ f z = z}
    subring_of l`
  ASSUME_TAC THENL
   [REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->bool`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `subfield_generated (l:B ring) s` RING_0) THEN
    MP_TAC(ISPEC `subfield_generated (l:B ring) s` RING_1) THEN
    MP_TAC(ISPEC `subfield_generated (l:B ring) s` RING_NEG) THEN
    MP_TAC(ISPEC `subfield_generated (l:B ring) s` RING_ADD) THEN
    MP_TAC(ISPEC `subfield_generated (l:B ring) s` RING_MUL) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `c:A->B`; `x:V->B`;
                 `p:(V->num)->A`;
                 `{z:B | z IN ring_carrier(subfield_generated l s) /\
                         f z = z}`]
    POLY_EXTEND_IN_SUBRING) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* If the preimages of a subring w0 under two endomorphisms sg (bijective)   *)
(* and th agree, the kernel of res on w0 is generated by c, and              *)
(* res (sg j) = (res j)^n, then res j is the n-th power of a residue.        *)
(* ------------------------------------------------------------------------- *)

let VALUATION_COMAP_RESIDUE_POWER = prove
 (`!(fn:A ring) w0 (l:C ring) res c sg th j n.
        w0 subring_of fn /\
        ring_homomorphism (subring_generated fn w0,l) res /\
        c IN w0 /\ res c = ring_0 l /\
        (!x. x IN w0 /\ res x = ring_0 l
             ==> ?y. y IN w0 /\ x = ring_mul fn c y) /\
        ring_homomorphism (fn,fn) sg /\ sg permutes ring_carrier fn /\
        sg c = c /\
        ring_homomorphism (fn,fn) th /\ th c = c /\
        (!x. x IN ring_carrier fn ==> (th x IN w0 <=> sg x IN w0)) /\
        j IN w0 /\ sg j IN w0 /\ th j = j /\
        res (sg j) = ring_pow l (res j) n
        ==> ?x. x IN w0 /\ res j = ring_pow l (res x) n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ker")
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `(!x:A. x IN w0 ==> x IN ring_carrier fn) /\
    (!x:A. x IN w0 ==> (res:A->C) x IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET];
      UNDISCH_TAC
       `ring_homomorphism (subring_generated fn w0,l) (res:A->C)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (fn:A ring) w0`; `l:C ring`;
                 `res:A->C`] RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`subring_generated (fn:A ring) w0`; `l:C ring`;
                 `res:A->C`] RING_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`subring_generated (fn:A ring) w0`; `l:C ring`;
                 `res:A->C`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`subring_generated (fn:A ring) w0`; `l:C ring`;
                 `res:A->C`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
               CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(LABEL_TAC "rmul") THEN DISCH_THEN(LABEL_TAC "radd") THEN
  DISCH_THEN(LABEL_TAC "rpow") THEN DISCH_THEN(LABEL_TAC "rsub") THEN
  ABBREV_TAC `e = ring_sub fn ((sg:A->A) j) (ring_pow fn j n)` THEN
  SUBGOAL_THEN `(e:A) IN w0 /\ (res:A->C) e = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_POW; RING_SUB_REFL; RING_POW];
    ALL_TAC] THEN
  REMOVE_THEN "ker" (MP_TAC o SPEC `e:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ey"))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_SURJECTIVE) THEN
  DISCH_THEN(fun th -> X_CHOOSE_TAC `x1:A` (SPEC `j:A` th) THEN
                       X_CHOOSE_TAC `y1:A` (SPEC `y:A` th)) THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier fn /\ (y1:A) IN ring_carrier fn`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP PERMUTES_IN_IMAGE th)]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add fn (ring_pow fn x1 n) (ring_mul fn c y1):A = j`
  (LABEL_TAC "jeq") THENL
   [CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC I [GSYM(MATCH_MP PERMUTES_INJECTIVE th)]) THEN
    MP_TAC(ISPECL [`fn:A ring`; `fn:A ring`; `sg:A->A`]
      RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`fn:A ring`; `fn:A ring`; `sg:A->A`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`fn:A ring`; `fn:A ring`; `sg:A->A`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
    REMOVE_THEN "ey" (SUBST1_TAC o SYM) THEN EXPAND_TAC "e" THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b:A. b = ring_add r a (ring_sub r b a)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(th:A->A) x1 IN w0 /\ th y1 IN w0` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(th:A->A) x1` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add fn (ring_pow fn ((th:A->A) x1) n) (ring_mul fn c (th y1)) = j`
  (SUBST1_TAC o SYM) THENL
   [MP_TAC(ISPECL [`fn:A ring`; `fn:A ring`; `th:A->A`]
      RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`fn:A ring`; `fn:A ring`; `th:A->A`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`fn:A ring`; `fn:A ring`; `th:A->A`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    UNDISCH_TAC `(th:A->A) j = j` THEN
    REMOVE_THEN "jeq" (fun eq ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [SYM eq]) THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_POW; IN_SUBRING_MUL; RING_MUL_LZERO;
               RING_ADD_RZERO; RING_POW]);;

(* ========================================================================= *)
(* Section 2. Vertical valuations of the field of X_1 and the diamonds.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Gauss ring is a vertical valuation.                                   *)
(* ------------------------------------------------------------------------- *)

let VERTICAL_VALUATION_GAUSS_RING = prove
 (`!(k:B ring) h w N.
        field k /\ ring_homomorphism (rational_field,k) h /\
        valuation_subring k w /\ DVR(subring_generated k w)
        ==> vertical_valuation (k,w) (x1_function_field_bar k h N)
              (modular_jq k)
              (laurent_gauss_ring (k,w) (x1_function_field_bar k h N))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x1_function_field_bar] THEN
  ABBREV_TAC
   `fb = laurent_base_change (rational_field,k:B ring) h
           (x1_function_field N)` THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`;
    `fb:(((1->num)->B)#((1->num)->B)->bool)ring`; `modular_jq (k:B ring)`]
    GAUSS_VALUATION_SUBRING_LAURENT_BASE_CHANGE_X1) THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; FIELD_RATIONAL_FIELD] THEN
  REWRITE_TAC[GSYM valuation_nonunits] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `w0:(((1->num)->B)#((1->num)->B)->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `laurent_gauss_ring (k:B ring,w) fb = w0` SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[laurent_gauss_ring; IN_ELIM_THM] THEN
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_CASES_TAC
     `(f:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier fb` THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `valuation_subring (fb:(((1->num)->B)#((1->num)->B)->bool)ring) w0`
    THEN REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o CONJUNCT1 o
      CONJUNCT2) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[vertical_valuation]);;

(* ------------------------------------------------------------------------- *)
(* The preimage of a vertical valuation under an automorphism that fixes     *)
(* the constants and j is a vertical valuation.                              *)
(* ------------------------------------------------------------------------- *)

let VERTICAL_VALUATION_PREIMAGE = prove
 (`!(k:A ring) w s jf vw f.
        valuation_subring k w /\
        vertical_valuation (k,w) (subfield_generated (laurent_field k) s)
          jf vw /\
        ring_automorphism (subfield_generated (laurent_field k) s) f /\
        (!a. a IN ring_carrier k
             ==> laurent_const k a IN
                 ring_carrier(subfield_generated (laurent_field k) s) /\
                 f (laurent_const k a) = laurent_const k a) /\
        jf IN ring_carrier(subfield_generated (laurent_field k) s) /\
        f jf = jf
        ==> vertical_valuation (k,w) (subfield_generated (laurent_field k) s)
              jf
              {z | z IN ring_carrier(subfield_generated (laurent_field k) s) /\
                   f z IN vw}`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `fn = subfield_generated (laurent_field (k:A ring)) s` THEN
  REWRITE_TAC[vertical_valuation] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pj"))))
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cst")
       STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`fn:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `f:(((1->num)->A)#((1->num)->A)->bool)->
       ((1->num)->A)#((1->num)->A)->bool`;
    `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    VALUATION_NONUNITS_AUTOMORPHISM_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_homomorphism (fn,fn)
     (f:(((1->num)->A)#((1->num)->A)->bool)->
        ((1->num)->A)#((1->num)->A)->bool) /\
    field fn /\
    (!a:A. a IN w ==> a IN ring_carrier k) /\
    (!a:A. a IN valuation_nonunits k w ==> a IN w)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[valuation_subring];
      UNDISCH_TAC `valuation_subring (k:A ring) w` THEN
      REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o CONJUNCT1 o
        CONJUNCT2) THEN
      REWRITE_TAC[SUBSET];
      SIMP_TAC[valuation_nonunits; IN_ELIM_THM]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "cst" (MP_TAC o SPEC `a:A`) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "cst" (MP_TAC o SPEC `a:A`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:(1->num)->A` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT1 th)) THEN
  REMOVE_THEN "pj" (MP_TAC o SPEC `p:(1->num)->A`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `laurent_field (k:A ring)`;
    `s:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `laurent_const (k:A ring)`;
    `(\i. jf):1->((1->num)->A)#((1->num)->A)->bool`;
    `f:(((1->num)->A)#((1->num)->A)->bool)->
       ((1->num)->A)#((1->num)->A)->bool`;
    `p:(1->num)->A`]
    RING_ENDOMORPHISM_FIXES_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `pv = poly_extend (k:A ring,laurent_field k) (laurent_const k)
           (\i:1. jf:((1->num)->A)#((1->num)->A)->bool) p` THEN
  ANTS_TAC THENL
   [X_GEN_TAC `m:1->num` THEN USE_THEN "cst" MATCH_MP_TAC THEN
    UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries]
    THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`fn:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `fn:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `f:(((1->num)->A)#((1->num)->A)->bool)->
       ((1->num)->A)#((1->num)->A)->bool`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `pv:((1->num)->A)#((1->num)->A)->bool`) THEN
  ASM_SIMP_TAC[RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* The residues of j and of the series z(q^n).                               *)
(* ------------------------------------------------------------------------- *)

let LAURENT_GAUSS_RESIDUE_MODULAR_JQ = prove
 (`!(k:A ring) w (kf:C ring) pr.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr)
        ==> (!i. laurent_coeff k i (modular_jq k) IN w) /\
            (?x y. laurent_gauss_presentation (k,w) (modular_jq k) (x,y)) /\
            laurent_gauss_residue (k,w) (kf,pr) (modular_jq k) =
            modular_jq kf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_residue_map]) THEN
  SUBGOAL_THEN
   `(pr:A->C) (ring_0 k) = ring_0 kf /\
    (!n. ring_of_int (k:A ring) n IN w) /\
    (!n. (pr:A->C) (ring_of_int k n) = ring_of_int kf n)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    MP_TAC(ISPEC `subring_generated (k:A ring) w` RING_OF_INT) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_OF_INT_SUBRING_GENERATED;
                 CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN
  MP_TAC(ISPEC `kf:C ring` MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. laurent_coeff k i (modular_jq (k:A ring)) IN w`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
                 `modular_jq (k:A ring)`] LAURENT_GAUSS_RESIDUE_COEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "rc"))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPEC `kf:C ring` LAURENT_COEFF_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let LAURENT_GAUSS_RESIDUE_QEXPAND = prove
 (`!(k:A ring) w (kf:C ring) pr n z.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        ~(n = 0) /\ z IN ring_carrier(laurent_field k) /\
        (!i. laurent_coeff k i z IN w)
        ==> (!i. laurent_coeff k i (laurent_qexpand k n z) IN w) /\
            (?x y. laurent_gauss_presentation (k,w)
                     (laurent_qexpand k n z) (x,y)) /\
            laurent_gauss_residue (k,w) (kf,pr) (laurent_qexpand k n z) =
            laurent_qexpand kf n (laurent_gauss_residue (k,w) (kf,pr) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_residue_map]) THEN
  SUBGOAL_THEN `(pr:A->C) (ring_0 k) = ring_0 kf` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`;
                 `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qk")) THEN
  SUBGOAL_THEN `!i. laurent_coeff k i (laurent_qexpand (k:A ring) n z) IN w`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "qk" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
                 `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_GAUSS_RESIDUE_COEFF) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
                 `laurent_qexpand (k:A ring) n z`]
    LAURENT_GAUSS_RESIDUE_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "r1"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "r2"))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kf:C ring`; `n:num`;
                 `laurent_gauss_residue (k:A ring,w) (kf:C ring,pr) z`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `kf:C ring` LAURENT_COEFF_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_gauss_cardbase_saved_interface;;
type_invention_error := mg_g6_gauss_cardbase_saved_tie;;
