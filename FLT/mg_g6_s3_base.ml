(* ========================================================================= *)
(* The base facts of the two-chart model of X_1(M) over a base (k,w) at q:   *)
(* the vertical valuations of its function field against the chart          *)
(* algebras. Let fk be the function field of X_1(M) over k, j the modular    *)
(* function, a1 and a2 the chart algebras over the ring of w at j and at     *)
(* 1/j (the integral closures of R[j] and R[1/j] in fk), and W0 the Gauss    *)
(* ring of fk.                                                               *)
(*                                                                           *)
(* G6S3_VERTICAL_GAUSS_UNITS (the bridge): a vertical valuation of a         *)
(* subfield of the Laurent field that contains the constants is a valuation  *)
(* ring over the ring of w in which the nonunits of that ring are nonunits   *)
(* and the values at j of the polynomials over that ring with a unit         *)
(* coefficient are units: the form in which FLT/twochartfibre.ml states      *)
(* its theorems on the valuation rings over a discrete valuation ring.       *)
(*                                                                           *)
(* G6S3_X1_CHART_SETTING: the facts on fk and j that those theorems ask.     *)
(*                                                                           *)
(* S3B_VERT_GAUSS: W0 is a vertical valuation.                               *)
(* S3B_VERT_CHARTS: a vertical valuation contains a1 and a2.                 *)
(* S3B_VERT_LOCAL: it is the ring of fractions of a1 at its centre.          *)
(* S3B_VERT_DISTINCT: two vertical valuations have different centres on a1.  *)
(* S3B_S1: the nonunits of W0 are its multiples of q, and W0 is the ring of  *)
(* fractions of a1 at its centre.                                            *)
(*                                                                           *)
(* The proofs join GAUSS_VALUATION_SUBRING_LAURENT_BASE_CHANGE_X1            *)
(* (FLT/modcurve_gaussx1.ml), X1_CHART_ALG_BASE_HYPOTHESES and               *)
(* GAUSS_VALUATION_SUBRING_CHART_ALG_FIN_X1_FRACTIONS                        *)
(* (FLT/modcurve_xonecentre.ml),                                             *)
(* TWO_CHART_CHART_ALG_VALUATION_SUBRING_HEIGHT_ONE_CENTRE                   *)
(* (FLT/twochartfibre.ml) and the lemmas on the Gauss ring of                *)
(* FLT/mg_g6_gauss.ml.                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

let mg_g6_s3_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_xonecentre.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;

let mg_g6_s3_base_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The bridge: vertical valuations in the form of the theorems on the        *)
(* valuation rings of a function field over a discrete valuation ring.       *)
(* ------------------------------------------------------------------------- *)

let G6S3_VERTICAL_GAUSS_UNITS =
  let into = prove
   (`!r r' s (h:A->B) v (x:V->B) p.
        p IN ring_carrier(poly_ring r v) /\
        ring_homomorphism(r,subfield_generated r' s) h /\
        (!i. i IN v ==> x i IN ring_carrier(subfield_generated r' s))
        ==> poly_extend (r,subfield_generated r' s) h x p =
            poly_extend (r,r') h x p`,
    REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_ACCEPT_TAC POLY_EXTEND_INTO_SUBRING_GENERATED) in
  prove
 (`!(k:A ring) w s jf vw.
     valuation_subring k w /\
     jf IN ring_carrier
            (subfield_generated (laurent_field k)
              (IMAGE (laurent_const k) (ring_carrier k) UNION s)) /\
     vertical_valuation (k,w)
       (subfield_generated (laurent_field k)
         (IMAGE (laurent_const k) (ring_carrier k) UNION s)) jf vw
     ==> let fn = subfield_generated (laurent_field k)
                   (IMAGE (laurent_const k) (ring_carrier k) UNION s)
         and rr = subring_generated k w in
         valuation_subring fn vw /\
         (!a. a IN ring_carrier rr ==> laurent_const k a IN vw) /\
         (!a. a IN ring_carrier rr /\ ~ring_unit rr a
              ==> laurent_const k a = ring_0 fn \/
                  ~(ring_inv fn (laurent_const k a) IN vw)) /\
         (!P i. P IN ring_carrier(poly_ring rr (:1)) /\
                ring_unit rr (P (\v:1. i))
                ==> poly_extend (rr,fn) (laurent_const k) (\v:1. jf) P
                    IN vw /\
                    ring_inv fn
                     (poly_extend (rr,fn) (laurent_const k) (\v:1. jf) P)
                    IN vw)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC
   `fn = subfield_generated (laurent_field (k:A ring))
          (IMAGE (laurent_const k) (ring_carrier k) UNION s)` THEN
  REWRITE_TAC[vertical_valuation; valuation_nonunits; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] LAURENT_GAUSS_BASE_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:A ring) w) = w`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    X_GEN_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `a:A`]
      RING_UNIT_SUBRING_OF_FIELD) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:(1->num)->A`; `i:num`] THEN
  ASM_SIMP_TAC[IN_POLY_RING_SUBRING_GENERATED_COEFF] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `laurent_field (k:A ring)`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION s`;
    `laurent_const (k:A ring)`; `(:1)`;
    `\v:1. (jf:((1->num)->A)#((1->num)->A)->bool)`; `P:(1->num)->A`]
   into) THEN
  ASM_REWRITE_TAC[IN_UNIV; POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN EXPAND_TAC "fn" THEN
    MATCH_MP_TAC FIELD_EXTENSION_LAURENT_CONST_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `i:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `coeff i (P:(1->num)->A)`]
    RING_UNIT_SUBRING_OF_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_unit (subring_generated (k:A ring) w)
              ((P:(1->num)->A) (\v:1. i))` THEN
  REWRITE_TAC[COEFF] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The function field of X_1(M) over a base and the modular function: what   *)
(* the theorems on the chart algebras ask of them.                           *)
(* ------------------------------------------------------------------------- *)

let G6S3_X1_CHART_SETTING = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0)
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         field k /\ valuation_subring k w /\ DVR rr /\ field fk /\
         ring_monomorphism (rr,fk) (laurent_const k) /\
         transcendental_over (rr,fk) (laurent_const k) jf /\
         jf IN ring_carrier fk /\ ~(jf = ring_0 fk) /\
         finite_extension
          (subfield_generated fk
            (IMAGE (laurent_const k) (ring_carrier rr) UNION {jf}),fk) I /\
         separable_extension
          (subfield_generated fk
            (IMAGE (laurent_const k) (ring_carrier rr) UNION {jf}),fk) I`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gauss_q_base; gauss_base] THEN
  STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `M:num`;
    `x1_function_field_bar (k:A ring) h M`; `modular_jq (k:A ring)`]
   X1_CHART_ALG_BASE_HYPOTHESES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[x1_function_field_bar] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`] MODULAR_JQ_COEFFEMB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC COEFFEMB_JQ_IN_LAURENT_BASE_CHANGE_X1 THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  MATCH_MP_TAC TRANSCENDENTAL_OVER_IMP_NONZERO THEN
  MAP_EVERY EXISTS_TAC
   [`subring_generated (k:A ring) w`; `laurent_const (k:A ring)`] THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               CONJUNCT2 SUBRING_GENERATED; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss ring is a vertical valuation.                                   *)
(* ------------------------------------------------------------------------- *)

let S3B_VERT_GAUSS = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0)
     ==> vertical_valuation (k,w) (x1_function_field_bar k h M)
           (modular_jq k)
           (laurent_gauss_ring (k,w) (x1_function_field_bar k h M))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(TOP_DEPTH_CONV let_CONV) o
    MATCH_MP G6S3_X1_CHART_SETTING) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `M:num`;
    `x1_function_field_bar (k:A ring) h M`; `modular_jq (k:A ring)`]
   GAUSS_VALUATION_SUBRING_LAURENT_BASE_CHANGE_X1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[x1_function_field_bar] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MODULAR_JQ_COEFFEMB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w0:(((1->num)->A)#((1->num)->A)->bool)->bool`
    (STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM])) THEN
  SUBGOAL_THEN
   `laurent_gauss_ring (k:A ring,w) (x1_function_field_bar k h M) = w0`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[laurent_gauss_ring; valuation_nonunits; IN_ELIM_THM] THEN
    X_GEN_TAC `f:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_CASES_TAC
     `(f:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier (x1_function_field_bar (k:A ring) h M)`
    THENL
     [ASM_SIMP_TAC[] THEN REFL_TAC;
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[vertical_valuation; valuation_nonunits; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A vertical valuation of the function field of X_1(M) satisfies the        *)
(* antecedents of TWO_CHART_CHART_ALG_VALUATION_SUBRING_HEIGHT_ONE_CENTRE,   *)
(* in the order of that theorem.                                             *)
(* ------------------------------------------------------------------------- *)

let G6S3_X1_VERTICAL_ANTECEDENTS = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M vw.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
     vertical_valuation (k,w) (x1_function_field_bar k h M) (modular_jq k) vw
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         DVR rr /\ field fk /\
         ring_monomorphism (rr,fk) (laurent_const k) /\
         transcendental_over (rr,fk) (laurent_const k) jf /\
         ~(jf = ring_0 fk) /\
         finite_extension
          (subfield_generated fk
            (IMAGE (laurent_const k) (ring_carrier rr) UNION {jf}),fk) I /\
         separable_extension
          (subfield_generated fk
            (IMAGE (laurent_const k) (ring_carrier rr) UNION {jf}),fk) I /\
         valuation_subring fk vw /\
         (!a. a IN ring_carrier rr ==> laurent_const k a IN vw) /\
         (!a. a IN ring_carrier rr /\ ~ring_unit rr a
              ==> laurent_const k a = ring_0 fk \/
                  ~(ring_inv fk (laurent_const k a) IN vw)) /\
         (!P i. P IN ring_carrier(poly_ring rr (:1)) /\
                ring_unit rr (P (\v:1. i))
                ==> poly_extend (rr,fk) (laurent_const k) (\v:1. jf) P
                    IN vw /\
                    ring_inv fk
                     (poly_extend (rr,fk) (laurent_const k) (\v:1. jf) P)
                    IN vw)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] G6S3_X1_CHART_SETTING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`;
    `IMAGE (laurent_coeffmap (rational_field,k:A ring) h)
           (ring_carrier (x1_function_field M))`;
    `modular_jq (k:A ring)`;
    `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   G6S3_VERTICAL_GAUSS_UNITS) THEN
  REWRITE_TAC[GSYM laurent_base_change; GSYM x1_function_field_bar] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A vertical valuation contains both chart algebras: it is integrally       *)
(* closed and holds the constants of w, j and 1/j.                           *)
(* ------------------------------------------------------------------------- *)

let S3B_VERT_CHARTS =
  let car = prove
   (`!(r:A ring) (f:B ring) (h:A->B) s.
        ring_carrier(two_chart_chart_alg (r,f) h s) =
        {x | integral_element
              (subring_generated f (IMAGE h (ring_carrier r) UNION s),f)
              I x}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION])
  and inside = prove
   (`!(f:B ring) vw g x.
        valuation_subring f vw /\ g SUBSET vw /\
        integral_element (subring_generated f g,f) I x
        ==> x IN vw`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `f:B ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`subring_generated (f:B ring) g`; `f:B ring`; `I:B->B`;
      `vw:B->bool`; `x:B`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    ASM_REWRITE_TAC[IMAGE_I;
      REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[]) in
  prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M vw.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
     vertical_valuation (k,w) (x1_function_field_bar k h M) (modular_jq k) vw
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         ring_carrier (two_chart_chart_alg (rr,fk) (laurent_const k) {jf})
         SUBSET vw /\
         ring_carrier
          (two_chart_chart_alg (rr,fk) (laurent_const k) {ring_inv fk jf})
         SUBSET vw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] G6S3_X1_CHART_SETTING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`; `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   G6S3_X1_VERTICAL_ANTECEDENTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  (* j and 1/j lie in the valuation ring: the polynomial X *)
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN vw /\
    ring_inv (x1_function_field_bar k h M) (modular_jq k) IN vw`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`poly_var (subring_generated (k:A ring) w) (one:1)`; `1`]) THEN
    REWRITE_TAC[POLY_VAR_UNIV; REWRITE_RULE[COEFF] COEFF_POLY_VAR;
                RING_UNIT_1] THEN
    MP_TAC(ISPECL
     [`subring_generated (k:A ring) w`; `x1_function_field_bar (k:A ring) h M`;
      `laurent_const (k:A ring)`;
      `\v:1. modular_jq (k:A ring)`; `one:1`] POLY_EXTEND_VAR) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[car; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC inside THEN
  EXISTS_TAC `x1_function_field_bar (k:A ring) h M` THENL
   [EXISTS_TAC
     `IMAGE (laurent_const (k:A ring))
            (ring_carrier (subring_generated k w)) UNION {modular_jq k}`;
    EXISTS_TAC
     `IMAGE (laurent_const (k:A ring))
            (ring_carrier (subring_generated k w)) UNION
      {ring_inv (x1_function_field_bar k h M) (modular_jq k)}`] THEN
  ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET; SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* A vertical valuation is the ring of fractions of the first chart algebra  *)
(* at its centre, and two vertical valuations have different centres there.  *)
(* ------------------------------------------------------------------------- *)

let S3B_VERT_DISTINCT = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M vw vw'.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
     vertical_valuation (k,w) (x1_function_field_bar k h M) (modular_jq k)
                        vw /\
     vertical_valuation (k,w) (x1_function_field_bar k h M) (modular_jq k)
                        vw' /\
     ~(vw = vw')
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         ?b. b IN ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k) {jf}) /\
             b IN valuation_nonunits fk vw' /\
             ~(b IN valuation_nonunits fk vw)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`; `vw':(((1->num)->A)#((1->num)->A)->bool)->bool`]
   G6S3_X1_VERTICAL_ANTECEDENTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`; `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   G6S3_X1_VERTICAL_ANTECEDENTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; CONV_TAC(TOP_DEPTH_CONV let_CONV)] THEN
  DISCH_THEN(MP_TAC o
    SPEC `vw':(((1->num)->A)#((1->num)->A)->bool)->bool` o
    CONJUNCT2 o CONJUNCT2 o
    MATCH_MP TWO_CHART_CHART_ALG_VALUATION_SUBRING_HEIGHT_ONE_CENTRE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* (S1): q is a uniformizer of the Gauss ring, and the Gauss ring is the     *)
(* ring of fractions of the first chart algebra at its centre.               *)
(* ------------------------------------------------------------------------- *)

let S3B_S1 = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0)
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         let a1 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k) {jf})
         and w0 = laurent_gauss_ring (k,w) fk in
         valuation_nonunits fk w0 =
         {ring_mul fk (laurent_const k (ring_of_num k q)) z | z | z IN w0} /\
         (!f. f IN ring_carrier fk
              ==> (f IN w0 <=>
                   ?c s. c IN a1 /\ s IN a1 /\
                         ~(s IN valuation_nonunits fk w0) /\
                         ring_mul fk f s = c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] S3B_VERT_GAUSS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [vertical_valuation])] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] G6S3_X1_CHART_SETTING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `gauss_base (k:A ring,w) (ring_of_num k q) /\
    valuation_residue_map (k,w) (kf:C ring,pr:A->C)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[gauss_q_base]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:A ring) = 0 /\ ring_of_num k q IN w`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[gauss_base]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
       IMAGE (laurent_coeffmap (rational_field,k) h)
             (ring_carrier (x1_function_field M))`;
      `ring_of_num (k:A ring) q`] LAURENT_GAUSS_RING_NONUNITS_UNIFORMIZER) THEN
    REWRITE_TAC[GSYM laurent_base_change; GSYM x1_function_field_bar] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gauss_base]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ring_1 (k:A ring)` THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_OF_NUM] THEN
      ASM_SMT_TAC[valuation_subring; subring_of];
      MATCH_MP_TAC GAUSS_BASE_UNIFORMIZER_NONZERO THEN
      EXISTS_TAC `w:A->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated (k:A ring) w` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      SUBGOAL_THEN `(w:A->bool) subring_of k` ASSUME_TAC THENL
       [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `M:num`;
    `x1_function_field_bar (k:A ring) h M`; `modular_jq (k:A ring)`;
    `laurent_gauss_ring (k:A ring,w) (x1_function_field_bar k h M)`]
   GAUSS_VALUATION_SUBRING_CHART_ALG_FIN_X1_FRACTIONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x1_function_field_bar];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_JQ_COEFFEMB THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[laurent_gauss_ring; valuation_nonunits; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM]]);;

the_interface := mg_g6_s3_base_saved_interface;;
type_invention_error := mg_g6_s3_base_saved_tie;;
