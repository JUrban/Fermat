(* ========================================================================= *)
(* The data of a torsion class of J_1(M) from a Kummer function on the       *)
(* two-chart model of X_1(M): the divisor over the base field and the class  *)
(* over the algebraically closed field of definition.                        *)
(*                                                                           *)
(* CURVE_DIVISOR_MULTIPLE_PRINCIPAL_DEGREE: a divisor with a principal       *)
(* multiple n e = div g, n not 0, has degree 0.                              *)
(* CHART_ALG_VALUATION_CASES: a valuation ring of the field over the base    *)
(* contains the chart algebra at j or the chart algebra at 1/j.              *)
(* G6D_X1_PLACE_CHART: so does every place of the function field of X_1(M)   *)
(* over the field of a base at q.                                            *)
(* LIFT_TORSION_KUMMER_DIVISOR: on a curve whose places contain a chart of   *)
(* a datum (FLT/mg_lift_bundle1.ml), a function u with t1^n = s u and        *)
(* t2^n = s u' for bundles q, l with q^n = s l'^n has a divisor d of degree  *)
(* 0 with n d = div u (u is a unit times an n-th power at every place).      *)
(* G6D_X1_KUMMER_DIVISOR: the same for X_1(M) over the field of a base.      *)
(* G6D_X1_DIVISOR_LIFT_ALGCLOSED: a divisor of degree 0 of X_1(M) over an    *)
(* algebraically closed field k of characteristic 0 has a lift to X_1(M)     *)
(* over an algebraically closed field that contains k.                       *)
(* G6D_X1_TORSION_CLASS: a divisor d of degree 0 over a subfield kr of c,    *)
(* c algebraic over kr, with n d = div u is the datum of a class y of        *)
(* J_1(M) over k (the lift of d to c is n-torsion, so it descends to k up    *)
(* to a principal divisor: the descent of torsion along an extension of      *)
(* algebraically closed fields).                                             *)
(* ========================================================================= *)

let mg_g6_dict_yldata_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_vert.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_dict_power.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_dict_divisor.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_dict_data.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_base.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsiongen.ml";;
type_invention_error := mg_g6_dict_yldata_saved_tie;;

let mg_g6_dict_yldata_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A divisor with a principal multiple has degree 0.                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_MULTIPLE_PRINCIPAL_DEGREE = prove
 (`!k l (h:A->B) e gp n.
        curve_has_principal_divisors (k,l) h /\ ~(n = 0) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        gp IN ring_carrier l /\ ~(gp = ring_0 l) /\
        (!w. curve_place (k,l) h w
             ==> &n * dest_frag e w = curve_ord l w gp)
        ==> curve_divisor_degree (k,l) h e = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[curve_has_principal_divisors] THEN
  DISCH_THEN(MP_TAC o SPEC `gp:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dg:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ord")
     (LABEL_TAC "deg")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `&n:int`; `e:(B->bool)frag`]
    CURVE_DIVISOR_DEGREE_CMUL) THEN
  SUBGOAL_THEN `frag_cmul (&n) (e:(B->bool)frag) = dg` SUBST1_TAC THENL
   [REWRITE_TAC[FRAG_EQ; DEST_FRAG_CMUL; FUN_EQ_THM] THEN
    X_GEN_TAC `w:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THENL
     [USE_THEN "ord" (fun th ->
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:(B->bool)frag`]
        G6D_DIVISOR_SUPPORT) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `dg:(B->bool)frag`]
        G6D_DIVISOR_SUPPORT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `w:B->bool` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `w:B->bool` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_MUL_RZERO]];
    ALL_TAC] THEN
  USE_THEN "deg" SUBST1_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
  REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A valuation ring over the base contains the chart algebra at j or the     *)
(* one at 1/j.                                                               *)
(* ------------------------------------------------------------------------- *)

let CHART_ALG_VALUATION_CASES = prove
 (`!r f (h:A->B) j v.
        ring_homomorphism (r,f) h /\ valuation_subring f v /\
        (!c. c IN ring_carrier r ==> h c IN v) /\ j IN ring_carrier f
        ==> (!x. x IN ring_carrier(two_chart_chart_alg (r,f) h {j})
                 ==> x IN v) \/
            (!x. x IN ring_carrier
                       (two_chart_chart_alg (r,f) h {ring_inv f j})
                 ==> x IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(j:B) IN v` THENL
   [DISJ1_TAC THEN MATCH_MP_TAC CHART_ALG_SUBSET_VALUATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ2_TAC THEN MATCH_MP_TAC CHART_ALG_SUBSET_VALUATION THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:B` o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  REWRITE_TAC[subring_of] THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 2. The divisor of the Kummer function.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A place of the function field of X_1(M) over the field k of a base (k,w)  *)
(* contains the first chart algebra or the second one.                       *)
(* ------------------------------------------------------------------------- *)

let G6D_X1_PLACE_CHART = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M v.
        gauss_q_base q (k,w) (kf,pr) /\
        ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        curve_place (k,x1_function_field_bar k h M) (laurent_const k) v
        ==> (!x. x IN ring_carrier
                       (two_chart_chart_alg
                         (subring_generated k w,x1_function_field_bar k h M)
                         (laurent_const k) {modular_jq k})
                 ==> x IN v) \/
            (!x. x IN ring_carrier
                       (two_chart_chart_alg
                         (subring_generated k w,x1_function_field_bar k h M)
                         (laurent_const k)
                         {ring_inv (x1_function_field_bar k h M)
                                   (modular_jq k)})
                 ==> x IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] G6S3_X1_CHART_SETTING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MATCH_MP_TAC CHART_ALG_VALUATION_CASES THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`]
    RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* On a curve whose places each contain a chart of the datum: the divisor    *)
(* of u is n times a divisor of degree 0 (LIFT_TORSION_NTH_POWER at every    *)
(* place, CURVE_DIVISOR_OF_LOCAL_POWERS).                                    *)
(* ------------------------------------------------------------------------- *)

let LIFT_TORSION_KUMMER_DIVISOR = prove
 (`!(kb:C ring) (hk:C->B) (r:A ring) (f:B ring) (h:A->B) pu j w a1 a2 a12
    q1 q1' q2 q2' l1 l1' l2 l2' s t1 t2 u u' i.
        curve_has_principal_divisors (kb,f) hk /\
        (!v. curve_place (kb,f) hk v
             ==> (!x. x IN a1 ==> x IN v) \/ (!x. x IN a2 ==> x IN v)) /\
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (q1,q1',q2,q2') /\
        lift_bundle (r,f) h (j,w) (a1,a2) (l1,l1',l2,l2') /\
        s IN ring_carrier f /\ ~(s = ring_0 f) /\
        ring_span (r,f) h (ring_setpow f q1 (SUC i)) =
        {ring_mul f s x | x |
         x IN ring_span (r,f) h (ring_setpow f l1' (SUC i))} /\
        ring_span (r,f) h (ring_setpow f q2 (SUC i)) =
        {ring_mul f s x | x |
         x IN ring_span (r,f) h (ring_setpow f l2' (SUC i))} /\
        t1 IN ring_carrier f /\ u IN ring_carrier f /\ ~(u = ring_0 f) /\
        ring_pow f t1 (SUC i) = ring_mul f s u /\
        t2 IN ring_carrier f /\ ~(t2 = ring_0 f) /\ u' IN ring_carrier f /\
        ring_pow f t2 (SUC i) = ring_mul f s u'
        ==> ?d. d IN group_carrier
                      (free_abelian_group {v | curve_place (kb,f) hk v}) /\
                (!v. curve_place (kb,f) hk v
                     ==> &(SUC i) * dest_frag d v = curve_ord f v u) /\
                curve_divisor_degree (kb,f) hk d = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pl")
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC CURVE_DIVISOR_OF_LOCAL_POWERS THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "pl" (MP_TAC o SPEC `v:B->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`;
    `a1:B->bool`; `a2:B->bool`; `a12:B->bool`;
    `q1:B->bool`; `q1':B->bool`; `q2:B->bool`; `q2':B->bool`;
    `l1:B->bool`; `l1':B->bool`; `l2:B->bool`; `l2':B->bool`;
    `s:B`; `t1:B`; `t2:B`; `u:B`; `u':B`; `i:num`; `v:B->bool`]
    LIFT_TORSION_NTH_POWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The same for the function field of X_1(M) over the field k of a base      *)
(* (k,w) at q with its two chart algebras: the datum and the bundles are     *)
(* those of the charts, the divisor is one of the curve over k.              *)
(* ------------------------------------------------------------------------- *)

let G6D_X1_KUMMER_DIVISOR = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M pu a12
    q1 q1' q2 q2' l1 l1' l2 l2' s t1 t2 u u' i.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0)
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         let a1 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k) {jf})
         and a2 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k)
                     {ring_inv fk jf}) in
         lift_datum (rr,fk) (laurent_const k) pu (jf,ring_inv fk jf)
           (a1,a2,a12) /\
         lift_bundle (rr,fk) (laurent_const k) (jf,ring_inv fk jf) (a1,a2)
           (q1,q1',q2,q2') /\
         lift_bundle (rr,fk) (laurent_const k) (jf,ring_inv fk jf) (a1,a2)
           (l1,l1',l2,l2') /\
         s IN ring_carrier fk /\ ~(s = ring_0 fk) /\
         ring_span (rr,fk) (laurent_const k) (ring_setpow fk q1 (SUC i)) =
         {ring_mul fk s x | x |
          x IN ring_span (rr,fk) (laurent_const k)
                 (ring_setpow fk l1' (SUC i))} /\
         ring_span (rr,fk) (laurent_const k) (ring_setpow fk q2 (SUC i)) =
         {ring_mul fk s x | x |
          x IN ring_span (rr,fk) (laurent_const k)
                 (ring_setpow fk l2' (SUC i))} /\
         t1 IN ring_carrier fk /\ u IN ring_carrier fk /\
         ~(u = ring_0 fk) /\
         ring_pow fk t1 (SUC i) = ring_mul fk s u /\
         t2 IN ring_carrier fk /\ ~(t2 = ring_0 fk) /\
         u' IN ring_carrier fk /\
         ring_pow fk t2 (SUC i) = ring_mul fk s u'
         ==> ?d. d IN group_carrier
                       (free_abelian_group
                         {v | curve_place (k,fk) (laurent_const k) v}) /\
                 (!v. curve_place (k,fk) (laurent_const k) v
                      ==> &(SUC i) * dest_frag d v = curve_ord fk v u) /\
                 curve_divisor_degree (k,fk) (laurent_const k) d = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `gauss_q_base q (k:A ring,w) (kf:C ring,pr)` THEN
    SIMP_TAC[gauss_q_base; gauss_base];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_over (k:A ring,x1_function_field_bar k h M) (laurent_const k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `h:real->A`; `\x:A. x`; `M:num`]
      G6D_X1_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `laurent_const (k:A ring)`; `subring_generated (k:A ring) w`;
    `x1_function_field_bar (k:A ring) h M`; `laurent_const (k:A ring)`;
    `pu:A`; `modular_jq (k:A ring)`;
    `ring_inv (x1_function_field_bar (k:A ring) h M) (modular_jq k)`;
    `ring_carrier
      (two_chart_chart_alg
        (subring_generated (k:A ring) w,x1_function_field_bar k h M)
        (laurent_const k) {modular_jq k})`;
    `ring_carrier
      (two_chart_chart_alg
        (subring_generated (k:A ring) w,x1_function_field_bar k h M)
        (laurent_const k)
        {ring_inv (x1_function_field_bar k h M) (modular_jq k)})`;
    `a12:g6d_la->bool`;
    `q1:g6d_la->bool`; `q1':g6d_la->bool`; `q2:g6d_la->bool`;
    `q2':g6d_la->bool`; `l1:g6d_la->bool`; `l1':g6d_la->bool`;
    `l2:g6d_la->bool`; `l2':g6d_la->bool`; `s:g6d_la`; `t1:g6d_la`;
    `t2:g6d_la`; `u:g6d_la`; `u':g6d_la`; `i:num`]
    LIFT_TORSION_KUMMER_DIVISOR) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP CURVE_OVER_IMP);
    X_GEN_TAC `v:g6d_la->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC G6D_X1_PLACE_CHART THEN
    MAP_EVERY EXISTS_TAC [`kf:C ring`; `pr:A->C`; `q:num`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 3. The class over the algebraically closed field of definition.   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A divisor of degree 0 of X_1(M) over an algebraically closed field k of   *)
(* characteristic 0 has a lift along an embedding em of k into an            *)
(* algebraically closed field c (em need not be algebraic: the places of     *)
(* the field over c that lie over no place of the field over k get the       *)
(* multiplicity 0).                                                          *)
(* ------------------------------------------------------------------------- *)

let G6D_X1_DIVISOR_LIFT_ALGCLOSED = prove
 (`!(k:B ring) (c:C ring) (h:real->B) (em:B->C) M e.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field c /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,c) em /\ ~(M = 0) /\
        e IN group_carrier
              (free_abelian_group
                {v | curve_place (k,x1_function_field_bar k h M)
                                 (laurent_const k) v}) /\
        curve_divisor_degree (k,x1_function_field_bar k h M)
                             (laurent_const k) e = &0
        ==> ?ec. curve_divisor_lifts (c,x1_function_field_bar c (em o h) M)
                   (laurent_const c)
                   (x1_function_field_bar k h M,laurent_coeffmap (k,c) em)
                   e ec`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ field (c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`]
    G6D_X1_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `f0 = x1_function_field_bar (k:B ring) h M` THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC `jk = laurent_coeffmap (k:B ring,c:C ring) em` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `f0:g6d_lb ring`; `c:C ring`; `fc:g6d_lc ring`;
    `laurent_const (k:B ring)`; `laurent_const (c:C ring)`; `em:B->C`;
    `jk:g6d_lb->g6d_lc`; `e:(g6d_lb->bool)frag`]
    CURVE_BASE_CHANGE_DEGREE_ZERO_LIFT_UNIQUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o BETA_RULE o
    GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `ec:(g6d_lc->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "old") (LABEL_TAC "new"))))) THEN
  EXISTS_TAC `ec:(g6d_lc->bool)frag` THEN
  REWRITE_TAC[curve_divisor_lifts] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `curve_place (k:B ring,f0:g6d_lb ring) (laurent_const k)
      {y | y IN ring_carrier f0 /\ (jk:g6d_lb->g6d_lc) y IN w}`
  THENL
   [REMOVE_THEN "old" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `e:(g6d_lb->bool)frag`] G6D_DIVISOR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{y | y IN ring_carrier f0 /\ (jk:g6d_lb->g6d_lc) y IN w}` o
   CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "new" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v0:g6d_lb->bool` THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC
   `~curve_place (k:B ring,f0:g6d_lb ring) (laurent_const k) v0` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The class. For k and c algebraically closed, k of characteristic 0        *)
(* inside c through em, and a subfield kr of c over which c is algebraic: a  *)
(* divisor d of degree 0 of X_1(M) over kr with n d = div u has the data     *)
(* (d,u) of a class y of J_1(M) over k: the lift dc of d to c has            *)
(* n dc = div u, so dc = lift(e) + div uc for a divisor e over k             *)
(* (CURVE_BASE_CHANGE_TORSION_DESCENT_GEN), n e is principal, e has degree   *)
(* 0, and y is the class of e.                                               *)
(* ------------------------------------------------------------------------- *)

let G6D_X1_TORSION_CLASS = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n kr d u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field c /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,c) em /\ ~(M = 0) /\ ~(n = 0) /\
        field kr /\ ring_homomorphism (rational_field,kr) (em o h) /\
        ring_homomorphism (kr,c) I /\ algebraic_extension (kr,c) I /\
        d IN group_carrier
              (free_abelian_group
                {w | curve_place (kr,x1_function_field_bar kr (em o h) M)
                                 (laurent_const kr) w}) /\
        curve_divisor_degree (kr,x1_function_field_bar kr (em o h) M)
                             (laurent_const kr) d = &0 /\
        u IN ring_carrier (x1_function_field_bar kr (em o h) M) /\
        ~(u = ring_0 (x1_function_field_bar kr (em o h) M)) /\
        (!w. curve_place (kr,x1_function_field_bar kr (em o h) M)
                         (laurent_const kr) w
             ==> &n * dest_frag d w =
                 curve_ord (x1_function_field_bar kr (em o h) M) w u)
        ==> ?y. jone_level_data (k,h) (c,em) M n kr (y,d,u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jone_level_data; LET_DEF; LET_END_DEF; jone] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ field (c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`;
                 `I:C->C`; `M:num`] G6D_X1_LIFT) THEN
  MP_TAC(ISPECL [`kr:C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`;
                 `I:C->C`; `M:num`] G6D_X1_EXTENSION) THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`]
    G6D_X1_EXTENSION) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  ABBREV_TAC `f0 = x1_function_field_bar (k:B ring) h M` THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC `jk = laurent_coeffmap (k:B ring,c:C ring) em` THEN
  ABBREV_TAC `jr = laurent_coeffmap (kr:C ring,c:C ring) I` THEN
  DISCH_THEN(LABEL_TAC "xk") THEN DISCH_THEN(LABEL_TAC "xr") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lo1") (LABEL_TAC "lo2")) THEN
  SUBGOAL_THEN
   `field (f0:g6d_lb ring) /\ field (fc:g6d_lc ring) /\
    ring_monomorphism (fk,fc) (jr:g6d_lc->g6d_lc) /\
    curve_over (k:B ring,f0) (laurent_const k)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "xk" MP_TAC THEN USE_THEN "xr" MP_TAC THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  REMOVE_THEN "lo2" (MP_TAC o SPEC `d:(g6d_lc->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `dc = curve_divisor_pullback (kr:C ring,fk:g6d_lc ring,fc:g6d_lc ring)
           (laurent_const kr) (jr:g6d_lc->g6d_lc) d` THEN
  DISCH_THEN(LABEL_TAC "dl" o CONJUNCT1) THEN
  USE_THEN "dl" (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dv") o
    GEN_REWRITE_RULE I [curve_divisor_lifts]) THEN
  SUBGOAL_THEN
   `!w. curve_place (c:C ring,fc:g6d_lc ring) (laurent_const c) w
        ==> &n * dest_frag (dc:(g6d_lc->bool)frag) w =
            curve_ord fc w ((jr:g6d_lc->g6d_lc) u)`
  (LABEL_TAC "kc") THENL
   [X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "lo1" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `u:g6d_lc`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "dv" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(jr:g6d_lc->g6d_lc) u IN ring_carrier fc /\ ~(jr u = ring_0 fc)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `fk:g6d_lc ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`fk:g6d_lc ring`; `fc:g6d_lc ring`;
                     `jr:g6d_lc->g6d_lc`; `u:g6d_lc`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `f0:g6d_lb ring`; `c:C ring`; `fc:g6d_lc ring`;
    `laurent_const (k:B ring)`; `laurent_const (c:C ring)`; `em:B->C`;
    `jk:g6d_lb->g6d_lc`; `n:num`; `dc:(g6d_lc->bool)frag`]
    CURVE_BASE_CHANGE_TORSION_DESCENT_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `(jr:g6d_lc->g6d_lc) u` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(g6d_lb->bool)frag`
   (X_CHOOSE_THEN `uc:g6d_lc`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `gp:g6d_lb` STRIP_ASSUME_TAC)
         (CONJUNCTS_THEN2 (LABEL_TAC "old") (LABEL_TAC "new")))))))) THEN
  SUBGOAL_THEN
   `curve_divisor_degree (k:B ring,f0:g6d_lb ring) (laurent_const k) e = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_MULTIPLE_PRINCIPAL_DEGREE THEN
    MAP_EVERY EXISTS_TAC [`gp:g6d_lb`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP CURVE_OVER_IMP);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`;
                 `e:(g6d_lb->bool)frag`] G6D_X1_DIVISOR_LIFT_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ec:(g6d_lc->bool)frag` (LABEL_TAC "el")) THEN
  EXISTS_TAC
   `right_coset
     (free_abelian_group
       {w | curve_place (k:B ring,f0:g6d_lb ring) (laurent_const k) w})
     (curve_principal_divisors (k,f0) (laurent_const k) INTER
      {x | curve_divisor_degree (k,f0) (laurent_const k) x = &0})
     (e:(g6d_lb->bool)frag)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
    EXISTS_TAC `e:(g6d_lb->bool)frag` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`e:(g6d_lb->bool)frag`; `dc:(g6d_lc->bool)frag`;
    `ec:(g6d_lc->bool)frag`; `uc:g6d_lc`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP];
    ALL_TAC] THEN
  X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
  USE_THEN "el" (MP_TAC o SPEC `w:g6d_lc->bool` o CONJUNCT2 o
    GEN_REWRITE_RULE I [curve_divisor_lifts]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC
   `curve_place (k:B ring,f0:g6d_lb ring) (laurent_const k)
      {y | y IN ring_carrier f0 /\ (jk:g6d_lb->g6d_lc) y IN w}`
  THENL
   [REMOVE_THEN "old" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `e:(g6d_lb->bool)frag`] G6D_DIVISOR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{y | y IN ring_carrier f0 /\ (jk:g6d_lb->g6d_lc) y IN w}` o
   CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ADD_LID] THEN
  REMOVE_THEN "new" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v0:g6d_lb->bool` THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC
   `~curve_place (k:B ring,f0:g6d_lb ring) (laurent_const k) v0` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_yldata_saved_interface;;
type_invention_error := mg_g6_dict_yldata_saved_tie;;
