(* ========================================================================= *)
(* The function f(t^q) at the valuation rings of the field F' of             *)
(* Gamma_1(M) INTER Gamma_0(M q) that lie over the Gauss ring of the field F *)
(* of X_1(M) along the inclusion, for a base (k,w) at q.                     *)
(*                                                                           *)
(* A valuation ring vw of F' over the Gauss ring of F has a preimage under   *)
(* the stretch t -> t^q that is a vertical valuation of F                    *)
(* (G6T_VERTICAL_ALONG_BETA), and it is the Gauss ring of F only for vw the  *)
(* Gauss ring of F' (G6T_GAUSS_UNIQUE). So for a function f of F that is a   *)
(* unit at the vertical valuations and, at those other than the Gauss ring,  *)
(* a constant times an n-th power modulo the nonunits                        *)
(* (vertical_kummer_trivial), the function g = f(t^q) is a unit of every     *)
(* such vw, and at vw other than the Gauss ring of F' there are a unit u     *)
(* and an element ct of vw with g u^n = ct modulo the nonunits, ct a root    *)
(* modulo the nonunits of a monic polynomial with constant coefficients      *)
(* from w: G6T_KUMMER_OVER_ALPHA. These are the antecedents on g of the      *)
(* theorem on the norm at a split place with residues                        *)
(* (VALUATION_SUBRING_NORM_SPLIT_PLACE_RESIDUES of                           *)
(* FLT/mg_valnorm_residues.ml) in the setting G6T_NORM_SETTING.              *)
(*                                                                           *)
(* The general part: data of this kind at the preimage of a valuation ring   *)
(* under a field extension pass to the valuation ring                        *)
(* (VALUATION_SUBRING_PREIMAGE_UNIT, VALUATION_SUBRING_PREIMAGE_KUMMER).     *)
(*                                                                           *)
(* The ring operations of F and F' are those of k((t)) (G6T_FIELD_OPS); the  *)
(* statement on g is written with the operations of laurent_field k.         *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_g6_tq_kummer_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_tq_normbase.ml";;
type_invention_error := mg_g6_tq_kummer_saved_tie;;

let mg_g6_tq_kummer_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* The type of the elements of k((t)) is abbreviated for the quotations of   *)
(* this file (the abbreviation is removed at the end).                       *)
new_type_abbrev("g6kser",`:((1->num)->A)#((1->num)->A)->bool`);;

(* ------------------------------------------------------------------------- *)
(* A monic relation under a ring homomorphism.                               *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_MONIC_RELATION = prove
 (`!(r:A ring) (r':B ring) h x n c.
        ring_homomorphism (r,r') h /\ x IN ring_carrier r /\
        (!i. i < n ==> c i IN ring_carrier r)
        ==> h (ring_add r (ring_pow r x n)
                (ring_sum r {i | i < n}
                   (\i. ring_mul r (c i) (ring_pow r x i)))) =
            ring_add r' (ring_pow r' (h x) n)
              (ring_sum r' {i | i < n}
                 (\i. ring_mul r' (h (c i)) (ring_pow r' (h x) i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `r':B ring`; `h:A->B`; `{i:num | i < n}`;
    `c:num->A`; `\i:num. ring_pow r (x:A) i`]
    RING_HOMOMORPHISM_SUM_MUL)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_POW] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; RING_SUM]));;

(* ------------------------------------------------------------------------- *)
(* In a valuation ring, a unit f that is ct ps^n modulo the nonunits, ps and *)
(* its inverse in the ring, has f u^n = ct modulo the nonunits for a unit u  *)
(* (the inverse of ps; u = 1 if ps = 0, which can happen for n = 0 only).    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_CONGRUENT_POW_INVERT = prove
 (`!(l:B ring) v n f ps ct.
        valuation_subring l v /\
        f IN v /\ ~(f IN valuation_nonunits l v) /\
        ps IN v /\ ring_inv l ps IN v /\ ct IN v /\
        ring_sub l f (ring_mul l ct (ring_pow l ps n)) IN
        valuation_nonunits l v
        ==> ?u. u IN v /\ ~(u IN valuation_nonunits l v) /\
                ring_sub l (ring_mul l f (ring_pow l u n)) ct IN
                valuation_nonunits l v`,
  let lemma1 = prove
   (`!l f ct P Q:B.
        f IN ring_carrier l /\ ct IN ring_carrier l /\
        P IN ring_carrier l /\ Q IN ring_carrier l /\
        ring_mul l P Q = ring_1 l
        ==> ring_sub l (ring_mul l f Q) ct =
            ring_mul l (ring_sub l f (ring_mul l ct P)) Q`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "vv fv fnu psv pinv ctv yy" THEN
  USE_THEN "vv" (fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
     (zip ["sub"; "nsub"; "n0"; "n1"; "nadd"; "nmul"; "nunit"; "nout"]
          (CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th)))) THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier l` (LABEL_TAC "car") THENL
   [USE_THEN "sub" MP_TAC THEN REWRITE_TAC[subring_of; SUBSET] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "vv" MP_TAC THEN REWRITE_TAC[valuation_subring] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ps:B = ring_0 l` THENL
   [ASM_CASES_TAC `n = 0` THENL
     [EXISTS_TAC `ring_1 l:B` THEN REMOVE_THEN "yy" MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_1; ring_pow; RING_MUL_RID];
      REMOVE_THEN "fnu" MP_TAC THEN REMOVE_THEN "yy" MP_TAC THEN
      ASM_SIMP_TAC[RING_POW_ZERO; RING_MUL_RZERO; RING_SUB_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l ps (ring_inv l ps):B = ring_1 l`
   (LABEL_TAC "pp") THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_inv l ps:B` THEN
  USE_THEN "pinv" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "n1" MP_TAC THEN REWRITE_TAC[] THEN
    REMOVE_THEN "pp" (SUBST1_TAC o SYM) THEN
    USE_THEN "nmul" (MP_TAC o SPECL [`ps:B`; `ring_inv l ps:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `f:B`; `ct:B`; `ring_pow l (ps:B) n`;
                 `ring_pow l (ring_inv l ps:B) n`] lemma1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; GSYM RING_MUL_POW; RING_POW_ONE];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "nmul" (MP_TAC o SPECL
   [`ring_pow l (ring_inv l ps:B) n`;
    `ring_sub l f (ring_mul l ct (ring_pow l (ps:B) n))`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_POW]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The preimage of a valuation ring vw under a field extension st. An        *)
(* element whose image and the image of whose inverse lie in vw has a unit   *)
(* of vw as its image.                                                       *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_PREIMAGE_UNIT = prove
 (`!(st:B->D) f1 f2 vw f.
        field_extension (f1,f2) st /\ valuation_subring f2 vw /\
        f IN ring_carrier f1 /\ ~(f = ring_0 f1) /\
        st f IN vw /\ st (ring_inv f1 f) IN vw
        ==> ~(st f IN valuation_nonunits f2 vw)`,
  REPEAT GEN_TAC THEN INTRO_TAC "e vv fc fn0 fv fiv" THEN
  USE_THEN "e" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`f1:B ring`; `f2:D ring`; `st:B->D`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `f:B`) THEN
  USE_THEN "fc" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "inv") THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
  REMOVE_THEN "fiv" MP_TAC THEN
  USE_THEN "inv" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f1:B ring`; `f2:D ring`; `st:B->D`; `f:B`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Kummer data at the preimage v of a valuation ring vw under a field        *)
(* extension st pass to vw. Here hc is a field of constants with a subring   *)
(* w that goes into v, its nonunits into the nonunits; f is a unit of v      *)
(* with f = ct ps^n modulo the nonunits, ps and its inverse in v, and ct a   *)
(* root modulo the nonunits of a polynomial over w with a unit coefficient.  *)
(* Then st f times the n-th power of a unit of vw is, modulo the nonunits    *)
(* of vw, an element with a monic relation over the constants.               *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_PREIMAGE_KUMMER = prove
 (`!(hc:A->B) (st:B->D) k f1 f2 w vw v s n f ps ct p.
        field_extension (k,f1) hc /\ field_extension (f1,f2) st /\
        w subring_of k /\ valuation_subring f2 vw /\
        valuation_subring f1 v /\
        (!x. x IN ring_carrier f1 ==> (x IN v <=> st x IN vw)) /\
        (!a. a IN w ==> hc a IN v) /\
        (!a. a IN valuation_nonunits k w
             ==> hc a IN valuation_nonunits f1 v) /\
        (!a. a IN w ==> st (hc a) IN s) /\
        f IN v /\ ring_inv f1 f IN v /\ ~(f = ring_0 f1) /\
        ps IN v /\ ring_inv f1 ps IN v /\ ct IN v /\
        p IN ring_carrier (poly_ring k (:1)) /\
        (!i. coeff i p IN w) /\
        (?i. ~(coeff i p IN valuation_nonunits k w)) /\
        poly_extend (k,f1) hc (\i:1. ct) p IN valuation_nonunits f1 v /\
        ring_sub f1 f (ring_mul f1 ct (ring_pow f1 ps n)) IN
        valuation_nonunits f1 v
        ==> ?u ct1 m c.
               u IN vw /\ ~(u IN valuation_nonunits f2 vw) /\
               ct1 IN vw /\ (!i. i < m ==> c i IN s) /\
               ring_add f2 (ring_pow f2 ct1 m)
                 (ring_sum f2 {i | i < m}
                    (\i. ring_mul f2 (c i) (ring_pow f2 ct1 i))) IN
               valuation_nonunits f2 vw /\
               ring_sub f2 (ring_mul f2 (st f) (ring_pow f2 u n)) ct1 IN
               valuation_nonunits f2 vw`,
  let rmcn = REWRITE_RULE[GSYM valuation_nonunits]
               RING_MONOMORPHISM_COMAP_NONUNIT
  and rmr = REWRITE_RULE[GSYM valuation_nonunits]
               VALUATION_SUBRING_RESIDUE_MONIC_RELATION in
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "e1 e2 ws vv v1 cm cv cnu cs fv fiv fn0 psv pinv ctv pp pc pu pe yy" THEN
  USE_THEN "e1" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  USE_THEN "e2" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,f1) (hc:A->B) /\
    ring_homomorphism (f1,f2) (st:B->D)`
   (CONJUNCTS_THEN2 (LABEL_TAC "hch") (LABEL_TAC "sth")) THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  USE_THEN "v1" (fun th ->
    let cl = MATCH_MP VALUATION_NONUNITS_CLAUSES th in
    LABEL_TAC "sub" (CONJUNCT1 cl) THEN
    LABEL_TAC "nsub" (REWRITE_RULE[SUBSET] (CONJUNCT1(CONJUNCT2 cl)))) THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier f1` (LABEL_TAC "vcar") THENL
   [USE_THEN "sub" MP_TAC THEN REWRITE_TAC[subring_of; SUBSET] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> (st:B->D) x IN vw` (LABEL_TAC "vst") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "cm" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL
     [USE_THEN "vcar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN valuation_nonunits f1 v
          ==> x IN ring_carrier f1 /\
              (st:B->D) x IN valuation_nonunits f2 vw`
   (LABEL_TAC "numem") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier f1` ASSUME_TAC THENL
     [USE_THEN "vcar" MATCH_MP_TAC THEN USE_THEN "nsub" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f1:B ring`; `f2:D ring`; `st:B->D`; `v:B->bool`;
                   `vw:D->bool`; `x:B`] rmcn) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier f1 /\
          (st:B->D) x IN valuation_nonunits f2 vw
          ==> x IN valuation_nonunits f1 v`
   (LABEL_TAC "nurev") THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f1:B ring`; `f2:D ring`; `st:B->D`; `v:B->bool`;
                   `vw:D->bool`; `x:B`] rmcn) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((f:B) IN valuation_nonunits f1 v)` (LABEL_TAC "fnu") THENL
   [REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f1:B ring`; `v:B->bool`; `n:num`; `f:B`; `ps:B`; `ct:B`]
    VALUATION_SUBRING_CONGRUENT_POW_INVERT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:B` (CONJUNCTS_THEN2 (LABEL_TAC "u1v")
    (CONJUNCTS_THEN2 (LABEL_TAC "u1nu") (LABEL_TAC "zz")))) THEN
  MP_TAC(ISPECL [`hc:A->B`; `k:A ring`; `f1:B ring`; `w:A->bool`;
                 `v:B->bool`; `p:(1->num)->A`; `ct:B`] rmr) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      USE_THEN "cnu" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[valuation_nonunits; IN_ELIM_THM];
      USE_THEN "pu" (X_CHOOSE_THEN `i0:num` MP_TAC) THEN
      REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[DE_MORGAN_THM] THEN DISCH_TAC THEN
      EXISTS_TAC `i0:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c0:num->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "c0w") (LABEL_TAC "rel")))) THEN
  SUBGOAL_THEN `!i. i < m ==> (hc:A->B) (c0 i) IN ring_carrier f1`
   (LABEL_TAC "hcc") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "vcar" MATCH_MP_TAC THEN USE_THEN "cv" MATCH_MP_TAC THEN
    USE_THEN "c0w" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u1:B) IN ring_carrier f1 /\ (ct:B) IN ring_carrier f1 /\
    (f:B) IN ring_carrier f1`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "vcar" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(st:B->D) u1`; `(st:B->D) ct`; `m:num`;
    `\i:num. (st:B->D) (hc ((c0:num->A) i))`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "vst" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN REMOVE_THEN "u1nu" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "nurev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "vst" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "cs" MATCH_MP_TAC THEN USE_THEN "c0w" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    REMOVE_THEN "rel" (fun th -> USE_THEN "numem" (fun nm ->
      MP_TAC(CONJUNCT2(MATCH_MP nm th)))) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`f1:B ring`; `f2:D ring`; `st:B->D`; `ct:B`; `m:num`;
      `\i:num. (hc:A->B) (c0 i)`] RING_HOMOMORPHISM_MONIC_RELATION)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    REMOVE_THEN "zz" (fun th -> USE_THEN "numem" (fun nm ->
      MP_TAC(CONJUNCT2(MATCH_MP nm th)))) THEN
    USE_THEN "sth" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th;
                   RING_MUL; RING_POW])]);;

(* ------------------------------------------------------------------------- *)
(* The function f(t^q) at the valuation rings of F' over the Gauss ring of   *)
(* F: the antecedents on g = f(t^q) of the theorem on the norm at a split    *)
(* place with residues, for every set s that holds the constants of w.       *)
(* ------------------------------------------------------------------------- *)

let G6T_KUMMER_OVER_ALPHA = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) M q n f s.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ prime q /\ q divides M
     ==> let f1 = qexp_function_field_c k (congruence_subgroup_1 M)
         and f2 =
             qexp_function_field_c k
                 (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))
                     in
         let w0 = laurent_gauss_ring (k,w) f1
         and wa = laurent_gauss_ring (k,w) f2 in
         f IN w0 /\ ring_inv f1 f IN w0 /\ ~(f = ring_0 (laurent_field k)) /\
         vertical_kummer_trivial n (k,w) f1 (modular_jq k) f /\
         (!a. a IN w ==> laurent_const k a IN s)
         ==> (!vw. valuation_subring f2 vw /\
                   (!c. c IN ring_carrier f1 ==> (c IN vw <=> c IN w0))
                   ==> laurent_qexpand k q f IN vw /\
                       ~(laurent_qexpand k q f IN valuation_nonunits f2 vw)) /\
             (!vw. valuation_subring f2 vw /\
                   (!c. c IN ring_carrier f1 ==> (c IN vw <=> c IN w0)) /\
                   ~(vw = wa)
                   ==> ?u ct m c.
                          u IN vw /\ ~(u IN valuation_nonunits f2 vw) /\
                          ct IN vw /\ (!i. i < m ==> c i IN s) /\
                          ring_add (laurent_field k)
                            (ring_pow (laurent_field k) ct m)
                            (ring_sum f2 {i | i < m}
                               (\i. ring_mul (laurent_field k) (c i)
                                      (ring_pow (laurent_field k) ct i))) IN
                          valuation_nonunits f2 vw /\
                          ring_sub (laurent_field k)
                            (ring_mul (laurent_field k)
                               (laurent_qexpand k q f)
                               (ring_pow (laurent_field k) u n)) ct IN
                          valuation_nonunits f2 vw)`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm" THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN INTRO_TAC "fw fiw fn0 kum cs" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `q:num`]
    G6T_BETA_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "e2" o CONJUNCT1 o REWRITE_RULE[finite_extension] o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_1 M`]
    QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "e1")] THEN
  SUBGOAL_THEN
   `(f:g6kser) IN
       ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M)) /\
    ~(f = ring_0 (qexp_function_field_c k (congruence_subgroup_1 M)))`
   (CONJUNCTS_THEN2 (LABEL_TAC "fc") (LABEL_TAC "fn1")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LAURENT_GAUSS_RING_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `w:A->bool`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[G6T_FIELD_OPS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN w
          ==> laurent_qexpand k q (laurent_const k a) IN (s:g6kser->bool)`
   (LABEL_TAC "cs2") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `laurent_qexpand k q (laurent_const k (a:A)) =
                  laurent_const k a` SUBST1_TAC THENL
     [MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN ASM_SIMP_TAC[];
      USE_THEN "cs" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "kum" (CONJUNCTS_THEN2 (LABEL_TAC "k1") (LABEL_TAC "k2") o
    GEN_REWRITE_RULE I [vertical_kummer_trivial]) THEN
  CONJ_TAC THEN X_GEN_TAC `vw:g6kser->bool` THENL
   [INTRO_TAC "vv av" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `M:num`; `q:num`; `vw:g6kser->bool`] G6T_VERTICAL_ALONG_BETA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "k1" (fun k1 -> MP_TAC(MATCH_MP k1 th))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC VALUATION_SUBRING_PREIMAGE_UNIT THEN
    EXISTS_TAC `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`
    THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INTRO_TAC "vv av ne" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `M:num`; `q:num`; `vw:g6kser->bool`] G6T_VERTICAL_ALONG_BETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "vert")] THEN
  SUBGOAL_THEN
   `~({z | z IN
       ring_carrier
           (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)) /\
           laurent_qexpand k q z IN vw} =
      laurent_gauss_ring (k,w)
          (qexp_function_field_c k (congruence_subgroup_1 M)))`
   (LABEL_TAC "v2ne") THENL
   [DISCH_THEN(LABEL_TAC "veq") THEN REMOVE_THEN "ne" MP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC G6T_GAUSS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`h:real->A`; `kf:C ring`; `pr:A->C`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:g6kser` THEN DISCH_TAC THEN
    REMOVE_THEN "veq" (MP_TAC o SPEC `z:g6kser` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "vert" (fun th -> USE_THEN "k1" (fun k1 ->
    LABEL_TAC "fv2" (MATCH_MP k1 th))) THEN
  USE_THEN "vert" (fun th -> USE_THEN "v2ne" (fun ne ->
    USE_THEN "k2" (fun k2 -> MP_TAC(MATCH_MP k2 (CONJ th ne))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:g6kser` (X_CHOOSE_THEN `ct:g6kser`
    (X_CHOOSE_THEN `p:(1->num)->A` (LABEL_TAC "dat")))) THEN
  USE_THEN "vert" (LABEL_TAC "vc" o REWRITE_RULE[vertical_valuation]) THEN
  USE_THEN "vert" (fun th -> MP_TAC(ISPECL
   [`laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) q`; `k:A ring`;
    `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:A ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `w:A->bool`; `vw:g6kser->bool`; rand(concl th); `s:g6kser->bool`;
    `n:num`; `f:g6kser`; `ps:g6kser`; `ct:g6kser`; `p:(1->num)->A`]
    VALUATION_SUBRING_PREIMAGE_KUMMER)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_ELIM_THM];
    REWRITE_TAC[G6T_FIELD_OPS]]);;

remove_type_abbrev "g6kser";;
the_interface := mg_g6_tq_kummer_saved_interface;;
type_invention_error := mg_g6_tq_kummer_saved_tie;;
