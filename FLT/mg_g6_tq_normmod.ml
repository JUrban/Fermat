(* ========================================================================= *)
(* The norm of f(t^q) from the field F' of Gamma_1(M) INTER Gamma_0(M q) to  *)
(* the field F of X_1(M), modulo the nonunits of the Gauss ring w0 of F,     *)
(* for a base (k,w) at q with q exactly once in M.                           *)
(*                                                                           *)
(* G6T_NORM_NONUNITS: for a unit f of w0 that is trivial at the other        *)
(* vertical valuations (vertical_kummer_trivial at the level n) there are a  *)
(* unit constant a of w, a unit b of w0 and g0 in w0 with f(t^q) = g0        *)
(* modulo the nonunits of the Gauss ring of F' and a b^n Nm(f(t^q)) = g0     *)
(* modulo the nonunits of w0, PROVIDED the elements of the function field    *)
(* of X_1(M) over the image field of the residue map that are algebraic      *)
(* over the constants are constants.                                         *)
(*                                                                           *)
(* The proof: s = the elements of w0 whose residue is a constant is a        *)
(* subring of w0 that holds q w0 and the constants of w                      *)
(* (G6T_CONSTANT_RESIDUE_SUBRING); the theorem on the norm at a split place  *)
(* with residues (FLT/mg_valnorm_residues.ml) in the setting                 *)
(* G6T_NORM_SETTING, with G6T_KUMMER_OVER_ALPHA at this s, gives             *)
(* Nm(f(t^q)) b^n = (g0 + q b1) x with units b, x of w0 and x integral over  *)
(* s; the residue of x is then algebraic over the constants                  *)
(* (G6T_INTEGRAL_RESIDUE_ALGEBRAIC), so a constant, the residue of a unit    *)
(* constant al of w, and a = 1/al.                                           *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_g6_tq_normmod_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_tq_kummer.ml";;
needs "FLT/curvelocalplaces.ml";;
type_invention_error := mg_g6_tq_normmod_saved_tie;;

let mg_g6_tq_normmod_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* The types of the elements of k((t)) and of kf((t)) are abbreviated for    *)
(* the quotations of this file (the abbreviations are removed at the end).   *)
new_type_abbrev("g6mser",`:((1->num)->A)#((1->num)->A)->bool`);;
new_type_abbrev("g6rser",`:((1->num)->C)#((1->num)->C)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The inclusion of a field of q-expansions in k((t)).                       *)
(* ------------------------------------------------------------------------- *)

let G6T_FIELD_INCLUSION = prove
 (`!(k:A ring) G.
        ring_monomorphism (qexp_function_field_c k G,laurent_field k) I`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_monomorphism; ring_homomorphism; I_THM; IMAGE_I;
              G6T_FIELD_OPS] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of the Gauss ring whose residue is a constant: a subring     *)
(* that holds q times the Gauss ring and the constants of w.                 *)
(* ------------------------------------------------------------------------- *)

let G6T_CONSTANT_RESIDUE_SUBRING = prove
 (`!(k:A ring) (w:A->bool) (kf:C ring) (pr:A->C) q G.
        gauss_q_base q (k,w) (kf,pr) /\ prime q /\
            G SUBSET group_carrier modular_group
        ==> let fn = qexp_function_field_c k G in
            let w0 = laurent_gauss_ring (k,w) fn in
            let sc = {x | x IN w0 /\
                          laurent_gauss_residue (k,w) (kf,pr) x IN
                          IMAGE (laurent_const kf) (ring_carrier kf)} in
            sc subring_of fn /\ sc SUBSET w0 /\
            (!b. b IN w0
                 ==> ring_mul (laurent_field k)
                       (laurent_const k (ring_of_num k q)) b IN sc) /\
            (!a. a IN w ==> laurent_const k a IN sc)`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pq gs" THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `G:mat2->bool`] G6T_GV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vs") (CONJUNCTS_THEN2
    (LABEL_TAC "nu") (CONJUNCTS_THEN2 (LABEL_TAC "resh") (LABEL_TAC "ker"))))
  THEN
  USE_THEN "vs" (fun th ->
    let cl = MATCH_MP VALUATION_NONUNITS_CLAUSES th in
    LABEL_TAC "sub" (CONJUNCT1 cl) THEN
    LABEL_TAC "nsub" (REWRITE_RULE[SUBSET] (CONJUNCT1(CONJUNCT2 cl)))) THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lch" o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_SUBRING_GENERATED_REV THEN
    USE_THEN "sub" (fun th -> EXISTS_TAC (lhand(concl th))) THEN
    USE_THEN "resh" (fun th ->
      let rr,res = dest_comb(concl th) in
      let r,r' = dest_pair(rand rr) in
      MP_TAC(ISPECL [r; r'; res;
        `IMAGE (laurent_const (kf:C ring)) (ring_carrier kf)`]
        SUBRING_OF_HOMOMORPHIC_PREIMAGE)) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `kf:C ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    X_GEN_TAC `b:g6mser` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (laurent_const k (ring_of_num k q))
        (b:g6mser) IN
      valuation_nonunits (qexp_function_field_c k G)
        (laurent_gauss_ring (k,w) (qexp_function_field_c k G))`
     (LABEL_TAC "pnu") THENL
     [USE_THEN "nu" SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM; G6T_FIELD_OPS] THEN
      EXISTS_TAC `b:g6mser` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "pnu" (fun th -> USE_THEN "nsub" (fun ns ->
      LABEL_TAC "pw" (MATCH_MP ns th))) THEN
    USE_THEN "pw" (fun th -> USE_THEN "ker" (fun ker ->
      MP_TAC(MATCH_MP ker th))) THEN
    USE_THEN "pnu" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_0 kf:C` THEN REWRITE_TAC[RING_0] THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "lch" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                   `G:mat2->bool`; `a:A`] G6T_CONST_GAUSS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `a:A`]
      LAURENT_GAUSS_RESIDUE_CONST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(pr:A->C) a` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
      VALUATION_RESIDUE_MAP_CLAUSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The residue of an element of the Gauss ring that is integral over the     *)
(* subring of the elements with a constant residue is algebraic over the     *)
(* constants (in any field of q-expansions over kf that holds it).           *)
(* ------------------------------------------------------------------------- *)

let G6T_INTEGRAL_RESIDUE_ALGEBRAIC = prove
 (`!(k:A ring) (w:A->bool) (kf:C ring) (pr:A->C) q G G' x.
        gauss_q_base q (k,w) (kf,pr) /\ prime q /\
            G SUBSET group_carrier modular_group
        ==> let fn = qexp_function_field_c k G in
            let w0 = laurent_gauss_ring (k,w) fn in
            let sc = {x | x IN w0 /\
                          laurent_gauss_residue (k,w) (kf,pr) x IN
                          IMAGE (laurent_const kf) (ring_carrier kf)} in
            x IN w0 /\
            integral_element (subring_generated fn sc,fn) I x /\
            laurent_gauss_residue (k,w) (kf,pr) x IN
            ring_carrier (qexp_function_field_c kf G')
            ==> algebraic_over (kf,qexp_function_field_c kf G')
                  (laurent_const kf) (laurent_gauss_residue (k,w) (kf,pr) x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pq gs" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `G:mat2->bool`] G6T_CONSTANT_RESIDUE_SUBRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2" o CONJUNCT1))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `G:mat2->bool`] G6T_GV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "sub" (CONJUNCT1(MATCH_MP VALUATION_NONUNITS_CLAUSES
      (CONJUNCT1 th))) THEN
    LABEL_TAC "resh" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lch" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`kf:C ring`; `G':mat2->bool`]
    QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "e3")] THEN
  USE_THEN "e3" (LABEL_TAC "hcig" o MATCH_MP
    RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_extension]) THEN
  LABEL_TAC "mono" (ISPECL [`kf:C ring`; `G':mat2->bool`]
    G6T_FIELD_INCLUSION) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const (kf:C ring)) (ring_carrier kf) subring_of
    laurent_field kf`
   (LABEL_TAC "cfs") THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `kf:C ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  ABBREV_TAC `fn = qexp_function_field_c (k:A ring) G` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:A ring,w) fn` THEN
  ABBREV_TAC `res = laurent_gauss_residue (k:A ring,w) (kf:C ring,pr)` THEN
  ABBREV_TAC `lf = laurent_field (kf:C ring)` THEN
  ABBREV_TAC `cf = IMAGE (laurent_const (kf:C ring)) (ring_carrier kf)` THEN
  ABBREV_TAC `ig = qexp_function_field_c (kf:C ring) G'` THEN
  SUBGOAL_THEN
   `!y:g6rser. y IN cf
               ==> ?a:C. a IN ring_carrier kf /\ y = laurent_const kf a`
   (LABEL_TAC "cfmem") THENL
   [EXPAND_TAC "cf" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:g6mser. y IN {x | x IN w0 /\ (res:g6mser->g6rser) x IN cf}
               ==> res y IN cf`
   (LABEL_TAC "scmem") THENL
   [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `sc = {x:g6mser | x IN w0 /\ (res:g6mser->g6rser) x IN cf}` THEN
  INTRO_TAC "xw xi rx" THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated fn sc,fn) (I:g6mser->g6mser) /\
    ring_homomorphism (subring_generated lf cf,lf) (I:g6rser->g6rser)`
   (CONJUNCTS_THEN2 (LABEL_TAC "hi") (LABEL_TAC "hic")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (subring_generated fn (sc:g6mser->bool)) = sc /\
    ring_carrier (subring_generated lf (cf:g6rser->bool)) = cf`
   (CONJUNCTS_THEN2 (LABEL_TAC "car0") (LABEL_TAC "carc")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated fn sc,subring_generated fn w0)
      (I:g6mser->g6mser)`
   (LABEL_TAC "hiw") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (fn:g6mser ring) sc`; `fn:g6mser ring`;
    `I:g6mser->g6mser`; `w0:g6mser->bool`; `x:g6mser`]
    INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(LABEL_TAC "xiw") THEN
  MP_TAC(ISPECL
   [`subring_generated (fn:g6mser ring) sc`;
    `subring_generated (fn:g6mser ring) w0`; `lf:g6rser ring`;
    `I:g6mser->g6mser`; `res:g6mser->g6rser`; `x:g6mser`]
    INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "xr") THEN
  MP_TAC(ISPECL
   [`subring_generated (fn:g6mser ring) sc`;
    `subring_generated (fn:g6mser ring) w0`; `lf:g6rser ring`;
    `I:g6mser->g6mser`; `res:g6mser->g6rser`]
    RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hres") THEN
  MP_TAC(ISPECL
   [`subring_generated (fn:g6mser ring) sc`; `lf:g6rser ring`;
    `(res:g6mser->g6rser) o (I:g6mser->g6mser)`; `cf:g6rser->bool`;
    `(res:g6mser->g6rser) x`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; I_THM] THEN
    USE_THEN "scmem" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "xc")] THEN
  SUBGOAL_THEN
   `ring_homomorphism (kf,subring_generated lf cf)
      (laurent_const (kf:C ring))`
   (LABEL_TAC "hcc") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:g6rser. y IN ring_carrier (subring_generated lf cf)
               ==> integral_element (kf,subring_generated lf cf)
                     (laurent_const (kf:C ring)) y`
   (LABEL_TAC "allint") THENL
   [USE_THEN "carc" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `y:g6rser` THEN
    DISCH_THEN(fun th -> USE_THEN "cfmem" (fun cm ->
      X_CHOOSE_THEN `a:C` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)
        (MATCH_MP cm th))) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `subring_generated (lf:g6rser ring) cf`; `lf:g6rser ring`;
    `laurent_const (kf:C ring)`; `I:g6rser->g6rser`;
    `(res:g6mser->g6rser) x`] INTEGRAL_ELEMENT_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "xk") THEN
  USE_THEN "e3" (fun th ->
    REWRITE_TAC[GSYM(MATCH_MP INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC th)]) THEN
  MATCH_MP_TAC(ISPECL
   [`kf:C ring`; `ig:g6rser ring`; `lf:g6rser ring`;
    `laurent_const (kf:C ring)`; `I:g6rser->g6rser`;
    `(res:g6mser->g6rser) x`] INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[I_THM]);;

(* ------------------------------------------------------------------------- *)
(* The norm of f(t^q) modulo the nonunits of the Gauss ring of F.            *)
(* ------------------------------------------------------------------------- *)

let G6T_NORM_NONUNITS = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) M q n f.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q /\
     (!z. z IN ring_carrier
                (x1_function_field_c
                  (subring_generated kf (IMAGE pr w)) M) /\
          algebraic_over
           (subring_generated kf (IMAGE pr w),
            x1_function_field_c (subring_generated kf (IMAGE pr w)) M)
           (laurent_const (subring_generated kf (IMAGE pr w))) z
          ==> ?a. a IN IMAGE pr w /\
                  z = laurent_const (subring_generated kf (IMAGE pr w)) a)
     ==> let f1 = qexp_function_field_c k (congruence_subgroup_1 M)
         and f2 =
             qexp_function_field_c k
                 (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))
                     in
         let w0 = laurent_gauss_ring (k,w) f1
         and wa = laurent_gauss_ring (k,w) f2 in
         f IN w0 /\ ring_inv f1 f IN w0 /\ ~(f = ring_0 f1) /\
         vertical_kummer_trivial n (k,w) f1 (modular_jq k) f
         ==> ?a b g0.
               a IN w /\ ring_inv k a IN w /\ ~(a = ring_0 k) /\
               b IN w0 /\ ring_inv f1 b IN w0 /\ ~(b = ring_0 f1) /\
               g0 IN w0 /\
               ring_sub f2 (laurent_qexpand k q f) g0 IN
               valuation_nonunits f2 wa /\
               ring_sub f1
                (ring_mul f1 (laurent_const k a)
                  (ring_mul f1 (ring_pow f1 b n)
                    (algebra_norm (f1,f2) I (laurent_qexpand k q f))))
                g0 IN valuation_nonunits f1 w0`,
  let f1 = `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`
  and f2 = `qexp_function_field_c (k:A ring)
      (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`
  and pq = `laurent_const (k:A ring) (ring_of_num k q)` in
  let w0 = mk_comb(`laurent_gauss_ring (k:A ring,w)`,f1)
  and wa = mk_comb(`laurent_gauss_ring (k:A ring,w)`,f2) in
  let k4 = REWRITE_RULE[G6T_FIELD_OPS; I_THM]
            (REWRITE_RULE[GSYM valuation_nonunits]
              (ISPECL [`I:g6mser->g6mser`; f1; f2; w0; pq; wa]
                 VALUATION_SUBRING_NORM_SPLIT_PLACE_RESIDUES))
  and gcar = prove
   (`!(k:A ring) w G z.
        z IN laurent_gauss_ring (k,w) (qexp_function_field_c k G)
        ==> z IN ring_carrier (laurent_field k)`,
    MESON_TAC[G6T_GAUSS_RING_PRESENTED])
  and fcar = prove
   (`!(k:A ring) G z.
        z IN ring_carrier (qexp_function_field_c k G)
        ==> z IN ring_carrier (laurent_field k)`,
    MESON_TAC[G6T_FIELD_OPS; SUBSET])
  and submul = prove
   (`!(r:B ring) h.
        h subring_of r
        ==> (!x y. x IN h /\ y IN h ==> ring_mul r x y IN h) /\
            (!x y. x IN h /\ y IN h ==> ring_sub r x y IN h)`,
    SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_SUB])
  and unitnu = prove
   (`!(l:B ring) v x.
        x IN v /\ ring_inv l x IN v /\ ~(x = ring_0 l)
        ==> ~(x IN valuation_nonunits l v)`,
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN MESON_TAC[])
  and nuadd = prove
   (`!(l:B ring) v y z.
        valuation_subring l v /\ y IN valuation_nonunits l v /\
        z IN valuation_nonunits l v
        ==> ring_add l y z IN valuation_nonunits l v`,
    MESON_TAC[VALUATION_NONUNITS_CLAUSES])
  and numull = prove
   (`!(l:B ring) v y z.
        valuation_subring l v /\ y IN v /\ z IN valuation_nonunits l v
        ==> ring_mul l y z IN valuation_nonunits l v`,
    MESON_TAC[VALUATION_NONUNITS_CLAUSES])
  and numulr = prove
   (`!(l:B ring) v y z.
        valuation_subring l v /\ y IN v /\ z IN valuation_nonunits l v
        ==> ring_mul l z y IN valuation_nonunits l v`,
    MESON_TAC[VALUATION_NONUNITS_CLAUSES])
  and lemma1 = prove
   (`!l nm bp g0 pq b1 x ca cal:B.
        nm IN ring_carrier l /\ bp IN ring_carrier l /\
        g0 IN ring_carrier l /\ pq IN ring_carrier l /\
        b1 IN ring_carrier l /\ x IN ring_carrier l /\
        ca IN ring_carrier l /\ cal IN ring_carrier l /\
        ring_mul l nm bp = ring_mul l (ring_add l g0 (ring_mul l pq b1)) x /\
        ring_mul l ca cal = ring_1 l
        ==> ring_sub l (ring_mul l ca (ring_mul l bp nm)) g0 =
            ring_add l (ring_mul l (ring_mul l g0 ca) (ring_sub l x cal))
                       (ring_mul l pq (ring_mul l b1 (ring_mul l ca x)))`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC)
  and lemma2 = prove
   (`!l a p:B.
        a IN ring_carrier l /\ p IN ring_carrier l
        ==> ring_sub l (ring_add l a p) a = p`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm q2 n5 alg" THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[G6T_FIELD_OPS] THEN
  INTRO_TAC "fw fiw fn0 kum" THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    GAUSS_Q_BASE_RESIDUE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "qbb" o CONJUNCT1) THEN
  ABBREV_TAC `kb = subring_generated (kf:C ring) (IMAGE (pr:A->C) w)` THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`] G6T_GV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "vs0" (CONJUNCT1 th) THEN
    LABEL_TAC "resh" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    LABEL_TAC "ker" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  USE_THEN "vs0" (fun th ->
    LABEL_TAC "sub" (CONJUNCT1(MATCH_MP VALUATION_NONUNITS_CLAUSES th))) THEN
  USE_THEN "sub" (fun th ->
    let cl = REWRITE_RULE[G6T_FIELD_OPS] (MATCH_MP submul th) in
    LABEL_TAC "wmul" (CONJUNCT1 cl) THEN LABEL_TAC "wsub" (CONJUNCT2 cl))
  THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `M:num`; `q:num`] G6T_NORM_SETTING)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "set")] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `q:num`;
    `congruence_subgroup_1 M`]
    G6T_CONSTANT_RESIDUE_SUBRING)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
  ABBREV_TAC
   `sc = {x:g6mser |
          x IN laurent_gauss_ring (k:A ring,w)
                 (qexp_function_field_c k (congruence_subgroup_1 M)) /\
          laurent_gauss_residue (k,w) (kb:C ring,pr) x IN
          IMAGE (laurent_const kb) (ring_carrier kb)}` THEN
  DISCH_THEN(LABEL_TAC "sfacts") THEN
  SUBGOAL_THEN
   `laurent_qexpand k q (f:g6mser) IN
    laurent_gauss_ring (k:A ring,w)
      (qexp_function_field_c k
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))`
   (LABEL_TAC "gwa") THENL
   [MATCH_MP_TAC G6T_GAUSS_BETA_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "gwa" (LABEL_TAC "gc" o MATCH_MP LAURENT_GAUSS_RING_IN_CARRIER)
  THEN
  USE_THEN "set" (fun th -> USE_THEN "gwa" (fun gw ->
    MP_TAC(MATCH_MP (last(CONJUNCTS th)) gw))) THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:g6mser` (X_CHOOSE_THEN `z1:g6mser`
    (CONJUNCTS_THEN2 (LABEL_TAC "g0w") (fun th ->
      LABEL_TAC "gex" (SIMPLE_EXISTS `z1:g6mser` th))))) THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `M:num`; `q:num`; `n:num`; `f:g6mser`; `sc:g6mser->bool`]
    G6T_KUMMER_OVER_ALPHA)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "kum2")] THEN
  MP_TAC(SPECL [`sc:g6mser->bool`; `laurent_qexpand k q (f:g6mser)`;
                `g0:g6mser`; `n:num`] k4) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:g6mser` (X_CHOOSE_THEN `b1:g6mser`
    (X_CHOOSE_THEN `x:g6mser` MP_TAC))) THEN
  INTRO_TAC "bw biw bn0 b1w xw xiw xn0 xint neq" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `w:A->bool`; `kb:C ring`;
                 `pr:A->C`; `M:num`; `q:num`] G6T_IGUSA_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "xw" (fun xw ->
    LABEL_TAC "rxc" (MATCH_MP (CONJUNCT1 th) xw))) THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `q:num`;
    `congruence_subgroup_1 M`;
    `congruence_subgroup_1 M`; `x:g6mser`] G6T_INTEGRAL_RESIDUE_ALGEBRAIC))
    THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "xalg")] THEN
  USE_THEN "alg" (MP_TAC o SPEC
    `laurent_gauss_residue (k:A ring,w) (kb:C ring,pr) (x:g6mser)` o
    REWRITE_RULE[x1_function_field_c]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:C` (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rxe")))
  THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    (LABEL_TAC "alw"))) THEN
  MP_TAC(REWRITE_RULE[G6T_FIELD_OPS] (ISPECL [f1; w0; `x:g6mser`] unitnu))
  THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "xnu")] THEN
  USE_THEN "xw" (fun xw -> USE_THEN "ker" (fun ker ->
    MP_TAC(MATCH_MP ker xw))) THEN
  USE_THEN "xnu" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rxe" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "cn0") THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "alw" (fun aw ->
    let cls = CONJUNCTS th in
    LABEL_TAC "prc" (MATCH_MP (el 3 cls) aw) THEN
    LABEL_TAC "prk" (MATCH_MP (el 7 cls) aw))) THEN
  SUBGOAL_THEN `~((al:A) IN valuation_nonunits k w)` (LABEL_TAC "alnu") THENL
   [USE_THEN "prk" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`kb:C ring`; `(pr:A->C) al`] LAURENT_CONST_EQ_0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "cn0" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] VALUATION_NONUNITS_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "kun" o el 6 o CONJUNCTS) THEN
  USE_THEN "kun" (MP_TAC o SPEC `al:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aln0") (CONJUNCTS_THEN2
    (LABEL_TAC "aiw") (LABEL_TAC "ainu"))) THEN
  USE_THEN "kun" (MP_TAC o SPEC `ring_inv k (al:A)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "an0") (LABEL_TAC "aiiw" o CONJUNCT1))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`; `al:A`] G6T_CONST_GAUSS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "calw" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`; `ring_inv k (al:A)`]
                 G6T_CONST_GAUSS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "caw" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`; `ring_of_num (k:A ring) q`]
                 G6T_CONST_GAUSS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun nu ->
    LABEL_TAC "pqnu" (MATCH_MP (CONJUNCT2 th) nu))) THEN
  MP_TAC(ISPECL [f1; `laurent_field (kb:C ring)`; w0;
                 `laurent_gauss_residue (k:A ring,w) (kb:C ring,pr)`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "rsub" o REWRITE_RULE[G6T_FIELD_OPS] o el 5 o
    CONJUNCTS) THEN
  USE_THEN "xw" (fun xw -> USE_THEN "calw" (fun cw -> USE_THEN "wsub"
    (fun ws -> LABEL_TAC "dw" (MATCH_MP ws (CONJ xw cw))))) THEN
  MP_TAC(ISPEC `kb:C ring` LAURENT_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "prc" (fun pc ->
    LABEL_TAC "lcc" (MATCH_MP (CONJUNCT1(CONJUNCT2 th)) pc))) THEN
  USE_THEN "dw" (fun dw -> USE_THEN "ker" (fun ker ->
    MP_TAC(MATCH_MP ker dw))) THEN
  USE_THEN "xw" (fun xw -> USE_THEN "calw" (fun cw -> USE_THEN "rsub"
    (fun rs -> REWRITE_TAC[MATCH_MP rs (CONJ xw cw)]))) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `al:A`]
    LAURENT_GAUSS_RESIDUE_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "rxe" SUBST1_TAC THEN
  USE_THEN "lcc" (fun th -> REWRITE_TAC[MATCH_MP RING_SUB_REFL th]) THEN
  DISCH_THEN(LABEL_TAC "xc") THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (laurent_const k (ring_inv k (al:A)))
      (laurent_const k al) = ring_1 (laurent_field k)`
   (LABEL_TAC "cc1") THENL
   [MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "lck" o CONJUNCT1) THEN
    USE_THEN "lck" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   GSYM(MATCH_MP RING_HOMOMORPHISM_1 th);
                   RING_INV; FIELD_MUL_LINV]);
    ALL_TAC] THEN
  MAP_EVERY (fun l -> USE_THEN l (ASSUME_TAC o MATCH_MP gcar))
    ["g0w"; "b1w"; "xw"; "caw"; "calw"; "bw"] THEN
  USE_THEN "set" (ASSUME_TAC o MATCH_MP gcar o el 4 o CONJUNCTS) THEN
  ASSUME_TAC(MATCH_MP fcar (CONJUNCT2(ISPECL
   [`I:g6mser->g6mser`; f1; f2; `laurent_qexpand k q (f:g6mser)`]
    ALGEBRA_TRACE_NORM_IN_CARRIER))) THEN
  MAP_EVERY EXISTS_TAC [`ring_inv k (al:A)`; `b:g6mser`; `g0:g6mser`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "gex" (X_CHOOSE_THEN `z2:g6mser`
      (CONJUNCTS_THEN2 (LABEL_TAC "z1w") SUBST1_TAC)) THEN
    USE_THEN "z1w" (ASSUME_TAC o MATCH_MP gcar) THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`; `g0:g6mser`;
      mk_comb(mk_comb(`ring_mul (laurent_field (k:A ring))`,pq),
              `z2:g6mser`)] lemma2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `q:num`;
      `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * q)`; `ring_of_num (k:A ring) q`]
      G6T_CONST_GAUSS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GAMMA1_SUBSET_SL2Z;
        SET_RULE `!s t u:mat2->bool. s SUBSET t ==> (s INTER u) SUBSET t`];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(fun nu ->
      ASSUME_TAC(MATCH_MP (CONJUNCT2 th) nu))) THEN
    USE_THEN "set" (MP_TAC o MATCH_MP VALUATION_NONUNITS_CLAUSES o el 7 o
      CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o SPECL [`z2:g6mser`; pq] o el 5 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "neq" (fun th ->
    let lhs = lhand(concl th) in
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`; lhand lhs; rand lhs; `g0:g6mser`; pq;
      `b1:g6mser`; `x:g6mser`; `laurent_const k (ring_inv k (al:A))`;
      `laurent_const k (al:A)`] lemma1)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[G6T_FIELD_OPS] (ISPECL [f1; w0] nuadd)) THEN
  USE_THEN "vs0" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[G6T_FIELD_OPS] (ISPECL [f1; w0] numull)) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(REWRITE_RULE[G6T_FIELD_OPS] (ISPECL [f1; w0] numulr)) THEN
    ASM_SIMP_TAC[]]);;

remove_type_abbrev "g6mser";;
remove_type_abbrev "g6rser";;
the_interface := mg_g6_tq_normmod_saved_interface;;
type_invention_error := mg_g6_tq_normmod_saved_tie;;
