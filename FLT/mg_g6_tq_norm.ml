(* ========================================================================= *)
(* The residue of the norm of f(t^q) in the setting of the geometry at q:    *)
(* over K_r with its ring R_r (a base at q by G6_KR), for a unit f of the    *)
(* Gauss ring w0 of the function field fk of X_1(M) over K_r that is         *)
(* trivial at the other vertical valuations, the norm along the inclusion    *)
(* of fk in the field fx of Gamma_1(M) INTER Gamma_0(M q) of the function    *)
(* f(t^q) is, up to a unit constant a of R_r and the n-th power of a unit b  *)
(* of w0, a unit of w0 with the residue (res f)(t^q): G6T_NORM_RESIDUE.      *)
(*                                                                           *)
(* The proof: G6T_NORM_NONUNITS over the base (K_r,R_r) gives a, b and g0    *)
(* in w0 with f(t^q) = g0 and a b^n Nm(f(t^q)) = g0 modulo the nonunits; the *)
(* residue map kills the nonunits (G6T_GV) and commutes with the stretch     *)
(* (G6T_GAUSS_RESIDUE_BETA). The antecedent of G6T_NORM_NONUNITS on the      *)
(* constants of the function field of X_1(M) over the image field of the     *)
(* residue map is the last clause of the theorem G6_IG_DEG of                *)
(* FLT/mg_g6_gauss_igdeg.ml, at that field.                                  *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_g6_tq_norm_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_igdeg.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_ssdiamond.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_tq_normmod.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_kr.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_lift_bundle1.ml";;
type_invention_error := mg_g6_tq_norm_saved_tie;;

let mg_g6_tq_norm_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* The types of the elements of K_r((t)) and of the q-adic numbers are       *)
(* abbreviated for the quotations of this file (removed at the end).         *)
new_type_abbrev("g6cser",`:((1->num)->C)#((1->num)->C)->bool`);;
new_type_abbrev("g6cqp",`:(num->int->bool)#(num->int->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The residue of the norm.                                                  *)
(* ------------------------------------------------------------------------- *)

let G6T_NORM_RESIDUE = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
  n r f.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r
     ==> let kr = padic_unramified_subfield q c hq r in
         let wr = padic_integral_closure q c hq INTER ring_carrier kr
         and fk = x1_function_field_bar kr (em o h) M
         and fx = laurent_base_change (rational_field,kr) (em o h)
                    (x1x0_function_field_c rational_field M (M * q)) in
         let w0 = laurent_gauss_ring (kr,wr) fk
         and res = laurent_gauss_residue (kr,wr) (kf,pr) in
         f IN w0 /\ ring_inv fk f IN w0 /\ ~(f = ring_0 fk) /\
         vertical_kummer_trivial n (kr,wr) fk (modular_jq kr) f
         ==> ?a b. a IN wr /\ ring_inv kr a IN wr /\ ~(a = ring_0 kr) /\
                   b IN w0 /\ ring_inv fk b IN w0 /\ ~(b = ring_0 fk) /\
                   (let nf = ring_mul fk (laurent_const kr a)
                               (ring_mul fk (ring_pow fk b n)
                                 (algebra_norm (fk,fx) I
                                   (laurent_qexpand kr q f))) in
                    nf IN w0 /\ ring_inv fk nf IN w0 /\
                    ~(nf = ring_0 fk) /\
                    res nf = laurent_qexpand kf q (res f))`,
  let reseq = prove
   (`!(r:A ring) (r':B ring) s f x y.
        s subring_of r /\ ring_homomorphism (subring_generated r s,r') f /\
        x IN s /\ y IN s /\ f (ring_sub r x y) = ring_0 r'
        ==> f x = f y`,
    REPEAT GEN_TAC THEN INTRO_TAC "sb hom xs ys eq" THEN
    MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `s:A->bool`; `f:A->B`]
      RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> let cls = CONJUNCTS th in
      ASSUME_TAC(el 0 cls) THEN MP_TAC(SPECL [`x:A`; `y:A`] (el 5 cls))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL [`r':B ring`; `(f:A->B) x`; `(f:A->B) y`]
      RING_SUB_EQ_0) THEN
    ASM_SIMP_TAC[])
  and unitnu = prove
   (`!(l:B ring) v x.
        x IN v /\ ring_inv l x IN v /\ ~(x = ring_0 l)
        ==> ~(x IN valuation_nonunits l v)`,
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN MESON_TAC[])
  and lemma1 = prove
   (`!l x y:B.
        x IN ring_carrier l /\ y IN ring_carrier l
        ==> x = ring_add l (ring_sub l x y) y`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "gs r0" THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  USE_THEN "gs" (STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  USE_THEN "gs" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [g6_setting] th) in
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [2;3;4;5;6;7;8;12;13]) THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`c:C ring`; `hq:g6cqp->C`; `q:num`; `r:num`; `kf:D ring`; `pr:C->D`]
    G6_KR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "qb" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6cqp->C`; `q:num`; `r:num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "fkr" (el 0 ths) THEN LABEL_TAC "hh" (el 3 ths)) THEN
  USE_THEN "fkr" (fun fk -> USE_THEN "hh" (fun hh ->
    REWRITE_TAC[MATCH_MP G6T_FIELD_EQ (CONJ fk hh)])) THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) (hq:g6cqp->C) r`
  THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) (hq:g6cqp->C) INTER
         ring_carrier kr` THEN
  INTRO_TAC "fw fiw fn0 kum" THEN
  MP_TAC(ISPECL [`q:num`; `kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`]
    GAUSS_Q_BASE_RESIDUE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qbb") (LABEL_TAC "kbc")) THEN
  MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`;
                 `subring_generated (kf:D ring) (IMAGE (pr:C->D) wr)`;
                 `pr:C->D`; `q:num`] G6T_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "pfb" (el 5 ths) THEN LABEL_TAC "chb" (el 9 ths)) THEN
  MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`; `q:num`]
    G6T_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`subring_generated (kf:D ring) (IMAGE (pr:C->D) wr)`; `M:num`; `q:num`]
    G6_IG_DEG)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REMOVE_THEN "kbc" (fun kc ->
    LABEL_TAC "alg" (REWRITE_RULE[kc] (last(CONJUNCTS th))))) THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kf:D ring`;
    `pr:C->D`; `M:num`; `q:num`; `n:num`; `f:g6cser`]
    G6T_NORM_NONUNITS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:g6cser`
    (X_CHOOSE_THEN `g0:g6cser` MP_TAC))) THEN
  INTRO_TAC "aw aiw an0 bw biw bn0 g0w gg nn" THEN
  MAP_EVERY EXISTS_TAC [`a:C`; `b:g6cser`] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "nn" (fun th ->
    ABBREV_TAC(mk_eq(`nf:g6cser`,lhand(lhand(concl th))))) THEN
  MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`; `q:num`;
                 `congruence_subgroup_1 M`] G6T_GV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "vs1" (CONJUNCT1 th) THEN
    LABEL_TAC "resh1" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    LABEL_TAC "ker1" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`; `q:num`;
                 `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)`]
                 G6T_GV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GAMMA1_SUBSET_SL2Z;
      SET_RULE `!s t u:mat2->bool. s SUBSET t ==> (s INTER u) SUBSET t`];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "vs2" (CONJUNCT1 th) THEN
    LABEL_TAC "resh2" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    LABEL_TAC "ker2" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  USE_THEN "vs1" (fun th ->
    let cls = CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th) in
    LABEL_TAC "sub1" (el 0 cls) THEN
    LABEL_TAC "nsub1" (REWRITE_RULE[SUBSET] (el 1 cls)) THEN
    LABEL_TAC "nunit1" (el 6 cls)) THEN
  USE_THEN "vs2" (fun th ->
    let cls = CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th) in
    LABEL_TAC "sub2" (el 0 cls) THEN
    LABEL_TAC "nsub2" (REWRITE_RULE[SUBSET] (el 1 cls))) THEN
  MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `M:num`; `q:num`; `f:g6cser`]
    G6T_GAUSS_BETA_IMP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "gwa")] THEN
  USE_THEN "g0w" (LABEL_TAC "g0c" o MATCH_MP LAURENT_GAUSS_RING_IN_CARRIER)
  THEN
  MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `M:num`; `q:num`; `g0:g6cser`]
    G6T_GAUSS_ALPHA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "g0w" (fun gw ->
    LABEL_TAC "g0a" (EQ_MP (SYM th) gw))) THEN
  SUBGOAL_THEN
   `(nf:g6cser) IN
       ring_carrier (qexp_function_field_c kr (congruence_subgroup_1 M))`
   (LABEL_TAC "nfc") THENL
   [MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`;
                   `q:num`; `congruence_subgroup_1 M`; `a:C`] G6T_CONST_GAUSS)
                   THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP LAURENT_GAUSS_RING_IN_CARRIER o
      CONJUNCT1) THEN
    USE_THEN "bw" (ASSUME_TAC o MATCH_MP LAURENT_GAUSS_RING_IN_CARRIER) THEN
    EXPAND_TAC "nf" THEN MATCH_MP_TAC RING_MUL THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "nn" (fun th -> USE_THEN "nsub1" (fun ns ->
    LABEL_TAC "d1w" (MATCH_MP ns th))) THEN
  USE_THEN "gg" (fun th -> USE_THEN "nsub2" (fun ns ->
    LABEL_TAC "d2w" (MATCH_MP ns th))) THEN
  SUBGOAL_THEN
   `(nf:g6cser) IN
    laurent_gauss_ring (kr:C ring,wr)
        (qexp_function_field_c kr (congruence_subgroup_1 M))`
   (LABEL_TAC "nfw") THENL
   [MP_TAC(ISPECL
           [`qexp_function_field_c (kr:C ring) (congruence_subgroup_1 M)`;
                   `nf:g6cser`; `g0:g6cser`] lemma1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_gauss_residue (kr:C ring,wr) (kf:D ring,pr) (nf:g6cser) =
    laurent_qexpand kf q (laurent_gauss_residue (kr,wr) (kf,pr) f)`
   (LABEL_TAC "rnf") THENL
   [MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`;
                   `congruence_subgroup_1 M`; `q:num`; `f:g6cser`]
                   G6T_GAUSS_RESIDUE_BETA)
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `laurent_gauss_residue (kr:C ring,wr) (kf:D ring,pr) (g0:g6cser)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC reseq THENL
     [USE_THEN "sub1" (fun th -> MAP_EVERY EXISTS_TAC
        [rand(concl th); `laurent_field (kf:D ring)`; lhand(concl th)]) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "d1w" (fun dw -> USE_THEN "ker1" (fun ker ->
        REWRITE_TAC[MATCH_MP ker dw])) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "sub2" (fun th -> MAP_EVERY EXISTS_TAC
        [rand(concl th); `laurent_field (kf:D ring)`; lhand(concl th)]) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "d2w" (fun dw -> USE_THEN "ker2" (fun ker ->
        REWRITE_TAC[MATCH_MP ker dw])) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((nf:g6cser) IN
      valuation_nonunits (qexp_function_field_c kr (congruence_subgroup_1 M))
        (laurent_gauss_ring (kr:C ring,wr)
           (qexp_function_field_c kr (congruence_subgroup_1 M))))`
   (LABEL_TAC "nfnu") THENL
   [USE_THEN "nfw" (fun nw -> USE_THEN "ker1" (fun ker ->
      REWRITE_TAC[GSYM(MATCH_MP ker nw)])) THEN
    USE_THEN "rnf" SUBST1_TAC THEN
    MP_TAC(ISPECL [`kf:D ring`; `q:num`;
      `laurent_gauss_residue (kr:C ring,wr) (kf:D ring,pr) (f:g6cser)`]
      LAURENT_QEXPAND_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "sub1" (fun sb -> USE_THEN "resh1" (fun rh ->
        MATCH_MP_TAC(el 0 (CONJUNCTS(MATCH_MP
          RING_HOMOMORPHISM_ON_SUBRING_CLAUSES (CONJ sb rh)))))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "fw" (fun fw -> USE_THEN "ker1" (fun ker ->
      REWRITE_TAC[MATCH_MP ker fw])) THEN
    MATCH_MP_TAC unitnu THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "nfw" (fun nw -> USE_THEN "nfnu" (fun nu ->
    USE_THEN "nunit1" (fun un -> MP_TAC(MATCH_MP un (CONJ nw nu))))) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

remove_type_abbrev "g6cser";;
remove_type_abbrev "g6cqp";;
the_interface := mg_g6_tq_norm_saved_interface;;
type_invention_error := mg_g6_tq_norm_saved_tie;;
