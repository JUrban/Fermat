(* ========================================================================= *)
(* THE HECKE OPERATOR AT q ON THE TORIC PART OF THE TORSION OF J_0(N q):     *)
(* THE ATKIN-LEHNER INVOLUTION, THE FROBENIUS ELEMENTS, AND THE STATEMENT ON *)
(* THE TORIC AND THE FINITE PART IN FULL.                                    *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml), with         *)
(* U x the image of a class x of J_0(N q) under hecke_gen q, w the           *)
(* Atkin-Lehner involution at q and x0nq_cover_sp the specialization of the  *)
(* covering of X_0(N q) by two charts:                                       *)
(*  - X0NQ_COVER_SP_TORSION_INJECTIVE: for n prime to q the specialization   *)
(*    is one to one on the good classes killed by n. This is the one place   *)
(*    where the order of a class enters.                                     *)
(*  - X0NQ_HECKE_ATQ_MUL_SWAP_SP: for a good class x with trivial pair the   *)
(*    class U x + w x is good and has the trivial specialization: it is the  *)
(*    pull back along the substitution q -> q^q of the push forward of x to  *)
(*    J_0(N) (the push forward and the pull back of a class with trivial     *)
(*    pair: CURVE_COVER_CHART_PUSH_PULL_TORIC, with the two degeneracy maps  *)
(*    as morphisms of the charts; the degrees are q + 1 = q + 1).            *)
(*  - X0NQ_GOOD_TORIC_HECKE_ATQ, X0NQ_GOOD_TORIC_FROBENIUS_ATQ,              *)
(*    X0NQ_GOOD_TORIC_ATQ_INVOLUTION: for every good class x with trivial    *)
(*    pair, of any order: U x is such a class again; a Frobenius element at  *)
(*    (v,m) maps x to a class with the specialization of the q-th multiple   *)
(*    of U x; U (U x) has the specialization of x                            *)
(*    (CURVE_COVER_OPERATOR_AT_NODES).                                       *)
(*  - X0NQ_TORIC_HECKE_ATQ, X0NQ_TORIC_FROBENIUS_ATQ,                        *)
(*    X0NQ_TORIC_ATQ_INVOLUTION: the same three statements for the classes   *)
(*    of toric n, as equations of classes.                                   *)
(*  - X0NQ_TORIC_FIN_TORSION: the statement on the toric and the finite part *)
(*    of the torsion of J_0(N q) at a prime q that divides the level once,   *)
(*    with its fourteen clauses: no clause says that n kills fin n, and      *)
(*    the subgroup and homomorphism properties of toric n, fin n and abq n   *)
(*    are clauses.                                                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_atq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_tfq.ml";;
type_invention_error := false;;
(* The priorities in front of the next needs line: its file is read under    *)
(* the order of the numeral priorities of its own load.                      *)
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/mg_cover_swap_toric.ml";;
type_invention_error := false;;
needs "FLT/mg_x0res_frobenius.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_one_pull.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_atkin_lehner.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_degen.ml";;
type_invention_error := true;;

let mg_x0inst_atq_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The specialization of the covering of the setting and its target, the     *)
(* glued Pic0 of the residue curve of X_0(N) at the supersingular places.    *)
(* ------------------------------------------------------------------------- *)

let x0nq_cover_sp = new_definition
 `x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) mm xs x =
   curve_cover_sp
     (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) v
     (x0_function_field k N,laurent_const k o red)
     ({U | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                       (laurent_const k0) U /\
           place_spec_strict_fst k k0 hq N q sp U} UNION
      x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N k),
      place_spec_reduce_fst k0 hq N q sp)
     ({U | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                       (laurent_const k0) U /\
           place_spec_strict_snd k k0 hq N q sp U} UNION
      x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N k),
      place_spec_reduce_snd k0 hq N q sp)
     (curve_cover_nodes mm
        (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e)))) x`;;

let x0nq_res_glued = new_definition
 `x0nq_res_glued (k:A ring) N q (v:B->bool) (red:B->A) mm xs =
   curve_glued_pic0
    (subfield_generated (x0_function_field k N)
       (IMAGE (laurent_const k o red) v),x0_function_field k N) I
    (curve_cover_nodes mm
       (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e))))`;;

(* ------------------------------------------------------------------------- *)
(* For n prime to q the specialization is one to one on the good classes     *)
(* killed by n (n is not 0 in the function field of the residue curve).      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COVER_SP_TORSION_INJECTIVE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !n. coprime(n,q)
                ==> !x y. (x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B)
                  N q v (red:B->A) sp) x /\ (x0nq_cover_good (k:A ring) (k0:B
                  ring) (hq:real->B) N q v (red:B->A) sp) y /\
                          group_pow (jzero (k0:B ring) (hq:real->B) (N * q)) x
                            n = group_id (jzero (k0:B ring) (hq:real->B) (N *
                            q)) /\
                          group_pow (jzero (k0:B ring) (hq:real->B) (N * q)) y
                            n = group_id (jzero (k0:B ring) (hq:real->B) (N *
                            q)) /\
                          (x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N
                            q v (red:B->A) sp mm xs) x = (x0nq_cover_sp (k:A
                            ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp
                            mm xs) y
                          ==> x = y`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[x0nq_cover_good; x0nq_cover_sp; jzero] THEN
  USE_THEN "cov" (fun cov -> MATCH_MP_TAC(MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_SP_TORSION_INJECTIVE) cov)) THEN
  MATCH_MP_TAC X0_FUNCTION_FIELD_OF_NUM_NONZERO THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a good class x with trivial pair the class U x + w x is good and has  *)
(* the trivial specialization. It is the class of the pull back along the    *)
(* substitution q -> q^q of the push forward along the inclusion of a        *)
(* divisor of x (the identity of the Hecke operator at q with the            *)
(* Atkin-Lehner involution), and the push forward to X_0(N) followed by the  *)
(* pull back maps the classes with trivial pair to classes with trivial      *)
(* specialization: the two maps are morphisms of the charts, with the        *)
(* identity and the substitution on the residue curve; over the base and on  *)
(* the residue curve principal divisors are pushed forward and the           *)
(* fundamental identity holds; the degrees are q + 1 = q + 1. (The local     *)
(* lemma mfb is MODULAR_FUNCTION_FIELD_BAR_FIELD_EXTENSION of FLT/           *)
(* jzerocusp.ml with its proof: that file is not among the files read here.) *)
(* ------------------------------------------------------------------------- *)

let X0NQ_HECKE_ATQ_MUL_SWAP_SP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !x. (x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
          (red:B->A) sp) x /\ (x0nq_cover_pair (k:A ring) (k0:B ring)
          (hq:real->B) N q v (red:B->A) sp mm xs) x = (group_id (x0nq_res_pic0
          (k:A ring) N (v:B->bool) (red:B->A)),group_id (x0nq_res_pic0 k N v
          red))
                ==> (x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
                  (red:B->A) sp) (group_mul (jzero (k0:B ring) (hq:real->B) (N
                  * q)) ((hecke_module_bar (k0:B ring) (hq:real->B) (N * q)
                  (hecke_gen q)) x) ((IMAGE (frag_extend (frag_of o IMAGE
                  (atkin_lehner_bar (k0:B ring) (hq:real->B) N q)))) x)) /\
                    (x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N q v
                      (red:B->A) sp mm xs) (group_mul (jzero (k0:B ring)
                      (hq:real->B) (N * q)) ((hecke_module_bar (k0:B ring)
                      (hq:real->B) (N * q) (hecke_gen q)) x) ((IMAGE
                      (frag_extend (frag_of o IMAGE (atkin_lehner_bar (k0:B
                      ring) (hq:real->B) N q)))) x)) = group_id (x0nq_res_glued
                      (k:A ring) N q (v:B->bool) (red:B->A) mm xs)`,
  let he = prove
   (`!(k:B ring) n l.
        hecke_alpha_bar k n l = I /\
        hecke_beta_bar k n l = laurent_qexpand k l`,
    REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; hecke_beta_bar; I_THM])
  and mfb = prove
   (`!(k:B ring) (h:real->B) n.
        field k
        ==> field_extension (k,modular_function_field_bar k h n)
                            (laurent_const k)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
    REWRITE_TAC[field_extension; modular_function_field_bar;
                laurent_base_change] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
    REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism (k,laurent_field k) (laurent_const (k:B ring))` THEN
      REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!c:B. c IN ring_carrier k
              ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
       (fun th -> ASM_MESON_TAC[th]) THEN
      ASM_SIMP_TAC[]])
  and pp =
    let avs = fst(strip_forall(concl CURVE_COVER_CHART_PUSH_PULL_TORIC)) in
    GENL avs (MATCH_MP
      (TAUT `(a /\ b /\ c ==> d) ==> a /\ b ==> c ==> d`)
      (SPECL avs CURVE_COVER_CHART_PUSH_PULL_TORIC)) in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN USE_THEN "set" MP_TAC THEN
  X0NQ_JOIN_SETTING_TAC THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "chq")
     (CONJUNCTS_THEN2 (LABEL_TAC "ack") (K ALL_TAC))))) THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  (* the four morphisms of the charts *)
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic"; Xv "k"; Xv "red"; Xv "redbar"; Xv "iota";
    Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"]
   X0N_DEGENERACY_CHART_MORPHISMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[he] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cm1") (CONJUNCTS_THEN2
   (LABEL_TAC "cm2") (CONJUNCTS_THEN2 (LABEL_TAC "cm3")
     (LABEL_TAC "cm4")))) THEN
  (* the identities over the base *)
  MG_X8_SPECL_TAC [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"]
    JZERO_HECKE_PRIME_IDENTITIES THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fbe") (CONJUNCTS_THEN2
   (LABEL_TAC "fal") (CONJUNCTS_THEN2 (LABEL_TAC "ibe")
     (LABEL_TAC "pal")))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    FINRANK_ALONG_HECKE_BETA_BAR) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar; he] THEN
  DISCH_THEN(LABEL_TAC "dbe") THEN
  (* the identities on the residue curve *)
  USE_THEN "cov" (fun cov ->
    let fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov) in
    LABEL_TAC "fl" (el 1 fs) THEN LABEL_TAC "ffb" (el 7 fs) THEN
    LABEL_TAC "fekb" (el 8 fs) THEN LABEL_TAC "ckb" (el 10 fs)) THEN
  SUBGOAL_THEN
   `finite_extension (x0_function_field (k:A ring) N,x0_function_field k N) I
     /\
    separable_extension (x0_function_field k N,x0_function_field k N) I /\
    extension_degree (x0_function_field k N,x0_function_field k N) I = 1`
  (CONJUNCTS_THEN2 (LABEL_TAC "fI") (CONJUNCTS_THEN2 (LABEL_TAC "sI")
    (LABEL_TAC "dI"))) THENL
   [ASM_SIMP_TAC[SEPARABLE_EXTENSION_REFL; EXTENSION_DEGREE_REFL] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[RING_ISOMORPHISM_I];
    ALL_TAC] THEN
  USE_THEN "fekb" (fun fe -> USE_THEN "fI" (fun fI -> USE_THEN "sI" (fun sI ->
    LABEL_TAC "iI" (MATCH_MP CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE
      (CONJ fe (CONJ fI sI))) THEN
    LABEL_TAC "pI" (MATCH_MP CURVE_PUSHFORWARD_PRINCIPAL_SEPARABLE
      (CONJ fe (CONJ fI sI)))))) THEN
  USE_THEN "fekb" (fun th ->
    let i = rand(concl th)
    and kb = fst(dest_pair(rand(rator(concl th)))) in
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; kb; i]
      X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS_BASE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IMAGE_I; IMAGE_o]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fq") (CONJUNCTS_THEN2
   (LABEL_TAC "dq") (CONJUNCTS_THEN2 (LABEL_TAC "iq") (LABEL_TAC "pq'")))) THEN
  (* the push forward and the pull back of the classes with trivial pair *)
  USE_THEN "cov" (fun cov -> USE_THEN "one" (fun one ->
    MP_TAC(MATCH_MP pp (CONJ cov one)))) THEN
  USE_THEN "cm1" (fun c1 -> USE_THEN "cm3" (fun c3 ->
   USE_THEN "cm4" (fun c4 -> USE_THEN "cm2" (fun c2 ->
    let al,ph1 = dest_pair(rand(concl c1))
    and ph2 = snd(dest_pair(rand(concl c3)))
    and be,ps1 = dest_pair(rand(concl c4))
    and ps2 = snd(dest_pair(rand(concl c2))) in
    DISCH_THEN(MP_TAC o SPECL [al; ph1; ph2; be; ps1; ps2]))))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[I_THM; LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
  REWRITE_TAC[GSYM x0nq_cover_good; GSYM x0nq_cover_pair;
              GSYM x0nq_cover_sp; GSYM x0nq_res_glued;
              GSYM x0nq_res_pic0] THEN
  DISCH_THEN(LABEL_TAC "ppt") THEN
  X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
    INTRO_TAC "gx px" THEN
  SUBGOAL_THEN `(x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) IN
    group_carrier (jzero (k0:B ring) (hq:real->B) (N * q))` (LABEL_TAC "xj")
    THENL
   [USE_THEN "gx" MP_TAC THEN REWRITE_TAC[x0nq_cover_good; jzero] THEN
    USE_THEN "cov" (fun cov -> MATCH_ACCEPT_TAC
      (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 cov));
    ALL_TAC] THEN
  (* U x + w x is the class of the pull back of the push forward *)
  MG_X8_SPECL_TAC [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "x"]
    HECKE_MODULE_BAR_SELF_ADD_ATKIN_LEHNER_SMUL THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[he] THEN
  DISCH_THEN(LABEL_TAC "uw") THEN
  (* a divisor of x and its push forward: divisors of degree 0 *)
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
      `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
      CURVE_PIC0_REPRESENTATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM jzero]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rd")
   (CONJUNCTS_THEN2 (LABEL_TAC "r0") (K ALL_TAC))) THEN
  (* the pull back of a class does not depend on the divisor *)
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
    `laurent_qexpand (k0:B ring) q`] CURVE_PIC0_PULLBACK_BASE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[mfb;
                 LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `curve_divisor_pushforward (modular_function_field_bar (k0:B ring) hq
     N,modular_function_field_bar k0 hq (N * q)) I (@d. d IN
     (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))` o
   CONJUNCT2) THEN
  ANTS_TAC THENL
   [USE_THEN "fal" (fun fal ->
      let args =
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`; rand(concl fal);
        `@d. d IN (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)`]
          in
      MP_TAC(ISPECL args CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
      MP_TAC(ISPECL args CURVE_DIVISOR_PUSHFORWARD_DIVISOR)) THEN
    ASM_SIMP_TAC[I_O_ID; mfb;
                 FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "br")] THEN
  USE_THEN "ppt" (MP_TAC o SPEC
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "br" (fun br -> USE_THEN "uw" (fun uw ->
    REWRITE_TAC[br; GSYM uw])));;

(* ------------------------------------------------------------------------- *)
(* For a good class x with trivial pair, U x is good and its specialization  *)
(* is the inverse of the specialization of w x (w x is good: the             *)
(* Atkin-Lehner involution is an automorphism of the covering that           *)
(* exchanges the charts).                                                    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_HECKE_ATQ_SWAP_SP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !x. (x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
          (red:B->A) sp) x /\ (x0nq_cover_pair (k:A ring) (k0:B ring)
          (hq:real->B) N q v (red:B->A) sp mm xs) x = (group_id (x0nq_res_pic0
          (k:A ring) N (v:B->bool) (red:B->A)),group_id (x0nq_res_pic0 k N v
          red))
                ==> (x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
                  (red:B->A) sp) ((hecke_module_bar (k0:B ring) (hq:real->B) (N
                  * q) (hecke_gen q)) x) /\
                    (x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N q v
                      (red:B->A) sp mm xs) ((hecke_module_bar (k0:B ring)
                      (hq:real->B) (N * q) (hecke_gen q)) x) = group_inv
                      (x0nq_res_glued (k:A ring) N q (v:B->bool) (red:B->A) mm
                      xs) ((x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N
                      q v (red:B->A) sp mm xs) ((IMAGE (frag_extend (frag_of o
                      IMAGE (atkin_lehner_bar (k0:B ring) (hq:real->B) N q))))
                      x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (LABEL_TAC "mul" o MATCH_MP X0NQ_HECKE_ATQ_MUL_SWAP_SP) THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  SUBGOAL_THEN `hecke_gen q IN ring_carrier hecke_alg` (LABEL_TAC "gq") THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"; Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota"; Xv "w1";
    Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom"; Xv "t1"; Xv "t2";
    Xv "qe"; Xv "wd"; Xv "xs"] X0NQ_SWAP_AUTOMORPHISM THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pe:num->num` (LABEL_TAC "asw" o CONJUNCT1)) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "asw" (fun aut ->
    let fold = REWRITE_RULE
     [GSYM x0nq_cover_good; GSYM x0nq_cover_sp; GSYM x0nq_res_glued;
      GSYM jzero] in
    LABEL_TAC "kgw" (fold
      (MATCH_MP CURVE_COVER_SWAP_KEEPS_GOOD (CONJ cov aut))) THEN
    LABEL_TAC "gin" (fold (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 cov)) THEN
    LABEL_TAC "gmul" (fold (MATCH_MP CURVE_COVER_GOOD_CLASS_MUL cov)) THEN
    LABEL_TAC "ginv" (fold (MATCH_MP CURVE_COVER_GOOD_CLASS_INV cov)) THEN
    LABEL_TAC "smul" (fold (MATCH_MP CURVE_COVER_SP_MUL cov)) THEN
    LABEL_TAC "sin" (fold (MATCH_MP CURVE_COVER_SP_IN_GLUED_PIC0 cov)))) THEN
  X0NQ_JOIN_SETTING_CLOSE_TAC THEN REMOVE_THEN "asw" (K ALL_TAC) THEN
  X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
    INTRO_TAC "gx px" THEN
  USE_THEN "mul" (MP_TAC o SPEC
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gm") (LABEL_TAC "sm")) THEN
  SUBGOAL_THEN `(x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
    (red:B->A) sp) ((IMAGE (frag_extend (frag_of o IMAGE (atkin_lehner_bar
    (k0:B ring) (hq:real->B) N q))))
    (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))` (LABEL_TAC
    "gw") THENL
   [USE_THEN "kgw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) IN group_carrier
     (jzero (k0:B ring) (hq:real->B) (N * q)) /\ (IMAGE (frag_extend (frag_of o
     IMAGE (atkin_lehner_bar (k0:B ring) (hq:real->B) N q))))
     (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) IN group_carrier
     (jzero (k0:B ring) (hq:real->B) (N * q))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "gin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hecke_module_bar (k0:B ring) (hq:real->B) (N * q) (hecke_gen
    q)) (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) IN
    group_carrier (jzero (k0:B ring) (hq:real->B) (N * q))` ASSUME_TAC THENL
   [USE_THEN "md" (fun md -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL md)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
    (red:B->A) sp) ((hecke_module_bar (k0:B ring) (hq:real->B) (N * q)
    (hecke_gen q)) (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`
    (LABEL_TAC "gu") THENL
   [SUBGOAL_THEN
     `(hecke_module_bar (k0:B ring) (hq:real->B) (N * q) (hecke_gen q))
       (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) = group_mul
       (jzero (k0:B ring) (hq:real->B) (N * q)) (group_mul (jzero (k0:B ring)
       (hq:real->B) (N * q)) ((hecke_module_bar (k0:B ring) (hq:real->B) (N *
       q) (hecke_gen q)) x) ((IMAGE (frag_extend (frag_of o IMAGE
       (atkin_lehner_bar (k0:B ring) (hq:real->B) N q)))) x)) (group_inv (jzero
       (k0:B ring) (hq:real->B) (N * q)) ((IMAGE (frag_extend (frag_of o IMAGE
       (atkin_lehner_bar (k0:B ring) (hq:real->B) N q)))) x))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    USE_THEN "gmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ginv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "gu" ACCEPT_TAC; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`(x0nq_res_glued (k:A ring) N q (v:B->bool) (red:B->A) mm
    xs)`; `(x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    sp mm xs) ((IMAGE (frag_extend (frag_of o IMAGE (atkin_lehner_bar (k0:B
    ring) (hq:real->B) N q))))
    (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
    `(x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp mm
    xs) ((hecke_module_bar (k0:B ring) (hq:real->B) (N * q) (hecke_gen q))
    (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`]
    GROUP_RINV_EQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN USE_THEN "sin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "smul" (fun th -> USE_THEN "gu" (fun gu -> USE_THEN "gw" (fun gw ->
    REWRITE_TAC[GSYM(MATCH_MP th (CONJ gu gw))]))) THEN
  USE_THEN "sm" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The operator at q, a Frobenius element and the Atkin-Lehner involution    *)
(* at the crossings (CURVE_COVER_OPERATOR_AT_NODES at the setting: the       *)
(* Frobenius element raises the constants of the residue curve to the q-th   *)
(* power, and both automorphisms move the supersingular places as the        *)
(* Frobenius map of the residue curve does).                                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_OPERATOR_ATQ_SP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !fr. is_frobenius_at (rational_field,k0) hq (v,m) q fr
                 ==> !x. (x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N
                   q v (red:B->A) sp) x /\ (x0nq_cover_pair (k:A ring) (k0:B
                   ring) (hq:real->B) N q v (red:B->A) sp mm xs) x = (group_id
                   (x0nq_res_pic0 (k:A ring) N (v:B->bool) (red:B->A)),group_id
                   (x0nq_res_pic0 k N v red))
                         ==> (x0nq_cover_good (k:A ring) (k0:B ring)
                           (hq:real->B) N q v (red:B->A) sp) ((hecke_module_bar
                           (k0:B ring) (hq:real->B) (N * q) (hecke_gen q)) x)
                           /\
                             (x0nq_cover_pair (k:A ring) (k0:B ring)
                               (hq:real->B) N q v (red:B->A) sp mm xs)
                               ((hecke_module_bar (k0:B ring) (hq:real->B) (N *
                               q) (hecke_gen q)) x) = (group_id (x0nq_res_pic0
                               (k:A ring) N (v:B->bool) (red:B->A)),group_id
                               (x0nq_res_pic0 k N v red)) /\
                             (x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B)
                               N q v (red:B->A) sp mm xs) ((IMAGE (frag_extend
                               (frag_of o IMAGE (laurent_coeffmap (k0:B
                               ring,k0) fr)))) x) =
                             group_pow (x0nq_res_glued (k:A ring) N q
                               (v:B->bool) (red:B->A) mm xs) ((x0nq_cover_sp
                               (k:A ring) (k0:B ring) (hq:real->B) N q v
                               (red:B->A) sp mm xs) ((hecke_module_bar (k0:B
                               ring) (hq:real->B) (N * q) (hecke_gen q)) x)) q
                               /\
                             (x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B)
                               N q v (red:B->A) sp mm xs) ((hecke_module_bar
                               (k0:B ring) (hq:real->B) (N * q) (hecke_gen q))
                               ((hecke_module_bar (k0:B ring) (hq:real->B) (N *
                               q) (hecke_gen q)) x)) = (x0nq_cover_sp (k:A
                               ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
                               sp mm xs) x`,
  let op =
    let avs = fst(strip_forall(concl CURVE_COVER_OPERATOR_AT_NODES)) in
    GENL avs (MATCH_MP
      (TAUT `(a /\ b /\ c /\ d ==> e) ==> a /\ b /\ c ==> d ==> e`)
      (SPECL avs CURVE_COVER_OPERATOR_AT_NODES))
  and folds =
   [GSYM x0nq_cover_good; GSYM x0nq_cover_pair; GSYM x0nq_cover_sp;
    GSYM x0nq_res_glued; GSYM x0nq_res_pic0] in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (LABEL_TAC "rel" o MATCH_MP X0NQ_HECKE_ATQ_SWAP_SP) THEN
  X_GEN_TAC `fr:B->B` THEN DISCH_THEN(LABEL_TAC "fr") THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "chq")
     (CONJUNCTS_THEN2 (LABEL_TAC "ack") (K ALL_TAC))))) THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"; Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota"; Xv "w1";
    Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom"; Xv "t1"; Xv "t2";
    Xv "qe"; Xv "wd"; Xv "xs"] X0NQ_SWAP_AUTOMORPHISM THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pe:num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "asw") (LABEL_TAC "xsw"))) THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"; Xv "sp"; Xv "sppic"; Xv "k"; Xv "red"; Xv "redbar";
    Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom";
    Xv "t1"; Xv "t2"; Xv "qe"; Xv "wd"; Xv "xs"; Xv "fr"]
   X0NQ_FROBENIUS_AUTOMORPHISM THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pe':num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "afr") (LABEL_TAC "xfr"))) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "asw" (fun asw ->
    USE_THEN "afr" (fun afr ->
      MP_TAC(MATCH_MP op (CONJ cov (CONJ asw afr)))))) THEN
  DISCH_THEN(MP_TAC o SPECL [`q:num`; `(hecke_module_bar (k0:B ring)
    (hq:real->B) (N * q) (hecke_gen q))`]) THEN
  ANTS_TAC THENL
   [ALL_TAC; REWRITE_TAC folds THEN DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the first residue map is the q-th power on the constants *)
    USE_THEN "cov" (fun cov -> REWRITE_TAC[el 10 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov))]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(red:B->A) a IN ring_carrier k` ASSUME_TAC THENL
     [USE_THEN "im" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
      X0_COEFFMAP_FROBENIUS_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(red:B->A) a` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`]
      X0_FUNCTION_FIELD_LAURENT_CONST_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    (* the two maps of the crossings *)
    ASM_SIMP_TAC[];
    (* the operator inverts the involution on the specializations *)
    REWRITE_TAC folds THEN USE_THEN "rel" ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE THREE STATEMENTS ON THE OPERATOR AT q FOR THE GOOD CLASSES WITH       *)
(* TRIVIAL PAIR, OF ANY ORDER.                                               *)
(* ========================================================================= *)

(* A Frobenius element at (v,m) exists (the trivial element of the           *)
(* decomposition group is a power of one times an element of inertia).       *)

let X0NQ_FROBENIUS_EXISTS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> ?fr. is_frobenius_at (rational_field,k0) hq (v,m) q fr`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `q:num`; `v:B->bool`; `m:B->bool`;
    `group_id (decomposition_group (rational_field,k0:B ring) (hq:real->B) m)`;
    `group_id (jzero (k0:B ring) (hq:real->B) (N * q))`]
      JZERO_DECOMPOSITION_GROUP_CLASS_FROBENIUS_POW) THEN
  ASM_REWRITE_TAC[GROUP_ID; MULT_EQ_0] THEN
  ANTS_TAC THENL
   [USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0]); MESON_TAC[]]);;

(* hecke_gen q maps the good classes with trivial pair to such classes, and  *)
(* applied twice it keeps their specializations.                             *)

let (X0NQ_OPERATOR_ATQ_TAC:tactic) =
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (X_CHOOSE_THEN `fr:B->B` (LABEL_TAC "fr") o
    MATCH_MP X0NQ_FROBENIUS_EXISTS) THEN
  USE_THEN "set" (fun set -> USE_THEN "fr" (fun fr -> LABEL_TAC "op"
    (MATCH_MP (MATCH_MP X0NQ_OPERATOR_ATQ_SP set) fr))) THEN
  GEN_TAC THEN DISCH_THEN(fun xx -> USE_THEN "op" (fun op ->
    STRIP_ASSUME_TAC(MATCH_MP op xx))) THEN
  ASM_REWRITE_TAC[];;

let X0NQ_GOOD_TORIC_HECKE_ATQ = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !x. (x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
          (red:B->A) sp) x /\ (x0nq_cover_pair (k:A ring) (k0:B ring)
          (hq:real->B) N q v (red:B->A) sp mm xs) x = (group_id (x0nq_res_pic0
          (k:A ring) N (v:B->bool) (red:B->A)),group_id (x0nq_res_pic0 k N v
          red))
                ==> (x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
                  (red:B->A) sp) ((hecke_module_bar (k0:B ring) (hq:real->B) (N
                  * q) (hecke_gen q)) x) /\ (x0nq_cover_pair (k:A ring) (k0:B
                  ring) (hq:real->B) N q v (red:B->A) sp mm xs)
                  ((hecke_module_bar (k0:B ring) (hq:real->B) (N * q)
                  (hecke_gen q)) x) = (group_id (x0nq_res_pic0 (k:A ring) N
                  (v:B->bool) (red:B->A)),group_id (x0nq_res_pic0 k N v red))`,
  X0NQ_OPERATOR_ATQ_TAC);;

let X0NQ_GOOD_TORIC_ATQ_INVOLUTION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !x. (x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
          (red:B->A) sp) x /\ (x0nq_cover_pair (k:A ring) (k0:B ring)
          (hq:real->B) N q v (red:B->A) sp mm xs) x = (group_id (x0nq_res_pic0
          (k:A ring) N (v:B->bool) (red:B->A)),group_id (x0nq_res_pic0 k N v
          red))
                ==> (x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N q v
                  (red:B->A) sp mm xs) ((hecke_module_bar (k0:B ring)
                  (hq:real->B) (N * q) (hecke_gen q)) ((hecke_module_bar (k0:B
                  ring) (hq:real->B) (N * q) (hecke_gen q)) x)) =
                  (x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N q v
                  (red:B->A) sp mm xs) x`,
  X0NQ_OPERATOR_ATQ_TAC);;

(* A Frobenius element at (v,m) maps a good class x with trivial pair to a   *)
(* class with the specialization of the q-th multiple of hecke_gen q x.      *)

let X0NQ_GOOD_TORIC_FROBENIUS_ATQ = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !fr x. is_frobenius_at (rational_field,k0) hq (v,m) q fr /\
                   (x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
                     (red:B->A) sp) x /\ (x0nq_cover_pair (k:A ring) (k0:B
                     ring) (hq:real->B) N q v (red:B->A) sp mm xs) x =
                     (group_id (x0nq_res_pic0 (k:A ring) N (v:B->bool)
                     (red:B->A)),group_id (x0nq_res_pic0 k N v red))
                   ==> (x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N q v
                     (red:B->A) sp mm xs) ((IMAGE (frag_extend (frag_of o IMAGE
                     (laurent_coeffmap (k0:B ring,k0) fr)))) x) =
                     (x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N q v
                     (red:B->A) sp mm xs) (group_pow (jzero (k0:B ring)
                     (hq:real->B) (N * q)) ((hecke_module_bar (k0:B ring)
                     (hq:real->B) (N * q) (hecke_gen q)) x) q)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (LABEL_TAC "op" o MATCH_MP X0NQ_OPERATOR_ATQ_SP) THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  USE_THEN "cov" (fun cov -> LABEL_TAC "spow" (REWRITE_RULE
   [GSYM x0nq_cover_good; GSYM x0nq_cover_sp; GSYM x0nq_res_glued;
    GSYM jzero] (MATCH_MP CURVE_COVER_SP_POW cov))) THEN
  X0NQ_JOIN_SETTING_CLOSE_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fr") (LABEL_TAC "xx")) THEN
  USE_THEN "op" (fun op -> USE_THEN "fr" (fun fr -> USE_THEN "xx" (fun xx ->
    STRIP_ASSUME_TAC(MATCH_MP (MATCH_MP op fr) xx)))) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* THE THREE STATEMENTS FOR THE CLASSES OF toric n, AS EQUATIONS OF CLASSES. *)
(* ========================================================================= *)

(* Two classes of toric n with the same specialization are equal (for n      *)
(* prime to q the specialization is one to one on the classes killed by n;   *)
(* otherwise toric n is trivial).                                            *)

let X0NQ_TORIC_SP_INJECTIVE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !n y1 y2. y1 IN (x0nq_toric (k:A ring) (k0:B ring) (hq:real->B) N q
          v (red:B->A) sp mm xs) n /\ y2 IN (x0nq_toric (k:A ring) (k0:B ring)
          (hq:real->B) N q v (red:B->A) sp mm xs) n /\
                      (coprime(n,q) ==> (x0nq_cover_sp (k:A ring) (k0:B ring)
                        (hq:real->B) N q v (red:B->A) sp mm xs) y1 =
                        (x0nq_cover_sp (k:A ring) (k0:B ring) (hq:real->B) N q
                        v (red:B->A) sp mm xs) y2)
                      ==> y1 = y2`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (LABEL_TAC "fg" o MATCH_MP X0NQ_FIN_GOOD) THEN
  USE_THEN "set" (LABEL_TAC "inj" o
    MATCH_MP X0NQ_COVER_SP_TORSION_INJECTIVE) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[x0nq_toric] THEN
  COND_CASES_TAC THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THENL
   [ALL_TAC; MESON_TAC[]] THEN
  STRIP_TAC THEN REMOVE_THEN "inj" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "fg" (fun fg ->
    MP_TAC(SPECL [`n:num`;
      `y1:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] fg) THEN
    MP_TAC(SPECL [`n:num`;
      `y2:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] fg)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* With the assumptions "xt": x in toric n and "cp": coprime (n,q): x is in  *)
(* fin n and its pair is trivial (two new assumptions).                      *)

let (X0NQ_TORIC_UNFOLD_TAC:tactic) =
  USE_THEN "xt" (fun xt -> USE_THEN "cp" (fun cp -> STRIP_ASSUME_TAC
   (REWRITE_RULE[x0nq_toric; cp; IN_ELIM_THM; GSYM x0nq_res_pic0] xt)));;

(* With these and "fg" (the classes of fin n are good): a goal               *)
(* "good x /\ pair x = trivial".                                             *)

let (X0NQ_TORIC_GOOD_TAC:tactic) =
  X0NQ_TORIC_UNFOLD_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "fg" (MP_TAC o SPEC_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];;

let X0NQ_TORIC_HECKE_ATQ = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !n x. x IN (x0nq_toric (k:A ring) (k0:B ring) (hq:real->B) N q v
          (red:B->A) sp mm xs) n ==> (hecke_module_bar (k0:B ring) (hq:real->B)
          (N * q) (hecke_gen q)) x IN (x0nq_toric (k:A ring) (k0:B ring)
          (hq:real->B) N q v (red:B->A) sp mm xs) n`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (LABEL_TAC "c7" o MATCH_MP X0NQ_FIN_HECKE) THEN
  USE_THEN "set" (LABEL_TAC "fg" o MATCH_MP X0NQ_FIN_GOOD) THEN
  USE_THEN "set" (LABEL_TAC "h8" o MATCH_MP X0NQ_GOOD_TORIC_HECKE_ATQ) THEN
  USE_THEN "set" (LABEL_TAC "pq" o el 3 o CONJUNCTS o
    GEN_REWRITE_RULE I [x0nq_join_setting]) THEN
  SUBGOAL_THEN `hecke_gen q IN ring_carrier hecke_alg` (LABEL_TAC "gq") THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `coprime(n:num,q)` THENL
   [POP_ASSUM(LABEL_TAC "cp");
    ASM_REWRITE_TAC[x0nq_toric; IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID th)) THEN
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(LABEL_TAC "xt") THEN
  SUBGOAL_THEN `(x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v
    (red:B->A) sp) (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) /\
    (x0nq_cover_pair (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp mm
    xs) x = (group_id (x0nq_res_pic0 (k:A ring) N (v:B->bool)
    (red:B->A)),group_id (x0nq_res_pic0 k N v red))` (LABEL_TAC "gp") THENL
   [X0NQ_TORIC_GOOD_TAC; ALL_TAC] THEN
  X0NQ_TORIC_UNFOLD_TAC THEN
  USE_THEN "cp" (fun cp -> REWRITE_TAC
   [x0nq_toric; cp; IN_ELIM_THM; GSYM x0nq_res_pic0]) THEN
  CONJ_TAC THENL
   [USE_THEN "c7" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "h8" (fun h8 -> USE_THEN "gp" (fun gp ->
      ACCEPT_TAC(CONJUNCT2(MATCH_MP h8 gp))))]);;

let X0NQ_TORIC_FROBENIUS_ATQ = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !n fr x. is_frobenius_at (rational_field,k0) hq (v,m) q fr /\
                     x IN (x0nq_toric (k:A ring) (k0:B ring) (hq:real->B) N q v
                       (red:B->A) sp mm xs) n
                     ==> (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
                       (k0:B ring,k0) fr)))) x = group_pow (jzero (k0:B ring)
                       (hq:real->B) (N * q)) ((hecke_module_bar (k0:B ring)
                       (hq:real->B) (N * q) (hecke_gen q)) x) q`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (LABEL_TAC "c1" o MATCH_MP X0NQ_TORIC_FIN_SUBGROUPS) THEN
  USE_THEN "set" (LABEL_TAC "fg" o MATCH_MP X0NQ_FIN_GOOD) THEN
  USE_THEN "set" (LABEL_TAC "ft" o MATCH_MP X0NQ_FROBENIUS_TORIC) THEN
  USE_THEN "set" (LABEL_TAC "h5" o
    MATCH_MP X0NQ_GOOD_TORIC_FROBENIUS_ATQ) THEN
  USE_THEN "set" (LABEL_TAC "h8" o MATCH_MP X0NQ_TORIC_HECKE_ATQ) THEN
  USE_THEN "set" (LABEL_TAC "tj" o MATCH_MP X0NQ_TORIC_SP_INJECTIVE) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `fr:B->B`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
  INTRO_TAC "fr xt" THEN
  USE_THEN "tj" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ft" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBGROUP_POW THEN CONJ_TAC THENL
     [USE_THEN "c1" (fun th -> REWRITE_TAC[th]);
      USE_THEN "h8" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "cp") THEN USE_THEN "h5" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "fr" ACCEPT_TAC; X0NQ_TORIC_GOOD_TAC]]);;

let X0NQ_TORIC_ATQ_INVOLUTION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !n x. x IN (x0nq_toric (k:A ring) (k0:B ring) (hq:real->B) N q v
          (red:B->A) sp mm xs) n ==> (hecke_module_bar (k0:B ring) (hq:real->B)
          (N * q) (hecke_gen q)) ((hecke_module_bar (k0:B ring) (hq:real->B) (N
          * q) (hecke_gen q)) x) = x`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (LABEL_TAC "fg" o MATCH_MP X0NQ_FIN_GOOD) THEN
  USE_THEN "set" (LABEL_TAC "h6" o
    MATCH_MP X0NQ_GOOD_TORIC_ATQ_INVOLUTION) THEN
  USE_THEN "set" (LABEL_TAC "h8" o MATCH_MP X0NQ_TORIC_HECKE_ATQ) THEN
  USE_THEN "set" (LABEL_TAC "tj" o MATCH_MP X0NQ_TORIC_SP_INJECTIVE) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "xt") THEN
  USE_THEN "tj" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "h8" MATCH_MP_TAC THEN USE_THEN "h8" MATCH_MP_TAC THEN
    USE_THEN "xt" ACCEPT_TAC;
    USE_THEN "xt" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "cp") THEN USE_THEN "h6" MATCH_MP_TAC THEN
    X0NQ_TORIC_GOOD_TAC]);;

(* ========================================================================= *)
(* THE STATEMENT IN FULL.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The toric and the finite part of the torsion of J_0(N q) at a prime q     *)
(* that does not divide N, over a valuation (v,m) of k over q: the fourteen  *)
(* clauses, with the three on the operator at q now proved in every setting. *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TORIC_FIN_TORSION = prove
 (`!(k:B ring) (h:real->B) (N:num) (q:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(N = 0) /\ prime q /\ ~(q divides N) /\
    valuation_lies_over k (v,m) q
    ==> let jq = jzero k h (N * q)
        and jn = jzero k h N
        and tq = hecke_module_bar k h (N * q)
        and tn = hecke_module_bar k h N
        and gal = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg)))
        and iq = group_carrier(inertia_group (rational_field,k) h
                                 (subring_generated k v) m)
        and dq = group_carrier(decomposition_group (rational_field,k) h m) in
        ?toric fin (c:num) abq.
          (!n. toric n subgroup_of jq /\ fin n subgroup_of jq /\
               toric n SUBSET fin n) /\
          (!n x sg. x IN fin n /\ sg IN iq ==> gal sg x = x) /\
          (!n sg x.
              coprime(n,q) /\ sg IN iq /\ x IN group_carrier jq /\
              group_pow jq x n = group_id jq
              ==> group_mul jq (gal sg x) (group_inv jq x) IN toric n) /\
          (!n sg x. sg IN dq /\ x IN toric n ==> gal sg x IN toric n) /\
          (!n sg x.
              is_frobenius_at (rational_field,k) h (v,m) q sg /\
              x IN toric n
              ==> gal sg x = group_pow jq (tq (hecke_gen q) x) q) /\
          (!n x. x IN toric n
                 ==> tq (hecke_gen q) (tq (hecke_gen q) x) = x) /\
          (!n t x. t IN ring_carrier hecke_alg /\ x IN fin n
                   ==> tq t x IN fin n) /\
          (!n t x. t IN ring_carrier hecke_alg /\ x IN toric n
                   ==> tq t x IN toric n) /\
          (!n. coprime(n,q)
               ==> group_homomorphism
                    (subgroup_generated jq (fin n),prod_group jn jn)
                    (abq n)) /\
          (!n x. coprime(n,q) /\ x IN fin n
                 ==> (abq n x = group_id(prod_group jn jn) <=>
                      x IN toric n)) /\
          (!n n2 x. coprime(n,q) /\ coprime(n2,q) /\
                    x IN fin n /\ x IN fin n2
                    ==> abq n2 x = abq n x) /\
          (!n l x. coprime(n,q) /\ prime l /\ ~(l divides N * q) /\
                   x IN fin n
                   ==> abq n (tq (hecke_gen l) x) =
                       (tn (hecke_gen l) (FST(abq n x)),
                        tn (hecke_gen l) (SND(abq n x)))) /\
          ~(c = 0) /\
          (!n x. coprime(n,q) /\ x IN group_carrier jq /\
                 group_pow jq x n = group_id jq /\
                 (!sg. sg IN iq ==> gal sg x = x)
                 ==> group_pow jq x c IN fin n)`,
  let set_tac th =
    MG_X8_SPECL_TAC
     [Xv "kk"; Xv "k"; Xv "h"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "abv"; Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota"; Xv "w1";
      Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom"; Xv "t1"; Xv "t2";
      Xv "qe"; Xv "wd"; Xv "xs"] th THEN
    ANTS_TAC THENL [USE_THEN "set" ACCEPT_TAC; DISCH_THEN ACCEPT_TAC] in
  REPEAT GEN_TAC THEN INTRO_TAC "ac alg nz pq nd vl" THEN
  MATCH_MP_TAC X0NQ_TORIC_FIN_TORSION_OF_ATQ THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  REPEAT CONJ_TAC THENL
   [set_tac X0NQ_TORIC_FROBENIUS_ATQ;
    set_tac X0NQ_TORIC_ATQ_INVOLUTION;
    set_tac X0NQ_TORIC_HECKE_ATQ]);;

the_interface := mg_x0inst_atq_saved_interface;;
type_invention_error := mg_x0inst_atq_saved_tie;;
