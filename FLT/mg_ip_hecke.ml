(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE HECKE ALGEBRA MAPS THE       *)
(* FINITE PART OF THE TORSION OF J_0(N p) INTO ITSELF.                       *)
(*                                                                           *)
(* k is algebraically closed and algebraic over the rationals through h, N   *)
(* is not 0, p a prime not dividing N, (v,m) a place of k over p; the finite *)
(* part mg_ip_fin k h N p (v,m) n is the set of the good classes of          *)
(* jzero k h (N * p) killed by n (FLT/mg_ip_defs.ml).                        *)
(*  - X0NQ_GOOD_HECKE_ATQ_GEN: in the setting x0nq_join_setting, where the   *)
(*    Hecke operators commute, the generator of the prime q of the level     *)
(*    maps good classes to good classes: U x * w x is the class of the pull  *)
(*    back along q -> q^q of the push forward of a divisor of x to the level *)
(*    N (HECKE_OPERATOR_BAR_SELF_ADD_ATKIN_LEHNER_SMUL), which is good by    *)
(*    X0NQ_PULLBACK_GOOD of FLT/mg_ip_pull.ml, and w x is good: the          *)
(*    Atkin-Lehner involution is an automorphism of the covering that        *)
(*    exchanges the charts (X0NQ_SWAP_AUTOMORPHISM,                          *)
(*    CURVE_COVER_SWAP_KEEPS_GOOD).                                          *)
(*  - X0NQ_GOOD_HECKE_PRIME_GEN: the same for the generator of a prime l     *)
(*    other than q, a correspondence between the coverings of the levels     *)
(*    N q and N q l (X0NQ_TOWER_CORRESPONDENCE_TAC of FLT/                   *)
(*    mg_x0inst_hecke.ml with CURVE_COVER_CORRESPONDENCE_GOOD_CLASS).        *)
(*  - MG_IP_FIN_HECKE_GEN, MG_IP_FIN_HECKE_OF_GENERATORS, MG_IP_FIN_HECKE:   *)
(*    if an instance mg_ip_instance exists, every generator, and then every  *)
(*    element of the Hecke algebra, maps the finite part into itself (where  *)
(*    the Hecke operators do not commute the generators act trivially).      *)
(*  - For p odd, by MG_IP_INSTANCE_EXISTS of FLT/mg_ip_exists.ml and         *)
(*    MG_IP_S5_EIS of FLT/mg_ip_s5_eis.ml:                                   *)
(*    MG_IP_P2 (the finite part is a subgroup, stable under the Hecke        *)
(*    algebra and under the decomposition group) and MG_IP_P5 (T_l - (l + 1) *)
(*    maps the extending part into the finite part, l a prime not dividing   *)
(*    N p).                                                                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_s5_eis.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_join.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_pull.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := true;;

let mg_ip_hecke_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE GENERATORS IN THE SETTING.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The generator of the prime q of the level. (The local lemma mfb is        *)
(* MODULAR_FUNCTION_FIELD_BAR_FIELD_EXTENSION of FLT/jzerocusp.ml with       *)
(* its proof.)                                                               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GOOD_HECKE_ATQ_GEN = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs /\
        hecke_operators_commute_bar k0 hq (N * q)
        ==> !x. x0nq_cover_good k k0 hq N q v red sp x
                ==> x0nq_cover_good k k0 hq N q v red sp
                     (hecke_module_bar k0 hq (N * q) (hecke_gen q) x)`,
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
  and hom = prove
   (`!(G:X group) (H:Y group) f.
        group_homomorphism (G,H) f
        ==> !x. x IN group_carrier G ==> f x IN group_carrier H`,
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "set") (LABEL_TAC "cm")) THEN
  USE_THEN "set" (LABEL_TAC "pull" o MATCH_MP X0NQ_PULLBACK_GOOD) THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (fun th -> SMT_TAC
     [th; algebraic_extension; field_extension; ring_monomorphism]);
    ALL_TAC] THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "md") THEN
  SUBGOAL_THEN `hecke_gen q IN ring_carrier hecke_alg` (LABEL_TAC "gq") THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_X8_SPECL_TAC [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"]
    JZERO_HECKE_PRIME_IDENTITIES THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fbe") (CONJUNCTS_THEN2
   (LABEL_TAC "fal") (CONJUNCTS_THEN2 (LABEL_TAC "ibe")
     (LABEL_TAC "pal")))) THEN
  USE_THEN "cov" (fun cov -> LABEL_TAC "fl"
    (el 1 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov)))) THEN
  (* the Atkin-Lehner involution keeps the good classes *)
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"; Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota"; Xv "w1";
    Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom"; Xv "t1"; Xv "t2";
    Xv "qe"; Xv "wd"; Xv "xs"] X0NQ_SWAP_AUTOMORPHISM THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pe:num->num` (LABEL_TAC "asw" o CONJUNCT1)) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "asw" (fun aut ->
    let fold = REWRITE_RULE[GSYM x0nq_cover_good; GSYM jzero] in
    LABEL_TAC "kgw" (fold
      (MATCH_MP CURVE_COVER_SWAP_KEEPS_GOOD (CONJ cov aut))) THEN
    LABEL_TAC "gin" (fold (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 cov)) THEN
    LABEL_TAC "gmul" (fold (MATCH_MP CURVE_COVER_GOOD_CLASS_MUL cov)) THEN
    LABEL_TAC "ginv" (fold (MATCH_MP CURVE_COVER_GOOD_CLASS_INV cov)))) THEN
  X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
  DISCH_THEN(LABEL_TAC "gx") THEN
  USE_THEN "gin" (fun th -> USE_THEN "gx" (LABEL_TAC "xj" o MATCH_MP th)) THEN
  USE_THEN "kgw" (fun th -> USE_THEN "gx" (LABEL_TAC "gw" o MATCH_MP th)) THEN
  USE_THEN "gin" (fun th -> USE_THEN "gw" (LABEL_TAC "wj" o MATCH_MP th)) THEN
  SUBGOAL_THEN
   `hecke_module_bar (k0:B ring) hq (N * q) (hecke_gen q)
      (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) IN
    group_carrier (jzero k0 hq (N * q))`
  (LABEL_TAC "uj") THENL
   [USE_THEN "md" (fun md -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL md)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* U x * w x is the class of the pull back of the push forward *)
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   HECKE_OPERATOR_BAR_SELF_ADD_ATKIN_LEHNER_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `q:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   HECKE_MODULE_BAR_HECKE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[he] THEN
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
  ANTS_TAC THENL [ASM_SIMP_TAC[mfb; LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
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
    ASM_SIMP_TAC[I_O_ID; mfb; FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "br")] THEN
  (* the class of the push forward is a class of J_0(N) *)
  USE_THEN "fal" (fun fal -> MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
    rand(concl fal)] CURVE_PIC0_PUSHFORWARD_BASE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[mfb; FINITE_IMP_ALGEBRAIC_EXTENSION; I_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` o
    MATCH_MP hom o CONJUNCT1) THEN
  ASM_REWRITE_TAC[GSYM jzero] THEN DISCH_THEN(LABEL_TAC "yj") THEN
  (* so U x * w x is good *)
  USE_THEN "pull" (fun th ->
    USE_THEN "yj" (MP_TAC o CONJUNCT1 o MATCH_MP th)) THEN
  USE_THEN "br" (fun br -> REMOVE_THEN "uw" (fun uw ->
    REWRITE_TAC[br; GSYM uw])) THEN
  DISCH_THEN(LABEL_TAC "gm") THEN
  (* and U x = (U x * w x) / w x *)
  SUBGOAL_THEN
   `hecke_module_bar (k0:B ring) hq (N * q) (hecke_gen q)
      (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) =
    group_mul (jzero k0 hq (N * q))
     (group_mul (jzero k0 hq (N * q))
       (hecke_module_bar k0 hq (N * q) (hecke_gen q) x)
       (IMAGE (frag_extend (frag_of o IMAGE (atkin_lehner_bar k0 hq N q)))
              x))
     (group_inv (jzero k0 hq (N * q))
       (IMAGE (frag_extend (frag_of o IMAGE (atkin_lehner_bar k0 hq N q)))
              x))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  USE_THEN "gmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ginv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The generator of a prime l other than q: the class map of a               *)
(* correspondence between the coverings of the levels N q and N q l.         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GOOD_HECKE_PRIME_GEN = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs /\
        hecke_operators_commute_bar k0 hq (N * q)
        ==> !l x. prime l /\ ~(l = q) /\
                  x0nq_cover_good k k0 hq N q v red sp x
                  ==> x0nq_cover_good k k0 hq N q v red sp
                       (hecke_module_bar k0 hq (N * q) (hecke_gen l) x)`,
  let e9 = REWRITE_RULE[curve_cover_correspondence]
             CURVE_COVER_CORRESPONDENCE_GOOD_CLASS in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "set") (LABEL_TAC "cm")) THEN
  MAP_EVERY X_GEN_TAC
   [`l:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl")
   (CONJUNCTS_THEN2 (LABEL_TAC "lq") (LABEL_TAC "gx"))) THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (fun th -> SMT_TAC
     [th; algebraic_extension; field_extension; ring_monomorphism]);
    ALL_TAC] THEN
  USE_THEN "cov" (fun cov -> USE_THEN "gx" (fun gx ->
    LABEL_TAC "xj" (REWRITE_RULE[GSYM jzero]
     (MATCH_MP (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 cov)
               (REWRITE_RULE[x0nq_cover_good] gx))))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `l:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   JZERO_HECKE_GEN_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0]);
    DISCH_THEN SUBST1_TAC] THEN
  X0NQ_TOWER_CORRESPONDENCE_TAC (fun corr ->
    MP_TAC(REWRITE_RULE[GSYM x0nq_cover_good] (MATCH_MP e9 corr))) THEN
  DISCH_THEN(MP_TAC o SPEC
   `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE CHOSEN INSTANCE.                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If an instance exists and the Hecke operators commute, the generator of   *)
(* every prime q maps the finite part into itself: the setting at the        *)
(* residue field on the cosets of m has the good classes of the chosen       *)
(* instance (MG_IP_PARTS_EXPLICIT), and the generator acts by a group        *)
(* homomorphism.                                                             *)
(* ------------------------------------------------------------------------- *)

let MG_IP_FIN_HECKE_GEN = prove
 (`!(k:A ring) (h:real->A) N p v m.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        ~(p divides N) /\ valuation_lies_over k (v,m) p /\
        (?c d. mg_ip_instance k h N p (v,m) c d) /\
        hecke_operators_commute_bar k h (N * p)
        ==> !q n x. prime q /\ x IN mg_ip_fin k h N p (v,m) n
                    ==> hecke_module_bar k h (N * p) (hecke_gen q) x IN
                        mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "alg" (el 1 c) THEN LABEL_TAC "inst" (el 6 c) THEN
    LABEL_TAC "cm" (el 7 c) THEN
    LABEL_TAC "base" (MATCH_MP MG_IP_SETTING
     (end_itlist CONJ [el 0 c; el 1 c; el 2 c; el 3 c; el 4 c; el 5 c]))) THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (k:A ring) v) m`; `k:A ring`;
    `h:real->A`; `N:num`; `p:num`; `v:A->bool`; `m:A->bool`;
    `ring_coset (subring_generated (k:A ring) v) m`]
   X0NQ_JOIN_SETTING_AT) THEN
  ANTS_TAC THENL
   [FIRST [USE_THEN "base" ACCEPT_TAC;
           USE_THEN "base" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [x0nq_join_setting] th) in
    LABEL_TAC "pt" (el 16 c) THEN LABEL_TAC "cov" (el 17 c)) THEN
  USE_THEN "alg" (fun a -> USE_THEN "inst" (fun b ->
   USE_THEN "pt" (fun c -> USE_THEN "cov" (fun d ->
    MP_TAC(MATCH_MP (mg_ip_inst_first 4 MG_IP_PARTS_EXPLICIT [a; b; c; d])
                    (end_itlist CONJ [a; b; c; d])))))) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 2 (CONJUNCTS th); IN_CURVE_COVER_FIN; GSYM jzero]) THEN
  (* the two lemmas of the setting, instantiated by its arguments (their    *)
  (* types are instantiated)                                                *)
  USE_THEN "set" (fun s -> USE_THEN "cm" (fun c ->
    let args = snd(strip_comb(concl s)) in
    let ap th =
      REWRITE_RULE[x0nq_cover_good] (MP (ISPECL args th) (CONJ s c)) in
    LABEL_TAC "gp" (ap X0NQ_GOOD_HECKE_ATQ_GEN) THEN
    LABEL_TAC "gl" (ap X0NQ_GOOD_HECKE_PRIME_GEN))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * p`]
    MODULE_HECKE_MODULE_BAR) THEN
  USE_THEN "base" (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  DISCH_THEN(LABEL_TAC "md") THEN
  MAP_EVERY X_GEN_TAC
   [`q:num`; `n:num`;
    `x:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`] THEN
  INTRO_TAC "pq xc xn xg" THEN
  SUBGOAL_THEN `hecke_gen q IN ring_carrier hecke_alg` (LABEL_TAC "gq") THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "md" (fun md -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL md)) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "md" (fun md ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_POW md);
                   MATCH_MP MODULE_SMUL_ID md]);
    ASM_CASES_TAC `q:num = p` THENL
     [UNDISCH_THEN `q:num = p` SUBST_ALL_TAC THEN
      USE_THEN "gp" MATCH_MP_TAC THEN USE_THEN "xg" ACCEPT_TAC;
      USE_THEN "gl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* From the generators to the Hecke algebra. Where the Hecke operators do    *)
(* not commute a generator acts trivially, and the trivial class lies in the *)
(* finite part.                                                              *)
(* ------------------------------------------------------------------------- *)

let MG_IP_FIN_HECKE_OF_GENERATORS = prove
 (`!(k:A ring) (h:real->A) N p v m.
        field k /\ (?c d. mg_ip_instance k h N p (v,m) c d) /\
        (hecke_operators_commute_bar k h (N * p)
         ==> !q n x. prime q /\ x IN mg_ip_fin k h N p (v,m) n
                     ==> hecke_module_bar k h (N * p) (hecke_gen q) x IN
                         mg_ip_fin k h N p (v,m) n)
        ==> !n t x. t IN ring_carrier hecke_alg /\
                    x IN mg_ip_fin k h N p (v,m) n
                    ==> hecke_module_bar k h (N * p) t x IN
                        mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk inst gen" THEN
  REPEAT GEN_TAC THEN INTRO_TAC "tt xx" THEN
  USE_THEN "inst" (LABEL_TAC "sub" o SPEC `n:num` o
    MATCH_MP MG_IP_FIN_SUBGROUP_OF_INSTANCE) THEN
  MATCH_MP_TAC HECKE_ALG_SMUL_SUBGROUP_OF_FORALL_GEN THEN
  EXISTS_TAC `jzero (k:A ring) h (N * p)` THEN
  ASM_SIMP_TAC[MODULE_HECKE_MODULE_BAR] THEN
  MAP_EVERY X_GEN_TAC
   [`q:num`;
    `z:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `hecke_operators_commute_bar (k:A ring) h (N * p)` THENL
   [USE_THEN "gen" (fun th ->
      FIRST_ASSUM(fun c -> MATCH_MP_TAC(MP th c))) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `N * p`; `q:num`;
      `z:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`]
     HECKE_MODULE_BAR_HECKE_GEN_OF_NOT_COMMUTE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "sub" (MATCH_MP_TAC o CONJUNCT1 o
        REWRITE_RULE[subgroup_of; SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN USE_THEN "sub" ACCEPT_TAC]);;

let MG_IP_FIN_HECKE = prove
 (`!(k:A ring) (h:real->A) N p v m.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        ~(p divides N) /\ valuation_lies_over k (v,m) p /\
        (?c d. mg_ip_instance k h N p (v,m) c d)
        ==> !n t x. t IN ring_carrier hecke_alg /\
                    x IN mg_ip_fin k h N p (v,m) n
                    ==> hecke_module_bar k h (N * p) t x IN
                        mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MG_IP_FIN_HECKE_OF_GENERATORS THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  MATCH_MP_TAC MG_IP_FIN_HECKE_GEN THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* p ODD: THE STATEMENTS AT EVERY PLACE OVER p.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The finite part is a subgroup, stable under the Hecke algebra and under   *)
(* the decomposition group.                                                  *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P2 = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p
    ==> let jp = jzero k h (N * p)
        and tp = hecke_module_bar k h (N * p)
        and gal = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg)))
        and dp = group_carrier(decomposition_group (rational_field,k) h m)
        and fin = mg_ip_fin k h N p (v,m) in
        (!n. fin n subgroup_of jp) /\
        (!n t x. t IN ring_carrier hecke_alg /\ x IN fin n
                 ==> tp t x IN fin n) /\
        (!n sg x. sg IN dp /\ x IN fin n ==> gal sg x IN fin n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MG_IP_P2_SUBGROUP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MG_IP_FIN_HECKE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MG_IP_INSTANCE_EXISTS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MG_IP_P2_DECOMPOSITION THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For the primes l not dividing N p, T_l - (l + 1) maps the extending part  *)
(* into the finite part.                                                     *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P5 = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    (!l. prime l ==> hecke_inputs_along k h (N * p) l) /\
    hecke_operators_commute_bar k h (N * p)
    ==> !n l x. prime l /\ ~(l divides N * p) /\
                x IN mg_ip_finpart k h N p (v,m) n
                ==> hecke_module_bar k h (N * p)
                     (ring_sub hecke_alg (hecke_gen l)
                        (poly_const integer_ring (&l + &1:int))) x IN
                    mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MG_IP_P5_OF_P2 THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    MATCH_MP_TAC MG_IP_P2_SUBGROUP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MG_IP_FIN_HECKE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MG_IP_INSTANCE_EXISTS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MG_IP_S5_EIS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_hecke_saved_interface;;
type_invention_error := mg_ip_hecke_saved_tie;;
