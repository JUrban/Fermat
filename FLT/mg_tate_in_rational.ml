(* ========================================================================= *)
(* The Tate module inside the rational Tate module.                          *)
(*                                                                           *)
(* For an abelian group gp and a prime p the Tate module of gp at p (the     *)
(* sequences x with x(n) killed by p^n and p x(n+1) = x(n)) is a subgroup of *)
(* the rational Tate module (the sequences of elements of p-power order with *)
(* p y(n+1) = y(n)), a module over the p-adic numbers:                       *)
(*                                                                           *)
(*   RATIONAL_TATE_MODULE_SMUL_INCLUSION   a p-adic integer acts on the Tate *)
(*     module as its image in the p-adic numbers acts on the rational one;   *)
(*   TATE_MODULE_INCLUSION_HOMOMORPHISM   the inclusion is a homomorphism of *)
(*     modules over the p-adic integers;                                     *)
(*   RATIONAL_TATE_MODULE_BASE_CHANGE   the base change of the Tate module   *)
(*     to the p-adic numbers is the rational Tate module (the map with       *)
(*     1 (x) x |-> x is an isomorphism);                                     *)
(*   TATE_MODULE_BASIS_RATIONAL_TATE_MODULE   a finite basis of the Tate     *)
(*     module over the p-adic integers is a basis of the rational Tate       *)
(*     module over the p-adic numbers.                                       *)
(*                                                                           *)
(* General lemmas, used for the eigenplane of a newform in the Tate module   *)
(* of J_0(N) and for the comparison of that Tate module with the period      *)
(* lattice. No new definitions. Numeral priority: num, pinned after the      *)
(* needs; the interface is restored at the end.                              *)
(* ========================================================================= *)

let mg_tate_in_rational_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_framed_plane.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/tatemodulefree.ml";;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/galrepfrob.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/eigenplanedet.ml";;

let mg_tate_in_rational_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* Type abbreviations for this file only (removed at the end): the p-adic    *)
(* integers, the p-adic numbers, and the elements of the base change to the  *)
(* p-adic numbers of a module of sequences in A over the p-adic integers.    *)

new_type_abbrev("mgd_zp",`:num->int->bool`);;
new_type_abbrev("mgd_qp",`:(num->int->bool)#(num->int->bool)->bool`);;
new_type_abbrev("mgd_qt",
 `:(((num->int->bool)#(num->int->bool)->bool)#(num->A)->num->int->bool)->
   bool`);;

(* ------------------------------------------------------------------------- *)
(* 1. The Tate module inside the rational Tate module.                       *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_SMUL_INCLUSION = prove
 (`!(gp:A group) p a x.
        prime p /\ abelian_group gp /\
        a IN ring_carrier(padic_integer_ring p) /\
        x IN group_carrier(tate_module gp p)
        ==> SND(rational_tate_module gp p) (padic_integer_inclusion p a) x =
            tate_module_smul gp p a x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`; `x:num->A`]
    TATE_MODULE_IN_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM o
    MATCH_MP PADIC_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `padic_integer_inclusion p a IN ring_carrier(padic_number_field p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gp:A group`; `p:num`; `padic_integer_inclusion p a`; `x:num->A`; `0`;
    `a:num->int->bool`; `0`] RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[EXP; RING_OF_NUM_1; GROUP_POW_ID; RING_MUL_RID];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[tate_module_smul; ADD_CLAUSES]]);;

let TATE_MODULE_INCLUSION_HOMOMORPHISM = prove
 (`!(gp:A group) p.
        prime p /\ abelian_group gp
        ==> module_homomorphism (padic_integer_ring p)
             ((tate_module gp p,tate_module_smul gp p),
              (FST(rational_tate_module gp p),
               \a. SND(rational_tate_module gp p)
                     (padic_integer_inclusion p a)))
             (\x. x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; TATE_MODULE_MUL_ID;
              RATIONAL_TATE_MODULE_MUL_ID] THEN
  ASM_SIMP_TAC[TATE_MODULE_IN_RATIONAL_TATE_MODULE;
               RATIONAL_TATE_MODULE_SMUL_INCLUSION]);;

(* The base change of the Tate module to the p-adic numbers is the rational *)
(* Tate module: the map kp with kp (1 (x) x) = x is an isomorphism.         *)

let RATIONAL_TATE_MODULE_BASE_CHANGE = prove
 (`!(gp:A group) p.
     prime p /\ abelian_group gp
     ==> ?kp. module_isomorphism (padic_number_field p)
               (base_change_module
                 (padic_integer_ring p,padic_number_field p)
                 (padic_integer_inclusion p)
                 (tate_module gp p,tate_module_smul gp p),
                rational_tate_module gp p) kp /\
              !x. x IN group_carrier(tate_module gp p)
                  ==> kp (module_tensor (padic_integer_ring p)
                           (algebra_module
                             (padic_integer_ring p,padic_number_field p)
                             (padic_integer_inclusion p),
                            (tate_module gp p,tate_module_smul gp p))
                           (ring_1(padic_number_field p)) x) = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pr") (LABEL_TAC "ab")) THEN
  USE_THEN "pr" (LABEL_TAC "fof" o MATCH_MP PADIC_NUMBER_FIELD) THEN
  USE_THEN "fof" (fun th ->
    let cj = MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th in
    LABEL_TAC "fq" (CONJUNCT1(CONJUNCT2 cj)) THEN
    LABEL_TAC "im" (CONJUNCT1(CONJUNCT2(CONJUNCT2 cj))) THEN
    LABEL_TAC "ih" (CONJUNCT2(CONJUNCT2(CONJUNCT2 cj)))) THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`] MODULE_PADIC_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mt") THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`] MODULE_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mv") THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`]
    TATE_MODULE_INCLUSION_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inch") THEN
  SUBGOAL_THEN
   `group_id (FST(rational_tate_module (gp:A group) p)) =
    group_id (tate_module gp p)`
  (LABEL_TAC "idvt") THENL
   [REWRITE_TAC[RATIONAL_TATE_MODULE_MUL_ID; TATE_MODULE_MUL_ID];
    ALL_TAC] THEN
  X_CHOOSE_THEN `vg:(num->A)group`
   (X_CHOOSE_THEN `vs:mgd_qp->(num->A)->num->A` (LABEL_TAC "veq"))
   (ISPEC `rational_tate_module (gp:A group) p` PAIR_SURJECTIVE) THEN
  REMOVE_THEN "veq" (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th; FST; SND]) THEN
    REWRITE_TAC[th; FST; SND] THEN LABEL_TAC "veq" th) THEN
  X_CHOOSE_THEN `yg:mgd_qt group`
   (X_CHOOSE_THEN `ys:mgd_qp->mgd_qt->mgd_qt` (LABEL_TAC "yeq"))
   (ISPEC `base_change_module (padic_integer_ring p,padic_number_field p)
            (padic_integer_inclusion p)
            (tate_module (gp:A group) p,tate_module_smul gp p)`
          PAIR_SURJECTIVE) THEN
  REMOVE_THEN "yeq" (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th; FST; SND]) THEN
    REWRITE_TAC[th; FST; SND] THEN LABEL_TAC "yeq" th) THEN
  ABBREV_TAC
   `io = module_tensor (padic_integer_ring p)
          (algebra_module (padic_integer_ring p,padic_number_field p)
            (padic_integer_inclusion p),
           (tate_module (gp:A group) p,tate_module_smul gp p))
          (ring_1(padic_number_field p))` THEN
  SUBGOAL_THEN
   `module (padic_number_field p) (yg:mgd_qt group,ys:mgd_qp->mgd_qt->mgd_qt)`
  (LABEL_TAC "my") THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `padic_number_field p`;
      `padic_integer_inclusion p`;
      `(tate_module (gp:A group) p,tate_module_smul gp p)`]
     MODULE_BASE_CHANGE_MODULE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_number_field p`;
    `padic_integer_inclusion p`;
    `(tate_module (gp:A group) p,tate_module_smul gp p)`]
   MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[module_homomorphism]) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ioin")
   (CONJUNCTS_THEN2 (LABEL_TAC "ioz") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_number_field p`;
    `padic_integer_inclusion p`; `tate_module (gp:A group) p`;
    `tate_module_smul (gp:A group) p`; `vg:(num->A)group`;
    `vs:mgd_qp->(num->A)->num->A`; `\x:num->A. x`]
   BASE_CHANGE_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kp:mgd_qt->num->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "kh") (CONJUNCTS_THEN2 (LABEL_TAC "kt")
     (K ALL_TAC)))) THEN
  EXISTS_TAC `kp:mgd_qt->num->A` THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "kt" ACCEPT_TAC] THEN
  USE_THEN "kh" (fun th ->
    let cj = REWRITE_RULE[module_homomorphism] th in
    LABEL_TAC "kg" (CONJUNCT1 cj) THEN LABEL_TAC "ks" (CONJUNCT2 cj)) THEN
  USE_THEN "kg" (LABEL_TAC "kin" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  (* kp is injective: clear the denominator of an element of the kernel. *)
  SUBGOAL_THEN `group_monomorphism (yg,vg) (kp:mgd_qt->num->A)`
  (LABEL_TAC "kmono") THENL
   [REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
    CONJ_TAC THENL [USE_THEN "kg" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `z:mgd_qt` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zin") (LABEL_TAC "kz")) THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `padic_number_field p`;
      `padic_integer_inclusion p`; `tate_module (gp:A group) p`;
      `tate_module_smul (gp:A group) p`; `z:mgd_qt`]
     BASE_CHANGE_MODULE_CLEAR_DENOMINATORS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:mgd_zp` (X_CHOOSE_THEN `x:num->A`
     (DESTRUCT_TAC "din dnz xin deq"))) THEN
    SUBGOAL_THEN
     `padic_integer_inclusion p d IN ring_carrier(padic_number_field p)`
    (LABEL_TAC "idin") THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `x:num->A = group_id vg` (LABEL_TAC "xz") THENL
     [MG_INST_THEN "kt" [`x:num->A`] ["xin"]
       (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
      USE_THEN "deq" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MG_INST_THEN "ks" [`padic_integer_inclusion p d`; `z:mgd_qt`]
       ["idin"; "zin"] (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "kz" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "mv" (fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID th)) THEN
      USE_THEN "idin" ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`padic_number_field p`;
      `(yg:mgd_qt group,ys:mgd_qp->mgd_qt->mgd_qt)`;
      `padic_integer_inclusion p d`; `z:mgd_qt`]
     MODULE_SMUL_UNIT_EQ_ID) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "fq" (fun th -> REWRITE_TAC[MATCH_MP FIELD_UNIT th]) THEN
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `padic_number_field p`;
        `padic_integer_inclusion p`; `d:mgd_zp`]
       RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "deq" SUBST1_TAC THEN USE_THEN "xz" SUBST1_TAC THEN
      USE_THEN "idvt" SUBST1_TAC THEN USE_THEN "ioz" ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[module_isomorphism; GROUP_ISOMORPHISM] THEN
  USE_THEN "kh" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "kg" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "kmono" (ACCEPT_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_monomorphism])] THEN
  (* kp is onto: a power of p brings an element into the Tate module. *)
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "kin" ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:num->A` THEN
  DISCH_THEN(LABEL_TAC "yin") THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`; `y:num->A`]
    IN_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (LABEL_TAC "kk") o CONJUNCT2) THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`; `y:num->A`; `k:num`]
    RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ABBREV_TAC
   `x = \n:num. group_pow (gp:A group) ((y:num->A) n) (p EXP k)` THEN
  ABBREV_TAC `s = ring_of_num (padic_number_field p) (p EXP k)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "sy")) THEN
  SUBGOAL_THEN `(s:mgd_qp) IN ring_carrier(padic_number_field p)`
  (LABEL_TAC "sin") THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(s = ring_0 (padic_number_field p))`
  (LABEL_TAC "snz") THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `ring_1 (padic_number_field p)`; `k:num`]
      PADIC_NUMBER_FIELD_MUL_PRIME_POWER_EQ_0) THEN
    USE_THEN "ih" (fun ih -> USE_THEN "fq" (fun fq ->
      ASM_SIMP_TAC[RING_1; RING_0; RING_MUL_RZERO;
                   MATCH_MP RING_HOMOMORPHISM_0 ih;
                   MATCH_MP FIELD_NONTRIVIAL fq]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (padic_number_field p) s IN ring_carrier(padic_number_field p)`
  (LABEL_TAC "sinv") THENL
   [MATCH_MP_TAC RING_INV THEN USE_THEN "sin" ACCEPT_TAC; ALL_TAC] THEN
  MG_INST_THEN "ioin" [`x:num->A`] ["xin"] (LABEL_TAC "ioxin") THEN
  EXISTS_TAC
   `(ys:mgd_qp->mgd_qt->mgd_qt) (ring_inv (padic_number_field p) s)
      ((io:(num->A)->mgd_qt) x)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "my" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[]] THEN
  MG_INST_THEN "ks"
   [`ring_inv (padic_number_field p) s`; `(io:(num->A)->mgd_qt) x`]
   ["sinv"; "ioxin"] (fun th -> REWRITE_TAC[th]) THEN
  MG_INST_THEN "kt" [`x:num->A`] ["xin"] (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "sy" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "mv" (fun th -> MG_LSIMP_TAC ["sin"; "sinv"; "yin"; "fq"; "snz"]
   [GSYM(MATCH_MP MODULE_MUL_SMUL th); MATCH_MP MODULE_1_SMUL th;
    FIELD_MUL_LINV]));;

(* A finite basis of the Tate module over the p-adic integers is a basis of *)
(* the rational Tate module over the p-adic numbers.                        *)

let TATE_MODULE_BASIS_RATIONAL_TATE_MODULE = prove
 (`!(gp:A group) p (bs:(num->A)->bool).
        prime p /\ abelian_group gp /\ FINITE bs /\
        module_basis (padic_integer_ring p)
          (tate_module gp p,tate_module_smul gp p) bs
        ==> module_basis (padic_number_field p)
              (rational_tate_module gp p) bs`,
  REPEAT GEN_TAC THEN INTRO_TAC "pr ab fin bas" THEN
  USE_THEN "pr" (fun th -> LABEL_TAC "ih"
   (CONJUNCT2(CONJUNCT2(CONJUNCT2
     (MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM
       (MATCH_MP PADIC_NUMBER_FIELD th)))))) THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`] MODULE_PADIC_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mt") THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`] MODULE_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mv") THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`]
    RATIONAL_TATE_MODULE_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kp:mgd_qt->num->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "kiso") (LABEL_TAC "kt"))) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_number_field p`;
    `padic_integer_inclusion p`;
    `(tate_module (gp:A group) p,tate_module_smul gp p)`;
    `bs:(num->A)->bool`] MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "bb" o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_number_field p`;
    `padic_integer_inclusion p`;
    `(tate_module (gp:A group) p,tate_module_smul gp p)`]
   MODULE_BASE_CHANGE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "my")] THEN
  USE_THEN "my" (fun t1 -> USE_THEN "mv" (fun t2 ->
    USE_THEN "kiso" (fun t3 -> USE_THEN "bb" (fun t4 ->
      MP_TAC(MATCH_MP MODULE_BASIS_ISOMORPHIC_IMAGE_GEN
              (CONJ t1 (CONJ t2 (CONJ t3 t4)))))))) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN s ==> (f:A->A) x = x) ==> IMAGE f s = s`) THEN
  X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  USE_THEN "kt" MATCH_MP_TAC THEN
  USE_THEN "bas" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

do_list remove_type_abbrev ["mgd_zp"; "mgd_qp"; "mgd_qt"];;
the_interface := mg_tate_in_rational_saved_interface;;
type_invention_error := mg_tate_in_rational_saved_tie;;
