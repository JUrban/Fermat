(* ========================================================================= *)
(* A subring a of a ring w0 of a field f with a homomorphism res of w0 into  *)
(* a field ig, such that every element of w0 is a fraction of elements of a  *)
(* with a denominator of residue not 0 (a chart algebra of a model inside    *)
(* the valuation ring of a component of its special fibre, res the residue   *)
(* map of that valuation ring). General algebra; no premise.                 *)
(*                                                                           *)
(* CHART_RESIDUE_KERNEL_ELEMENT: if a is noetherian and the kernel of res on *)
(* w0 is pq w0, there is e in a with res e not 0 that carries the kernel of  *)
(* res on a into pq a (the kernel is finitely generated over a; each         *)
(* generator is pq x with x a fraction; e is the product of the              *)
(* denominators).                                                            *)
(* CHART_RESIDUE_FINITE_DENOMINATOR: finitely many residues have a common    *)
(* denominator: e in a with res e not 0 and res(e) u in res(a) for each.     *)
(* CHART_RESIDUE_CONDUCTOR_ELEMENT: if res is onto ig, ig is finite over     *)
(* kf(tb) for a perfect field kf and a transcendental tb, and res(a) holds   *)
(* the constants and tb, there is e in a with res e not 0 such that res(e)   *)
(* carries every function that lies in all places of ig holding tb into      *)
(* res(a) (these functions are the integral closure of kf[tb] in ig, a       *)
(* finite module over kf[tb]: INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL; e is   *)
(* a common denominator of its generators).                                  *)
(* CHART_RESIDUE_MODEL_ELEMENT: one element with both properties, and        *)
(* CHART_RESIDUE_MODEL_MULTIPLE: its multiples in a with residue not 0 keep  *)
(* them.                                                                     *)
(* ========================================================================= *)

let mg_g6_s3_chart_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The files that this file needs, in the order of a fresh load. The two    *)
(* files before the calls of prioritize are those that                      *)
(* FLT/integralfinite.ml needs; the calls give that file an order of        *)
(* the numeral priorities under which the files of the tree that need it    *)
(* read it.                                                                 *)
needs "FLT/mg_lift_bundle5.ml";;
type_invention_error := false;;
needs "FLT/curveplace.ml";;
type_invention_error := false;;
needs "ANT/dedekind_extension.ml";;
type_invention_error := false;;
needs "Algebra/integral.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/integralfinite.ml";;

let mg_g6_s3_chart_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The kernel of the residue map on the chart                                *)
(* ------------------------------------------------------------------------- *)

let CHART_RESIDUE_KERNEL_ELEMENT = prove
 (`!(f:B ring) (ig:D ring) a w0 pq (res:B->D).
        field f /\ a subring_of f /\
        noetherian_ring (subring_generated f a) /\
        w0 subring_of f /\ a SUBSET w0 /\ pq IN ring_carrier f /\
        field ig /\ ring_homomorphism (subring_generated f w0,ig) res /\
        (!z. z IN w0 /\ res z = ring_0 ig
             ==> ?x. x IN w0 /\ z = ring_mul f pq x) /\
        (!x. x IN w0
             ==> ?c s. c IN a /\ s IN a /\ ~(res s = ring_0 ig) /\
                       ring_mul f x s = c)
        ==> ?e. e IN a /\ ~(res e = ring_0 ig) /\
                !t. t IN a /\ res t = ring_0 ig
                    ==> ?s. s IN a /\ ring_mul f e t = ring_mul f pq s`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "KER") (LABEL_TAC "FRAC")) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `w0:B->bool`] SUBRING_CLOSURE_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (f:B ring) w0`; `ig:D ring`;
                 `res:B->D`] RING_HOMOMORPHISM_RULES) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN a ==> x IN w0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `ker = {t:B | t IN a /\ (res:B->D) t = ring_0 ig}` THEN
  SUBGOAL_THEN `!t:B. t IN ker ==> t IN a` ASSUME_TAC THENL
   [EXPAND_TAC "ker" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_submodule (f:B ring) a ker` ASSUME_TAC THENL
   [EXPAND_TAC "ker" THEN
    REWRITE_TAC[ring_submodule; SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN w0 /\ (y:B) IN w0` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
      MAP_EVERY X_GEN_TAC [`c:B`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(c:B) IN w0 /\ (x:B) IN w0` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `ker:B->bool`]
    SUBRING_IDEAL_FINITE_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "GEN")))) THEN
  SUBGOAL_THEN
   `!s1:B->bool.
        FINITE s1
        ==> s1 SUBSET ker
            ==> ?e. e IN a /\ ~((res:B->D) e = ring_0 ig) /\
                    !p. p IN s1
                        ==> ?s. s IN a /\
                                ring_mul f e p = ring_mul f pq s`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `ring_1 f:B` THEN
      ASM_SIMP_TAC[NOT_IN_EMPTY; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:B`; `s1:B->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET; FORALL_IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") (K ALL_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      ASSUME_TAC th THEN REMOVE_THEN "IH" (MP_TAC o C MP th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EP")))) THEN
    UNDISCH_TAC `(p:B) IN ker` THEN EXPAND_TAC "ker" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "KER" (MP_TAC o SPEC `p:B`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    USE_THEN "FRAC" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `s:B`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(e:B) IN w0 /\ (s:B) IN w0` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul f e s:B` THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN CONJ_TAC THENL
     [EXISTS_TAC `ring_mul f e c:B` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; LFT_RING_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `p':B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p':B) IN a` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    REMOVE_THEN "EP" (MP_TAC o SPEC `p':B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s':B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul f s s':B` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; LFT_RING_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s0:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EP")))) THEN
  EXISTS_TAC `e:B` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "GEN" (MP_TAC o SPEC
   `{t:B | t IN ring_carrier f /\
           ?s. s IN a /\ ring_mul f e t = ring_mul f pq s}`) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "ker" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:B` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      REMOVE_THEN "EP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]] THEN
  REWRITE_TAC[ring_submodule; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_0] THEN EXISTS_TAC `ring_0 f:B` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `sx:B` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `sy:B` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `ring_add f sx sy:B` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; LFT_RING_TAC];
    MAP_EVERY X_GEN_TAC [`c:B`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `sx:B` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `ring_mul f c sx:B` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; LFT_RING_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Common denominators of finitely many residues                             *)
(* ------------------------------------------------------------------------- *)

let CHART_RESIDUE_FINITE_DENOMINATOR = prove
 (`!(f:B ring) (ig:D ring) a w0 (res:B->D) s1.
        a subring_of f /\ w0 subring_of f /\ a SUBSET w0 /\
        field ig /\ ring_homomorphism (subring_generated f w0,ig) res /\
        (!x. x IN w0
             ==> ?c s. c IN a /\ s IN a /\ ~(res s = ring_0 ig) /\
                       ring_mul f x s = c) /\
        FINITE s1 /\ s1 SUBSET IMAGE res w0
        ==> ?e. e IN a /\ ~(res e = ring_0 ig) /\
                !u. u IN s1
                    ==> ?b. b IN a /\ res b = ring_mul ig (res e) u`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "FRAC") MP_TAC) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `w0:B->bool`] SUBRING_CLOSURE_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (f:B ring) w0`; `ig:D ring`;
                 `res:B->D`] RING_HOMOMORPHISM_RULES) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN a ==> x IN w0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s1:D->bool`,`s1:D->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_1 f:B` THEN
    ASM_SIMP_TAC[NOT_IN_EMPTY; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:D`; `s1:D->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET; FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[IN_IMAGE]) (fun th ->
    ASSUME_TAC th THEN REMOVE_THEN "IH" (MP_TAC o C MP th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EP")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    ASSUME_TAC)) THEN
  USE_THEN "FRAC" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `s:B`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(e:B) IN w0 /\ (s:B) IN w0 /\ (c:B) IN w0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul f e s:B` THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_mul f e c:B` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_THEN `ring_mul f x s:B = c` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[] THEN LFT_RING_WITH [];
    ALL_TAC] THEN
  X_GEN_TAC `v:D` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(v:D) IN ring_carrier ig` ASSUME_TAC THENL
   [UNDISCH_TAC `s1 SUBSET IMAGE (res:B->D) w0` THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "EP" (MP_TAC o SPEC `v:D`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:B) IN w0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul f s b:B` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN LFT_RING_WITH []);;

(* ------------------------------------------------------------------------- *)
(* The conductor as one element                                              *)
(* ------------------------------------------------------------------------- *)

let CHART_RESIDUE_CONDUCTOR_ELEMENT = prove
 (`!(f:B ring) (ig:D ring) (kf:C ring) a w0 (res:B->D) (hc:C->D) tb.
        a subring_of f /\ w0 subring_of f /\ a SUBSET w0 /\
        field ig /\ ring_homomorphism (subring_generated f w0,ig) res /\
        (!x. x IN w0
             ==> ?c s. c IN a /\ s IN a /\ ~(res s = ring_0 ig) /\
                       ring_mul f x s = c) /\
        IMAGE res w0 = ring_carrier ig /\
        perfect_field kf /\ field_extension (kf,ig) hc /\
        transcendental_over (kf,ig) hc tb /\
        finite_extension
         (subfield_generated ig (tb INSERT IMAGE hc (ring_carrier kf)),ig)
         I /\
        (!c. c IN ring_carrier kf ==> hc c IN IMAGE res a) /\
        tb IN IMAGE res a
        ==> ?e. e IN a /\ ~(res e = ring_0 ig) /\
                !ph. ph IN ring_carrier ig /\
                     (!yp. curve_place (kf,ig) hc yp /\ tb IN yp
                           ==> ph IN yp)
                     ==> ?b. b IN a /\ res b = ring_mul ig (res e) ph`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "FRAC") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `w0:B->bool`] SUBRING_CLOSURE_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (f:B ring) w0`; `ig:D ring`;
                 `res:B->D`] RING_HOMOMORPHISM_RULES) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN a ==> x IN w0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN
   `IMAGE (hc:C->D) (ring_carrier kf) UNION {tb} =
    tb INSERT IMAGE hc (ring_carrier kf)`
   (fun th -> MP_TAC(REWRITE_RULE[th]
     (ISPECL [`kf:C ring`; `ig:D ring`; `hc:C->D`; `tb:D`]
       INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL)))
  THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[FINITE_ALGEBRA_RING_SPAN] THEN
  ABBREV_TAC `gs = tb INSERT IMAGE (hc:C->D) (ring_carrier kf)` THEN
  POP_ASSUM(LABEL_TAC "GSDEF") THEN
  ABBREV_TAC
   `ic = {x:D | integral_element (subring_generated ig gs,ig) I x}` THEN
  POP_ASSUM(LABEL_TAC "ICDEF") THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (ig:D ring) ic) = ic`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    USE_THEN "ICDEF" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b0:D->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!x:D. x IN ic ==> x IN ring_carrier ig` ASSUME_TAC THENL
   [USE_THEN "ICDEF" (SUBST1_TAC o SYM) THEN
    SIMP_TAC[IN_ELIM_THM; integral_element];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `a:B->bool`; `w0:B->bool`;
                 `res:B->D`; `b0:D->bool`]
    CHART_RESIDUE_FINITE_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(b0:D->bool) SUBSET ic` THEN REWRITE_TAC[SUBSET] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EP")))) THEN
  EXISTS_TAC `e:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e:B) IN w0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c0:D. c0 IN ring_carrier (subring_generated ig gs)
           ==> ?d:B. d IN a /\ (res:B->D) d = c0`
  (LABEL_TAC "KT") THENL
   [MP_TAC(ISPECL [`ig:D ring`; `IMAGE (res:B->D) a`; `gs:D->bool`]
      SUBRING_GENERATED_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "GSDEF" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[INSERT_SUBSET] THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
        MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `subring_generated (f:B ring) w0` THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SUBRING_OF_SUBRING_GENERATED THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:D. u IN ic
          ==> ?b:B. b IN a /\ (res:B->D) b = ring_mul ig (res e) u`
  (LABEL_TAC "SPAN") THENL
   [MP_TAC(ISPECL
     [`I:D->D`; `subring_generated (ig:D ring) gs`;
      `subring_generated (ig:D ring) ic`; `b0:D->bool`;
      `{u:D | u IN ring_carrier ig /\
              ?b:B. b IN a /\ (res:B->D) b = ring_mul ig (res e) u}`]
     RING_SPAN_MINIMAL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; I_THM] THEN
    ANTS_TAC THENL
     [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_0] THEN EXISTS_TAC `ring_0 f:B` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:D`; `y:D`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `bx:B` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `bz:B` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `ring_add f bx bz:B` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(bx:B) IN w0 /\ (bz:B) IN w0` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN LFT_RING_WITH [];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`c0:D`; `x:D`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `bx:B` STRIP_ASSUME_TAC))) THEN
      DISCH_THEN(fun th -> REMOVE_THEN "KT" (MP_TAC o C MATCH_MP th)) THEN
      DISCH_THEN(X_CHOOSE_THEN `d:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      SUBGOAL_THEN `(d:B) IN w0 /\ (bx:B) IN w0` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `ring_mul f d bx:B` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN LFT_RING_WITH [];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `u:D` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      REMOVE_THEN "EP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `ph:D` THEN STRIP_TAC THEN
  REMOVE_THEN "SPAN" MATCH_MP_TAC THEN
  USE_THEN "ICDEF" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  USE_THEN "GSDEF" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CURVE_INTEGRAL_ADJOIN_OF_PLACES THEN
  EXISTS_TAC `tb:D` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* One element with both properties, and its multiples                       *)
(* ------------------------------------------------------------------------- *)

let CHART_RESIDUE_MODEL_ELEMENT = prove
 (`!(f:B ring) (ig:D ring) (kf:C ring) a w0 pq (res:B->D) (hc:C->D) tb.
        field f /\ a subring_of f /\
        noetherian_ring (subring_generated f a) /\
        w0 subring_of f /\ a SUBSET w0 /\ pq IN ring_carrier f /\
        field ig /\ ring_homomorphism (subring_generated f w0,ig) res /\
        (!z. z IN w0 /\ res z = ring_0 ig
             ==> ?x. x IN w0 /\ z = ring_mul f pq x) /\
        (!x. x IN w0
             ==> ?c s. c IN a /\ s IN a /\ ~(res s = ring_0 ig) /\
                       ring_mul f x s = c) /\
        IMAGE res w0 = ring_carrier ig /\
        perfect_field kf /\ field_extension (kf,ig) hc /\
        transcendental_over (kf,ig) hc tb /\
        finite_extension
         (subfield_generated ig (tb INSERT IMAGE hc (ring_carrier kf)),ig)
         I /\
        (!c. c IN ring_carrier kf ==> hc c IN IMAGE res a) /\
        tb IN IMAGE res a
        ==> ?e. e IN a /\ ~(res e = ring_0 ig) /\
                (!t. t IN a /\ res t = ring_0 ig
                     ==> ?s. s IN a /\ ring_mul f e t = ring_mul f pq s) /\
                (!ph. ph IN ring_carrier ig /\
                      (!yp. curve_place (kf,ig) hc yp /\ tb IN yp
                            ==> ph IN yp)
                      ==> ?b. b IN a /\ res b = ring_mul ig (res e) ph)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `a:B->bool`; `w0:B->bool`;
                 `pq:B`; `res:B->D`] CHART_RESIDUE_KERNEL_ELEMENT) THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `kf:C ring`; `a:B->bool`;
                 `w0:B->bool`; `res:B->D`; `hc:C->D`; `tb:D`]
    CHART_RESIDUE_CONDUCTOR_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ec:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "CC")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `ek:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "KK")))) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `w0:B->bool`] SUBRING_CLOSURE_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (f:B ring) w0`; `ig:D ring`;
                 `res:B->D`] RING_HOMOMORPHISM_RULES) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN a ==> x IN w0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(ek:B) IN w0 /\ (ec:B) IN w0` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul f ek ec:B` THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:B` THEN STRIP_TAC THEN
    REMOVE_THEN "KK" (MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul f ec s:B` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; LFT_RING_TAC];
    X_GEN_TAC `ph:D` THEN STRIP_TAC THEN
    REMOVE_THEN "CC" (MP_TAC o SPEC `ph:D`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(b:B) IN w0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul f ek b:B` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN LFT_RING_WITH []]);;

let CHART_RESIDUE_MODEL_MULTIPLE = prove
 (`!(f:B ring) (ig:D ring) (kf:C ring) a w0 pq (res:B->D) (hc:C->D) tb
    e d.
        a subring_of f /\ w0 subring_of f /\ a SUBSET w0 /\
        pq IN ring_carrier f /\
        field ig /\ ring_homomorphism (subring_generated f w0,ig) res /\
        d IN a /\ ~(res d = ring_0 ig) /\
        e IN a /\ ~(res e = ring_0 ig) /\
        (!t. t IN a /\ res t = ring_0 ig
             ==> ?s. s IN a /\ ring_mul f e t = ring_mul f pq s) /\
        (!ph. ph IN ring_carrier ig /\
              (!yp. curve_place (kf,ig) hc yp /\ tb IN yp ==> ph IN yp)
              ==> ?b. b IN a /\ res b = ring_mul ig (res e) ph)
        ==> ring_mul f d e IN a /\
            ~(res (ring_mul f d e) = ring_0 ig) /\
            (!t. t IN a /\ res t = ring_0 ig
                 ==> ?s. s IN a /\
                         ring_mul f (ring_mul f d e) t = ring_mul f pq s) /\
            (!ph. ph IN ring_carrier ig /\
                  (!yp. curve_place (kf,ig) hc yp /\ tb IN yp
                        ==> ph IN yp)
                  ==> ?b. b IN a /\
                          res b = ring_mul ig (res (ring_mul f d e)) ph)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "KK") (LABEL_TAC "CC")) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `w0:B->bool`] SUBRING_CLOSURE_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (f:B ring) w0`; `ig:D ring`;
                 `res:B->D`] RING_HOMOMORPHISM_RULES) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN a ==> x IN w0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:B) IN w0 /\ (e:B) IN w0` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:B` THEN STRIP_TAC THEN
    REMOVE_THEN "KK" (MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul f d s:B` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; LFT_RING_TAC];
    X_GEN_TAC `ph:D` THEN STRIP_TAC THEN
    REMOVE_THEN "CC" (MP_TAC o SPEC `ph:D`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(b:B) IN w0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul f d b:B` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN LFT_RING_WITH []]);;

(* Two elements of w0 with product 1 have residues that are not 0 and      *)
(* inverse to each other                                                    *)
let CHART_RESIDUE_UNIT_NONZERO = prove
 (`!(f:B ring) (ig:D ring) w0 (res:B->D) x y.
        w0 subring_of f /\ field ig /\
        ring_homomorphism (subring_generated f w0,ig) res /\
        x IN w0 /\ y IN w0 /\ ring_mul f x y = ring_1 f
        ==> ~(res x = ring_0 ig) /\ ~(res y = ring_0 ig) /\
            ring_mul ig (res x) (res y) = ring_1 ig`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`subring_generated (f:B ring) w0`; `ig:D ring`;
                 `res:B->D`] RING_HOMOMORPHISM_RULES) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(res:B->D) (ring_mul f x y) = ring_mul ig (res x) (res y)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun xy ->
    MP_TAC(REWRITE_RULE[xy] th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN MP_TAC th THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; FIELD_NONTRIVIAL];
    DISCH_TAC THEN MP_TAC th THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; FIELD_NONTRIVIAL];
    ACCEPT_TAC(SYM th)]));;

(* ------------------------------------------------------------------------- *)
(* Two charts a1, a2 with j in a1, w = 1/j in a2: elements e1 of a1 and e2   *)
(* of a2 with the two properties give ea in a1 and eb = w^m ea in a2 with    *)
(* them, ea a multiple of j in a1 and eb a multiple of w in a2               *)
(* ------------------------------------------------------------------------- *)

let CHART_RESIDUE_TWO_CHARTS = prove
 (`!(f:B ring) (ig:D ring) (kf:C ring) a1 a2 w0 pq (res:B->D) (hc:C->D)
    j w tb1 tb2 e1 e2.
        a1 subring_of f /\ a2 subring_of f /\ w0 subring_of f /\
        a1 SUBSET w0 /\ a2 SUBSET w0 /\ pq IN ring_carrier f /\
        field ig /\ ring_homomorphism (subring_generated f w0,ig) res /\
        j IN a1 /\ w IN a2 /\ ring_mul f j w = ring_1 f /\
        (!y. y IN a2 ==> ?k. ring_mul f (ring_pow f j k) y IN a1) /\
        (!y. y IN a1 ==> ?k. ring_mul f (ring_pow f w k) y IN a2) /\
        (e1 IN a1 /\ ~(res e1 = ring_0 ig) /\
         (!t. t IN a1 /\ res t = ring_0 ig
              ==> ?s. s IN a1 /\ ring_mul f e1 t = ring_mul f pq s) /\
         (!ph. ph IN ring_carrier ig /\
               (!yp. curve_place (kf,ig) hc yp /\ tb1 IN yp ==> ph IN yp)
               ==> ?b. b IN a1 /\ res b = ring_mul ig (res e1) ph)) /\
        (e2 IN a2 /\ ~(res e2 = ring_0 ig) /\
         (!t. t IN a2 /\ res t = ring_0 ig
              ==> ?s. s IN a2 /\ ring_mul f e2 t = ring_mul f pq s) /\
         (!ph. ph IN ring_carrier ig /\
               (!yp. curve_place (kf,ig) hc yp /\ tb2 IN yp ==> ph IN yp)
               ==> ?b. b IN a2 /\ res b = ring_mul ig (res e2) ph))
        ==> ?ea eb m.
                ea IN a1 /\ eb IN a2 /\
                eb = ring_mul f (ring_pow f w m) ea /\
                ~(res ea = ring_0 ig) /\
                (?b. b IN a1 /\ ea = ring_mul f j b) /\
                (?b. b IN a2 /\ eb = ring_mul f w b) /\
                (!t. t IN a1 /\ res t = ring_0 ig
                     ==> ?s. s IN a1 /\
                             ring_mul f ea t = ring_mul f pq s) /\
                (!t. t IN a2 /\ res t = ring_0 ig
                     ==> ?s. s IN a2 /\
                             ring_mul f eb t = ring_mul f pq s) /\
                (!ph. ph IN ring_carrier ig /\
                      (!yp. curve_place (kf,ig) hc yp /\ tb1 IN yp
                            ==> ph IN yp)
                      ==> ?b. b IN a1 /\ res b = ring_mul ig (res ea) ph) /\
                (!ph. ph IN ring_carrier ig /\
                      (!yp. curve_place (kf,ig) hc yp /\ tb2 IN yp
                            ==> ph IN yp)
                      ==> ?b. b IN a2 /\ res b = ring_mul ig (res eb) ph)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "J2") (CONJUNCTS_THEN2
   (LABEL_TAC "W1") (CONJUNCTS_THEN2 (LABEL_TAC "P1")
     (LABEL_TAC "P2")))) THEN
  MP_TAC(ISPECL [`f:B ring`; `a1:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `a2:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `w0:B->bool`] SUBRING_CLOSURE_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:B. x IN a1 ==> x IN w0) /\ (!x:B. x IN a2 ==> x IN w0)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  USE_THEN "P1" (fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                           ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  USE_THEN "P2" (fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                           ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  REMOVE_THEN "J2" (MP_TAC o SPEC `e2:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k1:num`) THEN
  REMOVE_THEN "W1" (MP_TAC o SPEC `e1:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k2:num`) THEN
  SUBGOAL_THEN
   `(j:B) IN w0 /\ (w:B) IN w0 /\ (e1:B) IN w0 /\ (e2:B) IN w0 /\
    j IN ring_carrier f /\ w IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f j k1) (ring_pow f w k1):B = ring_1 f /\
    ring_mul f (ring_pow f w k2) (ring_pow f j k2):B = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_mul f w j:B = ring_1 f` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (f:B ring) w0`; `ig:D ring`;
                 `res:B->D`] RING_HOMOMORPHISM_RULES) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow f j k1:B IN w0 /\ ring_pow f w k1:B IN w0 /\
    ring_pow f w k2:B IN w0 /\ ring_pow f j k2:B IN w0 /\
    ring_mul f (ring_pow f j k1) e2:B IN w0 /\
    ring_mul f (ring_pow f w k2) e1:B IN w0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `w0:B->bool`; `res:B->D`;
                 `j:B`; `w:B`] CHART_RESIDUE_UNIT_NONZERO) THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `w0:B->bool`; `res:B->D`;
                 `ring_pow f j k1:B`; `ring_pow f w k1:B`]
    CHART_RESIDUE_UNIT_NONZERO) THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `w0:B->bool`; `res:B->D`;
                 `ring_pow f w k2:B`; `ring_pow f j k2:B`]
    CHART_RESIDUE_UNIT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `ring_mul f j (ring_mul f (ring_pow f j k1) e2):B IN a1 /\
    ~((res:B->D) (ring_mul f j (ring_mul f (ring_pow f j k1) e2)) =
      ring_0 ig) /\
    ring_mul f w (ring_mul f (ring_pow f w k2) e1):B IN a2 /\
    ~((res:B->D) (ring_mul f w (ring_mul f (ring_pow f w k2) e1)) =
      ring_0 ig)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `d1 = ring_mul f j (ring_mul f (ring_pow f j k1) e2):B` THEN
  ABBREV_TAC `d2 = ring_mul f w (ring_mul f (ring_pow f w k2) e1):B` THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `kf:C ring`; `a2:B->bool`;
                 `w0:B->bool`; `pq:B`; `res:B->D`; `hc:C->D`; `tb2:D`;
                 `e2:B`; `d2:B`] CHART_RESIDUE_MODEL_MULTIPLE) THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `kf:C ring`; `a1:B->bool`;
                 `w0:B->bool`; `pq:B`; `res:B->D`; `hc:C->D`; `tb1:D`;
                 `e1:B`; `d1:B`] CHART_RESIDUE_MODEL_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "A1") (LABEL_TAC "C1")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "A2") (LABEL_TAC "C2")))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul f d1 e1:B`; `ring_mul f d2 e2:B`; `k1 + k2 + 2`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_pow f w (k1 + k2 + 2):B =
      ring_mul f (ring_pow f w k1)
                 (ring_mul f (ring_pow f w k2) (ring_pow f w 2))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW_ADD]; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["d1"; "d2"] THEN
    LFT_RING_WITH
     [ASSUME `ring_pow f w (k1 + k2 + 2):B =
              ring_mul f (ring_pow f w k1)
                         (ring_mul f (ring_pow f w k2) (ring_pow f w 2))`;
      ASSUME `ring_mul f (ring_pow f j k1) (ring_pow f w k1):B = ring_1 f`;
      ASSUME `ring_mul f j w:B = ring_1 f`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ring_mul f (ring_mul f (ring_pow f j k1) e2) e1:B` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[]; EXPAND_TAC "d1" THEN LFT_RING_WITH []];
    EXISTS_TAC `ring_mul f (ring_mul f (ring_pow f w k2) e1) e2:B` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[]; EXPAND_TAC "d2" THEN LFT_RING_WITH []]]);;

(* Fractions of the first chart are fractions of the second: multiply        *)
(* numerator and denominator by a power of w                                 *)
let CHART_RESIDUE_FRACTIONS_SWAP = prove
 (`!(f:B ring) (ig:D ring) a1 a2 w0 (res:B->D) j w.
        a1 subring_of f /\ a2 subring_of f /\ w0 subring_of f /\
        a1 SUBSET w0 /\ a2 SUBSET w0 /\
        field ig /\ ring_homomorphism (subring_generated f w0,ig) res /\
        j IN a1 /\ w IN a2 /\ ring_mul f j w = ring_1 f /\
        (!y. y IN a1 ==> ?k. ring_mul f (ring_pow f w k) y IN a2) /\
        (!x. x IN w0
             ==> ?c s. c IN a1 /\ s IN a1 /\ ~(res s = ring_0 ig) /\
                       ring_mul f x s = c)
        ==> !x. x IN w0
                ==> ?c s. c IN a2 /\ s IN a2 /\ ~(res s = ring_0 ig) /\
                          ring_mul f x s = c`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "W1") (LABEL_TAC "FRAC")) THEN
  MP_TAC(ISPECL [`f:B ring`; `a1:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `a2:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `w0:B->bool`] SUBRING_CLOSURE_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (f:B ring) w0`; `ig:D ring`;
                 `res:B->D`] RING_HOMOMORPHISM_RULES) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:B. x IN a1 ==> x IN w0) /\ (!x:B. x IN a2 ==> x IN w0)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REMOVE_THEN "FRAC" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `s1:B`
    STRIP_ASSUME_TAC)) THEN
  USE_THEN "W1" (MP_TAC o SPEC `c1:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `kc:num`) THEN
  REMOVE_THEN "W1" (MP_TAC o SPEC `s1:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `ks:num`) THEN
  SUBGOAL_THEN
   `(j:B) IN w0 /\ (w:B) IN w0 /\ (s1:B) IN w0 /\
    j IN ring_carrier f /\ w IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f w (kc + ks)) (ring_pow f j (kc + ks)):B =
    ring_1 f`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_mul f w j:B = ring_1 f` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow f w (kc + ks):B IN w0 /\ ring_pow f j (kc + ks):B IN w0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `w0:B->bool`; `res:B->D`;
                 `ring_pow f w (kc + ks):B`; `ring_pow f j (kc + ks):B`]
    CHART_RESIDUE_UNIT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul f (ring_pow f w (kc + ks)) c1:B`;
    `ring_mul f (ring_pow f w (kc + ks)) s1:B`] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul f (ring_pow f w (kc + ks)) c1:B =
      ring_mul f (ring_pow f w ks) (ring_mul f (ring_pow f w kc) c1)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_ADD] THEN LFT_RING_WITH []; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul f (ring_pow f w (kc + ks)) s1:B =
      ring_mul f (ring_pow f w kc) (ring_mul f (ring_pow f w ks) s1)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_ADD] THEN LFT_RING_WITH []; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
  UNDISCH_THEN `ring_mul f x s1:B = c1` (fun th -> LFT_RING_WITH [th]));;

(* ------------------------------------------------------------------------- *)
(* The pair of charts of a lift datum: the clauses that are used, and the    *)
(* elements ea, eb for both charts from the facts on the first one           *)
(* ------------------------------------------------------------------------- *)

let LIFT_CHARTS_RESIDUE_FACTS = prove
 (`!r f (h:A->B) pu j w a1 a2 a12.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12)
        ==> field f /\ a1 subring_of f /\ a2 subring_of f /\
            (!c. c IN ring_carrier r ==> h c IN a1) /\
            (!c. c IN ring_carrier r ==> h c IN a2) /\
            j IN a1 /\ w IN a2 /\ ring_mul f j w = ring_1 f /\
            (!y. y IN a2 ==> ?k. ring_mul f (ring_pow f j k) y IN a1) /\
            (!y. y IN a1 ==> ?k. ring_mul f (ring_pow f w k) y IN a2) /\
            noetherian_ring (subring_generated f a1) /\
            noetherian_ring (subring_generated f a2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LIFT_CHARTS_NOETHERIAN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LIFT_CHARTS_NOETHERIAN o
              MATCH_MP LIFT_CHARTS_SYM) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_charts]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let CHART_RESIDUE_MODEL_PAIR = prove
 (`!(f:B ring) (ig:D ring) (kf:C ring) a1 a2 w0 pq (res:B->D) (hc:C->D)
    j w tb.
        field f /\ a1 subring_of f /\ a2 subring_of f /\
        noetherian_ring (subring_generated f a1) /\
        noetherian_ring (subring_generated f a2) /\
        w0 subring_of f /\ a1 SUBSET w0 /\ a2 SUBSET w0 /\
        pq IN ring_carrier f /\
        ring_homomorphism (subring_generated f w0,ig) res /\
        IMAGE res w0 = ring_carrier ig /\
        (!z. z IN w0 /\ res z = ring_0 ig
             ==> ?x. x IN w0 /\ z = ring_mul f pq x) /\
        (!x. x IN w0
             ==> ?c s. c IN a1 /\ s IN a1 /\ ~(res s = ring_0 ig) /\
                       ring_mul f x s = c) /\
        perfect_field kf /\ field_extension (kf,ig) hc /\
        transcendental_over (kf,ig) hc tb /\
        finite_extension
         (subfield_generated ig (tb INSERT IMAGE hc (ring_carrier kf)),ig)
         I /\
        (!c. c IN ring_carrier kf ==> hc c IN IMAGE res a1) /\
        (!c. c IN ring_carrier kf ==> hc c IN IMAGE res a2) /\
        j IN a1 /\ w IN a2 /\ ring_mul f j w = ring_1 f /\ res j = tb /\
        (!y. y IN a2 ==> ?k. ring_mul f (ring_pow f j k) y IN a1) /\
        (!y. y IN a1 ==> ?k. ring_mul f (ring_pow f w k) y IN a2)
        ==> ?ea eb m.
                ea IN a1 /\ eb IN a2 /\
                eb = ring_mul f (ring_pow f w m) ea /\
                ~(res ea = ring_0 ig) /\
                (?b. b IN a1 /\ ea = ring_mul f j b) /\
                (?b. b IN a2 /\ eb = ring_mul f w b) /\
                (!t. t IN a1 /\ res t = ring_0 ig
                     ==> ?s. s IN a1 /\
                             ring_mul f ea t = ring_mul f pq s) /\
                (!t. t IN a2 /\ res t = ring_0 ig
                     ==> ?s. s IN a2 /\
                             ring_mul f eb t = ring_mul f pq s) /\
                (!ph. ph IN ring_carrier ig /\
                      (!yp. curve_place (kf,ig) hc yp /\ tb IN yp
                            ==> ph IN yp)
                      ==> ?b. b IN a1 /\ res b = ring_mul ig (res ea) ph) /\
                (!ph. ph IN ring_carrier ig /\
                      (!yp. curve_place (kf,ig) hc yp /\
                            ring_inv ig tb IN yp
                            ==> ph IN yp)
                      ==> ?b. b IN a2 /\ res b = ring_mul ig (res eb) ph)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "KER") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "FRAC") MP_TAC) THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
   (CONJUNCTS_THEN2 (LABEL_TAC "J2") (LABEL_TAC "W1"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`f:B ring`; `a1:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `a2:B->bool`] SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `w0:B->bool`] SUBRING_CLOSURE_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (f:B ring) w0`; `ig:D ring`;
                 `res:B->D`] RING_HOMOMORPHISM_RULES) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:B. x IN a1 ==> x IN w0) /\ (!x:B. x IN a2 ==> x IN w0)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:B) IN w0 /\ (w:B) IN w0` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `w0:B->bool`; `res:B->D`;
                 `j:B`; `w:B`] CHART_RESIDUE_UNIT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(res:B->D) j IN IMAGE res a1 /\
    ring_inv ig ((res:B->D) j) IN IMAGE res a2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
     [EXISTS_TAC `j:B` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over (kf,ig) (hc:C->D) (ring_inv ig ((res:B->D) j))`
  ASSUME_TAC THENL
   [REWRITE_TAC[transcendental_over; algebraic_over;
                CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    ASM_SIMP_TAC[RING_INV] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
    X_GEN_TAC `p:(1->num)->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`hc:C->D`; `kf:C ring`; `ig:D ring`; `(res:B->D) j`;
                   `p:(1->num)->C`] POLY_EXTEND_INV_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated ig
       (ring_inv ig ((res:B->D) j) INSERT IMAGE (hc:C->D) (ring_carrier kf)),
      ig) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ig:D ring`; `IMAGE (hc:C->D) (ring_carrier kf)`;
                   `(res:B->D) j`] SUBFIELD_GENERATED_INSERT_INV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `a1:B->bool`; `a2:B->bool`;
                 `w0:B->bool`; `res:B->D`; `j:B`; `w:B`]
    CHART_RESIDUE_FRACTIONS_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "FRAC2") THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `kf:C ring`; `a1:B->bool`;
                 `w0:B->bool`; `pq:B`; `res:B->D`; `hc:C->D`;
                 `(res:B->D) j`] CHART_RESIDUE_MODEL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:B` (LABEL_TAC "P1")) THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `kf:C ring`; `a2:B->bool`;
                 `w0:B->bool`; `pq:B`; `res:B->D`; `hc:C->D`;
                 `ring_inv ig ((res:B->D) j)`]
    CHART_RESIDUE_MODEL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:B` (LABEL_TAC "P2")) THEN
  MP_TAC(ISPECL [`f:B ring`; `ig:D ring`; `kf:C ring`; `a1:B->bool`;
                 `a2:B->bool`; `w0:B->bool`; `pq:B`; `res:B->D`;
                 `hc:C->D`; `j:B`; `w:B`; `(res:B->D) j`;
                 `ring_inv ig ((res:B->D) j)`; `e1:B`; `e2:B`]
    CHART_RESIDUE_TWO_CHARTS) THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_g6_s3_chart_saved_interface;;
type_invention_error := mg_g6_s3_chart_saved_tie;;
