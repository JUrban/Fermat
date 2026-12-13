(* ========================================================================= *)
(* The finite layers of the local field inside an algebraic closure of Q:    *)
(* Hilbert's theorem 90 for the characters of the layer groups.              *)
(*                                                                           *)
(* In the setting of FLT/mg_loc_defs.ml let chi be a homomorphism from       *)
(* the group G_f to the p-th roots of 1 of k whose kernel is open in G_f     *)
(* (krull_open_in: it contains the elements of G_f that fix a finite subset  *)
(* of k pointwise). Then chi(t) = t(b) / b for a nonzero b in k              *)
(* (LOCAL_LAYER_HILBERT_90): the p-th roots of 1 are fixed by G_f, so chi is *)
(* a 1-cocycle; it factors through the restriction of G_f to a finite        *)
(* Galois subfield e of k that contains the finite set and the p-th roots of *)
(* 1, the restricted group is the Galois group of e over its fixed field,    *)
(* and HILBERT_90 (Library/galois.ml) applies there.                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

needs "FLT/mg_loc_field.ml";;

let mg_loc_hilbert90_saved_interface = !the_interface;;
let mg_loc_hilbert90_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A homomorphism chi on G_f that is trivial on the elements fixing a set e  *)
(* pointwise takes the same value on elements that agree on e.               *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_CHARACTER_AGREE = prove
 (`!(k:A ring) m p f (chi:(A->A)->A) e.
        (!t. t IN group_carrier(local_layer_group k m p f)
             ==> chi t IN ring_carrier k) /\
        (!s t. s IN group_carrier(local_layer_group k m p f) /\
               t IN group_carrier(local_layer_group k m p f)
               ==> chi(s o t) = ring_mul k (chi s) (chi t)) /\
        (!t. t IN group_carrier(local_layer_group k m p f) /\
             (!x. x IN e ==> t x = x)
             ==> chi t = ring_1 k)
        ==> !t t'. t IN group_carrier(local_layer_group k m p f) /\
                   t' IN group_carrier(local_layer_group k m p f) /\
                   (!x. x IN e ==> t x = t' x)
                   ==> chi t = chi t'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`t:A->A`; `t':A->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `inverse (t:A->A) o (t':A->A) IN
    group_carrier(local_layer_group k m p f)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`local_layer_group (k:A ring) m p f`;
                   `group_inv (local_layer_group (k:A ring) m p f) t`;
                   `t':A->A`] GROUP_MUL) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN REWRITE_TAC[LOCAL_LAYER_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. inverse (t:A->A) (t y) = y` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`local_layer_group (k:A ring) m p f`; `t:A->A`]
      GROUP_MUL_LINV) THEN
    ASM_REWRITE_TAC[LOCAL_LAYER_GROUP; FUN_EQ_THM; o_THM; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->A) o (inverse t o (t':A->A)) = t'`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th])
  THENL
   [MP_TAC(ISPECL [`local_layer_group (k:A ring) m p f`; `t:A->A`;
                   `group_inv (local_layer_group (k:A ring) m p f) t`;
                   `t':A->A`] GROUP_MUL_ASSOC) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID] THEN
    REWRITE_TAC[LOCAL_LAYER_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(chi:(A->A)->A) (inverse (t:A->A) o (t':A->A)) = ring_1 k`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    UNDISCH_TAC `!x:A. x IN e ==> (t:A->A) x = t' x` THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The restriction of G_f to a finite Galois subfield e of k: a subgroup of  *)
(* the Galois group of e, the restriction map being compatible with the      *)
(* composition.                                                              *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_GROUP_RESTRICTION = prove
 (`!(k:A ring) v m p f e.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> IMAGE (\t x. if x IN e then t x else x)
                  (group_carrier(local_layer_group k m p f))
            subgroup_of
            galois_group(subfield_generated k {},subfield_generated k e) I /\
            (!t x. t IN group_carrier(local_layer_group k m p f) /\ x IN e
                   ==> t x IN e) /\
            (!s t. s IN group_carrier(local_layer_group k m p f) /\
                   t IN group_carrier(local_layer_group k m p f)
                   ==> (\x. if x IN e then (s o t) x else x) =
                       (\x. if x IN e then s x else x) o
                       (\x. if x IN e then t x else x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM)) THEN
  SUBGOAL_THEN
   `group_carrier(local_layer_group (k:A ring) m p f) subgroup_of
    galois_group(subfield_generated k {},k) I`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; CONJUNCT2 GALOIS_GROUP; SUBSET] THEN
    MP_TAC(ISPEC `local_layer_group (k:A ring) m p f` GROUP_ID) THEN
    MP_TAC(ISPEC `local_layer_group (k:A ring) m p f` GROUP_INV) THEN
    MP_TAC(ISPEC `local_layer_group (k:A ring) m p f` GROUP_MUL) THEN
    REWRITE_TAC[LOCAL_LAYER_GROUP] THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A->A` THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                   `t:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x:A. t IN group_carrier(local_layer_group k m p f) /\ x IN e
            ==> t x IN e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (t:A->A) e = e` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN e` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert's theorem 90 for a character of G_f with open kernel.             *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_HILBERT_90 = prove
 (`!(k:A ring) v m p f (chi:(A->A)->A).
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\
        (!t. t IN group_carrier(local_layer_group k m p f)
             ==> chi t IN ring_carrier k /\
                 ring_pow k (chi t) p = ring_1 k) /\
        (!s t. s IN group_carrier(local_layer_group k m p f) /\
               t IN group_carrier(local_layer_group k m p f)
               ==> chi(s o t) = ring_mul k (chi s) (chi t)) /\
        krull_open_in k (group_carrier(local_layer_group k m p f))
          {t | t IN group_carrier(local_layer_group k m p f) /\
               chi t = ring_1 k}
        ==> ?b. b IN ring_carrier k /\ ~(b = ring_0 k) /\
                !t. t IN group_carrier(local_layer_group k m p f)
                    ==> chi t = ring_div k (t b) b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[krull_open_in] THEN STRIP_TAC THEN
  LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `(z:A) INSERT s`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `e:A->bool`] LOCAL_LAYER_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "in_e") (LABEL_TAC "res_o"))) THEN
  (* the values of chi lie in e, are not 0, and are fixed by G_f *)
  SUBGOAL_THEN
   `!t:A->A. t IN group_carrier(local_layer_group k m p f)
             ==> chi t IN e /\ ~(chi t = ring_0 k) /\
                 !u. u IN group_carrier(local_layer_group k m p f)
                     ==> u (chi t) = chi t`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!t:A->A. t IN group_carrier (local_layer_group k m p f)
               ==> chi t IN ring_carrier k /\
                   ring_pow k (chi t) p = ring_1 k` THEN
    DISCH_THEN(MP_TAC o SPEC `t:A->A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
        ROOTS_OF_UNITY_RING_ORDER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
      DISCH_THEN(MP_TAC o SPEC `(chi:(A->A)->A) t`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (SUBST1_TAC o CONJUNCT1)) THEN
      MATCH_MP_TAC IN_SUBRING_POW THEN
      ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
      DISCH_TAC THEN
      UNDISCH_TAC `ring_pow k ((chi:(A->A)->A) t) p = ring_1 k` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      X_GEN_TAC `u:A->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                     `u:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* chi is trivial on the elements that fix e, so it factors through the   *)
  (* restriction to e                                                       *)
  SUBGOAL_THEN
   `!t:A->A. t IN group_carrier(local_layer_group k m p f) /\
             (!x. x IN e ==> t x = x)
             ==> chi t = ring_1 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:A->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:A->A` o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(s:A->bool) SUBSET e` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `p:num`; `f:num`;
                 `chi:(A->A)->A`; `e:A->bool`]
    LOCAL_LAYER_CHARACTER_AGREE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\t:A->A. t IN group_carrier(local_layer_group (k:A ring) m p f)`;
    `chi:(A->A)->A`; `\(t:A->A) (x:A). if x IN e then t x else x`]
   FUNCTION_FACTORS_LEFT_GEN) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:A->A`; `t':A->A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `c:(A->A)->A` (LABEL_TAC "c"))] THEN
  (* the restricted group is the Galois group of e over its fixed field *)
  ABBREV_TAC
   `hh = IMAGE (\(t:A->A) (x:A). if x IN e then t x else x)
               (group_carrier(local_layer_group (k:A ring) m p f))` THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `subfield_generated (k:A ring) e`; `hh:(A->A)->bool`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (k:A ring) {}`;
    `subfield_generated (k:A ring) e`;
    `fixed_field (subfield_generated (k:A ring) e) (hh:(A->A)->bool)`]
   FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`I:A->A`;
    `subfield_generated (subfield_generated (k:A ring) e)
       (fixed_field (subfield_generated k e) (hh:(A->A)->bool))`;
    `subfield_generated (k:A ring) e`; `c:(A->A)->A`] HILBERT_90) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  UNDISCH_THEN
   `IMAGE (\(t:A->A) (x:A). if x IN e then t x else x)
          (group_carrier(local_layer_group (k:A ring) m p f)) = hh`
   (SUBST_ALL_TAC o SYM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_IMAGE_2] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
      USE_THEN "c" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
       `(t:A->A) IN group_carrier (local_layer_group k m p f)`))]) THEN
      USE_THEN "val" (fun th -> MP_TAC(MATCH_MP th (ASSUME
       `(t:A->A) IN group_carrier (local_layer_group k m p f)`))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:A->A`; `t':A->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(t:A->A) o (t':A->A) IN group_carrier(local_layer_group k m p f)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`local_layer_group (k:A ring) m p f`; `t:A->A`;
                     `t':A->A`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[LOCAL_LAYER_GROUP];
      ALL_TAC] THEN
    USE_THEN "res_o" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
     (ASSUME `(t:A->A) IN group_carrier (local_layer_group k m p f)`)
     (ASSUME `(t':A->A) IN group_carrier (local_layer_group k m p f)`)))])
    THEN
    USE_THEN "c" (fun th -> REWRITE_TAC(map (fun tm ->
       GSYM(MATCH_MP th (ASSUME tm)))
     [`(t:A->A) IN group_carrier (local_layer_group k m p f)`;
      `(t':A->A) IN group_carrier (local_layer_group k m p f)`;
      `(t:A->A) o (t':A->A) IN
       group_carrier (local_layer_group k m p f)`])) THEN
    USE_THEN "val" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `(t':A->A) IN group_carrier (local_layer_group k m p f)`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `t:A->A` o CONJUNCT2)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] SUBFIELD_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `\x:A. if x IN e then (t:A->A) x else x`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `t:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "c" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
   `(t:A->A) IN group_carrier (local_layer_group k m p f)`))]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ring_div; CONJUNCT2 SUBFIELD_GENERATED] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_loc_hilbert90_saved_interface;;
type_invention_error := mg_loc_hilbert90_saved_tie;;
