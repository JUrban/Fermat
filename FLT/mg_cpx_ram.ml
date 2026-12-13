(* ========================================================================= *)
(* The ramification of j on the q-expansion function field of a group G      *)
(* that contains Gamma_1(M): at every place of the field over an             *)
(* algebraically closed field of constants of characteristic 0 the order of  *)
(* j is at most 3, of j - 1728 at most 2 and of j - a at most 1 for the      *)
(* other constants a.                                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

let mg_cpx_ram_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cpx_places.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_heckeintegral.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_wptorspkg.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/mf_frickeorbit.ml";;
needs "FLT/mf_levelfracstable.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mg_cpx_forms.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_gammah.ml";;
needs "FLT/mf_g0ptrace.ml";;
needs "FLT/jonefinite_alg.ml";;
needs "FLT/jonefinite.ml";;
needs "FLT/ratfuncreduction.ml";;
needs "FLT/ratfuncordinfty.ml";;
needs "FLT/curvebcreduction.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "100/green.ml";;
needs "FLT/curvepathintegral.ml";;
needs "FLT/curveperiods.ml";;
needs "FLT/fieldcomplexembed.ml";;
needs "FLT/tensorfield.ml";;
needs "FLT/curvecfext.ml";;
needs "FLT/curvecfdescent.ml";;
needs "FLT/curvebcprincipal.ml";;
needs "FLT/curveconstext.ml";;
needs "FLT/curveconstaut.ml";;
needs "FLT/curvefrobdivisor.ml";;
needs "FLT/curvebctorsion.ml";;
needs "FLT/curvebcembed.ml";;
needs "FLT/curvebcderiv.ml";;
needs "FLT/curvebctorsiongen.ml";;
needs "FLT/integralfinite.ml";;
needs "FLT/curveintmodel.ml";;
needs "FLT/curveprolong.ml";;
needs "FLT/curveprolongord.ml";;
needs "FLT/curvereduction.ml";;
needs "FLT/curvebcdivisible.ml";;
needs "FLT/curveabelthm.ml";;
needs "FLT/curvetaterank.ml";;
needs "FLT/jonetorsion.ml";;
needs "FLT/jonehecke_opcomm.ml";;

let mg_cpx_ram_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A curve l over k, finite over k(y), embedded by emb in a field kn that is *)
(* Galois over kc(t), t the image of y. The compositum of kc and the image   *)
(* of l is a function field over kc to which the places of l extend with the *)
(* same orders (CURVE_FIELD_EMBEDDING_COMPOSITUM); every embedding of it     *)
(* over kc(t) is algebraic (CURVE_EMBEDDING_OVER_GENERATORS); so at a zero   *)
(* of y - j0 on l the order is at most the order of t - j0 at a place of kn  *)
(* over t = j0 (CURVE_ZERO_ORDER_LE_OF_GALOIS_EMBEDDING, with the Galois     *)
(* cover theorem CURVE_GALOIS_COVER_PLACES of FLT/curvegaloiscover.ml).      *)
(* ------------------------------------------------------------------------- *)

let mg_cpx_expand (lab:string) : tactic = USE_THEN lab (SUBST1_TAC o SYM);;

let CURVE_EMBEDDING_OVER_GENERATORS = prove
 (`!(kc:C ring) (kf:D ring) (kn:D ring) (hl:C->D) t l0 em.
        field kf /\ field kn /\ field_extension (kf,kn) I /\
        subfield_generated kf (t INSERT IMAGE hl (ring_carrier kc)) = l0 /\
        finite_extension (l0,kf) I /\ finite_extension (l0,kn) I /\
        ring_homomorphism (kf,kn) em /\
        (!c. c IN ring_carrier kc ==> em (hl c) = hl c) /\ em t = t
        ==> (!x. x IN ring_carrier l0 ==> em x = x) /\
            algebraic_extension (kf,kn) em`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`em:D->D`; `I:D->D`; `kf:D ring`; `kn:D ring`;
      `(t:D) INSERT IMAGE (hl:C->D) (ring_carrier kc)`]
     RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; I_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `field_extension (l0:D ring,kf:D ring) I /\
    field_extension (kf:D ring,kn:D ring) em`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `finite_extension (l0:D ring,kf:D ring) I` THEN
      SIMP_TAC[finite_extension];
      ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:D->D`; `em:D->D`; `l0:D ring`; `kf:D ring`; `kn:D ring`]
   ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_EXTENSION_EQ THEN EXISTS_TAC `I:D->D` THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; o_THM; I_THM];
    SIMP_TAC[]]);;

let CURVE_FIELD_EMBEDDING_COMPOSITUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) y (kc:C ring) (kn:D ring) (hl:C->D)
    (i:A->C) (emb:B->D) t l0 kf.
     algebraically_closed_field k /\ field_extension (k,l) h /\
     curve_over (k,l) h /\ transcendental_over (k,l) h y /\
     finite_extension
      (subfield_generated l (y INSERT IMAGE h (ring_carrier k)),l) I /\
     field_extension (kc,kn) hl /\
     field_extension (k,kc) i /\ ring_homomorphism (l,kn) emb /\
     (!c. c IN ring_carrier k ==> emb (h c) = hl (i c)) /\ emb y = t /\
     transcendental_over (kc,kn) hl t /\
     finite_extension
      (subfield_generated kn (t INSERT IMAGE hl (ring_carrier kc)),kn) I /\
     subfield_generated kn (t INSERT IMAGE hl (ring_carrier kc)) = l0 /\
     subfield_generated kn
      (IMAGE hl (ring_carrier kc) UNION IMAGE emb (ring_carrier l)) = kf
     ==> field kf /\ field_extension (kf,kn) I /\
         field_extension (kc,kf) hl /\ field_extension (l,kf) emb /\
         transcendental_over (kc,kf) hl t /\
         finite_extension (l0,kf) I /\
         subfield_generated kf (t INSERT IMAGE hl (ring_carrier kc)) = l0 /\
         ring_carrier kf subfield_of kn /\
         ring_carrier l0 SUBSET ring_carrier kf /\
         subfield_generated kn (ring_carrier kf) = kf /\
         t IN ring_carrier kf /\
         (!v. curve_place (k,l) h v
              ==> ?w. curve_place (kc,kf) hl w /\
                      {u | u IN ring_carrier l /\ emb u IN w} = v /\
                      !u. u IN ring_carrier l
                          ==> curve_ord kf w (emb u) = curve_ord l v u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["ack"; "fekl"; "cur"; "try"; "finy"; "fekc"; "fei"; "hemb";
         "comp"; "embt"; "trt"; "fint"; "dl0"; "dfe"]
        (CONJUNCTS th))) THEN
  REMOVE_THEN "fint" (fun fth -> USE_THEN "dl0" (fun th ->
    LABEL_TAC "fint" (PURE_ONCE_REWRITE_RULE[th] fth))) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (kc:C ring) /\
    field (kn:D ring) /\ (y:B) IN ring_carrier l /\
    (t:D) IN ring_carrier kn /\ ring_homomorphism (kc,kn) (hl:C->D)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fekl" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [field_extension]) THEN
    USE_THEN "fekc" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [field_extension]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "try" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      USE_THEN "trt" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `sgen = IMAGE (hl:C->D) (ring_carrier kc) UNION
           IMAGE (emb:B->D) (ring_carrier l)` THEN
  POP_ASSUM(LABEL_TAC "dss") THEN
  SUBGOAL_THEN `(sgen:D->bool) SUBSET ring_carrier kn` ASSUME_TAC THENL
   [mg_cpx_expand "dss" THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `kc:C ring`; EXISTS_TAC `l:B ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:D) IN sgen` ASSUME_TAC THENL
   [mg_cpx_expand "dss" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    DISJ2_TAC THEN EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (kf:D ring) subfield_of kn /\
    sgen SUBSET ring_carrier kf /\
    ring_carrier (l0:D ring) SUBSET ring_carrier kf /\
    subfield_generated kn (ring_carrier kf) = kf /\
    subring_generated kn (ring_carrier kf) = kf`
  STRIP_ASSUME_TAC THENL
   [mg_cpx_expand "dfe" THEN
    SIMP_TAC[ASSUME `field (kn:D ring)`; SUBFIELD_SUBFIELD_GENERATED;
             SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
             SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[];
      mg_cpx_expand "dl0" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
      mg_cpx_expand "dss" THEN REWRITE_TAC[INSERT_SUBSET; SUBSET_UNION] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (hl:C->D) (ring_carrier kc) SUBSET ring_carrier kf /\
    (t:D) IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(sgen:D->bool) SUBSET ring_carrier kf` THEN
    UNDISCH_TAC `(t:D) IN sgen` THEN mg_cpx_expand "dss" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (kc:C ring,kf:D ring) hl` ASSUME_TAC THENL
   [mg_cpx_expand "dfe" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN mg_cpx_expand "dss" THEN REWRITE_TAC[SUBSET_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l:B ring,kf:D ring) emb` ASSUME_TAC THENL
   [mg_cpx_expand "dfe" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      mg_cpx_expand "dss" THEN REWRITE_TAC[SUBSET_UNION]];
    ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (kc:C ring,kf:D ring) hl t`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kc:C ring`; `kn:D ring`; `hl:C->D`; `ring_carrier (kf:D ring)`;
      `t:D`] TRANSCENDENTAL_OVER_SUBFIELD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (l0:D ring,kf:D ring) I` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:D->D`; `l0:D ring`; `kn:D ring`; `ring_carrier (kf:D ring)`]
     FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (kf:D ring)
      (t INSERT IMAGE (hl:C->D) (ring_carrier kc)) = l0`
  ASSUME_TAC THENL
   [mg_cpx_expand "dfe" THEN mg_cpx_expand "dl0" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (kf:D ring) /\ field_extension (kf:D ring,kn) I`
  STRIP_ASSUME_TAC THENL
   [mg_cpx_expand "dfe" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `kc:C ring`; `kf:D ring`; `h:A->B`;
    `hl:C->D`; `i:A->C`; `emb:B->D`; `v:B->bool`]
   CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `t:D` THEN ASM_REWRITE_TAC[];
      mg_cpx_expand "dfe" THEN REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN SIMP_TAC[]);;

let INT_POS_MULTIPLE_LE = prove
 (`!e (c:int) x. 0 < e /\ x = &e * c /\ &0 < c ==> c <= x`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&e - &1:int`; `c:int`] INT_LE_MUL) THEN ANTS_TAC THENL
   [UNDISCH_TAC `0 < e` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    UNDISCH_TAC `&0 < c:int` THEN INT_ARITH_TAC;
    INT_ARITH_TAC]);;

let CURVE_ZERO_ORDER_LE_OF_GALOIS_EMBEDDING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) y (kc:C ring) (kn:D ring) (hl:C->D)
    (i:A->C) (emb:B->D) t j0 W.
     algebraically_closed_field k /\ field_extension (k,l) h /\
     curve_over (k,l) h /\ transcendental_over (k,l) h y /\
     finite_extension
      (subfield_generated l (y INSERT IMAGE h (ring_carrier k)),l) I /\
     algebraically_closed_field kc /\ field_extension (kc,kn) hl /\
     field_extension (k,kc) i /\ ring_homomorphism (l,kn) emb /\
     (!c. c IN ring_carrier k ==> emb (h c) = hl (i c)) /\ emb y = t /\
     transcendental_over (kc,kn) hl t /\
     finite_extension
      (subfield_generated kn (t INSERT IMAGE hl (ring_carrier kc)),kn) I /\
     galois_extension
      (subfield_generated kn (t INSERT IMAGE hl (ring_carrier kc)),kn) I /\
     j0 IN ring_carrier k /\
     curve_place (kc,kn) hl W /\
     &0 < curve_ord kn W (ring_sub kn t (hl (i j0))) /\
     ring_carrier kc = (:C)
     ==> !w. curve_place (k,l) h w
             ==> curve_ord l w (ring_sub l y (h j0)) <=
                 curve_ord kn W (ring_sub kn t (hl (i j0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
  MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["ack"; "fekl"; "cur"; "try"; "finy"; "ackc"; "fekc"; "fei"; "hemb";
         "comp"; "embt"; "trt"; "fint"; "galt"; "j0k"; "wpl"; "word"; "kcu"]
        (CONJUNCTS hyp))) THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `&0 < curve_ord l (w:B->bool) (ring_sub l y ((h:A->B) j0))`
  THENL
   [ALL_TAC;
    USE_THEN "word" MP_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC] THEN
  ABBREV_TAC
   `l0 = subfield_generated (kn:D ring)
           (t INSERT IMAGE (hl:C->D) (ring_carrier kc))` THEN
  POP_ASSUM(LABEL_TAC "dl0") THEN
  ABBREV_TAC
   `kf = subfield_generated (kn:D ring)
          (IMAGE (hl:C->D) (ring_carrier kc) UNION
           IMAGE (emb:B->D) (ring_carrier l))` THEN
  POP_ASSUM(LABEL_TAC "dfe") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `kc:C ring`; `kn:D ring`;
    `hl:C->D`; `i:A->C`; `emb:B->D`; `t:D`; `l0:D ring`; `kf:D ring`]
   CURVE_FIELD_EMBEDDING_COMPOSITUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    LABEL_TAC "ext" (last(CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `field (kn:D ring) /\ ring_homomorphism (kc,kn) (hl:C->D) /\
    ring_homomorphism (k,kc) (i:A->C) /\ ring_homomorphism (k,l) (h:A->B) /\
    ring_homomorphism (l,kf) (emb:B->D) /\
    ring_homomorphism (kf,kn) (I:D->D) /\
    (t:D) IN ring_carrier kn /\ (y:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fekc" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [field_extension]) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN CONJ_TAC THENL
     [USE_THEN "trt" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      USE_THEN "try" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) j0 IN ring_carrier l /\ (i:A->C) j0 IN ring_carrier kc /\
    (t:D) IN ring_carrier l0 /\
    (!c. c IN ring_carrier kc ==> (hl:C->D) c IN ring_carrier l0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      mg_cpx_expand "dl0" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      X_GEN_TAC `c:C` THEN DISCH_TAC THEN mg_cpx_expand "dl0" THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `kc:C ring` THEN ASM_REWRITE_TAC[];
        DISJ2_TAC THEN EXISTS_TAC `c:C` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REMOVE_THEN "ext" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:D->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (MP_TAC o SPEC `ring_sub l (y:B) ((h:A->B) j0)`)))) THEN
  ANTS_TAC THENL [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(emb:B->D) (ring_sub l y ((h:A->B) j0)) =
    ring_sub kf t ((hl:C->D) ((i:A->C) j0))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `kf:D ring`; `emb:B->D`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`y:B`; `(h:A->B) j0`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `!em. ring_homomorphism (kf,kn) em /\
         (!c. c IN ring_carrier kc ==> em ((hl:C->D) c) = hl c) /\
         em (t:D) = t
         ==> algebraic_extension (kf:D ring,kn:D ring) em`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`kc:C ring`; `kf:D ring`; `kn:D ring`; `hl:C->D`; `t:D`; `l0:D ring`;
      `em:D->D`] CURVE_EMBEDDING_OVER_GENERATORS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `st = {s | s IN group_carrier (galois_group (l0:D ring,kn:D ring) I) /\
              IMAGE s (W:D->bool) = W}` THEN
  POP_ASSUM(LABEL_TAC "dst") THEN
  SUBGOAL_THEN
   `!s. s IN st
        ==> s IN group_carrier (galois_group (l0:D ring,kn:D ring) I) /\
            IMAGE s (W:D->bool) = W`
  (LABEL_TAC "stf") THENL
   [GEN_TAC THEN mg_cpx_expand "dst" THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (st:(D->D)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier (galois_group (l0:D ring,kn:D ring) I)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:D->D`; `l0:D ring`; `kn:D ring`]
        CARD_GALOIS_GROUP_LE) THEN
      ASM_SIMP_TAC[];
      mg_cpx_expand "dst" THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kc:C ring`; `kf:D ring`; `kn:D ring`; `hl:C->D`; `hl:C->D`; `t:D`;
    `t:D`; `(i:A->C) j0`; `I:D->D`; `W:D->bool`]
   CURVE_GALOIS_COVER_PLACES) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "c3")
     (CONJUNCTS_THEN2 (LABEL_TAC "c4") (LABEL_TAC "c5"))))) THEN
  REMOVE_THEN "c3" (MP_TAC o SPEC `v:D->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `em:D->D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `algebraic_extension (kf:D ring,kn:D ring) em` ASSUME_TAC
  THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [algebraic_extension]) THEN
  SUBGOAL_THEN `(em:D->D) o (hl:C->D) = hl` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `c:C` THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    USE_THEN "kcu" (fun th -> REWRITE_TAC[th; IN_UNIV]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier kf ==> ((em:D->D) u IN W <=> u IN (v:D->bool))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `{y | y IN ring_carrier kf /\ (em:D->D) y IN W} = (v:D->bool)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hl:C->D) ((i:A->C) j0) IN ring_carrier kf /\
    ring_sub kf t ((hl:C->D) ((i:A->C) j0)) IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kc:C ring` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      DISCH_TAC THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(em:D->D) (ring_sub kf t ((hl:C->D) ((i:A->C) j0))) =
    ring_sub kn t (hl (i j0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kf:D ring`; `kn:D ring`; `em:D->D`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`t:D`; `(hl:C->D) ((i:A->C) j0)`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kc:C ring`; `kf:D ring`; `kn:D ring`; `hl:C->D`; `em:D->D`;
    `v:D->bool`; `W:D->bool`; `ring_sub kf (t:D) ((hl:C->D) ((i:A->C) j0))`]
   CURVE_ORD_RESTRICT) THEN
  MP_TAC(ISPECL
   [`kc:C ring`; `kf:D ring`; `kn:D ring`; `hl:C->D`; `em:D->D`;
    `v:D->bool`; `W:D->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[INT_POS_MULTIPLE_LE]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion function field of a group above Gamma_1(M) over an        *)
(* algebraically closed field k of characteristic 0 is a curve over k, with  *)
(* j transcendental and the field finite over k(j) (QEXP_FIELD_CURVE_FACTS:  *)
(* the finiteness from JONE_ES_EXISTS_TRANSCENDENTAL_FINITE_DIMENSIONAL_     *)
(* LAURENT_BASE_CHANGE of FLT/jonetorsion.ml and FUNCTION_FIELD_FINITE_      *)
(* TRANSCENDENTAL of FLT/curveresidue.ml).                                   *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_JQ_TRANSCENDENTAL = prove
 (`!(k:A ring) G.
        field k /\ modular_jq k IN ring_carrier(qexp_function_field_c k G)
        ==> transcendental_over (k,qexp_function_field_c k G)
              (laurent_const k) (modular_jq k)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[transcendental_over] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `modular_jq (k:A ring)`]
    QEXP_FUNCTION_FIELD_C_ALGEBRAIC_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `--(&1):int` o CONJUNCT2) THEN
  ASM_SIMP_TAC[LAURENT_CONST] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; MODULAR_JNUM_0] THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

let QEXP_FIELD_JQ_SUB = prove
 (`!(k:A ring) G.
        field k /\ modular_jq k IN ring_carrier(qexp_function_field_c k G)
        ==> ring_sub (qexp_function_field_c k G) (modular_jq k)
                     (laurent_const k (ring_0 k)) = modular_jq k /\
            !n. ring_sub (qexp_function_field_c k G) (modular_jq k)
                         (laurent_const k (ring_of_num k n)) =
                ring_sub (laurent_field k) (modular_jq k)
                         (ring_of_num (laurent_field k) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  REWRITE_TAC[ring_sub; QEXP_FUNCTION_FIELD_C;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[RING_NEG_0; RING_ADD_RZERO; MODULAR_JQ]);;

let QEXP_FIELD_RING_SUB = prove
 (`!(k:A ring) G x y.
        ring_sub (qexp_function_field_c k G) x y =
        ring_sub (laurent_field k) x y`,
  REWRITE_TAC[ring_sub; QEXP_FUNCTION_FIELD_C;
              CONJUNCT2 SUBFIELD_GENERATED]);;

let QEXP_FIELD_CURVE_FACTS = prove
 (`!(k:A ring) (h:real->A) M G.
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        G subgroup_of modular_group /\ congruence_subgroup_1 M SUBSET G
        ==> principal_congruence_subgroup M SUBSET G /\ sl2_t IN G /\
            field k /\
            ring_char k = 0 /\
            field_extension (k,qexp_function_field_c k G) (laurent_const k) /\
            modular_jq k IN ring_carrier(qexp_function_field_c k G) /\
            transcendental_over (k,qexp_function_field_c k G)
              (laurent_const k) (modular_jq k) /\
            finite_extension
             (subfield_generated (qexp_function_field_c k G)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G) I /\
            curve_over (k,qexp_function_field_c k G) (laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `principal_congruence_subgroup M SUBSET G /\ sl2_t IN G /\
       (G:mat2->bool) SUBSET group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `M:num` GAMMAN_SUBSET_GAMMA1) THEN ASM SET_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      REWRITE_TAC[GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION];
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SL2Z_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:A ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(qexp_function_field_c (k:A ring) G)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C; FIELD_SUBFIELD_GENERATED;
                 LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,qexp_function_field_c (k:A ring) G) (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; QEXP_FUNCTION_FIELD_C_CONST_HOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier(qexp_function_field_c k G)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; IN_UNION; MODULAR_JQ_IN_INT_FORM_RATIOS_C];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over (k,qexp_function_field_c (k:A ring) G)
      (laurent_const k) (modular_jq k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FIELD_JQ_TRANSCENDENTAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated (qexp_function_field_c (k:A ring) G)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      qexp_function_field_c k G) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `G:mat2->bool`]
      JONE_ES_EXISTS_TRANSCENDENTAL_FINITE_DIMENSIONAL_LAURENT_BASE_CHANGE)
    THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SL2Z_COSET_REPS_OF_FINITE_COSETS THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_SL2Z_COSETS_OF_GAMMAN_SUBSET THEN
      EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->A)#((1->num)->A)->bool`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FUNCTION_FIELD_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
  EXISTS_TAC `modular_jq (k:A ring)` THEN ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]);;

(* ------------------------------------------------------------------------- *)
(* The order of j - a on the function field of G is at most the order of     *)
(* j - io(a) at a place of the field of level M over it.                     *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_ORD_J_SUB_LE = prove
 (`!M G (k:A ring) (h:real->A) (io:A->complex) (kn:B ring) f a W w.
        ~(M = 0) /\ G subgroup_of modular_group /\
            congruence_subgroup_1 M SUBSET G /\
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,complex_ring) io /\
        field_of_fractions (level_n_ring M,kn) f /\
        a IN ring_carrier k /\
        curve_place (complex_ring,kn) (f o level_n_const) W /\
        &0 < curve_ord kn W
              (ring_sub kn (f level_n_jgen) (f (level_n_const (io a)))) /\
        curve_place (k,qexp_function_field_c k G) (laurent_const k) w
        ==> curve_ord (qexp_function_field_c k G) w
             (ring_sub (laurent_field k) (modular_jq k)
                       (laurent_const k a)) <=
            curve_ord kn W
             (ring_sub kn (f level_n_jgen) (f (level_n_const (io a))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `G:mat2->bool`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `k:A ring`; `io:A->complex`; `kn:B ring`;
    `f:(complex->complex)->B`] LEVEL_N_QEXP_FIELD_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `emb:(((1->num)->A)#((1->num)->A)->bool)->B`
   (fun th -> let cl = CONJUNCTS th in
              MAP_EVERY ASSUME_TAC [el 0 cl; el 2 cl; el 3 cl])) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_EXISTS_MONOIDHOM_ALGEQUIV_FIXED_FIELD_EQ_ADJOIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `sg:mat2->B->B`
     (fun th -> let cl = CONJUNCTS th in
                MAP_EVERY ASSUME_TAC [el 5 cl; el 6 cl; el 8 cl]))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LEVEL_N_CONST_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field_extension (k:A ring,complex_ring) io` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension; FIELD_COMPLEX_RING] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `qexp_function_field_c (k:A ring) G`;
    `laurent_const (k:A ring)`; `modular_jq (k:A ring)`; `complex_ring`;
    `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `io:A->complex`; `emb:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `(f:(complex->complex)->B) level_n_jgen`; `a:A`; `W:B->bool`]
   CURVE_ZERO_ORDER_LE_OF_GALOIS_EMBEDDING) THEN
  ASM_REWRITE_TAC[o_THM; COMPLEX_RING_CLAUSES;
                  ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  DISCH_THEN(MP_TAC o SPEC `w:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
  ASM_REWRITE_TAC[QEXP_FIELD_RING_SUB]);;

let QEXP_FIELD_ORD_J_SUB_BOUNDS = prove
 (`!M G (k:A ring) (h:real->A) (io:A->complex) (kn:B ring) f a w.
        ~(M = 0) /\ G subgroup_of modular_group /\
            congruence_subgroup_1 M SUBSET G /\
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,complex_ring) io /\
        field_of_fractions (level_n_ring M,kn) f /\
        a IN ring_carrier k /\
        curve_place (k,qexp_function_field_c k G) (laurent_const k) w
        ==> curve_ord (qexp_function_field_c k G) w
             (ring_sub (laurent_field k) (modular_jq k)
                       (laurent_const k a)) <= &3 /\
            (io a = Cx(&1728)
             ==> curve_ord (qexp_function_field_c k G) w
                  (ring_sub (laurent_field k) (modular_jq k)
                            (laurent_const k a)) <= &2) /\
            (~(io a = Cx(&0)) /\ ~(io a = Cx(&1728))
             ==> curve_ord (qexp_function_field_c k G) w
                  (ring_sub (laurent_field k) (modular_jq k)
                            (laurent_const k a)) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `t0:complex` STRIP_ASSUME_TAC
   (SPEC `(io:A->complex) a` KLEIN_J_SURJECTIVE) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`] LEVEL_N_POINT_PLACE_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `k:A ring`; `h:real->A`; `io:A->complex`;
    `kn:B ring`; `f:(complex->complex)->B`; `a:A`; `W:B->bool`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   QEXP_FIELD_ORD_J_SUB_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[INT_LE_TRANS];
    ASM_SMT_TAC[INT_LE_TRANS];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The theorems: over the complex numbers and over an algebraically closed   *)
(* field that is algebraic over the rationals.                               *)
(* ------------------------------------------------------------------------- *)

let ORD_J_LE_THREE_TWO_ONE_LBC_QEXP_FIELD = prove
 (`!M G (k:A ring) (h:real->A) w.
     ~(M = 0) /\ G subgroup_of modular_group /\
         congruence_subgroup_1 M SUBSET G /\
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     modular_jq k IN
     ring_carrier(laurent_base_change (rational_field,k) h
                    (qexp_function_field_c rational_field G)) /\
     curve_place
      (k,laurent_base_change (rational_field,k) h
           (qexp_function_field_c rational_field G))
      (laurent_const k) w
     ==> curve_ord
          (laurent_base_change (rational_field,k) h
             (qexp_function_field_c rational_field G)) w
          (modular_jq k) <= &3 /\
         curve_ord
          (laurent_base_change (rational_field,k) h
             (qexp_function_field_c rational_field G)) w
          (ring_sub (laurent_field k) (modular_jq k)
                    (ring_of_num (laurent_field k) 1728)) <= &2 /\
         (!a. a IN ring_carrier k /\ ~(a = ring_0 k) /\
              ~(a = ring_of_num k 1728)
              ==> curve_ord
                   (laurent_base_change (rational_field,k) h
                      (qexp_function_field_c rational_field G)) w
                   (ring_sub (laurent_field k) (modular_jq k)
                             (laurent_const k a)) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->A)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `?io:A->complex. ring_homomorphism (k,complex_ring) io`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`rational_field`; `k:A ring`; `complex_ring`; `h:real->A`; `Cx`]
     ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                  COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                  CX_MUL];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_base_change (rational_field,k) (h:real->A)
      (qexp_function_field_c rational_field G) =
    qexp_function_field_c k G`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_monomorphism (k:A ring,complex_ring) io` ASSUME_TAC
  THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `io:A->complex`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_OF_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> curve_ord (qexp_function_field_c k G) w
             (ring_sub (laurent_field k) (modular_jq k)
                       (laurent_const (k:A ring) a)) <= &3 /\
            (io a = Cx(&1728)
             ==> curve_ord (qexp_function_field_c k G) w
                  (ring_sub (laurent_field k) (modular_jq k)
                            (laurent_const k a)) <= &2) /\
            (~(io a = Cx(&0)) /\ ~(io a = Cx(&1728))
             ==> curve_ord (qexp_function_field_c k G) w
                  (ring_sub (laurent_field k) (modular_jq k)
                            (laurent_const k a)) <= &1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`M:num`; `G:mat2->bool`; `k:A ring`; `h:real->A`; `io:A->complex`;
      `fraction_ring (level_n_ring M)`;
      `ring_fractionate (level_n_ring M)
         {x | ring_regular (level_n_ring M) x}`;
      `a:A`; `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     QEXP_FIELD_ORD_J_SUB_BOUNDS) THEN
    ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING;
                    LEVEL_N_RING_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `ring_0 (k:A ring)`) THEN
    REWRITE_TAC[RING_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
                   `laurent_const (k:A ring)`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; MODULAR_JQ] THEN SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num (k:A ring) 1728`) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
                   `laurent_const (k:A ring)`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[];
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `io:A->complex`]
      RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SMT_TAC[RING_OF_NUM; RING_OF_NUM_0]]);;

the_interface := mg_cpx_ram_saved_interface;;
type_invention_error := mg_cpx_ram_saved_tie;;
