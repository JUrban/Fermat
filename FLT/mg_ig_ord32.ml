(* ========================================================================= *)
(* The orders of j at its zeros and of j - 1728 at its zeros on X_1(M),      *)
(* M >= 4: they are 3 and 2 (there are no elliptic points).                  *)
(*                                                                           *)
(*   CURVE_ZERO_ORDER_OF_GALOIS_EMBEDDING   a curve l over k, finite over    *)
(*       k(y), embedded in a field kn that is Galois over kc(t), t the image *)
(*       of y: if W is a place of kn over t = j0 whose stabilizer in the     *)
(*       Galois group meets no conjugate of the fixer of the image of l      *)
(*       outside the identity, then y - j0 has at each of its zeros on l the *)
(*       order that t - j0 has at W.                                         *)
(*   LEVEL_N_EXISTS_PLACE_ORD_JGEN_EQ_THREE_TWO   the field of level M over  *)
(*       C has a place where j has order 3, with stabilizer the powers of    *)
(*       the image of S T, and a place where j - 1728 has order 2, with      *)
(*       stabilizer the powers of the image of S (M >= 2).                   *)
(*   LEVEL_N_DESCENT_FIXER_LE   an element of SL2(Z) that fixes the image of *)
(*       the function field of Gamma_1(M) in the field of level M lies in    *)
(*       +-Gamma_1(M): the fixer contains +-Gamma_1(M), and the degrees      *)
(*       leave no room for more.                                             *)
(*   EXISTS_PLACE_ALGEBRAIC_CLOSURE_ORD_COMP_EQ_OF_LBC   a place of the      *)
(*       function field of G over an algebraically closed field k of         *)
(*       characteristic 0 that is not trivial on the elements coming from an *)
(*       algebraically closed subfield c restricts to a place of the         *)
(*       function field over c, with the same orders on those elements.      *)
(*   ORD_EQ_THREE_TWO_GAMMA1_ALGEBRAIC   the orders 3 and 2 over an          *)
(*       algebraic closure of the rationals; ORD_EQ_THREE_TWO_LBC_GAMMA1:    *)
(*       over every algebraically closed field of characteristic 0.          *)
(* ========================================================================= *)

let mg_ig_ord32_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_cusps.ml";;

let mg_ig_ord32_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* What membership in a Galois group of an inclusion says; an embedding      *)
(* that fixes generators of a subfield fixes the subfield, and the big       *)
(* field is algebraic over it.                                               *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_ELEMENT_FACTS = prove
 (`!(k:A ring) (l:A ring) s.
        s IN group_carrier(galois_group (k,l) I)
        ==> s permutes ring_carrier l /\ ring_homomorphism (l,l) s /\
            (!x. x IN ring_carrier k ==> s x = x) /\
            (!x. x IN ring_carrier l ==> s x IN ring_carrier l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
  REWRITE_TAC[ring_endomorphism] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `l:A ring` THEN ASM_REWRITE_TAC[]);;

let EMBEDDING_OVER_GENERATORS_FACTS = prove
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

(* ------------------------------------------------------------------------- *)
(* The compositum of the constants kc and the image of a curve l in kn: it   *)
(* is a function field over kc, finite over kc(t), and every place of l      *)
(* extends to it with the same orders.                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_EMBEDDING_COMPOSITUM = prove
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
   [mg_ig_expand "dss" THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `kc:C ring`; EXISTS_TAC `l:B ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:D) IN sgen` ASSUME_TAC THENL
   [mg_ig_expand "dss" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    DISJ2_TAC THEN EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (kf:D ring) subfield_of kn /\
    sgen SUBSET ring_carrier kf /\
    ring_carrier (l0:D ring) SUBSET ring_carrier kf /\
    subfield_generated kn (ring_carrier kf) = kf /\
    subring_generated kn (ring_carrier kf) = kf`
  STRIP_ASSUME_TAC THENL
   [mg_ig_expand "dfe" THEN
    SIMP_TAC[ASSUME `field (kn:D ring)`; SUBFIELD_SUBFIELD_GENERATED;
             SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
             SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[];
      mg_ig_expand "dl0" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
      mg_ig_expand "dss" THEN REWRITE_TAC[INSERT_SUBSET; SUBSET_UNION] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (hl:C->D) (ring_carrier kc) SUBSET ring_carrier kf /\
    (t:D) IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(sgen:D->bool) SUBSET ring_carrier kf` THEN
    UNDISCH_TAC `(t:D) IN sgen` THEN mg_ig_expand "dss" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (kc:C ring,kf:D ring) hl` ASSUME_TAC THENL
   [mg_ig_expand "dfe" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN mg_ig_expand "dss" THEN REWRITE_TAC[SUBSET_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l:B ring,kf:D ring) emb` ASSUME_TAC THENL
   [mg_ig_expand "dfe" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      mg_ig_expand "dss" THEN REWRITE_TAC[SUBSET_UNION]];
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
   [mg_ig_expand "dfe" THEN mg_ig_expand "dl0" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (kf:D ring) /\ field_extension (kf:D ring,kn) I`
  STRIP_ASSUME_TAC THENL
   [mg_ig_expand "dfe" THEN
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
      mg_ig_expand "dfe" THEN REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The order at a zero of y - j0 on l is the order of t - j0 at a place W of *)
(* the Galois field kn, if no element of the stabilizer of W other than the  *)
(* identity fixes a conjugate of the image of l pointwise. (The places of    *)
(* the compositum over t = j0 come from the embeddings into kn; those with   *)
(* the same place differ by the stabilizer, and the order is their number.)  *)
(* ------------------------------------------------------------------------- *)

let CURVE_ZERO_ORDER_OF_GALOIS_EMBEDDING = prove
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
     (!s a. s IN group_carrier
                  (galois_group
                    (subfield_generated kn
                      (t INSERT IMAGE hl (ring_carrier kc)),kn) I) /\
            IMAGE s W = W /\
            a IN group_carrier
                  (galois_group
                    (subfield_generated kn
                      (t INSERT IMAGE hl (ring_carrier kc)),kn) I) /\
            (!u. u IN ring_carrier l ==> s (a (emb u)) = a (emb u))
            ==> s = I)
     ==> !w. curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l y (h j0))
             ==> curve_ord l w (ring_sub l y (h j0)) =
                 curve_ord kn W (ring_sub kn t (hl (i j0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
  MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["ack"; "fekl"; "cur"; "try"; "finy"; "ackc"; "fekc"; "fei"; "hemb";
         "comp"; "embt"; "trt"; "fint"; "galt"; "j0k"; "wpl"; "word"]
        (butlast(CONJUNCTS hyp))) THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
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
   CURVE_EMBEDDING_COMPOSITUM) THEN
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
      mg_ig_expand "dl0" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      X_GEN_TAC `c:C` THEN DISCH_TAC THEN mg_ig_expand "dl0" THEN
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
      `em:D->D`] EMBEDDING_OVER_GENERATORS_FACTS) THEN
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
   [GEN_TAC THEN mg_ig_expand "dst" THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (st:(D->D)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier (galois_group (l0:D ring,kn:D ring) I)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:D->D`; `l0:D ring`; `kn:D ring`]
        CARD_GALOIS_GROUP_LE) THEN
      ASM_SIMP_TAC[];
      mg_ig_expand "dst" THEN SET_TAC[]];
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
  MP_TAC(ISPECL
   [`kc:C ring`; `kf:D ring`; `kn:D ring`; `hl:C->D`; `t:D`; `l0:D ring`;
    `em:D->D`] EMBEDDING_OVER_GENERATORS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`I:D->D`; `em:D->D`; `l0:D ring`; `kn:D ring`;
    `ring_carrier (kf:D ring)`] GALOIS_GROUP_EXTEND_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; IMAGE_I; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:D->D` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "c5" (MP_TAC o SPEC `em:D->D`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN USE_THEN "c1" SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  SUBGOAL_THEN
   `{em' | em' IN ring_homomorphism_extensions
                   (kc:C ring,kf:D ring,kn:D ring) ((hl:C->D),hl) /\
           em' (t:D) = t /\
           {y | y IN ring_carrier kf /\ em' y IN (W:D->bool)} = v} =
    IMAGE (\s. RESTRICTION (ring_carrier kf) (s o (em:D->D))) st`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `em':D->D` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; ring_homomorphism_extensions] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      REMOVE_THEN "c4" (MP_TAC o SPECL [`em:D->D`; `em':D->D`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:D->D` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `s:D->D` THEN CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
        X_GEN_TAC `z:D` THEN COND_CASES_TAC THENL
         [ASM_SIMP_TAC[];
          UNDISCH_TAC
           `(em':D->D) IN EXTENSIONAL (ring_carrier (kf:D ring))` THEN
          REWRITE_TAC[IN_EXTENSIONAL] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        mg_ig_expand "dst" THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
      DISCH_THEN(X_CHOOSE_THEN `s:D->D`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "stf" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(s:D->D) IN st`))) THEN
      MP_TAC(ISPECL [`l0:D ring`; `kn:D ring`; `s:D->D`]
        GALOIS_GROUP_ELEMENT_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_homomorphism (kf,kn)
         (RESTRICTION (ring_carrier kf) ((s:D->D) o (em:D->D))) /\
        (!c. c IN ring_carrier kc
             ==> RESTRICTION (ring_carrier kf) (s o em) ((hl:C->D) c) =
                 hl c) /\
        RESTRICTION (ring_carrier kf) (s o em) (t:D) = t`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
          EXISTS_TAC `(s:D->D) o (em:D->D)` THEN
          SIMP_TAC[RESTRICTION] THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `kn:D ring` THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `c:C` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(hl:C->D) c IN ring_carrier l0` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `(hl:C->D) c IN ring_carrier kf` ASSUME_TAC THENL
           [UNDISCH_TAC
             `ring_carrier (l0:D ring) SUBSET ring_carrier (kf:D ring)` THEN
            REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          ASM_SIMP_TAC[RESTRICTION; o_THM];
          ASM_SIMP_TAC[RESTRICTION; o_THM]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      REMOVE_THEN "c4" (MP_TAC o SPECL
       [`em:D->D`; `RESTRICTION (ring_carrier kf) ((s:D->D) o (em:D->D))`])
      THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
       [EXISTS_TAC `s:D->D` THEN ASM_SIMP_TAC[RESTRICTION; o_THM];
        DISCH_THEN(ACCEPT_TAC o SYM)]];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s1:D->D`; `s2:D->D`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN DISCH_TAC THEN
  USE_THEN "stf" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(s1:D->D) IN st`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(s2:D->D) IN st`))) THEN
  MP_TAC(ISPECL [`l0:D ring`; `kn:D ring`; `s2:D->D`]
    GALOIS_GROUP_ELEMENT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`inverse (s2:D->D) o (s1:D->D)`; `a:D->D`]
    (last(CONJUNCTS hyp))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`galois_group (l0:D ring,kn:D ring) I`; `inverse (s2:D->D)`;
        `s1:D->D`] GROUP_MUL) THEN
      REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`galois_group (l0:D ring,kn:D ring) I`; `s2:D->D`]
        GROUP_INV) THEN
      ASM_REWRITE_TAC[el 2 (CONJUNCTS GALOIS_GROUP)];
      REWRITE_TAC[IMAGE_o] THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [SYM(ASSUME `IMAGE (s2:D->D) W = W`)] THEN
      REWRITE_TAC[GSYM IMAGE_o] THEN
      MP_TAC(ISPECL [`s2:D->D`; `ring_carrier (kn:D ring)`]
        PERMUTES_INVERSES_o) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[IMAGE_I];
      X_GEN_TAC `u:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN `(emb:B->D) u IN ring_carrier kf` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`s2:D->D`; `ring_carrier (kn:D ring)`]
        PERMUTES_INVERSES) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `z:D` THEN
  MP_TAC(ISPECL [`s2:D->D`; `ring_carrier (kn:D ring)`]
    PERMUTES_INVERSES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(s1:D->D) z` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)));;

(* ------------------------------------------------------------------------- *)
(* Extension of algebraically closed constants: a place of the big curve     *)
(* that is not trivial on the small one restricts to a place of the small    *)
(* curve, with the same orders (the restriction has one extension only).     *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_ORD_OF_RESTRICTED_PLACE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) x x' w'.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        transcendental_over (k',l') h' x' /\
        finite_extension
         (subfield_generated l' (x' INSERT IMAGE h' (ring_carrier k')),l')
         I /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        curve_over (k,l) h /\ curve_place (k',l') h' w' /\
        (?y. y IN ring_carrier l /\ ~(j y IN w'))
        ==> curve_place (k,l) h {y | y IN ring_carrier l /\ j y IN w'} /\
            !f. f IN ring_carrier l
                ==> curve_ord l' w' (j f) =
                    curve_ord l {y | y IN ring_carrier l /\ j y IN w'} f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["fekl"; "fekl'"; "fei"; "fej"; "comp"; "ack"; "trx"; "finx";
         "trx'"; "finx'"; "gen"; "cur"; "wpl"; "nontriv"]
        (CONJUNCTS th))) THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->D) y IN w'}` THEN
  POP_ASSUM(LABEL_TAC "dv") THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [mg_ig_expand "dv" THEN MATCH_MP_TAC CURVE_PLACE_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC [`l':D ring`; `x:B`] THEN
    USE_THEN "wpl" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
      ASSUME_TAC(el 1 ths) THEN LABEL_TAC "wconst" (el 6 ths)) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN CONJ_TAC THENL
     [USE_THEN "trx" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      USE_THEN "wconst" MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`; `h':C->D`;
    `i:A->C`; `j:B->D`; `v:B->bool`]
   CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `x':D` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:D->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `w':D->bool`))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion function fields over two algebraically closed fields of   *)
(* characteristic 0, the second above the first: a place of the second that  *)
(* is not trivial on the image of the first comes from a place of the first. *)
(* ------------------------------------------------------------------------- *)

let EXISTS_PLACE_ALGEBRAIC_CLOSURE_ORD_COMP_EQ_OF_LBC = prove
 (`!(c:A ring) (k:B ring) (io:A->B) G w.
     algebraically_closed_field c /\ ring_char c = 0 /\
     algebraically_closed_field k /\ ring_char k = 0 /\
     ring_homomorphism (c,k) io /\
     G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
         sl2_t IN G /\
     curve_place (k,qexp_function_field_c k G) (laurent_const k) w /\
     (?f. f IN ring_carrier(qexp_function_field_c c G) /\
          ~(curve_ord (qexp_function_field_c k G) w
              (laurent_coeffmap (c,k) io f) = &0))
     ==> ?w0. curve_place (c,qexp_function_field_c c G) (laurent_const c)
                          w0 /\
              !f. f IN ring_carrier(qexp_function_field_c c G)
                  ==> curve_ord (qexp_function_field_c k G) w
                        (laurent_coeffmap (c,k) io f) =
                      curve_ord (qexp_function_field_c c G) w0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (c:A ring) /\ field (k:B ring) /\ field_extension (c,k) (io:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `G:mat2->bool`] QEXP_FIELD_CURVE_SETTING) THEN
  MP_TAC(ISPECL [`c:A ring`; `G:mat2->bool`] QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`c:A ring`; `k:B ring`; `io:A->B`; `G:mat2->bool`]
    QEXP_FIELD_COEFFMAP_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (qexp_function_field_c (c:A ring) G) /\
    laurent_coeffmap (c:A ring,k:B ring) io f IN
    ring_carrier (qexp_function_field_c k G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `field_extension (c:A ring,qexp_function_field_c c G)
                        (laurent_const c)` THEN
      SIMP_TAC[field_extension];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `qexp_function_field_c (c:A ring) G` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:A ring`; `qexp_function_field_c (c:A ring) G`; `k:B ring`;
    `qexp_function_field_c (k:B ring) G`; `laurent_const (c:A ring)`;
    `laurent_const (k:B ring)`; `io:A->B`;
    `laurent_coeffmap (c:A ring,k:B ring) io`; `modular_jq (c:A ring)`;
    `modular_jq (k:B ring)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   CURVE_BASE_CHANGE_ORD_OF_RESTRICTED_PLACE) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN ANTS_TAC THENL
   [ASM_CASES_TAC
     `&0 <= curve_ord (qexp_function_field_c (k:B ring) G) w
              (laurent_coeffmap (c:A ring,k) io f)`
    THENL
     [EXISTS_TAC `ring_inv (qexp_function_field_c (c:A ring) G) f` THEN
      ASM_SIMP_TAC[RING_INV] THEN
      MP_TAC(ISPECL
       [`qexp_function_field_c (c:A ring) G`;
        `qexp_function_field_c (k:B ring) G`;
        `laurent_coeffmap (c:A ring,k:B ring) io`]
       FIELD_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
      DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(ISPECL
       [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
        `laurent_const (k:B ring)`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `ring_inv (qexp_function_field_c (k:B ring) G)
                  (laurent_coeffmap (c:A ring,k) io f)`]
       CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(ISPECL
       [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
        `laurent_const (k:B ring)`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `laurent_coeffmap (c:A ring,k:B ring) io f`]
       CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC
       `~(curve_ord (qexp_function_field_c (k:B ring) G) w
            (laurent_coeffmap (c:A ring,k) io f) = &0)` THEN
      UNDISCH_TAC
       `&0 <= curve_ord (qexp_function_field_c (k:B ring) G) w
                (laurent_coeffmap (c:A ring,k) io f)` THEN
      INT_ARITH_TAC;
      EXISTS_TAC `f:((1->num)->A)#((1->num)->A)->bool` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
        `laurent_const (k:B ring)`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `laurent_coeffmap (c:A ring,k:B ring) io f`]
       CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `{y | y IN ring_carrier (qexp_function_field_c (c:A ring) G) /\
         laurent_coeffmap (c,k:B ring) (io:A->B) y IN w}` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fixer of the image of the function field of Gamma_1(M) in a field kn  *)
(* on which SL2(Z) acts through its Galois group over C(t): it is            *)
(* +-Gamma_1(M). (The compositum kf of C and the image has degree at least   *)
(* the index of +-Gamma_1(M) over C(t); the fixer is the preimage of the     *)
(* Galois group of kn over kf, of index [kf : C(t)], and it contains         *)
(* +-Gamma_1(M).)                                                            *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_DESCENT_FIXER_LE = prove
 (`!(c:A ring) M (kn:D ring) (hl:complex->D) t sg (io:A->complex) emb dl.
     algebraically_closed_field c /\ ring_char c = 0 /\ ~(M = 0) /\
     field_extension (complex_ring,kn) hl /\
     transcendental_over (complex_ring,kn) hl t /\
     finite_extension
      (subfield_generated kn (t INSERT IMAGE hl (:complex)),kn) I /\
     galois_extension
      (subfield_generated kn (t INSERT IMAGE hl (:complex)),kn) I /\
     group_homomorphism
      (modular_group,
       galois_group
        (subfield_generated kn (t INSERT IMAGE hl (:complex)),kn) I) sg /\
     IMAGE sg (group_carrier modular_group) =
     group_carrier
      (galois_group
        (subfield_generated kn (t INSERT IMAGE hl (:complex)),kn) I) /\
     sg (mat2_neg (ring_matrix_1 integer_ring)) = I /\
     ring_homomorphism (c,complex_ring) io /\
     ring_homomorphism (qexp_function_field_c c (congruence_subgroup_1 M),kn)
         emb /\
     (!x. x IN ring_carrier c ==> emb (laurent_const c x) = hl (io x)) /\
     emb (modular_jq c) = t /\
     (!gm u. gm IN congruence_subgroup_1 M /\
             u IN
                 ring_carrier
                     (qexp_function_field_c c (congruence_subgroup_1 M))
             ==> sg gm (emb u) = emb u) /\
     dl IN group_carrier modular_group /\
     (!u. u IN ring_carrier (qexp_function_field_c c (congruence_subgroup_1 M))
          ==> sg dl (emb u) = emb u)
     ==> dl IN congruence_subgroup_1 M \/
         mat2_neg dl IN congruence_subgroup_1 M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["ack"; "ch0"; "mnz"; "fekc"; "trt"; "fint"; "galt"; "ghom"; "gimg";
         "sneg"; "hio"; "hemb"; "comp"; "embt"; "gfix"; "dl"; "dfix"]
        (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`M:num`; `congruence_subgroup_1 M`] GAMMA1_SUPERGROUP_FACTS)
  THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`c:A ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (c:A ring,complex_ring) io /\ field (kn:D ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[field_extension; FIELD_COMPLEX_RING] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; FIELD_IMP_NONTRIVIAL_RING];
      USE_THEN "fekc" MP_TAC THEN SIMP_TAC[field_extension]];
    ALL_TAC] THEN
  ABBREV_TAC
   `l0 = subfield_generated (kn:D ring)
           (t INSERT IMAGE (hl:complex->D) (:complex))` THEN
  POP_ASSUM(LABEL_TAC "dl0") THEN
  ABBREV_TAC
   `kf = subfield_generated (kn:D ring)
          (IMAGE (hl:complex->D) (:complex) UNION
           IMAGE (emb:(((1->num)->A)#((1->num)->A)->bool)->D)
                 (ring_carrier (qexp_function_field_c (c:A ring)
                                  (congruence_subgroup_1 M))))` THEN
  POP_ASSUM(LABEL_TAC "dfe") THEN
  MP_TAC(ISPECL
   [`c:A ring`; `qexp_function_field_c (c:A ring) (congruence_subgroup_1 M)`;
    `laurent_const (c:A ring)`; `modular_jq (c:A ring)`; `complex_ring`;
    `kn:D ring`; `hl:complex->D`; `io:A->complex`;
    `emb:(((1->num)->A)#((1->num)->A)->bool)->D`; `t:D`; `l0:D ring`;
    `kf:D ring`]
   CURVE_EMBEDDING_COMPOSITUM) THEN
  REWRITE_TAC[CONJUNCT1 COMPLEX_RING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  SUBGOAL_THEN `!z. (hl:complex->D) z IN ring_carrier l0` ASSUME_TAC THENL
   [GEN_TAC THEN mg_ig_expand "dl0" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `complex_ring` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   CONJUNCT1 COMPLEX_RING_CLAUSES; IN_UNIV];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (kn:D ring,kn) I` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l0:D ring`; `kn:D ring`; `I:D->D`]
      GALOIS_GROUP_ELEMENT_FACTS) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC `galois_group (l0:D ring,kn:D ring) I` GROUP_ID) THEN
      REWRITE_TAC[el 1 (CONJUNCTS GALOIS_GROUP)];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier modular_group
        ==> (sg:mat2->D->D) x IN
            group_carrier (galois_group (l0:D ring,kn:D ring) I)`
  (LABEL_TAC "sgin") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "gimg" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `hf = group_carrier (galois_group (kf:D ring,kn:D ring) I)` THEN
  POP_ASSUM(LABEL_TAC "dhf") THEN
  ABBREV_TAC `pre =
      {x | x IN group_carrier modular_group /\ (sg:mat2->D->D) x IN hf}` THEN
  POP_ASSUM(LABEL_TAC "dpre") THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier modular_group /\
        (!u. u IN
         ring_carrier
             (qexp_function_field_c (c:A ring) (congruence_subgroup_1 M))
             ==> (sg:mat2->D->D) x (emb u) = emb u)
        ==> x IN pre`
  (LABEL_TAC "claim") THENL
   [X_GEN_TAC `x:mat2` THEN STRIP_TAC THEN
    mg_ig_expand "dpre" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN mg_ig_expand "dhf" THEN
    SUBGOAL_THEN
     `(sg:mat2->D->D) x IN
      group_carrier (galois_group (l0:D ring,kn:D ring) I)`
    MP_TAC THENL
     [USE_THEN "sgin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC th THEN
      STRIP_ASSUME_TAC(MATCH_MP GALOIS_GROUP_ELEMENT_FACTS th)) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`(sg:mat2->D->D) x`; `I:D->D`; `kn:D ring`; `kn:D ring`;
      `IMAGE (hl:complex->D) (:complex) UNION
       IMAGE (emb:(((1->num)->A)#((1->num)->A)->bool)->D)
             (ring_carrier
              (qexp_function_field_c (c:A ring) (congruence_subgroup_1 M)))`]
     RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:D->D`; `l0:D ring`; `kn:D ring`]
    GALOIS_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_carrier (kf:D ring)` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`modular_group`; `galois_group (l0:D ring,kn:D ring) I`; `sg:mat2->D->D`;
    `hf:(D->D)->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`modular_group`; `galois_group (l0:D ring,kn:D ring) I`; `sg:mat2->D->D`;
    `hf:(D->D)->bool`] CARD_EQ_GROUP_COSETS_PREIMAGE) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 M SUBSET
       {x | x IN congruence_subgroup_1 M \/
        mat2_neg x IN congruence_subgroup_1 M} /\
    {x | x IN congruence_subgroup_1 M \/ mat2_neg x IN congruence_subgroup_1 M}
        subgroup_of modular_group`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SL2Z_SUP_NEG_SUBGROUP; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN congruence_subgroup_1 M \/ mat2_neg x IN congruence_subgroup_1 M}
       SUBSET pre`
  ASSUME_TAC THENL
   [SIMP_TAC[SL2Z_SUP_NEG_EQ; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      USE_THEN "claim" MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_1) THEN
        REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "gfix" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      USE_THEN "claim" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[I_THM; MAT2_NEG_IN_SL2Z; MAT2_ID_IN_SL2Z]];
    ALL_TAC] THEN
  SUBGOAL_THEN `congruence_subgroup_1 M SUBSET pre` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
    `{x | x IN congruence_subgroup_1 M \/
      mat2_neg x IN congruence_subgroup_1 M}` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `pre:mat2->bool`] GAMMA1_SUPERGROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `CARD
       (group_cosets modular_group
        {x | x IN congruence_subgroup_1 M \/
         mat2_neg x IN congruence_subgroup_1 M}) <=
    CARD (group_cosets modular_group pre)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `extension_degree
       (subfield_generated
        (qexp_function_field_c (c:A ring) (congruence_subgroup_1 M))
         (modular_jq c INSERT IMAGE (laurent_const c) (ring_carrier c)),
        qexp_function_field_c c (congruence_subgroup_1 M)) I` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INDEX_SUP_NEG_GAMMA1_LE_FINRANK_ADJOIN_JQ THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `extension_degree (l0:D ring,kf:D ring) I` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`c:A ring`; `qexp_function_field_c (c:A ring)
        (congruence_subgroup_1 M)`;
        `laurent_const (c:A ring)`; `modular_jq (c:A ring)`;
        `complex_ring`; `io:A->complex`; `kn:D ring`; `hl:complex->D`;
        `t:D`; `ring_carrier (kf:D ring)`;
        `emb:(((1->num)->A)#((1->num)->A)->bool)->D`;
        `subfield_generated
            (qexp_function_field_c (c:A ring) (congruence_subgroup_1 M))
          (modular_jq c INSERT IMAGE (laurent_const c) (ring_carrier c))`;
        `l0:D ring`; `kf:D ring`]
       CURVE_BASE_CHANGE_DEGREE_AND_ZEROS_LE) THEN
      REWRITE_TAC[CONJUNCT1 COMPLEX_RING_CLAUSES] THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP_LE THEN
    MP_TAC(ISPECL
     [`I:D->D`; `l0:D ring`; `kn:D ring`; `ring_carrier (kf:D ring)`]
     GALOIS_CORRESPONDENCE_INDEX) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[group_cosets] THEN
    MATCH_MP_TAC CARD_EQ_CARD_IMP THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM group_cosets] THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN
      UNDISCH_TAC
       `group_cosets modular_group (pre:mat2->bool) =_c
        group_cosets (galois_group (l0:D ring,kn:D ring) I)
                     (hf:(D->D)->bool)` THEN
      REWRITE_TAC[group_cosets]];
    ALL_TAC] THEN
  MP_TAC(SPECL
         [`M:num`;
          `{x | x IN congruence_subgroup_1 M \/
            mat2_neg x IN congruence_subgroup_1 M}`]
    GAMMA1_SUPERGROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL
   [`pre:mat2->bool`;
    `{x | x IN congruence_subgroup_1 M \/
      mat2_neg x IN congruence_subgroup_1 M}`]
   SL2Z_INDEX_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `cs = {right_coset modular_group
            {x | x IN congruence_subgroup_1 M \/
             mat2_neg x IN congruence_subgroup_1 M} x | x IN pre}` THEN
  POP_ASSUM(LABEL_TAC "dcs") THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (cs:(mat2->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `group_cosets modular_group
         {x | x IN congruence_subgroup_1 M \/
          mat2_neg x IN congruence_subgroup_1 M}` THEN
    ASM_REWRITE_TAC[] THEN mg_ig_expand "dcs" THEN
    REWRITE_TAC[group_cosets] THEN
    UNDISCH_TAC `(pre:mat2->bool) subgroup_of modular_group` THEN
    REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD (cs:(mat2->bool)->bool) <= 1` ASSUME_TAC THENL
   [UNDISCH_TAC
     `CARD
         (group_cosets modular_group
          {x | x IN congruence_subgroup_1 M \/
           mat2_neg x IN congruence_subgroup_1 M}) <=
      CARD (group_cosets modular_group pre)` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `i = 1 * i`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC ASSUME_TAC) THEN
    UNDISCH_TAC
     `CARD
         (group_cosets modular_group
          {x | x IN congruence_subgroup_1 M \/
           mat2_neg x IN congruence_subgroup_1 M}) =
      CARD (cs:(mat2->bool)->bool) *
          CARD (group_cosets modular_group pre)` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[group_cosets] THEN
    MP_TAC MAT2_ID_IN_SL2Z THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `cs:(mat2->bool)->bool` CARD_LE_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:mat2->bool`) THEN
  SUBGOAL_THEN `(dl:mat2) IN pre /\
      ring_matrix_1 integer_ring IN pre` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "claim" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(pre:mat2->bool) subgroup_of modular_group` THEN
      SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset modular_group
      {x | x IN congruence_subgroup_1 M \/
       mat2_neg x IN congruence_subgroup_1 M} (ring_matrix_1 integer_ring) =
    right_coset modular_group
      {x | x IN congruence_subgroup_1 M \/
       mat2_neg x IN congruence_subgroup_1 M} dl`
  MP_TAC THENL
   [SUBGOAL_THEN
     `right_coset modular_group
        {x | x IN congruence_subgroup_1 M \/
         mat2_neg x IN congruence_subgroup_1 M} (ring_matrix_1 integer_ring) IN
             cs /\
      right_coset modular_group
        {x | x IN congruence_subgroup_1 M \/
         mat2_neg x IN congruence_subgroup_1 M} dl IN cs`
    MP_TAC THENL
     [mg_ig_expand "dcs" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `dl:mat2` THEN ASM_REWRITE_TAC[]];
      UNDISCH_TAC `(cs:(mat2->bool)->bool) SUBSET {a}` THEN SET_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SL2Z_COSET_EQ; MAT2_ID_IN_SL2Z; INTEGER_MATRIX_MUL_LID] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`modular_group`;
    `{x | x IN congruence_subgroup_1 M \/
      mat2_neg x IN congruence_subgroup_1 M}`;
    `mat2_adj dl`] IN_SUBGROUP_INV) THEN
  ASM_SIMP_TAC[SL2Z_GROUP; MAT2_ADJ_ADJ; MAT2_ADJ_IN_SL2Z] THEN
  REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The order of j - j(t) at t is 3 where j vanishes and 2 where j = 1728     *)
(* (at a zero of E4 the function j = E4^3 / Delta has order 3 ord E4, which  *)
(* is 2 ord E4 + ord E6 + 1 with ord E6 = 0; likewise for E6^2 / Delta).     *)
(* ------------------------------------------------------------------------- *)

let JINV_SUB_ORDER_AT_ELLIPTIC = prove
 (`!t. t IN upper_halfplane
       ==> (klein_j t = Cx(&0)
            ==> has_meromorphic_order (\z. klein_j z - klein_j t) t (&3)) /\
           (klein_j t = Cx(&1728)
            ==> has_meromorphic_order (\z. klein_j z - klein_j t) t (&2))`,
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `has_meromorphic_order (\w. inv(modular_discriminant w)) t (&0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `modular_discriminant analytic_on {t}` ASSUME_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET;
                   HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`modular_discriminant`; `t:complex`]
      HAS_MEROMORPHIC_ORDER_ANALYTIC) THEN
    ASM_SIMP_TAC[ANALYTIC_ORDER_EQ_0; MODULAR_DISCRIMINANT_NONZERO] THEN
    REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_INV) THEN
    REWRITE_TAC[INT_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `eisenstein_e 4 analytic_on {t} /\
      eisenstein_e 6 analytic_on {t}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET] THEN
    MATCH_MP_TAC MODULAR_FORM_HOLOMORPHIC THENL
     [MAP_EVERY EXISTS_TAC [`4`; `group_carrier modular_group`];
      MAP_EVERY EXISTS_TAC [`6`; `group_carrier modular_group`]] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPEC `t:complex` JINV_SUB_HAS_MEROMORPHIC_ORDER) THEN
  MP_TAC(SPEC `t:complex` EISNORM_4_6_HAS_MEROMORPHIC_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = analytic_order (eisenstein_e 4) t` THEN
  ABBREV_TAC `b = analytic_order (eisenstein_e 6) t` THEN
  STRIP_TAC THEN DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `~(eisenstein_e 6 t = Cx(&0)) /\ eisenstein_e 4 t = Cx(&0)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
      MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
      UNDISCH_TAC `klein_j t = Cx(&0)` THEN
      ASM_REWRITE_TAC[klein_j] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `b = 0` SUBST_ALL_TAC THENL
     [EXPAND_TAC "b" THEN MATCH_MP_TAC ANALYTIC_ORDER_EQ_0 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `has_meromorphic_order (\z. klein_j z - klein_j t) t (&3 * &a + &0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`eisenstein_e 4`; `t:complex`; `&a:int`; `3`]
        HAS_MEROMORPHIC_ORDER_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
             [`\w. eisenstein_e 4 w pow 3`; `\w. inv(modular_discriminant w)`;
                     `t:complex`; `&3 * &a:int`; `&0:int`]
        HAS_MEROMORPHIC_ORDER_MUL) THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:complex` THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
      REWRITE_TAC[klein_j; complex_div];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\z. klein_j z - klein_j t`; `t:complex`;
                   `&((2 * a + 0) + 1):int`; `&3 * &a + &0:int`]
      HAS_MEROMORPHIC_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `a = 1` SUBST_ALL_TAC THENL
     [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `has_meromorphic_order (\z. klein_j z - klein_j t) t (&3 * &1 + &0)` THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `eisenstein_e 6 t = Cx(&0) /\ ~(eisenstein_e 4 t = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
    MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    UNDISCH_TAC `klein_j t = Cx(&1728)` THEN
    ASM_REWRITE_TAC[klein_j] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `a = 0` SUBST_ALL_TAC THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC ANALYTIC_ORDER_EQ_0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `has_meromorphic_order (\z. klein_j z - klein_j t) t (&2 * &b + &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`eisenstein_e 6`; `t:complex`; `&b:int`; `2`]
      HAS_MEROMORPHIC_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
           [`\w. eisenstein_e 6 w pow 2`; `\w. inv(modular_discriminant w)`;
                   `t:complex`; `&2 * &b:int`; `&0:int`]
      HAS_MEROMORPHIC_ORDER_MUL) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
    EXISTS_TAC `\w. eisenstein_e 6 w pow 2 * inv(modular_discriminant w)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\w:complex. w IN upper_halfplane` THEN
    ASM_SIMP_TAC[EVENTUALLY_IN_OPEN; OPEN_UPPER_HALFPLANE] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `w:complex` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
    MP_TAC(SPEC `w:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    ASM_REWRITE_TAC[klein_j] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. klein_j z - klein_j t`; `t:complex`;
                 `&((2 * 0 + b) + 1):int`; `&2 * &b + &0:int`]
    HAS_MEROMORPHIC_ORDER_UNIQUE) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `b = 1` SUBST_ALL_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC
   `has_meromorphic_order (\z. klein_j z - klein_j t) t (&2 * &1 + &0)` THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A place of the field of level M at which the orders of the functions of   *)
(* the level ring are their orders at a point t0 of the upper half plane (up *)
(* to a factor e): an automorphism s of the field that acts on the ring as   *)
(* the translation by a matrix fixing t0 maps the place into itself.         *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_PLACE_STABLE_UNDER_FIXER = prove
 (`!M (kn:B ring) (f:(complex->complex)->B) s t0 w e gm.
     ~(M = 0) /\ field_of_fractions (level_n_ring M,kn) f /\
     ring_homomorphism (kn,kn) s /\
     gm IN group_carrier modular_group /\ fractional_linear gm t0 = t0 /\
         t0 IN upper_halfplane /\
     (!fn. fn IN ring_carrier(level_n_ring M)
           ==> level_n_translate gm fn IN ring_carrier(level_n_ring M) /\
               s (f fn) = f (level_n_translate gm fn)) /\
     curve_place (complex_ring,kn) (f o level_n_const) w /\ 0 < e /\
     (!fn. fn IN ring_carrier(level_n_ring M) /\
           ~(fn = ring_0 (level_n_ring M))
           ==> has_meromorphic_order fn t0 (&e * curve_ord kn w (f fn)))
     ==> !x. x IN w ==> s x IN w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["mnz"; "fof"; "hs"; "gm"; "fix"; "t0"; "tr"; "wpl"; "epos"; "ord"]
        (CONJUNCTS th))) THEN
  USE_THEN "fof" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [field_of_fractions]) THEN
  POP_ASSUM(LABEL_TAC "frac") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_monomorphism (kn:B ring,kn) s` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!fn. fn IN ring_carrier(level_n_ring M) /\
         ~((f:(complex->complex)->B) fn = ring_0 kn)
         ==> ~(f (level_n_translate gm fn) = ring_0 kn) /\
             curve_ord kn w (f (level_n_translate gm fn)) =
             curve_ord kn w (f fn)`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `fn:complex->complex` THEN STRIP_TAC THEN
    USE_THEN "tr" (MP_TAC o SPEC `fn:complex->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "seq")) THEN
    SUBGOAL_THEN
     `~((f:(complex->complex)->B) (level_n_translate gm fn) = ring_0 kn)`
    ASSUME_TAC THENL
     [USE_THEN "seq" (SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`kn:B ring`; `kn:B ring`; `s:B->B`;
        `(f:(complex->complex)->B) fn`] RING_MONOMORPHISM_EQ_0) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `level_n_ring M` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `~(fn = ring_0 (level_n_ring M)) /\
      ~(level_n_translate gm fn = ring_0 (level_n_ring M))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`level_n_ring M`; `kn:B ring`; `f:(complex->complex)->B`]
       RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]);
      ALL_TAC] THEN
    USE_THEN "ord" (MP_TAC o SPEC `fn:complex->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "ord" (MP_TAC o SPEC `level_n_translate gm fn`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`fn:complex->complex`; `fractional_linear gm`; `t0:complex`;
      `&e * curve_ord (kn:B ring) w ((f:(complex->complex)->B) fn)`]
     HAS_MEROMORPHIC_ORDER_COMPOSE) THEN
    ASM_SIMP_TAC[MOEBIUS_SL2Z_ANALYTIC_DERIVATIVE_NZ] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(fn:complex->complex) o
      fractional_linear gm`; `level_n_translate gm fn`;
      `t0:complex`;
      `&e * curve_ord (kn:B ring) w ((f:(complex->complex)->B) fn)`]
     HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EVENTUALLY_MONO THEN
      EXISTS_TAC `\z:complex. z IN upper_halfplane` THEN
      ASM_SIMP_TAC[EVENTUALLY_IN_OPEN; OPEN_UPPER_HALFPLANE] THEN
      SIMP_TAC[level_n_translate; RESTRICTION; o_THM];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`level_n_translate gm fn`; `t0:complex`;
      `&e * curve_ord (kn:B ring) w
              ((f:(complex->complex)->B) (level_n_translate gm fn))`;
      `&e * curve_ord (kn:B ring) w ((f:(complex->complex)->B) fn)`]
     HAS_MEROMORPHIC_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < e ==> ~(e = 0)`];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "wpl" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
    LABEL_TAC "wsub" (el 3 ths) THEN LABEL_TAC "w0" (el 4 ths)) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier kn` ASSUME_TAC THENL
   [USE_THEN "wsub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:B = ring_0 kn` THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`kn:B ring`; `kn:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "frac" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex->complex`
   (X_CHOOSE_THEN `b:complex->complex` STRIP_ASSUME_TAC)) THEN
  USE_THEN "tr" (MP_TAC o SPEC `a:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sa")) THEN
  USE_THEN "tr" (MP_TAC o SPEC `b:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sb")) THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) a IN ring_carrier kn /\
    f b IN ring_carrier kn /\
    f (level_n_translate gm a) IN ring_carrier kn /\
    f (level_n_translate gm b) IN ring_carrier kn`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `level_n_ring M` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((f:(complex->complex)->B) b = ring_0 kn)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`level_n_ring M`; `kn:B ring`; `f:(complex->complex)->B`;
      `b:complex->complex`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((f:(complex->complex)->B) a = ring_0 kn)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul kn ((f:(complex->complex)->B) b) x = f a` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN SUBST1_TAC(SYM th)) THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul kn ((f:(complex->complex)->B) (level_n_translate gm b))
                ((s:B->B) x) = f (level_n_translate gm a)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kn:B ring`; `kn:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(f:(complex->complex)->B) b`; `x:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  USE_THEN "inv" (MP_TAC o SPEC `a:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "inv" (MP_TAC o SPEC `b:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(s:B->B) x IN ring_carrier kn /\ ~(s x = ring_0 kn)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kn:B ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`kn:B ring`; `kn:B ring`; `s:B->B`; `x:B`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `w:B->bool`; `(f:(complex->complex)->B) b`; `x:B`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `w:B->bool`; `(f:(complex->complex)->B) (level_n_translate gm b)`;
    `(s:B->B) x`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `w:B->bool`; `x:B`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `w:B->bool`; `(s:B->B) x`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The place of the field of level M at a point t0 of the upper half plane:  *)
(* if j - j(t0) has order n at t0 and ms is a set of n matrices fixing t0 on *)
(* which the action is injective, then j - j(t0) has order n at the place    *)
(* and its stabilizer in the Galois group over C(j) is the image of ms.      *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_JGEN_IN_CARRIER = prove
 (`!N. level_n_jgen IN ring_carrier(level_n_ring N)`,
  GEN_TAC THEN REWRITE_TAC[level_n_ring; level_n_jgen] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; level_n_generators] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; PRODUCT_RING;
                RESTRICTION_IN_CARTESIAN_PRODUCT; COMPLEX_RING_CLAUSES;
                IN_UNIV];
    REWRITE_TAC[IN_UNION; level_n_generators; IN_INSERT]]);;

let LEVEL_N_PLACE_AT_POINT = prove
 (`!M (kn:B ring) (f:(complex->complex)->B) sg t0 n ms.
     ~(M = 0) /\ field_of_fractions (level_n_ring M,kn) f /\
     (!gm fn. gm IN group_carrier modular_group /\
      fn IN ring_carrier(level_n_ring M)
              ==> level_n_translate gm fn IN ring_carrier(level_n_ring M)) /\
     group_homomorphism
      (modular_group,
       galois_group
        (subfield_generated kn
          (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)),kn)
        I) sg /\
     (!gm fn. gm IN group_carrier modular_group /\
      fn IN ring_carrier(level_n_ring M)
              ==> sg gm (f fn) = f (level_n_translate (mat2_adj gm) fn)) /\
     transcendental_over (complex_ring,kn) (f o level_n_const)
       (f level_n_jgen) /\
     finite_extension
      (subfield_generated kn
        (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)),kn) I /\
     galois_extension
      (subfield_generated kn
        (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)),kn) I /\
     t0 IN upper_halfplane /\ ~(n = 0) /\
     has_meromorphic_order (\z. klein_j z - klein_j t0) t0 (&n) /\
     FINITE ms /\ CARD ms = n /\
     (!gm. gm IN ms
      ==> gm IN group_carrier modular_group /\ fractional_linear gm t0 = t0) /\
     (!gm gm'. gm IN ms /\ gm' IN ms /\ sg gm = sg gm' ==> gm = gm')
     ==> ?w. curve_place (complex_ring,kn) (f o level_n_const) w /\
             curve_ord kn w
              (ring_sub kn (f level_n_jgen) (f (level_n_const (klein_j t0)))) =
             &n /\
             !s. s IN group_carrier
                       (galois_group
                         (subfield_generated kn
                           (f level_n_jgen INSERT
                            IMAGE (f o level_n_const) (:complex)),kn) I) /\
                 IMAGE s w = w
                 ==> ?gm. gm IN ms /\ s = sg gm`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["mnz"; "fof"; "st"; "ghom"; "act"; "trt"; "fint"; "galt"; "t0";
         "nnz"; "jord"; "fms"; "cms"; "msfix"; "msinj"]
        (CONJUNCTS th))) THEN
  ABBREV_TAC
   `l0 = subfield_generated (kn:B ring)
          (f level_n_jgen INSERT
           IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex))` THEN
  POP_ASSUM(LABEL_TAC "dl0") THEN
  USE_THEN "fof" (ASSUME_TAC o MATCH_MP LEVEL_N_FIELD_EXTENSION) THEN
  USE_THEN "fof" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [field_of_fractions]) THEN
  POP_ASSUM(K ALL_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier modular_group
         ==> (sg:mat2->B->B) x IN
             group_carrier (galois_group (l0:B ring,kn:B ring) I)) /\
    sg (ring_matrix_1 integer_ring) = I /\
    (!x y. x IN group_carrier modular_group /\ y IN group_carrier modular_group
     ==> sg (ring_matrix_mul integer_ring x y) = sg x o sg y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "sgin")
    (CONJUNCTS_THEN2 (LABEL_TAC "sid") (LABEL_TAC "smul"))) THENL
   [USE_THEN "ghom" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SL2Z_GROUP; SUBSET; FORALL_IN_IMAGE;
                el 1 (CONJUNCTS GALOIS_GROUP); el 2 (CONJUNCTS GALOIS_GROUP);
                el 3 (CONJUNCTS GALOIS_GROUP)] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `t0:complex`]
   LEVEL_N_EXISTS_PLACE_ANALYTIC_ORDER_AT_EQ_MUL_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` (X_CHOOSE_THEN `e:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ord"))))) THEN
  EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `level_n_const (klein_j t0) IN ring_carrier(level_n_ring M) /\
    (f:(complex->complex)->B) level_n_jgen IN ring_carrier kn /\
    f (level_n_const (klein_j t0)) IN ring_carrier kn`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `complex_ring` THEN
      REWRITE_TAC[LEVEL_N_CONST_HOMOMORPHISM; COMPLEX_RING_CLAUSES; IN_UNIV];
      DISCH_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `level_n_ring M` THEN
      ASM_REWRITE_TAC[LEVEL_N_JGEN_IN_CARRIER]];
    ALL_TAC] THEN
  ABBREV_TAC
   `fn0 = ring_sub (level_n_ring M) level_n_jgen
                   (level_n_const (klein_j t0))` THEN
  POP_ASSUM(LABEL_TAC "dfn0") THEN
  SUBGOAL_THEN `fn0 IN ring_carrier(level_n_ring M)` ASSUME_TAC THENL
   [mg_ig_expand "dfn0" THEN MATCH_MP_TAC RING_SUB THEN
    ASM_REWRITE_TAC[LEVEL_N_JGEN_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) fn0 =
    ring_sub kn (f level_n_jgen) (f (level_n_const (klein_j t0)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`level_n_ring M`; `kn:B ring`; `f:(complex->complex)->B`]
     RING_HOMOMORPHISM_SUB) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    mg_ig_expand "dfn0" THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LEVEL_N_JGEN_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `eventually (\z. fn0 z = klein_j z - klein_j t0) (at t0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\z:complex. z IN upper_halfplane` THEN
    ASM_SIMP_TAC[EVENTUALLY_IN_OPEN; OPEN_UPPER_HALFPLANE] THEN
    mg_ig_expand "dfn0" THEN
    REWRITE_TAC[ring_sub; level_n_ring; CONJUNCT2 SUBRING_GENERATED;
                PRODUCT_RING; COMPLEX_RING_CLAUSES; level_n_jgen;
                level_n_const] THEN
    SIMP_TAC[RESTRICTION; complex_sub];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(fn0 = ring_0 (level_n_ring M))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:(complex->complex)->B) level_n_jgen =
      (f o level_n_const) (klein_j t0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`kn:B ring`; `(f:(complex->complex)->B) level_n_jgen`;
        `(f:(complex->complex)->B) (level_n_const (klein_j t0))`]
       RING_SUB_EQ_0) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC
       `(f:(complex->complex)->B) fn0 =
        ring_sub kn (f level_n_jgen) (f (level_n_const (klein_j t0)))` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "trt" MP_TAC THEN ASM_REWRITE_TAC[transcendental_over] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN
    ASM_REWRITE_TAC[CONJUNCT1 COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  USE_THEN "ord" (MP_TAC o SPEC `fn0:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `od = curve_ord (kn:B ring) w
          (ring_sub kn ((f:(complex->complex)->B) level_n_jgen)
                       (f (level_n_const (klein_j t0))))` THEN
  POP_ASSUM(LABEL_TAC "dod") THEN DISCH_TAC THEN
  SUBGOAL_THEN `&e * od:int = &n` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\z. klein_j z - klein_j t0`; `t0:complex`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
    EXISTS_TAC `fn0:complex->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < od:int` ASSUME_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `~(x:int <= &0) ==> &0 < x`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`&e:int`; `--od:int`] INT_LE_MUL) THEN
    REWRITE_TAC[INT_MUL_RNEG] THEN ASM_REWRITE_TAC[INT_POS] THEN
    MP_TAC(SPEC `n:num` INT_POS) THEN
    UNDISCH_TAC `~(n = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `od:int <= &0` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `st = {s | s IN group_carrier (galois_group (l0:B ring,kn:B ring) I) /\
              IMAGE s (w:B->bool) = w}` THEN
  POP_ASSUM(LABEL_TAC "dst") THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `(f:(complex->complex)->B) level_n_jgen`; `klein_j t0`; `w:B->bool`]
   CURVE_GALOIS_COVER_STABILIZER_CARD) THEN
  REWRITE_TAC[CONJUNCT1 COMPLEX_RING_CLAUSES; IN_UNIV; o_THM] THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (st:(B->B)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier (galois_group (l0:B ring,kn:B ring) I)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `l0:B ring`; `kn:B ring`]
        CARD_GALOIS_GROUP_LE) THEN
      ASM_SIMP_TAC[];
      mg_ig_expand "dst" THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier modular_group /\ fractional_linear gm t0 = t0
         ==> mat2_adj gm IN group_carrier modular_group /\
             fractional_linear (mat2_adj gm) t0 = t0 /\
             ring_homomorphism (kn:B ring,kn) ((sg:mat2->B->B) gm)`
  (LABEL_TAC "adj") THENL
   [X_GEN_TAC `gm:mat2` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z];
      MP_TAC(SPECL [`gm:mat2`; `t0:complex`] MOEBIUS_ADJ_INVERSE) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`l0:B ring`; `kn:B ring`; `(sg:mat2->B->B) gm`]
        GALOIS_GROUP_ELEMENT_FACTS) THEN
      ANTS_TAC THENL
       [USE_THEN "sgin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier modular_group /\ fractional_linear gm t0 = t0
         ==> !x. x IN w ==> (sg:mat2->B->B) gm x IN w`
  (LABEL_TAC "stab") THENL
   [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    USE_THEN "adj" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `gm IN group_carrier modular_group /\
       fractional_linear gm t0 = t0`))) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    MATCH_MP_TAC LEVEL_N_PLACE_STABLE_UNDER_FIXER THEN
    MAP_EVERY EXISTS_TAC
     [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `t0:complex`;
      `e:num`; `mat2_adj gm`] THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (sg:mat2->B->B) ms SUBSET st` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `gm:mat2` THEN
    DISCH_TAC THEN
    USE_THEN "msfix" (MP_TAC o SPEC `gm:mat2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "adj" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `gm IN group_carrier modular_group /\
       fractional_linear gm t0 = t0`))) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    mg_ig_expand "dst" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "sgin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    EXISTS_TAC `(sg:mat2->B->B) (mat2_adj gm) x` THEN CONJ_TAC THENL
     [USE_THEN "smul" (MP_TAC o SPECL [`gm:mat2`; `mat2_adj gm`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring gm (mat2_adj gm) =
          ring_matrix_1 integer_ring` SUBST1_TAC THENL
       [MATCH_MP_TAC MAT2_MUL_ADJ_RIGHT THEN
        UNDISCH_TAC `(gm:mat2) IN group_carrier modular_group` THEN
        SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
        ALL_TAC] THEN
      USE_THEN "sid" SUBST1_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]);
      USE_THEN "stab" (MP_TAC o SPEC `mat2_adj gm`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD (IMAGE (sg:mat2->B->B) ms) = n` ASSUME_TAC THENL
   [USE_THEN "cms" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `e * CARD (st:(B->B)->bool) = n` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `&e * od:int = &n` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE (sg:mat2->B->B) ms`; `st:(B->B)->bool`]
    CARD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CARD (st:(B->B)->bool) = n` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `n <= c /\ c <= n ==> c = n`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `e * CARD (st:(B->B)->bool) = n` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `c = 1 * c`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    UNDISCH_TAC `0 < e` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE (sg:mat2->B->B) ms`; `st:(B->B)->bool`]
    CARD_SUBSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->B) IN IMAGE (sg:mat2->B->B) ms` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN mg_ig_expand "dst" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The places of the field of level M over j = 0 and over j = 1728 (M >= 2). *)
(* The matrices S T, (S T)^2 and S are not in +-Gamma(M).                    *)
(* ------------------------------------------------------------------------- *)

let GAMMAN_NOT_ELLIPTIC_GENERATORS = prove
 (`!M. 2 <= M
       ==>
       ~(ring_matrix_mul integer_ring sl2_s sl2_t IN
         principal_congruence_subgroup M) /\
             ~(mat2_neg (ring_matrix_mul integer_ring sl2_s sl2_t) IN
               principal_congruence_subgroup M) /\
           ~(ring_matrix_mul integer_ring
             (ring_matrix_mul integer_ring sl2_s sl2_t)
                 (ring_matrix_mul integer_ring sl2_s sl2_t) IN
                     principal_congruence_subgroup M) /\
           ~(mat2_neg
             (ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring sl2_s sl2_t)
                  (ring_matrix_mul integer_ring sl2_s sl2_t)) IN
                      principal_congruence_subgroup M) /\
           ~(sl2_s IN principal_congruence_subgroup M) /\
               ~(mat2_neg sl2_s IN principal_congruence_subgroup M)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_MUL_MAT2; mat2_neg] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[IN_GAMMAN] THEN
  SUBGOAL_THEN
   `~((-- &1:int == &0) (mod &M)) /\ ~((&1:int == &0) (mod &M))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_RULE
     `((-- &1:int == &0) (mod n) <=> n divides &1) /\
      ((&1:int == &0) (mod n) <=> n divides &1)`;
     INT_DIVIDES_ONE; INT_ABS_NUM; INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `2 <= M` THEN ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* The statement asks that the image of j is transcendental over C.          *)
let LEVEL_N_EXISTS_PLACE_ORD_JGEN_EQ_THREE_TWO = prove
 (`!M (kn:B ring) (f:(complex->complex)->B) sg.
     2 <= M /\ field_of_fractions (level_n_ring M,kn) f /\
     (!gm fn. gm IN group_carrier modular_group /\
      fn IN ring_carrier(level_n_ring M)
              ==> level_n_translate gm fn IN ring_carrier(level_n_ring M)) /\
     group_homomorphism
      (modular_group,
       galois_group
        (subfield_generated kn
          (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)),kn)
        I) sg /\
     (!gm fn. gm IN group_carrier modular_group /\
      fn IN ring_carrier(level_n_ring M)
              ==> sg gm (f fn) = f (level_n_translate (mat2_adj gm) fn)) /\
     (!gm. gm IN group_carrier modular_group
           ==> (sg gm = I <=>
                gm IN principal_congruence_subgroup M \/
                    mat2_neg gm IN principal_congruence_subgroup M)) /\
     transcendental_over (complex_ring,kn) (f o level_n_const)
       (f level_n_jgen) /\
     finite_extension
      (subfield_generated kn
        (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)),kn) I /\
     galois_extension
      (subfield_generated kn
        (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)),kn) I
     ==> (?w. curve_place (complex_ring,kn) (f o level_n_const) w /\
              curve_ord kn w (f level_n_jgen) = &3 /\
              !s. s IN group_carrier
                        (galois_group
                          (subfield_generated kn
                            (f level_n_jgen INSERT
                             IMAGE (f o level_n_const) (:complex)),kn) I) /\
                  IMAGE s w = w
                  ==> s = I \/
                      s = sg (ring_matrix_mul integer_ring sl2_s sl2_t) \/
                      s =
                      sg
                      (ring_matrix_mul integer_ring
                       (ring_matrix_mul integer_ring sl2_s sl2_t)
                           (ring_matrix_mul integer_ring sl2_s sl2_t))) /\
         (?w. curve_place (complex_ring,kn) (f o level_n_const) w /\
              curve_ord kn w
               (ring_sub kn (f level_n_jgen)
                            (f (level_n_const (Cx(&1728))))) = &2 /\
              !s. s IN group_carrier
                        (galois_group
                          (subfield_generated kn
                            (f level_n_jgen INSERT
                             IMAGE (f o level_n_const) (:complex)),kn) I) /\
                  IMAGE s w = w
                  ==> s = I \/ s = sg sl2_s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m2"; "fof"; "st"; "ghom"; "act"; "ker"; "trt"; "fint"; "galt"]
        (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [USE_THEN "m2" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `l0 = subfield_generated (kn:B ring)
          (f level_n_jgen INSERT
           IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex))` THEN
  POP_ASSUM(LABEL_TAC "dl0") THEN
  ABBREV_TAC `rho = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` THEN
  POP_ASSUM(LABEL_TAC "drho") THEN
  SUBGOAL_THEN
   `rho IN upper_halfplane /\
       fractional_linear (ring_matrix_mul integer_ring sl2_s sl2_t) rho =
           rho /\ klein_j rho = Cx(&0) /\
    ii IN upper_halfplane /\ fractional_linear sl2_s ii = ii`
  STRIP_ASSUME_TAC THENL
   [mg_ig_expand "drho" THEN
    REWRITE_TAC[MOEBIUS_ST_RHO; MOEBIUS_S_I; JINV_RHO_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier modular_group
         ==> (sg:mat2->B->B) x IN
             group_carrier (galois_group (l0:B ring,kn:B ring) I)) /\
    sg (ring_matrix_1 integer_ring) = I /\
    (!x y. x IN group_carrier modular_group /\ y IN group_carrier modular_group
     ==> sg (ring_matrix_mul integer_ring x y) = sg x o sg y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "sgin")
    (CONJUNCTS_THEN2 (LABEL_TAC "sid") (LABEL_TAC "smul"))) THENL
   [USE_THEN "ghom" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SL2Z_GROUP; SUBSET; FORALL_IN_IMAGE;
                el 1 (CONJUNCTS GALOIS_GROUP); el 2 (CONJUNCTS GALOIS_GROUP);
                el 3 (CONJUNCTS GALOIS_GROUP)] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((sg:mat2->B->B) (ring_matrix_mul integer_ring sl2_s sl2_t) = I) /\
    ~(sg
      (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
       (ring_matrix_mul integer_ring sl2_s sl2_t)) = I) /\ ~(sg sl2_s = I)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "ker"
      (MP_TAC o SPEC `ring_matrix_mul integer_ring sl2_s sl2_t`);
      USE_THEN "ker"
      (MP_TAC o SPEC `ring_matrix_mul integer_ring
       (ring_matrix_mul integer_ring sl2_s sl2_t)
           (ring_matrix_mul integer_ring sl2_s sl2_t)`);
      USE_THEN "ker" (MP_TAC o SPEC `sl2_s`)] THEN
    (ANTS_TAC THENL
      [SIMP_TAC[MAT2_ST_IN_SL2Z; MAT2_S_IN_SL2Z; MAT2_MUL_IN_SL2Z];
       ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GAMMAN_NOT_ELLIPTIC_GENERATORS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((sg:mat2->B->B) (ring_matrix_mul integer_ring sl2_s sl2_t) =
      sg
      (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
       (ring_matrix_mul integer_ring sl2_s sl2_t)))`
  ASSUME_TAC THENL
   [USE_THEN "smul"
    (MP_TAC o SPECL
     [`ring_matrix_mul integer_ring sl2_s sl2_t`; `ring_matrix_mul integer_ring
      sl2_s sl2_t`]) THEN
    REWRITE_TAC[MAT2_ST_IN_SL2Z] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(LABEL_TAC "e") THEN
    UNDISCH_TAC
    `~((sg:mat2->B->B) (ring_matrix_mul integer_ring sl2_s sl2_t) = I)` THEN
    REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:B` THEN
    MP_TAC(ISPECL
     [`(sg:mat2->B->B) (ring_matrix_mul integer_ring sl2_s sl2_t)`;
      `ring_carrier (kn:B ring)`]
     PERMUTES_INJECTIVE) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`l0:B ring`; `kn:B ring`; `(sg:mat2->B->B)
        (ring_matrix_mul integer_ring sl2_s sl2_t)`]
       GALOIS_GROUP_ELEMENT_FACTS) THEN
      ANTS_TAC THENL
       [USE_THEN "sgin" MATCH_MP_TAC THEN REWRITE_TAC[MAT2_ST_IN_SL2Z];
        SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
               [`(sg:mat2->B->B) (ring_matrix_mul integer_ring sl2_s sl2_t) x`;
                `x:B`]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "e" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV) [th]) THEN
    REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_matrix_1 integer_ring = ring_matrix_mul integer_ring sl2_s sl2_t) /\
       ~(ring_matrix_1 integer_ring =
         ring_matrix_mul integer_ring
             (ring_matrix_mul integer_ring sl2_s sl2_t)
                 (ring_matrix_mul integer_ring sl2_s sl2_t)) /\
    ~(ring_matrix_mul integer_ring sl2_s sl2_t =
      ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
          (ring_matrix_mul integer_ring sl2_s sl2_t)) /\
              ~(ring_matrix_1 integer_ring = sl2_s)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_1_MAT2; INTEGER_MATRIX_MUL_MAT2;
                MAT2_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub kn ((f:(complex->complex)->B) level_n_jgen)
                (f (level_n_const (Cx(&0)))) = f level_n_jgen`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `kn:B ring`;
      `(f:(complex->complex)->B) o level_n_const`] RING_HOMOMORPHISM_0) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC LEVEL_N_FIELD_EXTENSION THEN
      EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUB_RZERO THEN
    USE_THEN "trt" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
      `rho:complex`; `3`;
      `{ring_matrix_1 integer_ring, ring_matrix_mul integer_ring sl2_s sl2_t,
        ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
            (ring_matrix_mul integer_ring sl2_s sl2_t)}`]
     LEVEL_N_PLACE_AT_POINT) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPEC `rho:complex` JINV_SUB_ORDER_AT_ELLIPTIC) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
        SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
        ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z; MAT2_ST_IN_SL2Z; FRACTIONAL_LINEAR_ID]
        THEN
        SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ST_IN_SL2Z] THEN
        MP_TAC(SPECL
               [`ring_matrix_mul integer_ring sl2_s sl2_t`; `ring_matrix_mul
                integer_ring sl2_s sl2_t`; `rho:complex`]
          FRACTIONAL_LINEAR_MUL_POS) THEN
        MP_TAC MAT2_ST_IN_SL2Z THEN
        REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
        DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; ARITH];
        REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_eq(concl th) && type_of(lhs(concl th)) = `:B->B`)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "stb"))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    USE_THEN "stb" (MP_TAC o SPEC `s:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:mat2` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))
    THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
      `ii`; `2`; `{ring_matrix_1 integer_ring, sl2_s}`]
     LEVEL_N_PLACE_AT_POINT) THEN
    ASM_REWRITE_TAC[ARITH_EQ; JINV_I_1728] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPEC `ii` JINV_SUB_ORDER_AT_ELLIPTIC) THEN
        ASM_SIMP_TAC[JINV_I_1728];
        REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
        SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
        ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z; MAT2_S_IN_SL2Z; FRACTIONAL_LINEAR_ID];
        REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_eq(concl th) && type_of(lhs(concl th)) = `:B->B`)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "stb"))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    USE_THEN "stb" (MP_TAC o SPEC `s:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:mat2` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))
    THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In the q-expansion function field: j - 0 = j, and j minus a constant      *)
(* integer is the difference taken in the field of Laurent series.           *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_JQ_SUB_CONST = prove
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

(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The orders 3 and 2 on the function field of Gamma_1(M), M >= 4, over an   *)
(* algebraic closure of the rationals: the field embeds in the field of      *)
(* level M; a matrix that fixes a point of the upper half plane and whose    *)
(* image fixes a conjugate of the embedded field is conjugate to an element  *)
(* of +-Gamma_1(M) with a fixed point, hence acts trivially.                 *)
(* ------------------------------------------------------------------------- *)

let ORD_EQ_THREE_TWO_GAMMA1_LEVEL_N = prove
 (`!(k:B ring) (h:real->B) M (kn:C ring) (f:(complex->complex)->C).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ 4 <= M /\
     field_of_fractions (level_n_ring M,kn) f
     ==> (!w. curve_place (k,qexp_function_field_c k (congruence_subgroup_1 M))
                          (laurent_const k) w /\
              &0 <
                  curve_ord (qexp_function_field_c k (congruence_subgroup_1 M))
                      w
                     (modular_jq k)
              ==> curve_ord (qexp_function_field_c k (congruence_subgroup_1 M))
                  w
                    (modular_jq k) = &3) /\
         (!w. curve_place (k,qexp_function_field_c k (congruence_subgroup_1 M))
                          (laurent_const k) w /\
              &0 <
                  curve_ord (qexp_function_field_c k (congruence_subgroup_1 M))
                      w
                     (ring_sub (laurent_field k) (modular_jq k)
                               (ring_of_num (laurent_field k) 1728))
              ==> curve_ord (qexp_function_field_c k (congruence_subgroup_1 M))
                  w
                    (ring_sub (laurent_field k) (modular_jq k)
                              (ring_of_num (laurent_field k) 1728)) = &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:B ring) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_CHAR_OF_RATIONAL_HOMOMORPHISM THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `congruence_subgroup_1 M`] GAMMA1_SUPERGROUP_FACTS)
  THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?io:B->complex. ring_homomorphism (k,complex_ring) io`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`rational_field`; `k:B ring`; `complex_ring`; `h:real->B`; `Cx`]
     ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                  COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                  CX_MUL];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:B ring,complex_ring) io` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension; FIELD_COMPLEX_RING] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LEVEL_N_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`M:num`; `kn:C ring`; `f:(complex->complex)->C`]
    LEVEL_N_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "st")
   (X_CHOOSE_THEN `sg:mat2->C->C` (fun th ->
      MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
       (zip ["gh"; "gi"; "s1"; "s3"; "s4"; "tr"; "fin"; "gal"]
            (CONJUNCTS th))))) THEN
  MP_TAC(ISPECL
   [`M:num`; `congruence_subgroup_1 M`; `k:B ring`; `h:real->B`;
    `io:B->complex`;
    `kn:C ring`; `f:(complex->complex)->C`]
   EXISTS_RINGHOM_LBC_QEXP_FIELD_LEVEL_N) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               GAMMAN_SUBSET_GAMMA1] THEN
  DISCH_THEN(X_CHOOSE_THEN `emb:(((1->num)->B)#((1->num)->B)->bool)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "embc")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "embfix"))))) THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier modular_group /\ b IN group_carrier modular_group
          ==> (sg:mat2->C->C) (ring_matrix_mul integer_ring a b) = sg a o sg b`
   (LABEL_TAC "smul") THENL
   [USE_THEN "gh" MP_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SL2Z_GROUP; GALOIS_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:mat2->C->C) (ring_matrix_1 integer_ring) = I /\
       sg (mat2_neg (ring_matrix_1 integer_ring)) = I`
  (CONJUNCTS_THEN2 (LABEL_TAC "sid") (LABEL_TAC "sneg")) THENL
   [USE_THEN "s4" (fun th ->
      SIMP_TAC[th; MAT2_ID_IN_SL2Z; MAT2_NEG_IN_SL2Z]) THEN
    REWRITE_TAC[MAT2_NEG_NEG] THEN
    MP_TAC(SPEC `M:num` SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP) THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm u. gm IN congruence_subgroup_1 M /\
           u IN
               ring_carrier
                   (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M))
           ==> (sg:mat2->C->C) gm
                ((emb:(((1->num)->B)#((1->num)->B)->bool)->C) u) = emb u`
  (LABEL_TAC "gfix") THENL
   [MAP_EVERY X_GEN_TAC
     [`gm:mat2`; `u:((1->num)->B)#((1->num)->B)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `gm IN group_carrier modular_group` ASSUME_TAC THENL
     [MP_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_1) THEN
      REWRITE_TAC[subgroup_of; SL2Z_GROUP; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "embfix"
     (MP_TAC o SPECL [`gm:mat2`; `(sg:mat2->C->C) gm`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN USE_THEN "st" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z];
        USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "s3" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y z. x IN group_carrier modular_group /\
       y IN group_carrier modular_group /\ z IN upper_halfplane
            ==> fractional_linear (ring_matrix_mul integer_ring x y) z =
                fractional_linear x (fractional_linear y z)`
  (LABEL_TAC "mm") THENL
   [REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g0 t0 a.
       g0 IN group_carrier modular_group /\ t0 IN upper_halfplane /\
           fractional_linear g0 t0 = t0 /\
       a IN group_carrier
             (galois_group
               (subfield_generated kn
                 ((f:(complex->complex)->C) level_n_jgen INSERT
                  IMAGE (f o level_n_const) (:complex)),kn) I) /\
       (!u. u IN
        ring_carrier
            (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M))
            ==> (sg:mat2->C->C) g0
                 (a ((emb:(((1->num)->B)#((1->num)->B)->bool)->C) u)) =
                a (emb u))
       ==> sg g0 = I`
  (LABEL_TAC "free") THENL
   [MAP_EVERY X_GEN_TAC [`g0:mat2`; `t0:complex`; `a:C->C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "fx"))))) THEN
    USE_THEN "gi" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:mat2`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    ABBREV_TAC `et =
        ring_matrix_mul integer_ring (mat2_adj d)
            (ring_matrix_mul integer_ring g0 d)` THEN
    POP_ASSUM(LABEL_TAC "det") THEN
    SUBGOAL_THEN
     `mat2_adj d IN group_carrier modular_group /\
         ring_matrix_mul integer_ring g0 d IN group_carrier modular_group /\
             et IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [mg_ig_expand "det" THEN
      SIMP_TAC[MAT2_ADJ_IN_SL2Z; MAT2_MUL_IN_SL2Z;
               ASSUME `(g0:mat2) IN
                   group_carrier modular_group`; ASSUME `(d:mat2) IN
                       group_carrier modular_group`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring d (mat2_adj d) =
         ring_matrix_1 integer_ring /\
      ring_matrix_mul integer_ring (mat2_adj d) d = ring_matrix_1 integer_ring`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MAT2_MUL_ADJ_RIGHT; MATCH_MP_TAC MAT2_MUL_ADJ_LEFT] THEN
      UNDISCH_TAC `(d:mat2) IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:mat2->C->C) et = sg (mat2_adj d) o sg g0 o sg d /\
      sg (mat2_adj d) o sg d = I /\ sg d o sg (mat2_adj d) = I`
    (CONJUNCTS_THEN2 (LABEL_TAC "set")
      (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2"))) THENL
     [REPEAT CONJ_TAC THENL
       [mg_ig_expand "det" THEN
        USE_THEN "smul" (fun th ->
          SIMP_TAC[th; ASSUME `mat2_adj d IN group_carrier modular_group`;
                   ASSUME `ring_matrix_mul integer_ring g0 (d:mat2) IN
                       group_carrier modular_group`;
                   ASSUME `(g0:mat2) IN
                       group_carrier modular_group`; ASSUME `(d:mat2) IN
                           group_carrier modular_group`]);
        USE_THEN "smul" (MP_TAC o SPECL [`mat2_adj d`; `d:mat2`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
        USE_THEN "smul" (MP_TAC o SPECL [`d:mat2`; `mat2_adj d`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u. u IN
         ring_carrier
             (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M))
          ==> (sg:mat2->C->C) et
               ((emb:(((1->num)->B)#((1->num)->B)->bool)->C) u) = emb u`
    ASSUME_TAC THENL
     [X_GEN_TAC `u:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
      USE_THEN "set" SUBST1_TAC THEN REWRITE_TAC[o_THM] THEN
      USE_THEN "fx"
       (MP_TAC o SPEC `u:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "p1" (MP_TAC o C AP_THM
       `(emb:(((1->num)->B)#((1->num)->B)->bool)->C) u`) THEN
      REWRITE_TAC[o_THM; I_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:B ring`; `M:num`; `kn:C ring`;
      `(f:(complex->complex)->C) o level_n_const`;
      `(f:(complex->complex)->C) level_n_jgen`; `sg:mat2->C->C`;
      `io:B->complex`; `emb:(((1->num)->B)#((1->num)->B)->bool)->C`;
      `et:mat2`] LEVEL_N_DESCENT_FIXER_LE) THEN
    REWRITE_TAC[o_THM] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`M:num`; `et:mat2`; `fractional_linear (mat2_adj d) t0`]
      EQ_ONE_OR_EQ_NEG_ONE_OF_MEM_GAMMA1_OF_SMUL_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `fractional_linear (mat2_adj d) t0 IN
          upper_halfplane` ASSUME_TAC THENL
       [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `mat2_adj d IN group_carrier modular_group` THEN
        REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
        DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN mg_ig_expand "det" THEN
      REMOVE_THEN "mm" (fun th ->
        MP_TAC(SPECL
         [`mat2_adj d`; `ring_matrix_mul integer_ring (g0:mat2) (d:mat2)`;
          `fractional_linear (mat2_adj d) t0`] th) THEN
        MP_TAC(SPECL
         [`g0:mat2`; `d:mat2`; `fractional_linear (mat2_adj d) t0`] th)) THEN
      MP_TAC(SPECL [`d:mat2`; `t0:complex`] MOEBIUS_ADJ_INVERSE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    REMOVE_THEN "set" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN
    DISCH_THEN(LABEL_TAC "e1") THEN
    REMOVE_THEN "p2" MP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN
    DISCH_THEN(LABEL_TAC "p2") THEN X_GEN_TAC `x:C` THEN
    (SUBGOAL_THEN
      `(sg:mat2->C->C) g0 x =
       sg d (sg (mat2_adj d) (sg g0 (sg d (sg (mat2_adj d) x))))`
     SUBST1_TAC THENL
      [USE_THEN "p2" (fun th -> REWRITE_TAC[th]);
       USE_THEN "e1" (fun th ->
         GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
       USE_THEN "p2" (fun th -> REWRITE_TAC[th])]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `kn:C ring`; `f:(complex->complex)->C`; `sg:mat2->C->C`]
   LEVEL_N_EXISTS_PLACE_ORD_JGEN_EQ_THREE_TWO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `4 <= M` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `W0:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "st0"))))
   (X_CHOOSE_THEN `W1:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "st1"))))) THEN
  ABBREV_TAC `rho = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` THEN
  POP_ASSUM(LABEL_TAC "drho") THEN
  SUBGOAL_THEN
   `rho IN upper_halfplane /\
       fractional_linear (ring_matrix_mul integer_ring sl2_s sl2_t) rho =
           rho /\
    ii IN upper_halfplane /\ fractional_linear sl2_s ii = ii`
  STRIP_ASSUME_TAC THENL
   [mg_ig_expand "drho" THEN REWRITE_TAC[MOEBIUS_ST_RHO; MOEBIUS_S_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
       (ring_matrix_mul integer_ring sl2_s sl2_t) IN
           group_carrier modular_group /\
    fractional_linear
        (ring_matrix_mul integer_ring
         (ring_matrix_mul integer_ring sl2_s sl2_t)
             (ring_matrix_mul integer_ring sl2_s sl2_t)) rho = rho`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ST_IN_SL2Z] THEN
    USE_THEN "mm"
    (MP_TAC o SPECL
     [`ring_matrix_mul integer_ring sl2_s sl2_t`; `ring_matrix_mul integer_ring
      sl2_s sl2_t`; `rho:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MAT2_ST_IN_SL2Z]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(io:B->complex) (ring_0 k) = Cx(&0) /\
    io (ring_of_num k 1728) = Cx(&1728)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `io:B->complex`]
      RING_HOMOMORPHISM_0) THEN
    MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `io:B->complex`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub kn ((f:(complex->complex)->C) level_n_jgen)
                (f (level_n_const (Cx(&0)))) = f level_n_jgen`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `kn:C ring`;
      `(f:(complex->complex)->C) o level_n_const`] RING_HOMOMORPHISM_0) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUB_RZERO THEN
    USE_THEN "tr" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_JQ_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SPEC `1728`)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
      `laurent_const (k:B ring)`; `modular_jq (k:B ring)`; `complex_ring`;
      `kn:C ring`; `(f:(complex->complex)->C) o level_n_const`;
      `io:B->complex`; `emb:(((1->num)->B)#((1->num)->B)->bool)->C`;
      `(f:(complex->complex)->C) level_n_jgen`; `ring_0 (k:B ring)`;
      `W0:C->bool`]
     CURVE_ZERO_ORDER_OF_GALOIS_EMBEDDING) THEN
    REWRITE_TAC[CONJUNCT1 COMPLEX_RING_CLAUSES; o_THM] THEN
    ASM_REWRITE_TAC[RING_0; ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                    INT_OF_NUM_LT; ARITH] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MAP_EVERY X_GEN_TAC [`s:C->C`; `a:C->C`] THEN STRIP_TAC THEN
    USE_THEN "st0" (MP_TAC o SPEC `s:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    REWRITE_TAC[] THEN USE_THEN "free" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`rho:complex`; `a:C->C`] THEN
    ASM_REWRITE_TAC[MAT2_ST_IN_SL2Z];
    MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
      `laurent_const (k:B ring)`; `modular_jq (k:B ring)`; `complex_ring`;
      `kn:C ring`; `(f:(complex->complex)->C) o level_n_const`;
      `io:B->complex`; `emb:(((1->num)->B)#((1->num)->B)->bool)->C`;
      `(f:(complex->complex)->C) level_n_jgen`; `ring_of_num (k:B ring) 1728`;
      `W1:C->bool`]
     CURVE_ZERO_ORDER_OF_GALOIS_EMBEDDING) THEN
    REWRITE_TAC[CONJUNCT1 COMPLEX_RING_CLAUSES; o_THM] THEN
    ASM_REWRITE_TAC[RING_OF_NUM; ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                    INT_OF_NUM_LT; ARITH] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MAP_EVERY X_GEN_TAC [`s:C->C`; `a:C->C`] THEN STRIP_TAC THEN
    USE_THEN "st1" (MP_TAC o SPEC `s:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    REWRITE_TAC[] THEN USE_THEN "free" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ii`; `a:C->C`] THEN
    ASM_REWRITE_TAC[MAT2_S_IN_SL2Z]]);;

let ORD_EQ_THREE_TWO_GAMMA1_ALGEBRAIC = prove
 (`!(k:B ring) (h:real->B) M.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ 4 <= M
     ==> (!w. curve_place (k,qexp_function_field_c k (congruence_subgroup_1 M))
                          (laurent_const k) w /\
              &0 <
                  curve_ord (qexp_function_field_c k (congruence_subgroup_1 M))
                      w
                     (modular_jq k)
              ==> curve_ord (qexp_function_field_c k (congruence_subgroup_1 M))
                  w
                    (modular_jq k) = &3) /\
         (!w. curve_place (k,qexp_function_field_c k (congruence_subgroup_1 M))
                          (laurent_const k) w /\
              &0 <
                  curve_ord (qexp_function_field_c k (congruence_subgroup_1 M))
                      w
                     (ring_sub (laurent_field k) (modular_jq k)
                               (ring_of_num (laurent_field k) 1728))
              ==> curve_ord (qexp_function_field_c k (congruence_subgroup_1 M))
                  w
                    (ring_sub (laurent_field k) (modular_jq k)
                              (ring_of_num (laurent_field k) 1728)) = &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `fraction_ring (level_n_ring M)`;
    `ring_fractionate (level_n_ring M)
       {a | ring_regular (level_n_ring M) a}`]
   ORD_EQ_THREE_TWO_GAMMA1_LEVEL_N) THEN
  ASM_SIMP_TAC[LEVEL_N_FIELD_OF_FRACTIONS]);;

(* ------------------------------------------------------------------------- *)
(* The orders 3 and 2 over every algebraically closed field of               *)
(* characteristic 0: a zero of j or of j - 1728 comes from a place over an   *)
(* algebraic closure of the rationals.                                       *)
(* ------------------------------------------------------------------------- *)

let ORD_EQ_THREE_TWO_LBC_GAMMA1 = prove
 (`!(k:B ring) (h:real->B) M.
       algebraically_closed_field k /\
       ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\ 4 <= M
       ==> let fb = laurent_base_change (rational_field,k) h
                     (qexp_function_field_c rational_field
                      (congruence_subgroup_1 M)) in
           modular_jq k IN ring_carrier fb
           ==> (!w. curve_place (k,fb) (laurent_const k) w /\
                    &0 < curve_ord fb w (modular_jq k)
                    ==> curve_ord fb w (modular_jq k) = &3) /\
               (!w. curve_place (k,fb) (laurent_const k) w /\
                    &0 < curve_ord fb w
                           (ring_sub (laurent_field k) (modular_jq k)
                              (ring_of_num (laurent_field k) 1728))
                    ==> curve_ord fb w
                          (ring_sub (laurent_field k) (modular_jq k)
                             (ring_of_num (laurent_field k) 1728)) = &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPEC `rational_field` EXISTS_ALGEBRAIC_CLOSURE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; algebraic_closure;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:(real#num)ring`; `j:real->real#num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field (c:(real#num)ring) /\
    ring_homomorphism (rational_field,c) (j:real->real#num)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_field`; `c:(real#num)ring`; `k:B ring`;
    `j:real->real#num`; `h:real->B`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `io:real#num->B` (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `ring_char (k:B ring) = 0 /\ ring_char (c:(real#num)ring) = 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_CHAR_OF_RATIONAL_HOMOMORPHISM THENL
     [EXISTS_TAC `h:real->B`; EXISTS_TAC `j:real->real#num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `congruence_subgroup_1 M`] GAMMA1_SUPERGROUP_FACTS)
  THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`c:(real#num)ring`; `congruence_subgroup_1 M`]
    QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:(real#num)ring`; `j:real->real#num`; `M:num`]
    ORD_EQ_THREE_TWO_GAMMA1_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "o3") (LABEL_TAC "o2")) THEN
  MP_TAC(ISPECL [`c:(real#num)ring`; `k:B ring`; `io:real#num->B`]
    MODULAR_JQ_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (c:(real#num)ring,k:B ring) io
      (ring_sub (laurent_field c) (modular_jq c)
                (ring_of_num (laurent_field c) 1728)) =
    ring_sub (laurent_field k) (modular_jq k)
             (ring_of_num (laurent_field k) 1728)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:(real#num)ring`; `k:B ring`; `io:real#num->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPECL
     [`modular_jq (c:(real#num)ring)`;
      `ring_of_num (laurent_field (c:(real#num)ring)) 1728`]
     (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
    ASM_SIMP_TAC[MODULAR_JQ; RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (laurent_field c) (modular_jq (c:(real#num)ring))
             (ring_of_num (laurent_field c) 1728) IN
    ring_carrier (qexp_function_field_c c (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:(real#num)ring`; `congruence_subgroup_1 M`]
      QEXP_FIELD_JQ_SUB_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o SPEC `1728` o CONJUNCT2) THEN
    MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `c:(real#num)ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place
       (k:B ring,qexp_function_field_c k (congruence_subgroup_1 M))
                    (laurent_const k) w
        ==> !f. f IN ring_carrier
                      (qexp_function_field_c (c:(real#num)ring)
                       (congruence_subgroup_1 M)) /\
                &0 <
                    curve_ord
                        (qexp_function_field_c k (congruence_subgroup_1 M)) w
                       (laurent_coeffmap (c,k) io f)
                ==> ?w0. curve_place
                    (c,qexp_function_field_c c (congruence_subgroup_1 M))
                                     (laurent_const c) w0 /\
                         curve_ord
                             (qexp_function_field_c k
                              (congruence_subgroup_1 M)) w
                           (laurent_coeffmap (c,k) io f) =
                         curve_ord
                             (qexp_function_field_c c
                              (congruence_subgroup_1 M)) w0 f`
  (LABEL_TAC "desc") THENL
   [X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN
    X_GEN_TAC `f:((1->num)->real#num)#((1->num)->real#num)->bool` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`c:(real#num)ring`; `k:B ring`; `io:real#num->B`; `congruence_subgroup_1
      M`;
      `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     EXISTS_PLACE_ALGEBRAIC_CLOSURE_ORD_COMP_EQ_OF_LBC) THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
     [EXISTS_TAC `f:((1->num)->real#num)#((1->num)->real#num)->bool` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `&0 <
           curve_ord
               (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)) w
              (laurent_coeffmap (c:(real#num)ring,k) io f)` THEN
      INT_ARITH_TAC;
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THEN
  X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  STRIP_TAC THEN
  USE_THEN "desc"
   (MP_TAC o SPEC `w:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THENL
   [DISCH_THEN(MP_TAC o SPEC `modular_jq (c:(real#num)ring)`);
    DISCH_THEN(MP_TAC o SPEC
     `ring_sub (laurent_field c) (modular_jq (c:(real#num)ring))
               (ring_of_num (laurent_field c) 1728)`)] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `w0:(((1->num)->real#num)#((1->num)->real#num)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  USE_THEN "eq" SUBST1_TAC THENL
   [USE_THEN "o3" MATCH_MP_TAC; USE_THEN "o2" MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "eq" (SUBST1_TAC o SYM) THEN
  FIRST_ASSUM ACCEPT_TAC);;

the_interface := mg_ig_ord32_saved_interface;;
type_invention_error := mg_ig_ord32_saved_tie;;
