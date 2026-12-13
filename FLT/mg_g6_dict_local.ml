(* ========================================================================= *)
(* The local side of the dictionary between the Jacobian J_1(M) over an      *)
(* algebraic closure k of the rationals and the function field of X_1(M)     *)
(* over the unramified extensions K_r of Q_q inside an algebraically closed  *)
(* algebraic extension c of Q_q, for an embedding em of k into c.            *)
(*                                                                           *)
(* G6_PLACE_OF_EMBEDDING: every valuation subring of k over q is the place   *)
(* of an embedding of k into c (QBAR_PADIC_EMBEDDING_PLACE_EXISTS of         *)
(* FLT/gslocal.ml, with the rational field through h in the place of         *)
(* the prime subfield).                                                      *)
(*                                                                           *)
(* G6_DOM_INERTIA: a class of J_1(M) that has data over some K_r (a divisor  *)
(* d of the function field over K_r whose lift to c is equivalent to the     *)
(* lift of a divisor of the class) is fixed by the inertia group of the      *)
(* place of em. Proof: an element sg of the inertia group is induced by an   *)
(* automorphism t of c over Q_q (LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_       *)
(* SURJECTIVE); sg fixes the roots of unity of order prime to q              *)
(* (VALUATION_INERTIA_GROUP_ROOT_OF_UNITY), so t fixes those of c and        *)
(* hence K_r; the coefficient map of t then fixes the lift of d and carries  *)
(* the lift of a divisor e to the lift of the image of e under sg; so the    *)
(* lift of sg e - e is principal over c, and principal divisors descend      *)
(* between algebraically closed constant fields                              *)
(* (CURVE_BASE_CHANGE_PRINCIPAL_DESCENT_GEN).                                *)
(*                                                                           *)
(* The general lemmas are in the first section.                              *)
(* ========================================================================= *)

(* The files that this file needs, in an order in which each of them is      *)
(* read as in its own fresh load; the four files on local fields before      *)
(* FLT/gslocal.ml are named for that order only.                             *)
let mg_g6_dict_local_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "Elliptic/ecgalq.ml";;
type_invention_error := false;;
needs "FLT/xhdiamondcomm.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_absval.ml";;
type_invention_error := false;;
needs "FLT/localfield_qbarp.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_cyclo.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/gslocal.ml";;
type_invention_error := false;;
needs "FLT/valuationtr28.ml";;
type_invention_error := false;;
needs "FLT/curvebcprincipal.ml";;
type_invention_error := false;;
needs "FLT/curvepushpull.ml";;
type_invention_error := false;;
needs "FLT/modcurve_coeffaut.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_bc.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1bar.ml";;
type_invention_error := false;;
needs "FLT/mf_ssdiamond.ml";;
type_invention_error := mg_g6_dict_local_saved_tie;;

let mg_g6_dict_local_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An algebraically closed field that is algebraic over the rational field   *)
(* through h has characteristic 0 and is Galois over its prime subfield,     *)
(* with the same Galois group (the text of                                   *)
(* QBAR_SETTING_OF_RATIONAL_ALGEBRAIC of FLT/mg_det_inertia.ml with          *)
(* its consequences).                                                        *)
(* ------------------------------------------------------------------------- *)

let G6D_QBAR_FACTS = prove
 (`!(k:B ring) (h:real->B).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h
        ==> field k /\ ring_char k = 0 /\
            ring_homomorphism (rational_field,k) h /\
            galois_extension (subfield_generated k {},k) I /\
            galois_group (rational_field,k) h =
            galois_group (subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `qbar_setting (k:B ring)` MP_TAC THENL
     [ASM_REWRITE_TAC[QBAR_SETTING_ALGEBRAIC; algebraic_extension;
                      FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:real->B`; `rational_field`; `k:B ring`; `x:B`]
        ALGEBRAIC_OVER_RANGE) THEN
      ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES;
                      SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      SIMP_TAC[qbar_setting]];
    MATCH_MP_TAC GALOIS_GROUP_RATIONAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The image of a chain under a ring automorphism of l acting on subsets of  *)
(* l, at any subset: the value of the chain at the inverse image (the form   *)
(* of CURVE_DIVISOR_IMAGE_APPLY of FLT/curvegalois.ml at a set that          *)
(* need not be a place).                                                     *)
(* ------------------------------------------------------------------------- *)

let FRAG_EXTEND_IMAGE_ISOMORPHISMS_AT = prove
 (`!(l:B ring) s s' d vs.
        ring_isomorphisms (l,l) (s,s') /\
        (!w. w IN frag_support d ==> w SUBSET ring_carrier l) /\
        vs SUBSET ring_carrier l
        ==> dest_frag (frag_extend (frag_of o IMAGE s) d) vs =
            dest_frag d (IMAGE s' vs)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
  SUBGOAL_THEN
   `{x | x IN frag_support d /\ IMAGE (s:B->B) x = vs} =
    {x | x IN frag_support d /\ x = IMAGE (s':B->B) vs}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:B->bool` THEN
    ASM_CASES_TAC `(x:B->bool) IN frag_support d` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `x:B->bool`]
      RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `vs:B->bool`]
      RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `IMAGE (s':B->B) vs IN frag_support d` THENL
   [SUBGOAL_THEN
     `{x | x IN frag_support d /\ x = IMAGE (s':B->B) vs} = {IMAGE s' vs}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[];
      REWRITE_TAC[ISUM_SING]];
    SUBGOAL_THEN
     `{x | x IN frag_support d /\ x = IMAGE (s':B->B) vs} = {}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ISUM_CLAUSES] THEN
    UNDISCH_TAC `~(IMAGE (s':B->B) vs IN frag_support d)` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ========================================================================= *)
(* Section 2. The place of an embedding.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Every valuation subring of k over q is the place of an embedding of k     *)
(* into c: QBAR_PADIC_EMBEDDING_PLACE_EXISTS for a field that is algebraic   *)
(* over the rational field through h.                                        *)
(* ------------------------------------------------------------------------- *)

let G6_PLACE_OF_EMBEDDING = prove
 (`!(k:B ring) (h:real->B) (c:C ring) hq q v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ prime q /\
     algebraically_closed_field c /\
     algebraic_extension (padic_number_field q,c) hq /\
     valuation_lies_over k (v,m) q
     ==> ?em. ring_monomorphism (k,c) em /\
              v = {x | x IN ring_carrier k /\
                       em x IN padic_integral_closure q c hq}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] G6D_QBAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `valuation_lies_over (k:B ring) (v,m) q` THEN
  ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `q:num`; `v:B->bool`; `m:B->bool`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`]
    QBAR_PADIC_EMBEDDING_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `em:B->C`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  EXISTS_TAC `em:B->C` THEN
  ASM_REWRITE_TAC[padic_integral_closure; IN_ELIM_THM]);;

(* ========================================================================= *)
(* Section 3. The local setting.                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* What the setting gives for the fields: characteristic 0, the embeddings   *)
(* as ring homomorphisms, the Galois group over the two bases, and v with    *)
(* its maximal ideal as a place over q (PADIC_EMBEDDING_PLACE).              *)
(* ------------------------------------------------------------------------- *)

let G6D_SETTING_FACTS = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D).
        g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr)
        ==> field k /\ field c /\ ring_char k = 0 /\ ring_char c = 0 /\
            ring_homomorphism (rational_field,k) h /\
            ring_homomorphism (k,c) em /\
            ring_homomorphism (rational_field,c) (em o h) /\
            field_extension (rational_field,k) h /\
            galois_extension (subfield_generated k {},k) I /\
            galois_group (rational_field,k) h =
            galois_group (subfield_generated k {},k) I /\
            valuation_subring k v /\ valuation_lies_over k (v,m) q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[g6_setting; padic_integral_closure; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] G6D_QBAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_char (c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `em:B->C`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:B ring`; `em:B->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (rational_field,k) (h:real->B)` ASSUME_TAC
  THENL [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  ASM_SIMP_TAC[valuation_lies_over; INT_DIVIDES_REFL] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two small facts: a permutation of s that preserves membership in a        *)
(* subset v of s maps v onto v; q does not divide q^r - 1.                   *)
(* ------------------------------------------------------------------------- *)

let G6D_RING_AUTOMORPHISM_HOM = prove
 (`!r (f:A->A). ring_automorphism r f ==> ring_homomorphism (r,r) f`,
  MESON_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism]);;

let G6D_PERMUTES_IMAGE_EQ = prove
 (`!(f:B->B) s v.
        f permutes s /\ v SUBSET s /\
        (!x. x IN s ==> (f x IN v <=> x IN v))
        ==> IMAGE f v = v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_SURJECTIVE) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [permutes]) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN SET_TAC[]);;

let G6D_PRIME_EXP_SUB_1 = prove
 (`!q r. prime q /\ 0 < r
         ==> ~(q EXP r - 1 = 0) /\ ~(q divides (q EXP r - 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `?s. r = SUC s` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[num_CASES; LT_REFL]; ALL_TAC] THEN
  REWRITE_TAC[EXP] THEN
  SUBGOAL_THEN `2 <= q * q EXP s` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `q * 1` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `q * q EXP s - 1`; `1`] DIVIDES_ADD_REVR) THEN
  ASM_REWRITE_TAC[DIVIDES_ONE] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> n - 1 + 1 = n`] THEN
  REWRITE_TAC[NUMBER_RULE `(q:num) divides q * x`] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* An element sg of the inertia group of the place of em is induced by an    *)
(* automorphism t of c over Q_q that fixes every K_r pointwise: t exists by  *)
(* LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_SURJECTIVE; a root of unity of c of  *)
(* order prime to q is the image of one of k                                 *)
(* (ALGEBRAICALLY_CLOSED_FIELD_ROOTS_OF_UNITY_IMAGE), which sg fixes         *)
(* (VALUATION_INERTIA_GROUP_ROOT_OF_UNITY).                                  *)
(* ------------------------------------------------------------------------- *)

let G6D_INERTIA_LOCAL = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    sg.
        g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
        sg IN group_carrier(inertia_group (rational_field,k) h
                              (subring_generated k v) m)
        ==> ring_automorphism k sg /\
            ?t. ring_automorphism c t /\
                (!x. x IN ring_carrier k ==> t (em x) = em (sg x)) /\
                (!r z. 0 < r /\
                       z IN ring_carrier(padic_unramified_subfield q c hq r)
                       ==> t z = z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    REWRITE_RULE[padic_integral_closure; IN_ELIM_THM] o
    check (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MP_TAC(ISPECL [`h:real->B`; `rational_field`; `k:B ring`; `v:B->bool`;
                 `m:B->bool`; `sg:B->B`]
    VALUATION_SUBRING_INERTIA_GROUP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sg IN group_carrier(galois_group (subfield_generated k {},k) (I:B->B))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `IMAGE (sg:B->B) v = v` ASSUME_TAC THENL
   [MATCH_MP_TAC G6D_PERMUTES_IMAGE_EQ THEN
    EXISTS_TAC `ring_carrier (k:B ring)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:B ring`; `em:B->C`; `m:B->bool`; `sg:B->B`]
    LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_SURJECTIVE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:C->C` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
    check (fun th -> free_in `t:C->C` (concl th) &&
                     not(is_forall(concl th)))) THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `em:B->C`; `t:C->C`]
    LOCAL_GALOIS_TO_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:num`; `z:C`] THEN
  REWRITE_TAC[padic_unramified_subfield] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`t:C->C`; `\x:C. x`; `c:C ring`; `c:C ring`;
    `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
           (ring_carrier(padic_number_field q)) UNION
     {z | z IN ring_carrier c /\ ring_pow c z (q EXP r - 1) = ring_1 c}`]
    RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `z:C`) THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN MP_TAC)) THENL
   [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `em:B->C`; `q EXP r - 1`]
    ALGEBRAICALLY_CLOSED_FIELD_ROOTS_OF_UNITY_IMAGE) THEN
  ASM_SIMP_TAC[DIVIDES_ZERO; G6D_PRIME_EXP_SUB_1] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:real->B`; `rational_field`; `k:B ring`; `v:B->bool`;
                 `m:B->bool`; `q:num`; `q EXP r - 1`; `sg:B->B`; `x0:B`]
    VALUATION_INERTIA_GROUP_ROOT_OF_UNITY) THEN
  ASM_SIMP_TAC[G6D_PRIME_EXP_SUB_1] THEN ASM_SMT_TAC[]);;

(* ========================================================================= *)
(* Section 4. Coefficient maps on the function fields.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The coefficient map depends on the map of the constants only through its  *)
(* values on the constants; it commutes with maps of the constants that      *)
(* commute, and the coefficient map of a map that fixes the image of f fixes *)
(* the image of the coefficient map of f.                                    *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_EQ_ON_CARRIER = prove
 (`!(k:A ring) (k':B ring) (f:A->B) gq z.
        field k /\ z IN ring_carrier(laurent_field k) /\
        (!a. a IN ring_carrier k ==> f a = gq a)
        ==> laurent_coeffmap (k,k') f z = laurent_coeffmap (k,k') gq z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_coeffmap] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]);;

let LAURENT_COEFFMAP_COMMUTE = prove
 (`!(k:A ring) (k':B ring) (f:A->B) (s:A->A) (s':B->B) z.
        field k /\ field k' /\ ring_homomorphism (k,k') f /\
        ring_homomorphism (k,k) s /\ ring_homomorphism (k',k') s' /\
        (!a. a IN ring_carrier k ==> s' (f a) = f (s a)) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k',k') s' (laurent_coeffmap (k,k') f z) =
            laurent_coeffmap (k,k') f (laurent_coeffmap (k,k) s z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `k':B ring`; `f:A->B`; `s':B->B`;
                 `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFFMAP_COMPOSE) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `k':B ring`; `s:A->A`; `f:A->B`;
                 `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFFMAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_EQ_ON_CARRIER THEN
  ASM_REWRITE_TAC[o_THM]);;

let LAURENT_COEFFMAP_FIXED = prove
 (`!(k:A ring) (k':B ring) (f:A->B) (s':B->B) z.
        field k /\ field k' /\ ring_homomorphism (k,k') f /\
        ring_homomorphism (k',k') s' /\
        (!a. a IN ring_carrier k ==> s' (f a) = f a) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k',k') s' (laurent_coeffmap (k,k') f z) =
            laurent_coeffmap (k,k') f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `k':B ring`; `f:A->B`; `s':B->B`;
                 `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFFMAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_EQ_ON_CARRIER THEN
  ASM_REWRITE_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* On the function field of X_1(M) over a field k of characteristic 0: the   *)
(* coefficient map of an automorphism of k is an automorphism, semilinear    *)
(* over it (LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM), and the coefficient  *)
(* map of a homomorphism k -> k' maps the field over k into the field over   *)
(* k' (QEXP_FIELD_COEFFMAP_HOM).                                             *)
(* ------------------------------------------------------------------------- *)

let G6D_X1_COEFFMAP_AUTOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M (sg:B->B).
        field k /\ ring_homomorphism(rational_field,k) h /\
        ring_automorphism k sg
        ==> ring_automorphism (x1_function_field_bar k h M)
                              (laurent_coeffmap (k,k) sg) /\
            (!a. a IN ring_carrier k
                 ==> laurent_coeffmap (k,k) sg (laurent_const k a) =
                     laurent_const k (sg a))`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[x1_function_field_bar] THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[x1_function_field; x1_function_field_c;
                    QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD];
    MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism]]);;

let G6D_X1_COEFFMAP_HOM = prove
 (`!(k:A ring) (k':B ring) (gq:real->A) (f:A->B) M.
        field k /\ field k' /\ ring_homomorphism (rational_field,k) gq /\
        ring_homomorphism (k,k') f
        ==> ring_homomorphism
             (x1_function_field_bar k gq M,x1_function_field_bar k' (f o gq) M)
             (laurent_coeffmap (k,k') f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (rational_field,k') ((f:A->B) o (gq:real->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR; QEXP_FIELD_COEFFMAP_HOM]);;

(* ========================================================================= *)
(* Section 5. Lifts of divisors and semilinear automorphisms.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Places are subsets of the field; a divisor is supported on places and     *)
(* vanishes at every set that is not a place.                                *)
(* ------------------------------------------------------------------------- *)

let G6D_CURVE_PLACE_SUBSET = prove
 (`!k l (h:A->B) w. curve_place (k,l) h w ==> w SUBSET ring_carrier l`,
  REWRITE_TAC[curve_place; valuation_subring] THEN
  MESON_TAC[SUBRING_OF_IMP_SUBSET]);;

let G6D_DIVISOR_SUPPORT = prove
 (`!k l (h:A->B) d.
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> (!w. w IN frag_support d ==> curve_place (k,l) h w) /\
            (!w. w IN frag_support d ==> w SUBSET ring_carrier l) /\
            (!w. ~curve_place (k,l) h w ==> dest_frag d w = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[G6D_CURVE_PLACE_SUBSET; SUBSET];
    X_GEN_TAC `w:B->bool` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* K_r is a subfield of c that contains the image of the rational field.     *)
(* ------------------------------------------------------------------------- *)

let G6D_UNRAMIFIED_SUBFIELD = prove
 (`!(c:C ring) hq q r (gq:real->C).
        field c /\ ring_homomorphism (rational_field,c) gq
        ==> field (padic_unramified_subfield q c hq r) /\
            ring_carrier (padic_unramified_subfield q c hq r) SUBSET
            ring_carrier c /\
            ring_homomorphism (padic_unramified_subfield q c hq r,c) I /\
            ring_homomorphism
             (rational_field,padic_unramified_subfield q c hq r) gq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[padic_unramified_subfield] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `gq:real->C`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ;
                  RATIONAL_FIELD_CLAUSES] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN REWRITE_TAC[EMPTY_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The lift of divisors along j : l -> l' commutes with a pair of            *)
(* automorphisms s of l and S of l' with S o j = j o s (S semilinear over    *)
(* an automorphism of the constants of l').                                  *)
(* ------------------------------------------------------------------------- *)

let G6D_DIVISOR_LIFTS_IMAGE = prove
 (`!(k':C ring) (l':D ring) (h':C->D) (l:B ring) (j:B->D) s s1 sb sb1 t' d d'.
        ring_homomorphism (l,l') j /\
        ring_isomorphisms (l,l) (s,s1) /\
        ring_isomorphisms (l',l') (sb,sb1) /\
        ring_automorphism k' t' /\
        (!c. c IN ring_carrier k' ==> sb (h' c) = h' (t' c)) /\
        (!x. x IN ring_carrier l ==> sb (j x) = j (s x)) /\
        (!w. w IN frag_support d ==> w SUBSET ring_carrier l) /\
        curve_divisor_lifts (k',l') h' (l,j) d d'
        ==> curve_divisor_lifts (k',l') h' (l,j)
              (frag_extend (frag_of o IMAGE s) d)
              (frag_extend (frag_of o IMAGE sb) d')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_divisor_lifts] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_automorphism (l':D ring) sb /\ ring_automorphism l' sb1 /\
    ring_automorphism (l:B ring) s1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
    ASM_SMT_TAC[RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `t':C->C` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP G6D_CURVE_PLACE_SUBSET) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `d':(D->bool)frag`]
    G6D_DIVISOR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l':D ring`; `sb:D->D`; `sb1:D->D`; `d':(D->bool)frag`;
                 `w:D->bool`] FRAG_EXTEND_IMAGE_ISOMORPHISMS_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s1:B->B`; `d:(B->bool)frag`;
                 `{y | y IN ring_carrier l /\ (j:B->D) y IN w}`]
    FRAG_EXTEND_IMAGE_ISOMORPHISMS_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `curve_place (k',l') (h':C->D) (IMAGE (sb1:D->D) w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`sb:D->D`; `t':C->C`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (sb1:D->D) w` o check (fun th ->
    is_forall(concl th) && free_in `d':(D->bool)frag` (concl th) &&
    free_in `d:(B->bool)frag` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_RESTRICT_IMAGE THEN EXISTS_TAC `l':D ring` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s1:B->B`]
    RING_ISOMORPHISMS_SELF_IMP) THEN
  MP_TAC(ISPECL [`l':D ring`; `sb:D->D`; `sb1:D->D`]
    RING_ISOMORPHISMS_SELF_IMP) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The lift of a divisor d of l to d' has the values of d at the places      *)
(* over places of l and 0 at the other places: the form in which the         *)
(* descent theorems of FLT/curvebcprincipal.ml take a lift.                  *)
(* ------------------------------------------------------------------------- *)

let G6D_DIVISOR_LIFTS_VALUES = prove
 (`!k l (h:A->B) (k':C ring) (l':D ring) (h':C->D) (j:B->D) d d'.
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v}) /\
        curve_divisor_lifts (k',l') h' (l,j) d d'
        ==> d' IN group_carrier
                   (free_abelian_group {w | curve_place (k',l') h' w}) /\
            (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
                   {y | y IN ring_carrier l /\ j y IN w} = v
                   ==> dest_frag d' w = dest_frag d v) /\
            (!w. curve_place (k',l') h' w /\
                 (!v. curve_place (k,l) h v
                      ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
                 ==> dest_frag d' w = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_divisor_lifts] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
      G6D_DIVISOR_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The function fields of X_1(M) over k and over k' along a homomorphism f   *)
(* of the constants: the extension data of the constant field extension, in  *)
(* the form of the hypotheses of FLT/curvebcprincipal.ml (for fields of      *)
(* characteristic 0; the coefficient map is QEXP_FIELD_COEFFMAP_HOM).        *)
(* ------------------------------------------------------------------------- *)

let G6D_X1_EXTENSION = prove
 (`!(k:A ring) (k':B ring) (gq:real->A) (f:A->B) M.
        field k /\ field k' /\ ring_homomorphism (rational_field,k) gq /\
        ring_homomorphism (k,k') f /\ ~(M = 0)
        ==> field_extension (k,x1_function_field_bar k gq M)
                            (laurent_const k) /\
            field_extension (k',x1_function_field_bar k' (f o gq) M)
                            (laurent_const k') /\
            field_extension (k,k') f /\
            field_extension
             (x1_function_field_bar k gq M,x1_function_field_bar k' (f o gq) M)
             (laurent_coeffmap (k,k') f) /\
            (!a. a IN ring_carrier k
                 ==> laurent_coeffmap (k,k') f (laurent_const k a) =
                     laurent_const k' (f a)) /\
            (?x. transcendental_over (k,x1_function_field_bar k gq M)
                   (laurent_const k) x /\
                 finite_extension
                  (subfield_generated (x1_function_field_bar k gq M)
                    (x INSERT IMAGE (laurent_const k) (ring_carrier k)),
                   x1_function_field_bar k gq M) I) /\
            (?x. transcendental_over (k',x1_function_field_bar k' (f o gq) M)
                   (laurent_const k') x /\
                 finite_extension
                  (subfield_generated (x1_function_field_bar k' (f o gq) M)
                    (x INSERT IMAGE (laurent_const k') (ring_carrier k')),
                   x1_function_field_bar k' (f o gq) M) I) /\
            subfield_generated (x1_function_field_bar k' (f o gq) M)
             (IMAGE (laurent_const k') (ring_carrier k') UNION
              IMAGE (laurent_coeffmap (k,k') f)
                    (ring_carrier (x1_function_field_bar k gq M))) =
            x1_function_field_bar k' (f o gq) M /\
            curve_over (k,x1_function_field_bar k gq M) (laurent_const k) /\
            curve_over (k',x1_function_field_bar k' (f o gq) M)
                       (laurent_const k') /\
            ring_homomorphism (rational_field,k') (f o gq)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (rational_field,k') ((f:A->B) o (gq:real->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `gq:real->A`; `f:A->B`; `M:num`]
    G6D_X1_COEFFMAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_extension (k,x1_function_field_bar k gq M)
      (laurent_const (k:A ring)) /\
    field_extension (k',x1_function_field_bar k' (f o gq) M)
      (laurent_const (k':B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (x1_function_field_bar (k:A ring) gq M) /\
    field (x1_function_field_bar (k':B ring) (f o gq) M)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR_TRANSCENDENTAL;
               IS_CURVE_OVER_X1_FUNCTION_FIELD_BAR;
               LAURENT_COEFFMAP_CONST] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR] THEN
    MP_TAC(ISPECL
           [`k:A ring`; `k':B ring`; `f:A->B`; `congruence_subgroup_1 M`]
      QEXP_FUNCTION_FIELD_C_LAURENT_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[laurent_base_change; SUBFIELD_GENERATED_IDEMPOT]]);;

(* ------------------------------------------------------------------------- *)
(* Lifts of divisors are compatible with differences; the function field of  *)
(* X_1(M) over k lies in the Laurent series field; a class of Pic0 is the    *)
(* coset of each of its divisors (CURVE_PIC0_COSET_MEMBER).                  *)
(* ------------------------------------------------------------------------- *)

let G6D_DIVISOR_LIFTS_DIV = prove
 (`!(k':C ring) (l':D ring) (h':C->D) (l:B ring) (j:B->D) P a a' b b'.
        curve_divisor_lifts (k',l') h' (l,j) a a' /\
        curve_divisor_lifts (k',l') h' (l,j) b b'
        ==> curve_divisor_lifts (k',l') h' (l,j)
              (group_div (free_abelian_group P) a b)
              (group_div (free_abelian_group {w | curve_place (k',l') h' w})
                         a' b')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_divisor_lifts] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; DEST_FRAG_ADD;
                DEST_FRAG_NEG] THEN
    ASM_SIMP_TAC[]]);;

let G6D_X1_SUBSET_LAURENT = prove
 (`!(k:B ring) (h:real->B) M x.
        x IN ring_carrier(x1_function_field_bar k h M)
        ==> x IN ring_carrier(laurent_field k)`,
  REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

let G6D_PIC0_CLASS_MEMBER = prove
 (`!k l (h:A->B) x d.
        field l /\ x IN group_carrier(curve_pic0 (k,l) h) /\ d IN x
        ==> d IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) h w}) /\
            curve_divisor_degree (k,l) h d = &0 /\
            x = right_coset (free_abelian_group {w | curve_place (k,l) h w})
                  (curve_principal_divisors (k,l) h INTER
                   {e | curve_divisor_degree (k,l) h e = &0}) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?d0. d0 IN group_carrier
                (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
         curve_divisor_degree (k,l) h d0 = &0 /\
         x = right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d0`
  MP_TAC THENL
   [UNDISCH_TAC `x IN group_carrier(curve_pic0 (k,l) (h:A->B))` THEN
    ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d0:(B->bool)frag`;
                 `d:(B->bool)frag`] CURVE_PIC0_COSET_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Principal divisors descend from the function field of X_1(M) over c to    *)
(* the one over k, for algebraically closed k and c: CURVE_BASE_CHANGE_      *)
(* PRINCIPAL_DESCENT_GEN with the extension data above.                      *)
(* ------------------------------------------------------------------------- *)

let G6D_X1_PRINCIPAL_DESCENT = prove
 (`!(k:B ring) (c:C ring) (h:real->B) (em:B->C) M d d'.
        algebraically_closed_field k /\ algebraically_closed_field c /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,c) em /\ ~(M = 0) /\
        d IN group_carrier
              (free_abelian_group
                {v | curve_place (k,x1_function_field_bar k h M)
                                 (laurent_const k) v}) /\
        curve_divisor_lifts (c,x1_function_field_bar c (em o h) M)
          (laurent_const c)
          (x1_function_field_bar k h M,laurent_coeffmap (k,c) em) d d' /\
        d' IN curve_principal_divisors
               (c,x1_function_field_bar c (em o h) M) (laurent_const c)
        ==> d IN curve_principal_divisors
                  (k,x1_function_field_bar k h M) (laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ field (c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`]
    G6D_X1_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `laurent_const (k:B ring)`; `c:C ring`;
    `x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M`;
    `laurent_const (c:C ring)`;
    `laurent_coeffmap (k:B ring,c:C ring) (em:B->C)`;
    `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `d':((((1->num)->C)#((1->num)->C)->bool)->bool)frag`]
    G6D_DIVISOR_LIFTS_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`; `c:C ring`;
    `x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M`;
    `laurent_const (k:B ring)`; `laurent_const (c:C ring)`; `em:B->C`;
    `laurent_coeffmap (k:B ring,c:C ring) (em:B->C)`;
    `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `d':((((1->num)->C)#((1->num)->C)->bool)->bool)frag`]
    CURVE_BASE_CHANGE_PRINCIPAL_DESCENT_GEN) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 6. Transport and uniqueness of data of classes.                   *)
(* ========================================================================= *)

new_type_abbrev("g6d_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("g6d_lc",`:((1->num)->C)#((1->num)->C)->bool`);;

(* ------------------------------------------------------------------------- *)
(* TRANSPORT. Let s0, tk, tc be automorphisms of the function fields f0, fk, *)
(* fc of X_1(M) over k, K_r, c, semilinear over automorphisms sg, tr, t of   *)
(* the constants, and compatible with the two coefficient maps into fc. If   *)
(* the class y has the data (d,f) over K_r, the image of y under s0 has the  *)
(* data (tk d, tk f). (Used with the coefficient maps of Galois              *)
(* automorphisms and with the diamond automorphisms.)                        *)
(* ------------------------------------------------------------------------- *)

let G6D_LEVEL_DATA_TRANSPORT = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n kr y d f
    (sg:B->B) (t:C->C) (tr:C->C) s0 s1 tc tc1 tk tk1 f0 fc fk.
        x1_function_field_bar k h M = f0 /\
        x1_function_field_bar c (em o h) M = fc /\
        x1_function_field_bar kr (em o h) M = fk /\
        field_extension (k,f0) (laurent_const k) /\
        field_extension (kr,fk) (laurent_const kr) /\
        field_extension (c,fc) (laurent_const c) /\
        ring_homomorphism (f0,fc) (laurent_coeffmap (k,c) em) /\
        ring_homomorphism (fk,fc) (laurent_coeffmap (kr,c) I) /\
        ring_isomorphisms (f0,f0) (s0,s1) /\ ring_automorphism k sg /\
        (!a. a IN ring_carrier k
             ==> s0 (laurent_const k a) = laurent_const k (sg a)) /\
        ring_isomorphisms (fk,fk) (tk,tk1) /\ ring_automorphism kr tr /\
        (!a. a IN ring_carrier kr
             ==> tk (laurent_const kr a) = laurent_const kr (tr a)) /\
        ring_isomorphisms (fc,fc) (tc,tc1) /\ ring_automorphism c t /\
        (!a. a IN ring_carrier c
             ==> tc (laurent_const c a) = laurent_const c (t a)) /\
        (!x. x IN ring_carrier f0
             ==> tc (laurent_coeffmap (k,c) em x) =
                 laurent_coeffmap (k,c) em (s0 x)) /\
        (!x. x IN ring_carrier fk
             ==> tc (laurent_coeffmap (kr,c) I x) =
                 laurent_coeffmap (kr,c) I (tk x)) /\
        jone_level_data (k,h) (c,em) M n kr (y,d,f)
        ==> jone_level_data (k,h) (c,em) M n kr
              (IMAGE (frag_extend (frag_of o IMAGE s0)) y,
               frag_extend (frag_of o IMAGE tk) d,
               tk f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [jone_level_data]) THEN
  REWRITE_TAC[jone_level_data] THEN
  ASM_REWRITE_TAC[jone; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e0:(g6d_lb->bool)frag`
    (X_CHOOSE_THEN `dc:(g6d_lc->bool)frag`
      (X_CHOOSE_THEN `ec:(g6d_lc->bool)frag`
        (X_CHOOSE_THEN `u:g6d_lc` STRIP_ASSUME_TAC))) o
    check (is_exists o concl)) THEN
  SUBGOAL_THEN
   `field (f0:g6d_lb ring) /\ field (fk:g6d_lc ring) /\
    field (fc:g6d_lc ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism (f0:g6d_lb ring) s0 /\
    ring_automorphism (fk:g6d_lc ring) tk /\
    ring_automorphism (fc:g6d_lc ring) tc`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP RING_ISOMORPHISMS_SELF_IMP th)
    with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
                 `d:(g6d_lc->bool)frag`] G6D_DIVISOR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `y:(g6d_lb->bool)frag->bool`; `e0:(g6d_lb->bool)frag`]
    G6D_PIC0_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `e0:(g6d_lb->bool)frag`] G6D_DIVISOR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dc IN group_carrier(free_abelian_group
           {w | curve_place (c,fc) (laurent_const (c:C ring)) w}) /\
    ec IN group_carrier(free_abelian_group
           {w | curve_place (c,fc) (laurent_const (c:C ring)) w})`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [curve_divisor_lifts])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
                 `dc:(g6d_lc->bool)frag`] G6D_DIVISOR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
                 `ec:(g6d_lc->bool)frag`] G6D_DIVISOR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                   `s0:g6d_lb->g6d_lb`; `sg:B->B`]
      CURVE_PIC0_IMAGE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `tr:C->C` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
                   `tk:g6d_lc->g6d_lc`; `tr:C->C`; `d:(g6d_lc->bool)frag`]
      CURVE_DIVISOR_DEGREE_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    POP_ASSUM(MP_TAC o AP_TERM `tk1:g6d_lc->g6d_lc`) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP G6D_CURVE_PLACE_SUBSET) THEN
    MP_TAC(ISPECL [`fk:g6d_lc ring`; `tk:g6d_lc->g6d_lc`;
                   `tk1:g6d_lc->g6d_lc`; `d:(g6d_lc->bool)frag`;
                   `w:g6d_lc->bool`] FRAG_EXTEND_IMAGE_ISOMORPHISMS_AT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `curve_place (kr,fk) (laurent_const (kr:C ring))
                  (IMAGE (tk1:g6d_lc->g6d_lc) w)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
      MAP_EVERY EXISTS_TAC [`tk:g6d_lc->g6d_lc`; `tr:C->C`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
                   `tk:g6d_lc->g6d_lc`; `IMAGE (tk1:g6d_lc->g6d_lc) w`;
                   `f:g6d_lc`] CURVE_ORD_IMAGE) THEN
    MP_TAC(ISPECL [`fk:g6d_lc ring`; `tk:g6d_lc->g6d_lc`;
                   `tk1:g6d_lc->g6d_lc`; `w:g6d_lc->bool`]
      RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`frag_extend (frag_of o IMAGE (s0:g6d_lb->g6d_lb)) e0`;
    `frag_extend (frag_of o IMAGE (tc:g6d_lc->g6d_lc)) dc`;
    `frag_extend (frag_of o IMAGE (tc:g6d_lc->g6d_lc)) ec`;
    `(tc:g6d_lc->g6d_lc) u`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC G6D_DIVISOR_LIFTS_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`tk1:g6d_lc->g6d_lc`; `tc1:g6d_lc->g6d_lc`; `t:C->C`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC G6D_DIVISOR_LIFTS_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`s1:g6d_lb->g6d_lb`; `tc1:g6d_lc->g6d_lc`; `t:C->C`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    POP_ASSUM(MP_TAC o AP_TERM `tc1:g6d_lc->g6d_lc`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP G6D_CURVE_PLACE_SUBSET) THEN
  MP_TAC(ISPECL [`fc:g6d_lc ring`; `tc:g6d_lc->g6d_lc`;
                 `tc1:g6d_lc->g6d_lc`; `dc:(g6d_lc->bool)frag`;
                 `w:g6d_lc->bool`] FRAG_EXTEND_IMAGE_ISOMORPHISMS_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`fc:g6d_lc ring`; `tc:g6d_lc->g6d_lc`;
                 `tc1:g6d_lc->g6d_lc`; `ec:(g6d_lc->bool)frag`;
                 `w:g6d_lc->bool`] FRAG_EXTEND_IMAGE_ISOMORPHISMS_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `curve_place (c,fc) (laurent_const (c:C ring))
                (IMAGE (tc1:g6d_lc->g6d_lc) w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`tc:g6d_lc->g6d_lc`; `t:C->C`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
                 `tc:g6d_lc->g6d_lc`; `IMAGE (tc1:g6d_lc->g6d_lc) w`;
                 `u:g6d_lc`] CURVE_ORD_IMAGE) THEN
  MP_TAC(ISPECL [`fc:g6d_lc ring`; `tc:g6d_lc->g6d_lc`;
                 `tc1:g6d_lc->g6d_lc`; `w:g6d_lc->bool`]
    RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* UNIQUENESS. Two classes of J_1(M) with data on the same divisor d over    *)
(* K_r are equal: the lifts of their divisors are both equivalent to the     *)
(* lift of d, so the lift of the difference is principal over c, and         *)
(* principal divisors descend (G6D_X1_PRINCIPAL_DESCENT).                    *)
(* ------------------------------------------------------------------------- *)

let G6D_LEVEL_DATA_UNIQUE = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n n' kr y y' d f f'.
        algebraically_closed_field k /\ algebraically_closed_field c /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,c) em /\ ~(M = 0) /\
        jone_level_data (k,h) (c,em) M n kr (y,d,f) /\
        jone_level_data (k,h) (c,em) M n' kr (y',d,f')
        ==> y = y'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jone_level_data; jone; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `f0 = x1_function_field_bar (k:B ring) h M` THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ field (c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `field (f0:g6d_lb ring) /\ field (fc:g6d_lc ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`]
      G6D_X1_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec IN group_carrier(free_abelian_group
           {w | curve_place (c,fc) (laurent_const (c:C ring)) w}) /\
    ec' IN group_carrier(free_abelian_group
           {w | curve_place (c,fc) (laurent_const (c:C ring)) w}) /\
    (!w. curve_place (c,fc) (laurent_const (c:C ring)) w
         ==> dest_frag (dc:(g6d_lc->bool)frag) w = dest_frag dc' w)`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [curve_divisor_lifts])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `y:(g6d_lb->bool)frag->bool`; `e:(g6d_lb->bool)frag`]
    G6D_PIC0_CLASS_MEMBER) THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `y':(g6d_lb->bool)frag->bool`; `e':(g6d_lb->bool)frag`]
    G6D_PIC0_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`free_abelian_group
      {w | curve_place (k,f0) (laurent_const (k:B ring)) w}`;
    `curve_principal_divisors (k,f0) (laurent_const (k:B ring)) INTER
     {x | curve_divisor_degree (k,f0) (laurent_const k) x = &0}`;
    `e:(g6d_lb->bool)frag`; `e':(g6d_lb->bool)frag`] RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; CURVE_DIVISOR_DEGREE_ADD;
                CURVE_DIVISOR_DEGREE_NEG] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`;
    `group_div (free_abelian_group
       {w | curve_place (k,f0) (laurent_const (k:B ring)) w})
       (e:(g6d_lb->bool)frag) e'`;
    `group_div (free_abelian_group
       {w | curve_place (c,fc) (laurent_const (c:C ring)) w})
       (ec:(g6d_lc->bool)frag) ec'`] G6D_X1_PRINCIPAL_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC G6D_DIVISOR_LIFTS_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_div fc (u':g6d_lc) u` THEN
  ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
  X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
                 `w:g6d_lc->bool`; `u':g6d_lc`; `u:g6d_lc`]
    CURVE_ORD_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; DEST_FRAG_ADD;
              DEST_FRAG_NEG] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:g6d_lc->bool` o check (fun th ->
    is_forall(concl th) &&
    (free_in `dc:(g6d_lc->bool)frag` (concl th) ||
     free_in `dc':(g6d_lc->bool)frag` (concl th))))) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* Section 7. The inertia group fixes the classes that have data.            *)
(* ========================================================================= *)

let G6_DOM_INERTIA = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    p e y gr sg.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
     prime p /\ ~(p = q) /\
     g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e) y gr /\
     sg IN group_carrier(inertia_group (rational_field,k) h
                           (subring_generated k v) m)
     ==> IMAGE (frag_extend (frag_of o
                  IMAGE (laurent_coeffmap (k,k) sg))) y = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
    `em:B->C`; `kf:D ring`; `pr:C->D`; `sg:B->B`] G6D_INERTIA_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `t:C->C` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  SUBGOAL_THEN
   `algebraically_closed_field (k:B ring) /\
    algebraically_closed_field (c:C ring) /\ ~(M = 0)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [g6_rho]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `d:(g6d_lc->bool)frag`
    (X_CHOOSE_THEN `f:g6d_lc`
      (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))))) THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq r` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC `f0 = x1_function_field_bar (k:B ring) h M` THEN
  MP_TAC(ISPECL [`c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `q:num`; `r:num`; `(em:B->C) o (h:real->B)`]
    G6D_UNRAMIFIED_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,k) (sg:B->B) /\ ring_homomorphism (c,c) (t:C->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[G6D_RING_AUTOMORPHISM_HOM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`c:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`]
    G6D_X1_COEFFMAP_HOM) THEN
  MP_TAC(ISPECL [`kr:C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`;
                 `I:C->C`; `M:num`] G6D_X1_COEFFMAP_HOM) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `(em:B->C) o (h:real->B)`; `M:num`; `t:C->C`]
    G6D_X1_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_TAC `tc1:g6d_lc->g6d_lc` o
     REWRITE_RULE[ring_automorphism; ring_isomorphism]) ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `sg:B->B`]
    G6D_X1_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_TAC `s1:g6d_lb->g6d_lb` o
     REWRITE_RULE[ring_automorphism; ring_isomorphism]) ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_isomorphisms (fk,fk) ((I:g6d_lc->g6d_lc),I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_isomorphisms; I_THM] THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (f0:g6d_lb ring)
        ==> laurent_coeffmap (c,c) (t:C->C)
              (laurent_coeffmap (k,c) (em:B->C) x) =
            laurent_coeffmap (k,c) em (laurent_coeffmap (k,k) (sg:B->B) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:g6d_lb` THEN EXPAND_TAC "f0" THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP G6D_X1_SUBSET_LAURENT) THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_COMMUTE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (fk:g6d_lc ring)
        ==> laurent_coeffmap (c,c) (t:C->C)
              (laurent_coeffmap (kr,c) (I:C->C) x) =
            laurent_coeffmap (kr,c) I x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:g6d_lc` THEN EXPAND_TAC "fk" THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP G6D_X1_SUBSET_LAURENT) THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_FIXED THEN ASM_REWRITE_TAC[I_THM] THEN
    EXPAND_TAC "kr" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `p EXP e`;
    `kr:C ring`; `y:(g6d_lb->bool)frag->bool`; `d:(g6d_lc->bool)frag`;
    `f:g6d_lc`; `sg:B->B`; `t:C->C`; `I:C->C`;
    `laurent_coeffmap (k:B ring,k) sg`; `s1:g6d_lb->g6d_lb`;
    `laurent_coeffmap (c:C ring,c) t`; `tc1:g6d_lc->g6d_lc`;
    `I:g6d_lc->g6d_lc`; `I:g6d_lc->g6d_lc`;
    `f0:g6d_lb ring`; `fc:g6d_lc ring`; `fk:g6d_lc ring`]
    G6D_LEVEL_DATA_TRANSPORT) THEN
  ASM_REWRITE_TAC[I_THM; FRAG_EXTEND_IMAGE_I; RING_AUTOMORPHISM_I] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `p EXP e`;
    `p EXP e`; `kr:C ring`;
    `IMAGE (frag_extend (frag_of o
        IMAGE (laurent_coeffmap (k:B ring,k) sg)))
       (y:(g6d_lb->bool)frag->bool)`;
    `y:(g6d_lb->bool)frag->bool`; `d:(g6d_lc->bool)frag`;
    `f:g6d_lc`; `f:g6d_lc`] G6D_LEVEL_DATA_UNIQUE) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 8. K_r with its valuation ring and residue map.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The integers of c meet K_r in a valuation subring of K_r                  *)
(* (VALUATION_SUBRING_SUBFIELD), and a residue map of the integers of c      *)
(* restricts to a residue map of it.                                         *)
(* ------------------------------------------------------------------------- *)

let G6D_KR_VALUATION = prove
 (`!(c:C ring) hq q r (kf:D ring) (pr:C->D).
        prime q /\ algebraic_extension (padic_number_field q,c) hq /\
        valuation_residue_map (c,padic_integral_closure q c hq) (kf,pr)
        ==> valuation_subring c (padic_integral_closure q c hq) /\
            valuation_subring (padic_unramified_subfield q c hq r)
              (padic_integral_closure q c hq INTER
               ring_carrier(padic_unramified_subfield q c hq r)) /\
            valuation_residue_map
              (padic_unramified_subfield q c hq r,
               padic_integral_closure q c hq INTER
               ring_carrier(padic_unramified_subfield q c hq r)) (kf,pr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `valuation_subring (c:C ring) (padic_integral_closure q c hq)`
  ASSUME_TAC THENL
   [REWRITE_TAC[padic_integral_closure] THEN
    MATCH_MP_TAC PADIC_ALGEBRAIC_EXTENSION_VALUATION_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `oc = padic_integral_closure q (c:C ring) hq` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [valuation_subring])
  THEN
  SUBGOAL_THEN
   `ring_carrier (padic_unramified_subfield q (c:C ring) hq r)
    subfield_of c /\
    subfield_generated c
     (ring_carrier (padic_unramified_subfield q c hq r)) =
    padic_unramified_subfield q c hq r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[padic_unramified_subfield] THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq r` THEN
  MP_TAC(ISPECL [`c:C ring`; `oc:C->bool`;
                 `valuation_nonunits (c:C ring) oc`;
                 `ring_carrier (kr:C ring)`] VALUATION_SUBRING_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    REWRITE_TAC[valuation_nonunits];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `oc INTER ring_carrier (kr:C ring)`;
                 `valuation_nonunits (c:C ring) oc INTER ring_carrier kr`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[GSYM valuation_nonunits] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `oc subring_of (c:C ring) /\
    (oc INTER ring_carrier kr) subring_of (kr:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  UNDISCH_TAC `valuation_residue_map (c:C ring,oc) (kf:D ring,pr:C->D)` THEN
  REWRITE_TAC[valuation_residue_map] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (subring_generated (c:C ring) oc,kf:D ring) pr` THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "kr" THEN
    REWRITE_TAC[padic_unramified_subfield; CONJUNCT2 SUBFIELD_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN SMT_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_binary "INTER" (lhs(concl th)))) THEN
    ASM_SIMP_TAC[IN_INTER]]);;

the_interface := mg_g6_dict_local_saved_interface;;
type_invention_error := mg_g6_dict_local_saved_tie;;
