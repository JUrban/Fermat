(* ========================================================================= *)
(* Lemmas for the image of a principal divisor under the reduction of        *)
(* places, with no new constant.                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

needs "FLT/ratfuncordinfty.ml";;
needs "FLT/curvebcnewplaces.ml";;

(* ------------------------------------------------------------------------- *)
(* Places of l over the places of k(X)                                       *)
(* ------------------------------------------------------------------------- *)

(* z lies in a place w when z - h a does, for a constant a                   *)
let CURVE_PLACE_SUB_CONST_IN = prove
 (`!k l (h:A->B) w z a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        z IN ring_carrier l /\ a IN ring_carrier k /\
        ring_sub l z (h a) IN w
        ==> z IN w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `z = ring_add l (ring_sub l z ((h:A->B) a)) (h a)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `z = ring_add (l:B ring) (ring_sub l z y) y`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[]]);;

(* At a place w, z - h a and z - h b in the maximal ideal force a = b        *)
let CURVE_PLACE_RESIDUE_CONST_UNIQUE = prove
 (`!k l (h:A->B) w z a b.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        z IN ring_carrier l /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ring_sub l z (h a) IN w /\
        (ring_sub l z (h a) = ring_0 l \/
         ~(ring_inv l (ring_sub l z (h a)) IN w)) /\
        ring_sub l z (h b) IN w /\
        (ring_sub l z (h b) = ring_0 l \/
         ~(ring_inv l (ring_sub l z (h b)) IN w))
        ==> a = b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`; `z:B`;
    `a:A`; `b:A`] VALUATION_SUBRING_RESIDUE_CONST_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC CURVE_PLACE_SUB_CONST_IN THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sums over fibres and supports                                             *)
(* ------------------------------------------------------------------------- *)

(* With l finite over some k(x0), an element has finitely many zeros and     *)
(* poles                                                                     *)
let CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x0 y.
        field_extension (k,l) h /\ transcendental_over (k,l) h x0 /\
        finite_extension
         (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
        y IN ring_carrier l
        ==> FINITE {w | curve_place (k,l) h w /\ ~(curve_ord l w y = &0)}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `y = ring_0 (l:B ring)` THENL
   [ASM_REWRITE_TAC[CURVE_ORD_0; EMPTY_GSPEC; FINITE_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w /\ ~(y IN w)} UNION
              {w | curve_place (k,l) (h:A->B) w /\ ~(ring_inv l y IN w)}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
    MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `x0:B` THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_inv l (y:B)`] CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(curve_ord l w (y:B) = &0)` THEN INT_ARITH_TAC);;

let CURVE_CONSTANT_REDUCTION_PLACE_SURJECTIVE = prove
 (`!k l k0 l0 (h:A->B) (h0:C->D) oo rho (r:(B->bool)->(D->bool)).
        curve_has_principal_divisors (k,l) h /\
        valuation_subring l oo /\
        ring_homomorphism (subring_generated l oo,l0) rho /\
        (!u. u IN ring_carrier l0 ==> ?y. y IN oo /\ rho y = u) /\
        (!f d. f IN oo /\ ~(rho f = ring_0 l0) /\
               d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
               (!w. curve_place (k,l) h w ==> dest_frag d w = curve_ord l w f)
               ==> !v. curve_place (k0,l0) h0 v
                       ==> dest_frag (frag_extend (frag_of o r) d) v =
                           curve_ord l0 v (rho f))
        ==> !v. curve_place (k0,l0) h0 v
                ==> ?w. curve_place (k,l) h w /\ r w = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `v:D->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?u:D. u IN ring_carrier l0 /\ ~(u IN v)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s t:D->bool. s SUBSET t /\ ~(s = t) ==> ?u. u IN t /\ ~(u IN s)`) THEN
    UNDISCH_TAC `curve_place (k0,l0) (h0:C->D) v` THEN
    SIMP_TAC[curve_place; valuation_subring; subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:D = ring_0 l0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `curve_place (k0,l0) (h0:C->D) v` THEN
    ASM_SIMP_TAC[curve_place; valuation_subring; subring_of];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:D`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l /\ ~(y = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ASSUME `(y:B) IN oo`) THEN
      UNDISCH_TAC `valuation_subring l (oo:B->bool)` THEN
      REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((rho:B->D) (ring_0 l) = ring_0 l0)` THEN
      REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      REWRITE_TAC[SUBRING_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(SPEC `y:B` (REWRITE_RULE[curve_has_principal_divisors]
    (ASSUME `curve_has_principal_divisors (k,l) (h:A->B)`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:B`; `d:(B->bool)frag`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `v:D->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(curve_ord l0 v ((rho:B->D) y) = &0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:C ring`; `l0:D ring`; `h0:C->D`; `v:D->bool`;
                   `(rho:B->D) y`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:D->bool) IN
    frag_support (frag_extend (frag_of o (r:(B->bool)->(D->bool))) d)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[frag_support; IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    (REWRITE_RULE[SUBSET] FRAG_SUPPORT_FRAG_EXTEND)) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; o_THM; FRAG_SUPPORT_OF; IN_SING] THEN
  UNDISCH_TAC `(d:(B->bool)frag) IN
    group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w})` THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  MESON_TAC[IN_SING]);;

let CURVE_CONSTANT_REDUCTION_PIC0_SURJECTIVE =
  let deg_push = prove
 (`!k l k0 l0 (h:A->B) (h0:C->D) (r:(B->bool)->(D->bool)) d.
        (!w. curve_place (k,l) h w
             ==> curve_place_degree (k0,l0) h0 (r w) =
                 curve_place_degree (k,l) h w) /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_divisor_degree (k0,l0) h0 (frag_extend (frag_of o r) d) =
            curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM;
              CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_SUB;
              CURVE_DIVISOR_DEGREE_OF; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]) in
  prove
 (`!k l k0 l0 (h:A->B) (h0:C->D) oo rho (r:(B->bool)->(D->bool)) pm.
        field l /\ field l0 /\
        curve_has_principal_divisors (k,l) h /\
        valuation_subring l oo /\
        ring_homomorphism (subring_generated l oo,l0) rho /\
        (!u. u IN ring_carrier l0 ==> ?y. y IN oo /\ rho y = u) /\
        (!w. curve_place (k,l) h w
             ==> curve_place_degree (k0,l0) h0 (r w) =
                 curve_place_degree (k,l) h w) /\
        (!f d. f IN oo /\ ~(rho f = ring_0 l0) /\
               d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
               (!w. curve_place (k,l) h w ==> dest_frag d w = curve_ord l w f)
               ==> !v. curve_place (k0,l0) h0 v
                       ==> dest_frag (frag_extend (frag_of o r) d) v =
                           curve_ord l0 v (rho f)) /\
        (!d. d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             curve_divisor_degree (k,l) h d = &0
             ==> pm (right_coset
                      (free_abelian_group {w | curve_place (k,l) h w})
                      (curve_principal_divisors (k,l) h INTER
                       {e | curve_divisor_degree (k,l) h e = &0}) d) =
                 right_coset
                  (free_abelian_group {w | curve_place (k0,l0) h0 w})
                  (curve_principal_divisors (k0,l0) h0 INTER
                   {e | curve_divisor_degree (k0,l0) h0 e = &0})
                  (frag_extend (frag_of o r) d))
        ==> !c. c IN group_carrier (curve_pic0 (k0,l0) h0)
                ==> ?b. b IN group_carrier (curve_pic0 (k,l) h) /\ pm b = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k0:C ring`; `l0:D ring`; `h:A->B`;
                 `h0:C->D`; `oo:B->bool`; `rho:B->D`;
                 `r:(B->bool)->(D->bool)`]
         CURVE_CONSTANT_REDUCTION_PLACE_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:(D->bool)->(B->bool)`) THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `c:(D->bool)frag->bool` THEN X_GEN_TAC `d:(D->bool)frag` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `!v:D->bool. v IN frag_support (d:(D->bool)frag)
               ==> curve_place (k0,l0) (h0:C->D) v`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(d:(D->bool)frag) IN
      group_carrier (free_abelian_group {w | curve_place (k0,l0) (h0:C->D) w})`
    THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `dd = frag_extend (frag_of o (s:(D->bool)->(B->bool))) d` THEN
  SUBGOAL_THEN `frag_extend (frag_of o (r:(B->bool)->(D->bool))) dd = d`
  ASSUME_TAC THENL
   [EXPAND_TAC "dd" THEN REWRITE_TAC[FRAG_EXTEND_COMPOSE] THEN
    GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[o_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(dd:(B->bool)frag) IN
    group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [EXPAND_TAC "dd" THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    W(MP_TAC o PART_MATCH lhand FRAG_SUPPORT_FRAG_EXTEND o lhand o snd) THEN
    MATCH_MP_TAC(SET_RULE
     `(t:(B->bool)->bool) SUBSET u ==> s SUBSET t ==> s SUBSET u`) THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; o_THM; FRAG_SUPPORT_OF] THEN
    REWRITE_TAC[SUBSET; IN_SING; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_divisor_degree (k,l) (h:A->B) dd = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k0:C ring`; `l0:D ring`;
                   `h:A->B`; `h0:C->D`; `r:(B->bool)->(D->bool)`;
                   `dd:(B->bool)frag`] deg_push) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
     (curve_principal_divisors (k,l) h INTER
      {e | curve_divisor_degree (k,l) h e = &0}) dd` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `dd:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;
