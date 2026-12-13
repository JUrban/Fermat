(* ========================================================================= *)
(* Pushforward and pullback of divisors along finite maps of function        *)
(* fields, correspondences, and the induced maps on Pic0.                    *)
(*                                                                           *)
(* For field maps h:k->l and j:l->l', curve_divisor_pushforward (l,l') j     *)
(* sends a place w of l' to its restriction R(w) = {x | x IN ring_carrier l  *)
(* /\ j x IN w} with multiplicity times the inertia degree f(w), and         *)
(* curve_divisor_pullback (k,l,l') h j gives a place w of l' over k (via     *)
(* j o h) the ramification index e(w) times the multiplicity of R(w). For l' *)
(* finite over l the pullback has                                            *)
(* finite support and that value at each place (the formula lemma            *)
(* CURVE_DIVISOR_PULLBACK, used instead of unfolding mk_frag). Both maps are *)
(* homomorphisms of the divisor groups; deg of the pushforward is deg        *)
(* (CURVE_DIVISOR_DEGREE_PUSHFORWARD), deg of the pullback is [l':l] deg     *)
(* (CURVE_DIVISOR_DEGREE_PULLBACK), principal divisors pull back to          *)
(* principal divisors, both are functorial in towers                         *)
(* (CURVE_DIVISOR_PUSHFORWARD_TRANS, _PULLBACK_TRANS), pushforward after     *)
(* pullback is multiplication by [l':l] (CURVE_DIVISOR_PUSHFORWARD_          *)
(* PULLBACK), and both commute with automorphism pairs intertwining the maps *)
(* (CURVE_DIVISOR_PUSHFORWARD_IMAGE, _PULLBACK_IMAGE). The correspondence of *)
(* phi and psi is the pushforward along psi after the pullback along phi (no *)
(* constant; CURVE_CORRESPONDENCE_SINGLE, _IMAGE, _COMPOSE). The maps on     *)
(* Pic0 (CURVE_PIC0_PULLBACK, _PUSHFORWARD, _CORRESPONDENCE) send a class c  *)
(* to the class of the image of @d. d IN c. The fundamental identities enter *)
(* as hypotheses written out (CURVE_FUNDAMENTAL_IDENTITY_DEGREE and          *)
(* CURVE_FUNDAMENTAL_IDENTITY give them for separable extensions), and the   *)
(* norm formula only through its consequence that principal divisors push    *)
(* forward to principal divisors (curvenorm.ml proves it for separable       *)
(* extensions).                                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 47 theorems of this file are kept.  *)

needs "FLT/curvefundid.ml";;

(* ------------------------------------------------------------------------- *)
(* The constants                                                             *)
(* ------------------------------------------------------------------------- *)

(* The place w of l' goes to its restriction {x | x IN ring_carrier l /\ j x *)
(* IN w}, with multiplicity times the inertia degree f of w over it.         *)
let curve_divisor_pushforward = new_definition
 `curve_divisor_pushforward (l:B ring,l':C ring) (j:B->C)
                            (d:(C->bool)frag) =
        frag_extend
         (\w. frag_cmul
               (&(residue_degree
                   (subring_generated l
                     {x | x IN ring_carrier l /\ j x IN w},
                    subring_generated l' w) j
                   {y | y IN w /\
                        (y = ring_0 l' \/ ~(ring_inv l' y IN w))}))
               (frag_of {x | x IN ring_carrier l /\ j x IN w}))
         d`;;

(* A place w of l' over k gets the ramification index e of w over its        *)
(* restriction times the multiplicity of the restriction; the support is     *)
(* finite for l' finite over l (CURVE_PLACE_RESTRICT_FIBER_FINITE). Proofs   *)
(* use the formula lemma CURVE_DIVISOR_PULLBACK, not mk_frag.                *)
let curve_divisor_pullback = new_definition
 `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B) (j:B->C)
                         (d:(B->bool)frag) =
        mk_frag
         (\w. if curve_place (k,l') (j o h) w
              then &(ramification_index
                      (subring_generated l
                        {x | x IN ring_carrier l /\ j x IN w},
                       subring_generated l' w) j
                      {y | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
                   dest_frag d {x | x IN ring_carrier l /\ j x IN w}
              else &0)`;;

(* ------------------------------------------------------------------------- *)
(* Pushforward of divisors                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_PUSHFORWARD_SINGLE = prove
 (`!l l' (j:B->C) w n.
        curve_divisor_pushforward (l,l') j (frag_cmul n (frag_of w)) =
        frag_cmul
         (n * &(residue_degree
                 (subring_generated l {x | x IN ring_carrier l /\ j x IN w},
                  subring_generated l' w) j
                 {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}))
         (frag_of {x | x IN ring_carrier l /\ j x IN w})`,
  REWRITE_TAC[curve_divisor_pushforward; FRAG_EXTEND_CMUL; FRAG_EXTEND_OF] THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_cmul ((a:int) * b) (c:A frag) = frag_cmul a (frag_cmul b c)`]);;

(* An additive map                                                           *)
let CURVE_DIVISOR_PUSHFORWARD_LINEAR = prove
 (`!l l' (j:B->C).
        curve_divisor_pushforward (l,l') j frag_0 = frag_0 /\
        (!d. curve_divisor_pushforward (l,l') j (frag_neg d) =
             frag_neg (curve_divisor_pushforward (l,l') j d)) /\
        (!d1 d2. curve_divisor_pushforward (l,l') j (frag_add d1 d2) =
                 frag_add (curve_divisor_pushforward (l,l') j d1)
                          (curve_divisor_pushforward (l,l') j d2)) /\
        (!d1 d2. curve_divisor_pushforward (l,l') j (frag_sub d1 d2) =
                 frag_sub (curve_divisor_pushforward (l,l') j d1)
                          (curve_divisor_pushforward (l,l') j d2)) /\
        (!n d. curve_divisor_pushforward (l,l') j (frag_cmul n d) =
               frag_cmul n (curve_divisor_pushforward (l,l') j d))`,
  REWRITE_TAC[curve_divisor_pushforward; FRAG_EXTEND_0; FRAG_EXTEND_NEG;
              FRAG_EXTEND_ADD; FRAG_EXTEND_SUB; FRAG_EXTEND_CMUL]);;

let CURVE_DIVISOR_PUSHFORWARD_APPLY = prove
 (`!l l' (j:B->C) d v.
        dest_frag (curve_divisor_pushforward (l,l') j d) v =
        isum (frag_support d)
         (\w. if {x | x IN ring_carrier l /\ j x IN w} = v
              then dest_frag d w *
                   &(residue_degree
                      (subring_generated l
                        {x | x IN ring_carrier l /\ j x IN w},
                       subring_generated l' w) j
                      {y | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
              else &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_divisor_pushforward; frag_extend] THEN
  SIMP_TAC[DEST_FRAG_SUM; FINITE_FRAG_SUPPORT] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
  ASM_CASES_TAC `{x | x IN ring_carrier l /\ (j:B->C) x IN w} = v` THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO]);;

let CURVE_DIVISOR_PUSHFORWARD_SUPPORT = prove
 (`!l l' (j:B->C) d.
        frag_support (curve_divisor_pushforward (l,l') j d) SUBSET
        IMAGE (\w. {x | x IN ring_carrier l /\ j x IN w}) (frag_support d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_divisor_pushforward] THEN
  W(MP_TAC o PART_MATCH lhand FRAG_SUPPORT_FRAG_EXTEND o lhand o snd) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SUBSET_TRANS) THEN
  REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `frag_support(frag_of {x | x IN ring_carrier l /\
                                        (j:B->C) x IN w})` THEN
  REWRITE_TAC[FRAG_SUPPORT_CMUL; FRAG_SUPPORT_OF; SING_SUBSET; IN_IMAGE] THEN
  EXISTS_TAC `w:C->bool` THEN ASM_REWRITE_TAC[]);;

(* The pushforward of a divisor is a divisor                                 *)
let CURVE_DIVISOR_PUSHFORWARD_DIVISOR = prove
 (`!k l l' (h:A->B) (j:B->C) d.
        field_extension (k,l) h /\ algebraic_extension (l,l') j /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,l') (j o h) w})
        ==> curve_divisor_pushforward (l,l') j d IN
            group_carrier(free_abelian_group {v | curve_place (k,l) h v})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `IMAGE (\w. {x | x IN ring_carrier l /\ (j:B->C) x IN w})
                    (frag_support (d:(C->bool)frag))` THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_SUPPORT] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[]);;

let CURVE_DIVISOR_PUSHFORWARD_HOMOMORPHISM = prove
 (`!k l l' (h:A->B) (j:B->C).
        field_extension (k,l) h /\ algebraic_extension (l,l') j
        ==> group_homomorphism
             (free_abelian_group {w | curve_place (k,l') (j o h) w},
              free_abelian_group {v | curve_place (k,l) h v})
             (curve_divisor_pushforward (l,l') j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:(C->bool)frag` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_DIVISOR_PUSHFORWARD_DIVISOR THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FREE_ABELIAN_GROUP; CURVE_DIVISOR_PUSHFORWARD_LINEAR]]);;

let CURVE_DIVISOR_DEGREE_PUSHFORWARD = prove
 (`!k l l' (h:A->B) (j:B->C) d.
        field_extension (k,l) h /\ algebraic_extension (l,l') j /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,l') (j o h) w})
        ==> curve_divisor_degree (k,l) h
             (curve_divisor_pushforward (l,l') j d) =
            curve_divisor_degree (k,l') (j o h) d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:(C->bool)frag`,`d:(C->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR; CURVE_DIVISOR_DEGREE_0;
              CURVE_DIVISOR_DEGREE_SUB] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[curve_divisor_pushforward; FRAG_EXTEND_OF] THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_SINGLE; CURVE_DIVISOR_DEGREE_OF] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  MATCH_MP_TAC CURVE_PLACE_DEGREE_RESTRICT THEN
  ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; IN_ELIM_THM] THEN
  MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pullback of divisors                                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The formula lemma                                                         *)
(* ------------------------------------------------------------------------- *)

(* The formula lemma, with the finite support, used instead of unfolding *)
(* mk_frag *)
let CURVE_DIVISOR_PULLBACK = prove
 (`!k l l' (h:A->B) (j:B->C) d.
        field_extension (k,l) h /\ finite_extension (l,l') j
        ==> curve_divisor_pullback (k,l,l') h j d IN
            group_carrier
             (free_abelian_group {w | curve_place (k,l') (j o h) w}) /\
            !w. dest_frag (curve_divisor_pullback (k,l,l') h j d) w =
                if curve_place (k,l') (j o h) w
                then &(ramification_index
                        (subring_generated l
                          {x | x IN ring_carrier l /\ j x IN w},
                         subring_generated l' w) j
                        {y | y IN w /\
                             (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
                     dest_frag d {x | x IN ring_carrier l /\ j x IN w}
                else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dest_frag (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->C) d) =
    \w. if curve_place (k,l') (j o h) w
        then &(ramification_index
                (subring_generated l {x | x IN ring_carrier l /\ j x IN w},
                 subring_generated l' w) j
                {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
             dest_frag d {x | x IN ring_carrier l /\ j x IN w}
        else &0`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_divisor_pullback; GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\v. {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                              !x. x IN ring_carrier l
                                  ==> (j x IN w <=> x IN v)})
                    {v | v IN frag_support d /\ curve_place (k,l) h v})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_RESTRICT THEN
        REWRITE_TAC[FINITE_FRAG_SUPPORT];
        X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
      X_GEN_TAC `w:C->bool` THEN COND_CASES_TAC THEN
      REWRITE_TAC[INT_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
      EXISTS_TAC `{x | x IN ring_carrier l /\ (j:B->C) x IN w}` THEN
      ASM_SIMP_TAC[frag_support; IN_ELIM_THM] THEN
      MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]];
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    X_GEN_TAC `w:C->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Additivity, single places, support                                        *)
(* ------------------------------------------------------------------------- *)

(* An additive map                                                           *)
let CURVE_DIVISOR_PULLBACK_LINEAR = prove
 (`!k l l' (h:A->B) (j:B->C).
        field_extension (k,l) h /\ finite_extension (l,l') j
        ==> curve_divisor_pullback (k,l,l') h j frag_0 = frag_0 /\
            (!d. curve_divisor_pullback (k,l,l') h j (frag_neg d) =
                 frag_neg (curve_divisor_pullback (k,l,l') h j d)) /\
            (!d1 d2. curve_divisor_pullback (k,l,l') h j (frag_add d1 d2) =
                     frag_add (curve_divisor_pullback (k,l,l') h j d1)
                              (curve_divisor_pullback (k,l,l') h j d2)) /\
            (!d1 d2. curve_divisor_pullback (k,l,l') h j (frag_sub d1 d2) =
                     frag_sub (curve_divisor_pullback (k,l,l') h j d1)
                              (curve_divisor_pullback (k,l,l') h j d2)) /\
            (!n d. curve_divisor_pullback (k,l,l') h j (frag_cmul n d) =
                   frag_cmul n (curve_divisor_pullback (k,l,l') h j d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK; DEST_FRAG_0; DEST_FRAG_NEG;
               DEST_FRAG_ADD; DEST_FRAG_SUB; DEST_FRAG_CMUL] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC INT_RING);;

let CURVE_DIVISOR_PULLBACK_SINGLE = prove
 (`!k l l' (h:A->B) (j:B->C) v n.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v
        ==> curve_divisor_pullback (k,l,l') h j (frag_cmul n (frag_of v)) =
            iterate frag_add
             {w | curve_place (k,l') (j o h) w /\
                  !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}
             (\w. frag_cmul
                   (n * &(ramification_index
                           (subring_generated l v,subring_generated l' w) j
                           {y | y IN w /\
                                (y = ring_0 l' \/ ~(ring_inv l' y IN w))}))
                   (frag_of w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `w:C->bool` THEN
  ASM_SIMP_TAC[DEST_FRAG_SUM; CURVE_DIVISOR_PULLBACK;
               DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
  SUBGOAL_THEN
   `!s (f:(C->bool)->int).
        isum s (\u. f u * (if w = u then &1 else &0)) =
        if w IN s then f w else &0`
  (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ISUM_DELTA_GEN] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `u:C->bool` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier l ==> ((j:B->C) x IN w <=> x IN v)) <=>
    {x | x IN ring_carrier l /\ j x IN w} = v`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; EXTENSION; IN_ELIM_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `{x | x IN ring_carrier l /\ (j:B->C) x IN w} = v` THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_MUL_RID; COND_ID] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC INT_RING);;

let CURVE_DIVISOR_PULLBACK_SUPPORT = prove
 (`!k l l' (h:A->B) (j:B->C) d.
        field_extension (k,l) h /\ finite_extension (l,l') j
        ==> frag_support (curve_divisor_pullback (k,l,l') h j d) SUBSET
            {w | curve_place (k,l') (j o h) w /\
                 {x | x IN ring_carrier l /\ j x IN w} IN frag_support d}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; frag_support; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK] THEN
  X_GEN_TAC `w:C->bool` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_ENTIRE; DE_MORGAN_THM]);;

let CURVE_DIVISOR_PULLBACK_HOMOMORPHISM = prove
 (`!k l l' (h:A->B) (j:B->C).
        field_extension (k,l) h /\ finite_extension (l,l') j
        ==> group_homomorphism
             (free_abelian_group {v | curve_place (k,l) h v},
              free_abelian_group {w | curve_place (k,l') (j o h) w})
             (curve_divisor_pullback (k,l,l') h j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK; CONJUNCT2 FREE_ABELIAN_GROUP;
               CURVE_DIVISOR_PULLBACK_LINEAR]);;

(* ------------------------------------------------------------------------- *)
(* Degree                                                                    *)
(* ------------------------------------------------------------------------- *)

(* the degree of a finite sum of divisors *)
let CURVE_DIVISOR_DEGREE_ITERATE = prove
 (`!k l (h:A->B) (f:K->(B->bool)frag) s.
        FINITE s
        ==> curve_divisor_degree (k,l) h (iterate frag_add s f) =
            isum s (\i. curve_divisor_degree (k,l) h (f i))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; ISUM_CLAUSES;
           NEUTRAL_FRAG_ADD; CURVE_DIVISOR_DEGREE_0;
           CURVE_DIVISOR_DEGREE_ADD]);;

(* The fundamental identity is written out as the third hypothesis           *)
let CURVE_DIVISOR_DEGREE_PULLBACK = prove
 (`!k l l' (h:A->B) (j:B->C) d.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j o h) w /\
                           !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j o h) w) =
                 extension_degree (l,l') j * curve_place_degree (k,l) h v) /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v})
        ==> curve_divisor_degree (k,l') (j o h)
             (curve_divisor_pullback (k,l,l') h j d) =
            &(extension_degree (l,l') j) * curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK_LINEAR; CURVE_DIVISOR_DEGREE_0;
               CURVE_DIVISOR_DEGREE_SUB; INT_MUL_RZERO; INT_SUB_LDISTRIB] THEN
  X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[FRAG_MODULE
   `frag_of (v:B->bool) = frag_cmul (&1) (frag_of v)`] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK_SINGLE;
               CURVE_DIVISOR_DEGREE_ITERATE;
               CURVE_PLACE_RESTRICT_FIBER_FINITE;
               CURVE_DIVISOR_DEGREE_SINGLE; INT_MUL_LID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_ISUM; CURVE_PLACE_RESTRICT_FIBER_FINITE;
               GSYM INT_OF_NUM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Principal divisors                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_PULLBACK_ORD = prove
 (`!k l l' (h:A->B) (j:B->C) d x w.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        x IN ring_carrier l /\
        (!v. curve_place (k,l) h v ==> dest_frag d v = curve_ord l v x) /\
        curve_place (k,l') (j o h) w
        ==> dest_frag (curve_divisor_pullback (k,l,l') h j d) w =
            curve_ord l' w (j x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `{y | y IN ring_carrier l /\ (j:B->C) y IN w}`;
                 `w:C->bool`; `x:B`] CURVE_ORD_RESTRICT) THEN
  ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; IN_ELIM_THM]);;

let CURVE_PRINCIPAL_DIVISORS_PULLBACK = prove
 (`!k l l' (h:A->B) (j:B->C) d.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        d IN curve_principal_divisors (k,l) h
        ==> curve_divisor_pullback (k,l,l') h j d IN
            curve_principal_divisors (k,l') (j o h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
  STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK]; ALL_TAC] THEN
  EXISTS_TAC `(j:B->C) x` THEN
  SUBGOAL_THEN `ring_monomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_ORD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Towers and automorphisms                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Composites of field maps                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_PUSHFORWARD_TRANS = prove
 (`!k l l' l'' (h:A->B) (j:B->C) (j':C->D) d.
        field_extension (k,l) h /\ algebraic_extension (l,l') j /\
        algebraic_extension (l',l'') j' /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,l'') (j' o j o h) w})
        ==> curve_divisor_pushforward (l,l') j
              (curve_divisor_pushforward (l',l'') j' d) =
            curve_divisor_pushforward (l,l'') (j' o j) d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b /\ c ==> d ==> e`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (l:B ring,l') (j:B->C) /\
    field_extension (l':C ring,l'') (j':C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,l') ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SPEC_TAC(`d:(D->bool)frag`,`d:(D->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[ISPECL [`l:B ring`; `l':C ring`; `j:B->C`]
                CURVE_DIVISOR_PUSHFORWARD_LINEAR;
              ISPECL [`l':C ring`; `l'':D ring`; `j':C->D`]
                CURVE_DIVISOR_PUSHFORWARD_LINEAR;
              ISPECL [`l:B ring`; `l'':D ring`; `(j':C->D) o (j:B->C)`]
                CURVE_DIVISOR_PUSHFORWARD_LINEAR; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `frag_of (w:D->bool) = frag_cmul (&1) (frag_of w)`
  SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  REWRITE_TAC[ISPECL [`l:B ring`; `l':C ring`; `j:B->C`]
                CURVE_DIVISOR_PUSHFORWARD_SINGLE;
              ISPECL [`l':C ring`; `l'':D ring`; `j':C->D`]
                CURVE_DIVISOR_PUSHFORWARD_SINGLE;
              ISPECL [`l:B ring`; `l'':D ring`; `(j':C->D) o (j:B->C)`]
                CURVE_DIVISOR_PUSHFORWARD_SINGLE] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `j':C->D`; `w:D->bool`]
    CURVE_PLACE_RESTRICT_TRANS) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[INT_MUL_LID; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
  SUBGOAL_THEN
   `curve_place (k,l') ((j:B->C) o (h:A->B))
      {y | y IN ring_carrier l' /\ (j':C->D) y IN w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l'':D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B)
      {x | x IN ring_carrier l /\ ((j':C->D) o (j:B->C)) x IN w}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `j':C->D`; `w:D->bool`]
      CURVE_PLACE_RESTRICT_TRANS) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `l'':D ring`; `h:A->B`; `j:B->C`;
    `j':C->D`; `{x | x IN ring_carrier l /\ ((j':C->D) o (j:B->C)) x IN w}`;
    `{y | y IN ring_carrier l' /\ (j':C->D) y IN w}`; `w:D->bool`]
   CURVE_INERTIA_DEGREE_TRANS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_CARRIER];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let CURVE_DIVISOR_PULLBACK_TRANS = prove
 (`!k l l' l'' (h:A->B) (j:B->C) (j':C->D) d.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        finite_extension (l',l'') j'
        ==> curve_divisor_pullback (k,l',l'') (j o h) j'
              (curve_divisor_pullback (k,l,l') h j d) =
            curve_divisor_pullback (k,l,l'') h (j' o j) d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (l:B ring,l') (j:B->C) /\
    field_extension (l':C ring,l'') (j':C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,l') ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (l:B ring,l'') ((j':C->D) o (j:B->C))`
  ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_EXTENSION_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l'':D ring`; `h:A->B`;
                 `(j':C->D) o (j:B->C)`; `d:(B->bool)frag`]
    CURVE_DIVISOR_PULLBACK) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `l'':D ring`;
                 `(j:B->C) o (h:A->B)`; `j':C->D`;
                 `curve_divisor_pullback (k,l,l') (h:A->B) (j:B->C) d`]
    CURVE_DIVISOR_PULLBACK) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; GSYM o_ASSOC] THEN
  X_GEN_TAC `w:D->bool` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `curve_place (k,l') ((j:B->C) o (h:A->B))
      {y | y IN ring_carrier l' /\ (j':C->D) y IN w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l'':D ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `j':C->D`; `w:D->bool`]
    CURVE_PLACE_RESTRICT_TRANS) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B)
      {x | x IN ring_carrier l /\ ((j':C->D) o (j:B->C)) x IN w}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l'':D ring`; `h:A->B`;
                   `(j':C->D) o (j:B->C)`; `w:D->bool`]
      CURVE_PLACE_RESTRICT) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; GSYM o_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `l'':D ring`; `h:A->B`; `j:B->C`;
    `j':C->D`; `{x | x IN ring_carrier l /\ ((j':C->D) o (j:B->C)) x IN w}`;
    `{y | y IN ring_carrier l' /\ (j':C->D) y IN w}`; `w:D->bool`]
   CURVE_RAMIFICATION_INDEX_TRANS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Images under a pair of automorphisms intertwining j1 and j2               *)
(* ------------------------------------------------------------------------- *)

(* a place over k via h is one via any h' with h'(k) inside it               *)
let CURVE_PLACE_BASE = prove
 (`!k l (h:A->B) h' w.
        curve_place (k,l) h w /\ (!c. c IN ring_carrier k ==> h' c IN w)
        ==> curve_place (k,l) h' w`,
  SIMP_TAC[curve_place]);;

(* CURVE_PLACE_IMAGE with two base maps: s(h c) = h'(t c)                    *)
let CURVE_PLACE_IMAGE_ALONG = prove
 (`!k l (h:A->B) h' s t w.
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h'(t c)) /\
        curve_place (k,l) h w
        ==> curve_place (k,l) h' (IMAGE s w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `s':B->B`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `t':A->A`) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
    VALUATION_SUBRING_DVR_ISOMORPHISM_IMAGE) THEN
  ASM_SIMP_TAC[curve_place] THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `(h:A->B)((t':A->A) c)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (k,k) (t:A->A,t')`)) THEN
  ASM_SIMP_TAC[]);;

(* Images of places over places under a pair of automorphisms intertwining   *)
(* two maps j1, j2 (CURVE_PLACE_IMAGE_PAIR for j1 = j2)                      *)
let CURVE_PLACE_IMAGE_PAIR2 = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) s t s' v w.
        field_extension (k,l) h /\ field_extension (l,l') j1 /\
        field_extension (l,l') j2 /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j1 x) = j2(s x)) /\
        curve_place (k,l) h v /\ curve_place (k,l') (j1 o h) w /\
        (!y. y IN ring_carrier l ==> (j1 y IN w <=> y IN v))
        ==> curve_place (k,l) h (IMAGE s v) /\
            curve_place (k,l') (j2 o h) (IMAGE s' w) /\
            (!y. y IN ring_carrier l
                 ==> (j2 y IN IMAGE s' w <=> y IN IMAGE s v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `field_extension (l,l') (j1:B->C)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `field_extension (l,l') (j2:B->C)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th ->
      concl th = `curve_place (k,l') ((j1:B->C) o (h:A->B)) w`)) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j1:B->C) o (h:A->B)`;
                   `(j2:B->C) o (h:A->B)`; `s':C->C`; `t:A->A`; `w:C->bool`]
      CURVE_PLACE_IMAGE_ALONG) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j2:B->C`; `j1:B->C`; `s':C->C`;
                 `s:B->B`; `w:C->bool`] CURVE_PLACE_RESTRICT_IMAGE2) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `{x | x IN ring_carrier l /\ (j1:B->C) x IN w} = v`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

let CURVE_RAMIFICATION_INDEX_IMAGE2 = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) s t s' v w.
        field_extension (k,l) h /\ field_extension (l,l') j1 /\
        field_extension (l,l') j2 /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j1 x) = j2(s x)) /\
        curve_place (k,l) h v /\ curve_place (k,l') (j1 o h) w /\
        (!y. y IN ring_carrier l ==> (j1 y IN w <=> y IN v))
        ==> ramification_index
             (subring_generated l (IMAGE s v),
              subring_generated l' (IMAGE s' w)) j2
             {y | y IN IMAGE s' w /\
                  (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE s' w))} =
            ramification_index
             (subring_generated l v,subring_generated l' w) j1
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `j2:B->C`; `s:B->B`; `t:A->A`; `s':C->C`; `v:B->bool`;
                 `w:C->bool`] CURVE_PLACE_IMAGE_PAIR2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ORD_EQ_1 o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  SUBGOAL_THEN `(s:B->B) x IN ring_carrier l /\ (j1:B->C) x IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; FIELD_EXTENSION_CARRIER];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `v:B->bool`; `w:C->bool`; `x:B`] CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[INT_MUL_RID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                 `IMAGE (s:B->B) v`; `IMAGE (s':C->C) w`; `(s:B->B) x`]
    CURVE_ORD_RESTRICT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `v:B->bool`;
                 `x:B`] CURVE_ORD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MUL_RID] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  SUBGOAL_THEN `(j2:B->C)((s:B->B) x) = (s':C->C)((j1:B->C) x)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_ORD_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `(j1:B->C) o (h:A->B)`] THEN
  ASM_REWRITE_TAC[]);;

(* The inertia degree form                                                   *)
let CURVE_INERTIA_DEGREE_IMAGE2 = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) s t s' v w.
        field_extension (k,l) h /\ field_extension (l,l') j1 /\
        field_extension (l,l') j2 /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j1 x) = j2(s x)) /\
        curve_place (k,l) h v /\ curve_place (k,l') (j1 o h) w /\
        (!y. y IN ring_carrier l ==> (j1 y IN w <=> y IN v))
        ==> residue_degree
             (subring_generated l (IMAGE s v),
              subring_generated l' (IMAGE s' w)) j2
             {y | y IN IMAGE s' w /\
                  (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE s' w))} =
            residue_degree
             (subring_generated l v,subring_generated l' w) j1
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `j2:B->C`; `s:B->B`; `t:A->A`; `s':C->C`; `v:B->bool`;
                 `w:C->bool`] CURVE_PLACE_IMAGE_PAIR2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->(C->bool)` (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                 `IMAGE (s:B->B) v`; `IMAGE (s':C->C) w`]
    CURVE_INERTIA_DEGREE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':(B->bool)->(C->bool)` (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `v:B->bool`]
    CURVE_PLACE_RESIDUE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:(B->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th ->
      concl th = `curve_place (k,l') ((j1:B->C) o (h:A->B)) w`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th =
      `curve_place (k,l') ((j2:B->C) o (h:A->B)) (IMAGE (s':C->C) w)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `\c:A. ring_0 l':C`; `s':C->C`;
                 `w:C->bool`] CURVE_PLACE_RESIDUE_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_BASE
    THENL
     [EXISTS_TAC `(j1:B->C) o (h:A->B)`;
      EXISTS_TAC `(j2:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg':(C->bool)->(C->bool)` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> aconv (concl th)
     `field_extension
       (quotient_ring (subring_generated l (IMAGE (s:B->B) v))
         {y | y IN IMAGE s v /\
              (y = ring_0 l \/ ~(ring_inv l y IN IMAGE s v))},
        quotient_ring (subring_generated l' (IMAGE (s':C->C) w))
         {y | y IN IMAGE s' w /\
              (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE s' w))})
       (g':(B->bool)->(C->bool))`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> aconv (concl th)
     `field_extension
       (quotient_ring (subring_generated l v)
         {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))},
        quotient_ring (subring_generated l' w)
         {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
       (g:(B->bool)->(C->bool))`)) THEN
  MP_TAC(ISPECL
   [`sg:(B->bool)->(B->bool)`; `g':(B->bool)->(C->bool)`;
    `quotient_ring (subring_generated l v)
      {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`;
    `quotient_ring (subring_generated l (IMAGE (s:B->B) v))
      {y:B | y IN IMAGE s v /\
             (y = ring_0 l \/ ~(ring_inv l y IN IMAGE s v))}`;
    `quotient_ring (subring_generated l' (IMAGE (s':C->C) w))
      {y:C | y IN IMAGE s' w /\
             (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE s' w))}`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  MP_TAC(ISPECL
   [`g:(B->bool)->(C->bool)`; `sg':(C->bool)->(C->bool)`;
    `quotient_ring (subring_generated l v)
      {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`;
    `quotient_ring (subring_generated l' w)
      {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `quotient_ring (subring_generated l' (IMAGE (s':C->C) w))
      {y:C | y IN IMAGE s' w /\
             (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE s' w))}`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_SIMP_TAC[field_extension; RING_ISOMORPHISM_IMP_MONOMORPHISM;
               EXTENSION_DEGREE_ISOMORPHISM; MULT_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN MATCH_MP_TAC IMAGE_EQ THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; MAXIMAL_IMP_RING_IDEAL;
               CARRIER_SUBRING_GENERATED_SUBRING; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(j1:B->C) y IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->B) y IN IMAGE s v` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM]);;

let CURVE_DIVISOR_PUSHFORWARD_IMAGE = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) s t s' d.
        field_extension (k,l) h /\ algebraic_extension (l,l') j1 /\
        algebraic_extension (l,l') j2 /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j1 x) = j2(s x)) /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,l') (j1 o h) w})
        ==> curve_divisor_pushforward (l,l') j2
              (frag_extend (frag_of o IMAGE s') d) =
            frag_extend (frag_of o IMAGE s)
              (curve_divisor_pushforward (l,l') j1 d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h /\ i ==> j <=>
                    a /\ b /\ c /\ d /\ e /\ f /\ g /\ h ==> i ==> j`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (l:B ring,l') (j1:B->C) /\
    field_extension (l:B ring,l') (j2:B->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SPEC_TAC(`d:(C->bool)frag`,`d:(C->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM;
              CURVE_DIVISOR_PUSHFORWARD_LINEAR; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `frag_of (IMAGE (s':C->C) w) = frag_cmul (&1) (frag_of (IMAGE s' w)) /\
    frag_of (w:C->bool) = frag_cmul (&1) (frag_of w)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_SINGLE; CURVE_DIVISOR_IMAGE_SINGLE;
              INT_MUL_LID] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th ->
      concl th = `curve_place (k,l') ((j1:B->C) o (h:A->B)) w`)) THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j2:B->C`; `j1:B->C`; `s':C->C`;
                 `s:B->B`; `w:C->bool`] CURVE_PLACE_RESTRICT_IMAGE2) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `j2:B->C`; `s:B->B`; `t:A->A`; `s':C->C`;
                 `{x | x IN ring_carrier l /\ (j1:B->C) x IN w}`;
                 `w:C->bool`] CURVE_INERTIA_DEGREE_IMAGE2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
      ASM_REWRITE_TAC[];
      MESON_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* CURVE_DIVISOR_IMAGE with two base maps                                    *)
let CURVE_DIVISOR_IMAGE_ALONG = prove
 (`!k l (h:A->B) h' s t d.
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h'(t c)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> frag_extend (frag_of o IMAGE s) d IN
            group_carrier(free_abelian_group {w | curve_place (k,l) h' w})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  W(MP_TAC o PART_MATCH lhand FRAG_SUPPORT_FRAG_EXTEND o lhand o snd) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SUBSET_TRANS) THEN
  REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; o_THM; FRAG_SUPPORT_OF;
              SING_SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `h':A->B`; `s:B->B`;
                 `t:A->A`; `a:B->bool`] CURVE_PLACE_IMAGE_ALONG) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* the inverses of an intertwining pair intertwine j2 and j1                 *)
let RING_ISOMORPHISMS_INTERTWINE_INVERSE = prove
 (`!l l' (j1:B->C) (j2:B->C) s u s' u'.
        ring_isomorphisms (l,l) (s,u) /\ ring_isomorphisms (l',l') (s',u') /\
        (!x. x IN ring_carrier l ==> j1 x IN ring_carrier l') /\
        (!x. x IN ring_carrier l ==> s'(j1 x) = j2(s x))
        ==> !y. y IN ring_carrier l ==> u'(j2 y) = j1(u y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (l,l) (s:B->B,u)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (l',l') (s':C->C,u')`))
  THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:B->B) y IN ring_carrier l /\
                (j1:B->C)((u:B->B) y) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(j2:B->C) y = (s':C->C)((j1:B->C)((u:B->B) y))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

let CURVE_DIVISOR_PULLBACK_IMAGE = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) s t s' d.
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        finite_extension (l,l') j2 /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j1 x) = j2(s x)) /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v})
        ==> curve_divisor_pullback (k,l,l') h j2
              (frag_extend (frag_of o IMAGE s) d) =
            frag_extend (frag_of o IMAGE s')
              (curve_divisor_pullback (k,l,l') h j1 d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (l:B ring,l') (j1:B->C) /\
    field_extension (l:B ring,l') (j2:B->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN ring_carrier l ==> (j1:B->C) x IN ring_carrier l') /\
    (!c:A. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o IMAGE (s:B->B)) d IN
    group_carrier(free_abelian_group {v | curve_place (k,l) (h:A->B) v})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                 `frag_extend (frag_of o IMAGE (s:B->B)) d`]
    CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1")) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `u:B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (s:B->B)`)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `t':A->A` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism k (t:A->A)`)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `u':C->C` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l' (s':C->C)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `u:B->B`;
                 `t:A->A`; `t':A->A`] CURVE_SEMILINEAR_PAIR_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j1:B->C`; `j2:B->C`; `s:B->B`;
                 `u:B->B`; `s':C->C`; `u':C->C`]
                     RING_ISOMORPHISMS_INTERTWINE_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_automorphism l' (u':C->C)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
    EXISTS_TAC `s':C->C` THEN ASM_SMT_TAC[RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j2:B->C) o (h:A->B)`]
    CURVE_DIVISOR_EQ) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j1:B->C) o (h:A->B)`;
                   `(j2:B->C) o (h:A->B)`; `s':C->C`; `t:A->A`;
                   `curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) d`]
      CURVE_DIVISOR_IMAGE_ALONG) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  X_GEN_TAC `w':C->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?w. curve_place (k,l') ((j1:B->C) o (h:A->B)) w /\
        w' = IMAGE (s':C->C) w`
  (X_CHOOSE_THEN `w:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
  THENL
   [EXISTS_TAC `IMAGE (u':C->C) w'` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j2:B->C) o (h:A->B)`;
                     `(j1:B->C) o (h:A->B)`; `u':C->C`; `t':A->A`;
                     `w':C->bool`] CURVE_PLACE_IMAGE_ALONG) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[o_THM];
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`l':C ring`; `s':C->C`; `u':C->C`; `w':C->bool`]
        RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
      ASM_SMT_TAC[CURVE_PLACE_IMP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j1:B->C) o (h:A->B)`;
                 `s':C->C`; `curve_divisor_pullback (k,l,l') (h:A->B)
                 (j1:B->C) d`; `w:C->bool`] CURVE_DIVISOR_IMAGE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "f1" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "f2" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th ->
      concl th = `curve_place (k,l') ((j1:B->C) o (h:A->B)) w`)) THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j2:B->C`; `j1:B->C`; `s':C->C`;
                 `s:B->B`; `w:C->bool`] CURVE_PLACE_RESTRICT_IMAGE2) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) {x | x IN ring_carrier l /\ (j1:B->C) x IN w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                 `d:(B->bool)frag`;
                 `{x | x IN ring_carrier l /\ (j1:B->C) x IN w}`]
    CURVE_DIVISOR_IMAGE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `j2:B->C`; `s:B->B`; `t:A->A`; `s':C->C`;
                 `{x | x IN ring_carrier l /\ (j1:B->C) x IN w}`;
                 `w:C->bool`] CURVE_RAMIFICATION_INDEX_IMAGE2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restriction and pullback along an automorphism                            *)
(* ------------------------------------------------------------------------- *)

(* The restriction along s is IMAGE of the inverse of s                      *)
let CURVE_PLACE_RESTRICT_AUTOMORPHISM = prove
 (`!l (s:B->B) w.
        ring_automorphism l s /\ w SUBSET ring_carrier l
        ==> IMAGE s {x | x IN ring_carrier l /\ s x IN w} = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `u:B->B`) ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `u:B->B`; `s:B->B`; `w:B->bool`]
    RING_ISOMORPHISMS_IMAGE_PREIMAGE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RING_ISOMORPHISMS_SYM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `u:B->B`; `w:B->bool`]
    RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
  ASM_SIMP_TAC[]);;

let CURVE_DIVISOR_PULLBACK_AUTOMORPHISM = prove
 (`!k l (h:A->B) s d.
        field_extension (k,l) h /\ ring_automorphism l s /\
        (!c. c IN ring_carrier k ==> s(h c) = h c) /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v})
        ==> curve_divisor_pullback (k,l,l) h s d =
            frag_extend (frag_of o IMAGE s) d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `finite_extension (l:B ring,l) (s:B->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) ((s:B->B) o (h:A->B)) w <=> curve_place (k,l) h w`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_place; o_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `u:B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (s:B->B)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f")) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_DIVISOR_EQ)
  THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `I:A->A` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "f" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) w`)) THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier l /\ (s:B->B) x IN w} = IMAGE (u:B->B) w`
  (LABEL_TAC "eqw") THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ISOMORPHISMS_IMAGE_PREIMAGE THEN
    ASM_SMT_TAC[RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (u:B->B) w)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`s:B->B`; `I:A->A`] THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (s:B->B) (IMAGE u w) = w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `u:B->B`; `w:B->bool`]
      RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index
     (subring_generated l {x | x IN ring_carrier l /\ (s:B->B) x IN w},
      subring_generated l w) s
     {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} = 1`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o
      MATCH_MP CURVE_ORD_EQ_1 o
      check (fun th ->
        concl th = `curve_place (k,l) (h:A->B) (IMAGE (u:B->B) w)`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                   `IMAGE (u:B->B) w`; `w:B->bool`; `x:B`]
      CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
      USE_THEN "eqw" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                   `IMAGE (u:B->B) w`; `x:B`] CURVE_ORD_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_MUL_LID] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                 `d:(B->bool)frag`; `IMAGE (u:B->B) w`]
    CURVE_DIVISOR_IMAGE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Pushforward after pullback                                                *)
(* ------------------------------------------------------------------------- *)

(* A sum of multiples of one generator                                       *)
let ITERATE_FRAG_CMUL_OF = prove
 (`!(c:K->int) (d:K->int) (r:K->A) (x:A) s.
        FINITE s /\ (!i. i IN s ==> c i = d i /\ r i = x)
        ==> iterate frag_add s (\i. frag_cmul (c i) (frag_of (r i))) =
            frag_cmul (isum s d) (frag_of x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `iterate frag_add s (\i:K. frag_cmul (d i) (frag_of (x:A)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN ASM_SIMP_TAC[];
    UNDISCH_TAC `FINITE (s:K->bool)` THEN
    SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; ISUM_CLAUSES;
             NEUTRAL_FRAG_ADD] THEN
    CONJ_TAC THENL [CONV_TAC FRAG_MODULE; REPEAT STRIP_TAC] THEN
    CONV_TAC FRAG_MODULE]);;

(* The identity sum e(w) f(w) = [l':l] is written out as the third *)
(* hypothesis *)
let CURVE_DIVISOR_PUSHFORWARD_PULLBACK = prove
 (`!k l l' (h:A->B) (j:B->C) d.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j o h) w /\
                           !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           residue_degree
                            (subring_generated l v,subring_generated l' w) j
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
                 extension_degree (l,l') j) /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v})
        ==> curve_divisor_pushforward (l,l') j
              (curve_divisor_pullback (k,l,l') h j d) =
            frag_cmul (&(extension_degree (l,l') j)) d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`]
    CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `&1:int`] CURVE_DIVISOR_PULLBACK_SINGLE) THEN
  ASM_REWRITE_TAC[FRAG_MODULE `frag_cmul (&1) (x:(B->bool)frag) = x`;
                  INT_MUL_LID] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s (g:(C->bool)->(C->bool)frag).
        FINITE s
        ==> curve_divisor_pushforward (l,l') (j:B->C) (iterate frag_add s g) =
            iterate frag_add s (\w. curve_divisor_pushforward (l,l') j (g w))`
   (fun th -> ASM_SIMP_TAC[th])
  THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[curve_divisor_pushforward; FRAG_EXTEND_SUM] THEN
    REWRITE_TAC[o_DEF];
    REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_SINGLE]] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP
    (ASSUME `curve_place (k,l) (h:A->B) v`)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_ISUM] THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC ITERATE_FRAG_CMUL_OF THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{x | x IN ring_carrier l /\ (j:B->C) x IN w} = v`
   (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `!x. x IN ring_carrier l ==> ((j:B->C) x IN w <=> x IN v)` THEN
  UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN SET_TAC[]);;

let CURVE_DIVISOR_PUSHFORWARD_RATIONAL = prove
 (`!k l l' (h:A->B) (j:B->C) w.
        field_extension (k,l) h /\ algebraic_extension (l,l') j /\
        curve_place (k,l') (j o h) w /\
        curve_place_degree (k,l') (j o h) w = 1
        ==> curve_divisor_pushforward (l,l') j (frag_of w) =
            frag_of {x | x IN ring_carrier l /\ j x IN w}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `w:C->bool`; `&1:int`]
    CURVE_DIVISOR_PUSHFORWARD_SINGLE) THEN
  REWRITE_TAC[FRAG_MODULE `frag_cmul (&1) (x:(C->bool)frag) = x`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `{x | x IN ring_carrier l /\ (j:B->C) x IN w}`; `w:C->bool`]
    CURVE_INERTIA_DEGREE_RATIONAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; IN_ELIM_THM] THEN
    MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE]);;

let CURVE_FUNDAMENTAL_IDENTITY_RATIONAL = prove
 (`!k l l' (h:A->B) (j:B->C) v.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        (!w. curve_place (k,l') (j o h) w /\
             (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
             ==> curve_place_degree (k,l') (j o h) w = 1)
        ==> nsum {w | curve_place (k,l') (j o h) w /\
                      !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}
                 (\w. ramification_index
                       (subring_generated l v,subring_generated l' w) j
                       {y | y IN w /\
                            (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
            extension_degree (l,l') j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `w:C->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_RATIONAL) THEN
  ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Maps on Pic0 through representatives; the pullback on Pic0                *)
(* ------------------------------------------------------------------------- *)

(* A homomorphism mapping n into n' respects any representative of a coset   *)
let RIGHT_COSET_HOMOMORPHISM_REPRESENTATIVE = prove
 (`!G G' n n' (f:A->B) x.
        n subgroup_of G /\ n' subgroup_of G' /\
        group_homomorphism (G,G') f /\ (!y. y IN n ==> f y IN n') /\
        x IN group_carrier G
        ==> right_coset G' n' (f (@y. y IN right_coset G n x)) =
            right_coset G' n' (f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:A. y IN right_coset G n x`; `x:A`] SELECT_AX) THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET_SELF] THEN
  ABBREV_TAC `y = @y:A. y IN right_coset G n x` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `n:A->bool`; `x:A`] RIGHT_COSET) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_div G y x IN (n:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `n:A->bool`; `y:A`; `x:A`]
      IN_RIGHT_COSET) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; group_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->B) y IN group_carrier G' /\ f x IN group_carrier G'`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `f:A->B`]
    GROUP_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`y:A`; `x:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A homomorphism f of divisor groups keeping degree 0 and sending           *)
(* principal divisors of degree 0 to principal divisors induces the map on   *)
(* Pic0 sending a class c to the class of f (@d. d IN c). For a composite    *)
(* map, ISPECL f as a lambda and BETA_RULE (and BETA_TAC the goal).          *)
let CURVE_PIC0_MAP = prove
 (`!k1 l1 (h1:A->B) k2 l2 (h2:C->D) (f:(B->bool)frag->(D->bool)frag).
        field l1 /\ field l2 /\
        group_homomorphism
         (free_abelian_group {w | curve_place (k1,l1) h1 w},
          free_abelian_group {w | curve_place (k2,l2) h2 w}) f /\
        (!d. d IN group_carrier
                   (free_abelian_group {w | curve_place (k1,l1) h1 w}) /\
             curve_divisor_degree (k1,l1) h1 d = &0
             ==> curve_divisor_degree (k2,l2) h2 (f d) = &0) /\
        (!d. d IN curve_principal_divisors (k1,l1) h1 /\
             curve_divisor_degree (k1,l1) h1 d = &0
             ==> f d IN curve_principal_divisors (k2,l2) h2)
        ==> group_homomorphism (curve_pic0 (k1,l1) h1,curve_pic0 (k2,l2) h2)
             (\c. right_coset
                   (free_abelian_group {w | curve_place (k2,l2) h2 w})
                   (curve_principal_divisors (k2,l2) h2 INTER
                    {e | curve_divisor_degree (k2,l2) h2 e = &0})
                   (f (@d. d IN c))) /\
            (!d. d IN group_carrier
                       (free_abelian_group {w | curve_place (k1,l1) h1 w}) /\
                 curve_divisor_degree (k1,l1) h1 d = &0
                 ==> (\c. right_coset
                           (free_abelian_group
                             {w | curve_place (k2,l2) h2 w})
                           (curve_principal_divisors (k2,l2) h2 INTER
                            {e | curve_divisor_degree (k2,l2) h2 e = &0})
                           (f (@d. d IN c)))
                     (right_coset
                       (free_abelian_group {w | curve_place (k1,l1) h1 w})
                       (curve_principal_divisors (k1,l1) h1 INTER
                        {e | curve_divisor_degree (k1,l1) h1 e = &0}) d) =
                     right_coset
                      (free_abelian_group {w | curve_place (k2,l2) h2 w})
                      (curve_principal_divisors (k2,l2) h2 INTER
                       {e | curve_divisor_degree (k2,l2) h2 e = &0})
                      (f d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC RIGHT_COSET_HOMOMORPHISM_REPRESENTATIVE THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `e:(B->bool)frag` THEN STRIP_TAC THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[IN_CURVE_PRINCIPAL_DIVISORS];
    DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k1,l1) (h1:A->B) w})
        ==> (f:(B->bool)frag->(D->bool)frag) d IN
            group_carrier
             (free_abelian_group {w | curve_place (k2,l2) (h2:C->D) w})`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(f:(B->bool)frag->(D->bool)frag) d` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `e:(B->bool)frag` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `frag_add d e IN
    group_carrier
     (free_abelian_group {w | curve_place (k1,l1) (h1:A->B) w}) /\
    (f:(B->bool)frag->(D->bool)frag) (frag_add d e) = frag_add (f d) (f e)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`d:(B->bool)frag`; `e:(B->bool)frag`] o
      MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k1,l1) (h1:A->B) w}`;
      `d:(B->bool)frag`; `e:(B->bool)frag`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_PIC0_MUL; CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID]);;

(* The fundamental identity is written out as the third hypothesis           *)
let CURVE_PIC0_PULLBACK = prove
 (`!k l l' (h:A->B) (j:B->C).
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j o h) w /\
                           !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j o h) w) =
                 extension_degree (l,l') j * curve_place_degree (k,l) h v)
        ==> group_homomorphism (curve_pic0 (k,l) h,curve_pic0 (k,l') (j o h))
             (\c. right_coset
                   (free_abelian_group {w | curve_place (k,l') (j o h) w})
                   (curve_principal_divisors (k,l') (j o h) INTER
                    {e | curve_divisor_degree (k,l') (j o h) e = &0})
                   (curve_divisor_pullback (k,l,l') h j (@d. d IN c))) /\
            (!d. d IN group_carrier
                       (free_abelian_group {v | curve_place (k,l) h v}) /\
                 curve_divisor_degree (k,l) h d = &0
                 ==> (\c. right_coset
                           (free_abelian_group
                             {w | curve_place (k,l') (j o h) w})
                           (curve_principal_divisors (k,l') (j o h) INTER
                            {e | curve_divisor_degree (k,l') (j o h) e = &0})
                           (curve_divisor_pullback (k,l,l') h j (@d. d IN c)))
                     (right_coset
                       (free_abelian_group {v | curve_place (k,l) h v})
                       (curve_principal_divisors (k,l) h INTER
                        {e | curve_divisor_degree (k,l) h e = &0}) d) =
                     right_coset
                      (free_abelian_group {w | curve_place (k,l') (j o h) w})
                      (curve_principal_divisors (k,l') (j o h) INTER
                       {e | curve_divisor_degree (k,l') (j o h) e = &0})
                      (curve_divisor_pullback (k,l,l') h j d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `k:A ring`; `l':C ring`;
                 `(j:B->C) o (h:A->B)`;
                 `curve_divisor_pullback (k,l,l') (h:A->B) (j:B->C)`]
    CURVE_PIC0_MAP) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK_HOMOMORPHISM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[field_extension];
    ASM_SMT_TAC[field_extension; FINITE_IMP_FIELD_EXTENSION];
    X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_PULLBACK THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Correspondences and the maps on Pic0                                      *)
(* ------------------------------------------------------------------------- *)

(* Places, their degrees, divisor degrees and principal divisors over k      *)
(* depend only on the values of the base map on k                            *)
let CURVE_PLACE_CONG = prove
 (`!k l (h1:A->B) h2.
        (!c. c IN ring_carrier k ==> h1 c = h2 c)
        ==> curve_place (k,l) h1 = curve_place (k,l) h2 /\
            curve_place_degree (k,l) h1 = curve_place_degree (k,l) h2 /\
            curve_divisor_degree (k,l) h1 = curve_divisor_degree (k,l) h2 /\
            curve_principal_divisors (k,l) h1 =
            curve_principal_divisors (k,l) h2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h1:A->B) = curve_place (k,l) h2`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; curve_place] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place_degree (k,l) (h1:A->B) = curve_place_degree (k,l) h2`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; curve_place_degree; residue_degree] THEN
    SUBGOAL_THEN
     `!(s:B ring) (m:B->bool).
        IMAGE (ring_coset s m o (h1:A->B)) (ring_carrier k) =
        IMAGE (ring_coset s m o h2) (ring_carrier k)`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; curve_divisor_degree; curve_principal_divisors] THEN
  ASM_REWRITE_TAC[]);;

(* The pushforward of a finite sum                                           *)
let CURVE_DIVISOR_PUSHFORWARD_ITERATE = prove
 (`!l l' (j:B->C) (s:K->bool) g.
        FINITE s
        ==> curve_divisor_pushforward (l,l') j (iterate frag_add s g) =
            iterate frag_add s (\i. curve_divisor_pushforward (l,l') j (g i))`,
  SIMP_TAC[curve_divisor_pushforward; FRAG_EXTEND_SUM; o_DEF]);;

(* The members of a Pic0 class are divisors of degree 0 with that class      *)
let CURVE_PIC0_COSET_MEMBER = prove
 (`!k l (h:A->B) d e.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        e IN right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d
        ==> e IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) h w}) /\
            curve_divisor_degree (k,l) h e = &0 /\
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) e =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b /\ c ==> d ==> e`] THEN
  STRIP_TAC THEN
  DISCH_THEN(MP_TAC o
    REWRITE_RULE[right_coset; group_setmul; IN_ELIM_THM; IN_SING]) THEN
  DISCH_THEN(MP_TAC o
    REWRITE_RULE[TAUT `(p /\ q) /\ r <=> q /\ p /\ r`; UNWIND_THM2]) THEN
  DISCH_THEN(MP_TAC o
    REWRITE_RULE[FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `(p:(B->bool)frag) IN group_carrier
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_CURVE_PRINCIPAL_DIVISORS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_add p d IN group_carrier
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `p:(B->bool)frag`; `d:(B->bool)frag`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 FREE_ABELIAN_GROUP))];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; CURVE_PIC0_SUBGROUP] THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; FRAG_MODULE
   `frag_add (frag_add (a:(B->bool)frag) b) (frag_neg b) = a`] THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM]);;

(* The correspondence of j1 and j2 is the pushforward along j2 after the     *)
(* pullback along j1                                                         *)
let CURVE_CORRESPONDENCE_SINGLE = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) v n.
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        curve_place (k,l) h v
        ==> curve_divisor_pushforward (l,l') j2
             (curve_divisor_pullback (k,l,l') h j1
               (frag_cmul n (frag_of v))) =
            iterate frag_add
             {w | curve_place (k,l') (j1 o h) w /\
                  !x. x IN ring_carrier l ==> (j1 x IN w <=> x IN v)}
             (\w. frag_cmul
                   (n * &(ramification_index
                           (subring_generated l v,subring_generated l' w) j1
                           {y | y IN w /\
                                (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
                    &(residue_degree
                       (subring_generated l
                         {x | x IN ring_carrier l /\ j2 x IN w},
                        subring_generated l' w) j2
                       {y | y IN w /\
                            (y = ring_0 l' \/ ~(ring_inv l' y IN w))}))
                   (frag_of {x | x IN ring_carrier l /\ j2 x IN w}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `v:B->bool`; `n:int`] CURVE_DIVISOR_PULLBACK_SINGLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PUSHFORWARD_ITERATE] THEN DISCH_THEN(K ALL_TAC)
      THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_SINGLE; INT_MUL_ASSOC]);;

(* The norm formula enters only as its consequence: principal divisors push  *)
(* forward to principal divisors                                             *)
let CURVE_PIC0_PUSHFORWARD = prove
 (`!k l l' (h:A->B) (j:B->C).
        field_extension (k,l) h /\ algebraic_extension (l,l') j /\
        (!d. d IN curve_principal_divisors (k,l') (j o h)
             ==> curve_divisor_pushforward (l,l') j d IN
                 curve_principal_divisors (k,l) h)
        ==> group_homomorphism (curve_pic0 (k,l') (j o h),curve_pic0 (k,l) h)
             (\c. right_coset
                   (free_abelian_group {v | curve_place (k,l) h v})
                   (curve_principal_divisors (k,l) h INTER
                    {e | curve_divisor_degree (k,l) h e = &0})
                   (curve_divisor_pushforward (l,l') j (@d. d IN c))) /\
            (!d. d IN group_carrier
                       (free_abelian_group
                         {w | curve_place (k,l') (j o h) w}) /\
                 curve_divisor_degree (k,l') (j o h) d = &0
                 ==> (\c. right_coset
                           (free_abelian_group {v | curve_place (k,l) h v})
                           (curve_principal_divisors (k,l) h INTER
                            {e | curve_divisor_degree (k,l) h e = &0})
                           (curve_divisor_pushforward (l,l') j (@d. d IN c)))
                     (right_coset
                       (free_abelian_group {w | curve_place (k,l') (j o h) w})
                       (curve_principal_divisors (k,l') (j o h) INTER
                        {e | curve_divisor_degree (k,l') (j o h) e = &0}) d) =
                     right_coset
                      (free_abelian_group {v | curve_place (k,l) h v})
                      (curve_principal_divisors (k,l) h INTER
                       {e | curve_divisor_degree (k,l) h e = &0})
                      (curve_divisor_pushforward (l,l') j d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `k:A ring`;
                 `l:B ring`; `h:A->B`;
                 `curve_divisor_pushforward (l,l') (j:B->C)`]
    CURVE_PIC0_MAP) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[field_extension; ALGEBRAIC_IMP_FIELD_EXTENSION];
    ASM_MESON_TAC[field_extension];
    MATCH_MP_TAC CURVE_DIVISOR_PUSHFORWARD_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `d:(C->bool)frag`] CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* The fundamental identity for j1 is written out; for j2 only that          *)
(* principal divisors push forward to principal divisors                     *)
let CURVE_PIC0_CORRESPONDENCE = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C).
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        algebraic_extension (l,l') j2 /\
        (!c. c IN ring_carrier k ==> j2(h c) = j1(h c)) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j1 o h) w /\
                           !x. x IN ring_carrier l ==> (j1 x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j1
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j1 o h) w) =
                 extension_degree (l,l') j1 * curve_place_degree (k,l) h v) /\
        (!d. d IN curve_principal_divisors (k,l') (j2 o h)
             ==> curve_divisor_pushforward (l,l') j2 d IN
                 curve_principal_divisors (k,l) h)
        ==> group_homomorphism (curve_pic0 (k,l) h,curve_pic0 (k,l) h)
             (\c. right_coset
                   (free_abelian_group {v | curve_place (k,l) h v})
                   (curve_principal_divisors (k,l) h INTER
                    {e | curve_divisor_degree (k,l) h e = &0})
                   (curve_divisor_pushforward (l,l') j2
                     (curve_divisor_pullback (k,l,l') h j1 (@d. d IN c))))
            /\
            (!d. d IN group_carrier
                       (free_abelian_group {v | curve_place (k,l) h v}) /\
                 curve_divisor_degree (k,l) h d = &0
                 ==> (\c. right_coset
                           (free_abelian_group {v | curve_place (k,l) h v})
                           (curve_principal_divisors (k,l) h INTER
                            {e | curve_divisor_degree (k,l) h e = &0})
                           (curve_divisor_pushforward (l,l') j2
                             (curve_divisor_pullback (k,l,l') h j1
                               (@d. d IN c))))
                     (right_coset
                       (free_abelian_group {v | curve_place (k,l) h v})
                       (curve_principal_divisors (k,l) h INTER
                        {e | curve_divisor_degree (k,l) h e = &0}) d) =
                     right_coset
                      (free_abelian_group {v | curve_place (k,l) h v})
                      (curve_principal_divisors (k,l) h INTER
                       {e | curve_divisor_degree (k,l) h e = &0})
                      (curve_divisor_pushforward (l,l') j2
                        (curve_divisor_pullback (k,l,l') h j1 d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j2:B->C) o (h:A->B)`;
                 `(j1:B->C) o (h:A->B)`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `k:A ring`; `l:B ring`;
     `h:A->B`;
     `curve_divisor_pushforward (l,l') (j2:B->C) o
      curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C)`]
   CURVE_PIC0_MAP) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `free_abelian_group {w | curve_place (k,l') ((j1:B->C) o (h:A->B)) w}`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j2:B->C`] CURVE_DIVISOR_PUSHFORWARD_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                   `curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) d`]
      CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_PULLBACK THEN ASM_REWRITE_TAC[]]);;

let CURVE_CORRESPONDENCE_IMAGE = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) (j1':B->C) (j2':B->C) s t s' d.
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        finite_extension (l,l') j1' /\ algebraic_extension (l,l') j2 /\
        algebraic_extension (l,l') j2' /\
        (!c. c IN ring_carrier k ==> j2(h c) = j1(h c)) /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j1 x) = j1'(s x)) /\
        (!x. x IN ring_carrier l ==> s'(j2 x) = j2'(s x)) /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v})
        ==> curve_divisor_pushforward (l,l') j2'
             (curve_divisor_pullback (k,l,l') h j1'
               (frag_extend (frag_of o IMAGE s) d)) =
            frag_extend (frag_of o IMAGE s)
             (curve_divisor_pushforward (l,l') j2
               (curve_divisor_pullback (k,l,l') h j1 d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `j1':B->C`; `s:B->B`; `t:A->A`; `s':C->C`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                 `j2':B->C`; `s:B->B`; `t:A->A`; `s':C->C`;
                 `curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) d`]
    CURVE_DIVISOR_PUSHFORWARD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j2:B->C) o (h:A->B)`;
                 `(j1:B->C) o (h:A->B)`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)]
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_SIMP_TAC[]);;

let CURVE_PIC0_CORRESPONDENCE_IMAGE = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) (j1':B->C) (j2':B->C) s t s' cl.
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        finite_extension (l,l') j1' /\ algebraic_extension (l,l') j2 /\
        algebraic_extension (l,l') j2' /\
        (!c. c IN ring_carrier k ==> j2(h c) = j1(h c)) /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j1 x) = j1'(s x)) /\
        (!x. x IN ring_carrier l ==> s'(j2 x) = j2'(s x)) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j1 o h) w /\
                           !x. x IN ring_carrier l ==> (j1 x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j1
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j1 o h) w) =
                 extension_degree (l,l') j1 * curve_place_degree (k,l) h v) /\
        (!d. d IN curve_principal_divisors (k,l') (j2 o h)
             ==> curve_divisor_pushforward (l,l') j2 d IN
                 curve_principal_divisors (k,l) h) /\
        cl IN group_carrier(curve_pic0 (k,l) h)
        ==> (\c. right_coset
                  (free_abelian_group {v | curve_place (k,l) h v})
                  (curve_principal_divisors (k,l) h INTER
                   {e | curve_divisor_degree (k,l) h e = &0})
                  (curve_divisor_pushforward (l,l') j2'
                    (curve_divisor_pullback (k,l,l') h j1' (@d. d IN c))))
            (IMAGE (frag_extend (frag_of o IMAGE s)) cl) =
            IMAGE (frag_extend (frag_of o IMAGE s))
             ((\c. right_coset
                    (free_abelian_group {v | curve_place (k,l) h v})
                    (curve_principal_divisors (k,l) h INTER
                     {e | curve_divisor_degree (k,l) h e = &0})
                    (curve_divisor_pushforward (l,l') j2
                      (curve_divisor_pullback (k,l,l') h j1 (@d. d IN c))))
              cl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `j2:B->C`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mk") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`]
    CURVE_PIC0_SUBGROUP_IMAGE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `(cl:(B->bool)frag->bool) IN group_carrier(curve_pic0 (k,l) (h:A->B))`
  THEN ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:(B->bool)frag`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  ABBREV_TAC
   `d1 = @d. d IN IMAGE (frag_extend (frag_of o IMAGE (s:B->B)))
                   (right_coset
                     (free_abelian_group {v | curve_place (k,l) (h:A->B) v})
                     (curve_principal_divisors (k,l) h INTER
                      {e | curve_divisor_degree (k,l) h e = &0}) d0)` THEN
  SUBGOAL_THEN
   `(d1:(B->bool)frag) IN IMAGE (frag_extend (frag_of o IMAGE (s:B->B)))
      (right_coset (free_abelian_group {v | curve_place (k,l) (h:A->B) v})
        (curve_principal_divisors (k,l) h INTER
         {e | curve_divisor_degree (k,l) h e = &0}) d0)`
  MP_TAC THENL
   [EXPAND_TAC "d1" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `frag_extend (frag_of o IMAGE (s:B->B)) d0` THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:(B->bool)frag`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d0:(B->bool)frag`;
                 `d2:(B->bool)frag`] CURVE_PIC0_COSET_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `j2:B->C`; `j1':B->C`; `j2':B->C`; `s:B->B`; `t:A->A`;
                 `s':C->C`; `d2:(B->bool)frag`]
    CURVE_CORRESPONDENCE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP FRAG_EXTEND_IMAGE_RIGHT_COSET th)]) THEN
  AP_TERM_TAC THEN
  REMOVE_THEN "mk" (fun th -> MP_TAC(SPEC `d2:(B->bool)frag` th) THEN
                              MP_TAC(SPEC `d0:(B->bool)frag` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REFL_TAC);;
