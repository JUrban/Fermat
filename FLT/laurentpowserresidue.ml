(* ========================================================================= *)
(* Reduction of Laurent series presentations modulo a maximal ideal. Let a   *)
(* be a ring with a ring monomorphism j into a field l, m a maximal ideal of *)
(* a, kc a subfield of laurent_field l and w a valuation subring of kc whose *)
(* elements are exactly those f in kc with f * j(y) = j(x) for power series  *)
(* x, y over a with some coefficient of y outside m, the nonunits of w being *)
(* those with all coefficients of x in m. Then f |-> (x mod m)/(y mod m) is  *)
(* a ring homomorphism from w to laurent_field(quotient_ring a m) with       *)
(* kernel the nonunits of w (VALUATION_SUBRING_POWSER_PRESENTATION_RESIDUE_  *)
(* HOM). The general                                                         *)
(* lemmas: FIELD_PRESENTATION_RING_HOMOMORPHISM (well-definedness and the    *)
(* ring laws of v(x)/v(y)), LAURENT_EMBED_POWSER_MAP_HOMOMORPHISM and        *)
(* _MONOMORPHISM, POWSER1_RING_COSET_EQ_0.                                   *)
(* (no new definitions).                                                     *)
(* ========================================================================= *)

let laurentpowserresidue_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/fieldtheory.ml";;
needs "FLT/laurentfield.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism from fraction presentations: if a subring w of k1 has *)
(* for each f a presentation f * u(y) = u(x) through a monomorphism u, with  *)
(* v(y) nonzero for a homomorphism v into a field k2, then f |-> v(x) / v(y) *)
(* is a well-defined ring homomorphism on w.                                 *)
(* ------------------------------------------------------------------------- *)

let FIELD_PRESENTATION_RING_HOMOMORPHISM =
  let FDIV_EQ = prove
   (`!k x y x' y':A.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        x' IN ring_carrier k /\ y' IN ring_carrier k /\
        ~(y = ring_0 k) /\ ~(y' = ring_0 k)
        ==> (ring_div k x y = ring_div k x' y' <=>
             ring_mul k x y' = ring_mul k x' y)`,
    REPEAT STRIP_TAC THEN FIELD_TAC)
  and FDIV_ADD = prove
   (`!k x y x' y':A.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        x' IN ring_carrier k /\ y' IN ring_carrier k /\
        ~(y = ring_0 k) /\ ~(y' = ring_0 k)
        ==> ring_div k (ring_add k (ring_mul k x y') (ring_mul k x' y))
                     (ring_mul k y y') =
            ring_add k (ring_div k x y) (ring_div k x' y')`,
    REPEAT STRIP_TAC THEN FIELD_TAC)
  and FDIV_MUL = prove
   (`!k x y x' y':A.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        x' IN ring_carrier k /\ y' IN ring_carrier k /\
        ~(y = ring_0 k) /\ ~(y' = ring_0 k)
        ==> ring_div k (ring_mul k x x') (ring_mul k y y') =
            ring_mul k (ring_div k x y) (ring_div k x' y')`,
    REPEAT STRIP_TAC THEN FIELD_TAC)
  and SWAP_ID = prove
   (`!r f a b:A.
        f IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_mul r (ring_mul r f a) b = ring_mul r (ring_mul r f b) a`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and ADD_ID = prove
   (`!r f g a b:A.
        f IN ring_carrier r /\ g IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_mul r (ring_add r f g) (ring_mul r a b) =
            ring_add r (ring_mul r (ring_mul r f a) b)
                       (ring_mul r (ring_mul r g b) a)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and MUL_ID = prove
   (`!r f g a b:A.
        f IN ring_carrier r /\ g IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_mul r (ring_mul r f g) (ring_mul r a b) =
            ring_mul r (ring_mul r f a) (ring_mul r g b)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  prove
 (`!(p:A ring) (k1:B ring) (k2:C ring) (u:A->B) (v:A->C) w.
        ring_monomorphism(p,k1) u /\ field k2 /\
        ring_homomorphism(p,k2) v /\ w subring_of k1 /\
        (!f. f IN w
             ==> ?x y. x IN ring_carrier p /\ y IN ring_carrier p /\
                       ~(v y = ring_0 k2) /\ ring_mul k1 f (u y) = u x)
        ==> ?red. ring_homomorphism(subring_generated k1 w,k2) red /\
                  !f x y. f IN w /\ x IN ring_carrier p /\
                          y IN ring_carrier p /\ ~(v y = ring_0 k2) /\
                          ring_mul k1 f (u y) = u x
                          ==> red f = ring_div k2 (v x) (v y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `w SUBSET ring_carrier(k1:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k2 = ring_0(k2:C ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[field]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(k2:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier p
        ==> (u:A->B) z IN ring_carrier k1 /\ (v:A->C) z IN ring_carrier k2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [ISPECL [`p:A ring`; `k1:B ring`; `u:A->B`] RING_HOMOMORPHISM_MUL;
    ISPECL [`p:A ring`; `k1:B ring`; `u:A->B`] RING_HOMOMORPHISM_ADD;
    ISPECL [`p:A ring`; `k1:B ring`; `u:A->B`] RING_HOMOMORPHISM_1;
    ISPECL [`p:A ring`; `k2:C ring`; `v:A->C`] RING_HOMOMORPHISM_MUL;
    ISPECL [`p:A ring`; `k2:C ring`; `v:A->C`] RING_HOMOMORPHISM_ADD;
    ISPECL [`p:A ring`; `k2:C ring`; `v:A->C`] RING_HOMOMORPHISM_1] THEN
  SUBGOAL_THEN
   `!f x y x' y'.
      f IN ring_carrier k1 /\ x IN ring_carrier p /\ y IN ring_carrier p /\
      x' IN ring_carrier p /\ y' IN ring_carrier p /\
      ~((v:A->C) y = ring_0 k2) /\ ~(v y' = ring_0 k2) /\
      ring_mul k1 f ((u:A->B) y) = u x /\ ring_mul k1 f (u y') = u x'
      ==> ring_div k2 (v x) (v y) = ring_div k2 (v x') (v y')`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul p (x:A) y' = ring_mul p x' y` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`p:A ring`; `k1:B ring`; `u:A->B`;
                     `ring_mul p (x:A) y'`; `ring_mul p (x':A) y`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `ring_mul k1 f ((u:A->B) y) = u x` THEN
      UNDISCH_TAC `ring_mul k1 f ((u:A->B) y') = u x'` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `(u:A->B) y IN ring_carrier k1 /\
                    u y' IN ring_carrier k1` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC SWAP_ID THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FDIV_EQ] THEN
    UNDISCH_TAC `ring_mul p (x:A) y' = ring_mul p x' y` THEN
    DISCH_THEN(MP_TAC o AP_TERM `v:A->C`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SKOLEM_THM; RIGHT_IMP_EXISTS_THM] o
    GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `X:B->A`
   (X_CHOOSE_THEN `Y:B->A` (LABEL_TAC "sk"))) THEN
  SUBGOAL_THEN
   `!f x y. f IN w /\ x IN ring_carrier p /\ y IN ring_carrier p /\
            ~((v:A->C) y = ring_0 k2) /\ ring_mul k1 f ((u:A->B) y) = u x
            ==> ring_div k2 (v((X:B->A) f)) (v((Y:B->A) f)) =
                ring_div k2 (v x) (v y)`
  (LABEL_TAC "form") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "sk" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(f:B) IN w`))) THEN
    USE_THEN "key" MATCH_MP_TAC THEN EXISTS_TAC `f:B` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\f. ring_div k2 ((v:A->C)((X:B->A) f)) (v((Y:B->A) f))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN USE_THEN "form" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[RING_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_div] THEN
    X_GEN_TAC `f:B` THEN DISCH_TAC THEN
    USE_THEN "sk" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(f:B) IN w`))) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV];
    SUBGOAL_THEN `ring_1 k1 IN (w:B->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    USE_THEN "form" (MP_TAC o SPECL
      [`ring_1 k1:B`; `ring_1 p:A`; `ring_1 p:A`]) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_div; RING_INV_1] THEN SIMP_TAC[RING_MUL_LID; RING_1];
    MAP_EVERY X_GEN_TAC [`f:B`; `g:B`] THEN STRIP_TAC THEN
    USE_THEN "sk" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(f:B) IN w`))) THEN
    USE_THEN "sk" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(g:B) IN w`))) THEN
    USE_THEN "form" (MP_TAC o SPECL
      [`ring_add k1 f g:B`;
       `ring_add p (ring_mul p ((X:B->A) f) ((Y:B->A) g))
                   (ring_mul p (X g) (Y f)):A`;
       `ring_mul p ((Y:B->A) f) (Y g):A`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[subring_of];
        ASM_SIMP_TAC[RING_ADD; RING_MUL];
        ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
        ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN
        UNDISCH_TAC `ring_mul k1 f ((u:A->B)((Y:B->A) f)) = u((X:B->A) f)` THEN
        UNDISCH_TAC `ring_mul k1 g ((u:A->B)((Y:B->A) g)) = u((X:B->A) g)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN `(f:B) IN ring_carrier k1 /\ (g:B) IN ring_carrier k1 /\
                      (u:A->B)((Y:B->A) f) IN ring_carrier k1 /\
                      u(Y g) IN ring_carrier k1` STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[] THEN ASM SET_TAC[];
          MATCH_MP_TAC ADD_ID THEN ASM_REWRITE_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(v:A->C)((X:B->A) f) IN ring_carrier k2 /\
                  v(X g) IN ring_carrier k2 /\
                  v((Y:B->A) f) IN ring_carrier k2 /\
                  v(Y g) IN ring_carrier k2` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; FDIV_ADD];
    MAP_EVERY X_GEN_TAC [`f:B`; `g:B`] THEN STRIP_TAC THEN
    USE_THEN "sk" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(f:B) IN w`))) THEN
    USE_THEN "sk" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(g:B) IN w`))) THEN
    USE_THEN "form" (MP_TAC o SPECL
      [`ring_mul k1 f g:B`;
       `ring_mul p ((X:B->A) f) (X g):A`;
       `ring_mul p ((Y:B->A) f) (Y g):A`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[subring_of];
        ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
        ASM_SIMP_TAC[RING_MUL] THEN
        UNDISCH_TAC `ring_mul k1 f ((u:A->B)((Y:B->A) f)) = u((X:B->A) f)` THEN
        UNDISCH_TAC `ring_mul k1 g ((u:A->B)((Y:B->A) g)) = u((X:B->A) g)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN `(f:B) IN ring_carrier k1 /\ (g:B) IN ring_carrier k1 /\
                      (u:A->B)((Y:B->A) f) IN ring_carrier k1 /\
                      u(Y g) IN ring_carrier k1` STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[] THEN ASM SET_TAC[];
          MATCH_MP_TAC MUL_ID THEN ASM_REWRITE_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(v:A->C)((X:B->A) f) IN ring_carrier k2 /\
                  v(X g) IN ring_carrier k2 /\
                  v((Y:B->A) f) IN ring_carrier k2 /\
                  v(Y g) IN ring_carrier k2` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; FDIV_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficientwise images of power series in the Laurent field: x |->        *)
(* laurent_embed l (j o x) is a ring homomorphism for a homomorphism j into  *)
(* a field l.                                                                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_EMBED_POWSER_MAP_HOMOMORPHISM = prove
 (`!(a:A ring) (l:B ring) (j:A->B).
        field l /\ ring_homomorphism(a,l) j
        ==> ring_homomorphism(powser_ring a (:1),laurent_field l)
                             (\x. laurent_embed l (j o x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. laurent_embed l ((j:A->B) o x)) =
                laurent_embed l o (\x. j o x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (l:B ring) (:1)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_RINGS] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
  ASM_SIMP_TAC[LRF_BASICS]);;

(* ------------------------------------------------------------------------- *)
(* The same map is a ring monomorphism when j is one.                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_EMBED_POWSER_MAP_MONOMORPHISM = prove
 (`!(a:A ring) (l:B ring) (j:A->B).
        field l /\ ring_monomorphism(a,l) j
        ==> ring_monomorphism(powser_ring a (:1),laurent_field l)
                             (\x. laurent_embed l (j o x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. laurent_embed l ((j:A->B) o x)) =
                laurent_embed l o (\x. j o x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (l:B ring) (:1)` THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_POWSER_RINGS; LRF_BASICS]);;

(* ------------------------------------------------------------------------- *)
(* A power series in one variable maps to 0 modulo an ideal j                *)
(* (coefficientwise) iff all its coefficients lie in j.                      *)
(* ------------------------------------------------------------------------- *)

let POWSER1_RING_COSET_EQ_0 = prove
 (`!(r:A ring) j p.
        ring_ideal r j /\ p IN ring_carrier(powser_ring r (:1))
        ==> (ring_coset r j o p = ring_0(powser_ring (quotient_ring r j) (:1))
             <=> !n. coeff n p IN j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!mm:1->num. mm = (\v:1. mm one)` (LABEL_TAC "one1") THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:1` THEN
    AP_TERM_TAC THEN MATCH_ACCEPT_TAC one;
    ALL_TAC] THEN
  SUBGOAL_THEN `!mm:1->num. (p:(1->num)->A) mm IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `mm:1->num` THEN
    USE_THEN "one1" (SUBST1_TAC o SPEC `mm:1->num`) THEN
    UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(powser_ring r (:1))` THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER; coeff] THEN
    DISCH_THEN(MP_TAC o SPEC `(mm:1->num) one`) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN
  ASM_SIMP_TAC[POWSER_RING; POLY_0; QUOTIENT_RING_0; o_THM;
               RING_COSET_EQ_IDEAL] THEN
  REWRITE_TAC[coeff] THEN EQ_TAC THENL
   [SIMP_TAC[];
    DISCH_TAC THEN X_GEN_TAC `mm:1->num` THEN
    USE_THEN "one1" (SUBST1_TAC o SPEC `mm:1->num`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction homomorphism of a valuation subring w of a subfield of the  *)
(* Laurent series over l given by power series presentations over a ring a   *)
(* with a ring monomorphism j into l: red f = (x mod m)/(y mod m) for every  *)
(* presentation f * j(y) = j(x) with y not 0 mod the maximal ideal m, and    *)
(* the kernel of red is the maximal ideal (the nonunits) of w.               *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_POWSER_PRESENTATION_RESIDUE_HOM = prove
 (`!(l:B ring) (a:A ring) (j:A->B) (m:A->bool) kc w.
        field l /\ ring_monomorphism(a,l) j /\ maximal_ideal a m /\
        kc subfield_of laurent_field l /\
        valuation_subring (subring_generated (laurent_field l) kc) w /\
        (!f. f IN kc
             ==> (f IN w <=>
                  ?x y. x IN ring_carrier(powser_ring a (:1)) /\
                        y IN ring_carrier(powser_ring a (:1)) /\
                        (?n. ~(coeff n y IN m)) /\
                        ring_mul (laurent_field l) f (laurent_embed l (j o y)) =
                        laurent_embed l (j o x))) /\
        (!f x y. f IN kc /\
                 x IN ring_carrier(powser_ring a (:1)) /\
                 y IN ring_carrier(powser_ring a (:1)) /\
                 (?n. ~(coeff n y IN m)) /\
                 ring_mul (laurent_field l) f (laurent_embed l (j o y)) =
                 laurent_embed l (j o x)
                 ==> (f IN w /\
                      (f = ring_0(laurent_field l) \/
                       ~(ring_inv (laurent_field l) f IN w)) <=>
                      !n. coeff n x IN m))
        ==> ?red. ring_homomorphism
                   (subring_generated (laurent_field l) w,
                    laurent_field(quotient_ring a m)) red /\
                  (!f x y. f IN w /\
                           x IN ring_carrier(powser_ring a (:1)) /\
                           y IN ring_carrier(powser_ring a (:1)) /\
                           (?n. ~(coeff n y IN m)) /\
                           ring_mul (laurent_field l) f
                             (laurent_embed l (j o y)) =
                           laurent_embed l (j o x)
                           ==> red f =
                               ring_div (laurent_field(quotient_ring a m))
                                (laurent_embed (quotient_ring a m)
                                  (ring_coset a m o x))
                                (laurent_embed (quotient_ring a m)
                                  (ring_coset a m o y))) /\
                  ring_kernel(subring_generated (laurent_field l) w,
                              laurent_field(quotient_ring a m)) red =
                  {f | f IN w /\
                       (f = ring_0(laurent_field l) \/
                        ~(ring_inv (laurent_field l) f IN w))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hw") (LABEL_TAC "hnu"))))))) THEN
  SUBGOAL_THEN `ring_ideal a (m:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring a (m:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `kc subring_of laurent_field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subfield_of]; ALL_TAC] THEN
  SUBGOAL_THEN `w SUBSET kc /\ w subring_of laurent_field(l:B ring)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    REWRITE_TAC[subring_of] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of]) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(powser_ring (a:A ring) (:1))
        ==> laurent_embed (quotient_ring a m) (ring_coset a m o z) IN
            ring_carrier(laurent_field(quotient_ring a m))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`powser_ring (a:A ring) (:1)`;
                   `laurent_field(quotient_ring (a:A ring) m)`;
                   `\x. laurent_embed (quotient_ring (a:A ring) m)
                          (ring_coset a m o x)`;
                   `z:(1->num)->A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[LAURENT_EMBED_POWSER_MAP_HOMOMORPHISM;
                 RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(powser_ring (a:A ring) (:1))
        ==> (laurent_embed (quotient_ring a m) (ring_coset a m o y) =
             ring_0(laurent_field(quotient_ring a m)) <=>
             !n. coeff n y IN m)`
  (LABEL_TAC "z0") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`powser_ring (quotient_ring (a:A ring) m) (:1)`;
                   `laurent_field(quotient_ring (a:A ring) m)`;
                   `laurent_embed (quotient_ring (a:A ring) m)`;
                   `ring_coset (a:A ring) m o (y:(1->num)->A)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD] THEN
      MATCH_MP_TAC IN_RING_POWERSERIES_CARRIER_COMPOSE THEN
      EXISTS_TAC `a:A ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[POWSER1_RING_COSET_EQ_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`powser_ring (a:A ring) (:1)`; `laurent_field(l:B ring)`;
    `laurent_field(quotient_ring (a:A ring) m)`;
    `\x. laurent_embed (l:B ring) ((j:A->B) o x)`;
    `\x. laurent_embed (quotient_ring (a:A ring) m) (ring_coset a m o x)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   FIELD_PRESENTATION_RING_HOMOMORPHISM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[LAURENT_EMBED_POWSER_MAP_MONOMORPHISM;
                 LAURENT_EMBED_POWSER_MAP_HOMOMORPHISM;
                 RING_HOMOMORPHISM_RING_COSET; LAURENT_FIELD] THEN
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    USE_THEN "hw" (MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(1->num)->A`
      (X_CHOOSE_THEN `y:(1->num)->A`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
    ASM_SIMP_TAC[NOT_FORALL_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fm")) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "fm" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NOT_FORALL_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_kernel] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN
  ASM_CASES_TAC `(f:((1->num)->B)#((1->num)->B)->bool) IN w` THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "hw" (MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(1->num)->A`
    (X_CHOOSE_THEN `y:(1->num)->A`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  USE_THEN "fm" (MP_TAC o SPECL
    [`f:((1->num)->B)#((1->num)->B)->bool`; `x:(1->num)->A`;
     `y:(1->num)->A`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NOT_FORALL_THM]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "hnu" (MP_TAC o SPECL
    [`f:((1->num)->B)#((1->num)->B)->bool`; `x:(1->num)->A`;
     `y:(1->num)->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_0; LAURENT_FIELD] THEN ASM_SMT_TAC[]);;

the_interface := laurentpowserresidue_saved_interface;;
