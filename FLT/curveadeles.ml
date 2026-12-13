(* ========================================================================= *)
(* Repartitions, A(D) and the index of speciality and Riemann's theorem      *)
(* (Stichtenoth 1.5.1-1.5.4).                                                *)
(*                                                                           *)
(* The constants: curve_adele_space (k,l) h (restricted_product_ring over    *)
(* the places with factor l and subring w, a k-module through the constant   *)
(* families of h), curve_adele_bdd (k,l) h d (a w = 0 or ord_w (a w) + D(w)  *)
(* >= 0 at every place) and curve_speciality_index (k,l) h d (the dimension  *)
(* of A/(A(D) + K), 0 when infinite; CURVE_SPECIALITY_INDEX_ALT states it    *)
(* through the other two). The constant families are written out: IMAGE (\x. *)
(* RESTRICTION {w | curve_place (k,l) h w} (\w. x)) (ring_carrier l).        *)
(*                                                                           *)
(* The first part develops everything written out, with the ring and the     *)
(* module named by equations r = ..., m = ... (the twelve theorems the       *)
(* constant forms restate are named NAME_EXPLICIT). The second states the    *)
(* API and the theorems through the constants: A(D) is a submodule,          *)
(* monotone, meeting the constant families in L(D), and every repartition    *)
(* lies in some A(D); dim A(D2)/A(D1) = deg D2 - deg D1 and dim              *)
(* (A(D2)+K)/(A(D1)+K) = (deg D2 - ell D2) - (deg D1 - ell D1) for D1 <= D2; *)
(* when D0 reaches the genus g, A = A(D0) + K (CURVE_ADELE_EQ_REACHED) and   *)
(* A/(A(D) + K) is finite dimensional of dimension ell D - (deg D + 1 - g)   *)
(* (CURVE_SPECIALITY_FORMULA, Riemann's theorem). The index of speciality is *)
(* then ell D - (deg D + 1 - g) (CURVE_SPECIALITY_INDEX_REACHED), 0 at D0    *)
(* and at a multiple of any place, and the genus formula holds for curves    *)
(* over perfect fields (CURVE_SPECIALITY_INDEX_CURVE).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 41 of the 55 theorems of this file are kept.  *)

needs "FLT/curvegenus.ml";;

(* ------------------------------------------------------------------------- *)
(* The constants                                                             *)
(* ------------------------------------------------------------------------- *)

(* The repartitions, restricted_product_ring over the places with factor l   *)
(* and subring w (the families with finitely many poles), a k-module through *)
(* the constant families of h.                                               *)
let curve_adele_space = new_definition
 `curve_adele_space (k:A ring,l:B ring) (h:A->B) =
        algebra_module
         (k,restricted_product_ring {w | curve_place (k,l) h w}
              (\w. l) (\w. w))
         (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a))`;;

(* The repartitions a with a w = 0 or ord_w (a w) + D(w) >= 0 at every place *)
(* (the sign of curve_lspace).                                               *)
let curve_adele_bdd = new_definition
 `curve_adele_bdd (k:A ring,l:B ring) (h:A->B) (d:(B->bool)frag) =
        {a | a IN ring_carrier
                   (restricted_product_ring {w | curve_place (k,l) h w}
                     (\w. l) (\w. w)) /\
             !w. curve_place (k,l) h w
                 ==> a w = ring_0 l \/
                     &0 <= curve_ord l w (a w) + dest_frag d w}`;;

(* The dimension over k of A/(A(D) + K), with the convention 0 when it is    *)
(* not finitely generated; the k-span of A(D) and the constant families      *)
(* keeps only members of the repartitions. CURVE_SPECIALITY_INDEX_ALT states *)
(* it through curve_adele_space and curve_adele_bdd.                         *)
let curve_speciality_index = new_definition
 `curve_speciality_index (k:A ring,l:B ring) (h:A->B) (d:(B->bool)frag) =
        let r = restricted_product_ring {w | curve_place (k,l) h w}
                 (\w. l) (\w. w) in
        let m = algebra_module (k,r)
                 (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)) in
        let q = quotient_module m
                 (module_span k m
                   ({a | a IN ring_carrier r /\
                         !w. curve_place (k,l) h w
                             ==> a w = ring_0 l \/
                                 &0 <= curve_ord l w (a w) + dest_frag d w}
                    UNION
                    IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w}
                                (\w. x))
                          (ring_carrier l))) in
        if finitely_generated_module k q then module_dimension k q else 0`;;

(* ------------------------------------------------------------------------- *)
(* The repartitions, A(D) and the constant families                          *)
(* ------------------------------------------------------------------------- *)

(* The repartitions are the families with finitely many poles                *)
let CURVE_REPARTITION_CARRIER = prove
 (`!k l (h:A->B).
        field_extension (k,l) h
        ==> ring_carrier
             (restricted_product_ring {w | curve_place (k,l) h w}
               (\w. l) (\w. w)) =
            {a | a IN cartesian_product {w | curve_place (k,l) h w}
                        (\w. ring_carrier l) /\
                 FINITE {w | curve_place (k,l) h w /\ ~(a w IN w)}}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{w | curve_place (k,l) (h:A->B) w}`;
                 `(\w. l):(B->bool)->B ring`; `(\w. w):(B->bool)->B->bool`]
    (CONJUNCT1 RESTRICTED_PRODUCT_RING)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MESON_TAC[CURVE_PLACE_IMP]; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* The repartitions are a k-module through the constant families of h        *)
let CURVE_REPARTITION_MODULE = prove
 (`!k l (h:A->B).
        field_extension (k,l) h
        ==> ring_homomorphism
             (k,restricted_product_ring {w | curve_place (k,l) h w}
                  (\w. l) (\w. w))
             (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)) /\
            module k
             (algebra_module
               (k,restricted_product_ring {w | curve_place (k,l) h w}
                    (\w. l) (\w. w))
               (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  REWRITE_TAC[MODULE_ALGEBRA_MODULE] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `{w | curve_place (k,l) (h:A->B) w}`;
                 `(\w. l):(B->bool)->B ring`; `(\w. w):(B->bool)->B->bool`;
                 `\a. RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                                  (\w. h a)`]
    RING_HOMOMORPHISM_RESTRICTED_PRODUCT_COMPONENTWISE) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MESON_TAC[CURVE_PLACE_IMP]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  SIMP_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:(B->bool)->bool` THEN
  REWRITE_TAC[FINITE_EMPTY; SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[CURVE_PLACE_IMP]);;

(* The components of a repartition at the places are in l                    *)
let CURVE_REPARTITION_COMPONENT = prove
 (`!k l (h:A->B) r a w.
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        a IN ring_carrier r /\ curve_place (k,l) h w
        ==> a w IN ring_carrier l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN SUBST1_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`(\w. l):(B->bool)->B ring`;
                 `{w | curve_place (k,l) (h:A->B) w}`;
                 `(\w. w):(B->bool)->B->bool`; `w:B->bool`]
    RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `a:(B->bool)->B` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  ASM_REWRITE_TAC[]);;

(* Written-out form of CURVE_ADELE_BDD_SUBMODULE:                            *)
(* A(D) is a k-submodule of the repartitions                                 *)
let CURVE_ADELE_BDD_SUBMODULE_EXPLICIT = prove
 (`!k l (h:A->B) r m d.
        field_extension (k,l) h /\
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        m = algebra_module (k,r)
             (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a))
        ==> submodule k m
             {a | a IN ring_carrier r /\
                  !w. curve_place (k,l) h w
                      ==> a w = ring_0 l \/
                          &0 <= curve_ord l w (a w) + dest_frag d w}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "comp"
     (MATCH_MP (REWRITE_RULE[IMP_CONJ] CURVE_REPARTITION_COMPONENT) th) THEN
    SUBST_ALL_TAC th) THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_REPARTITION_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[algebra_module; submodule; subgroup_of; RING_ADDITIVE_GROUP;
              SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[RING_0];
    REWRITE_TAC[RESTRICTED_PRODUCT_RING] THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM];
    X_GEN_TAC `x:(B->bool)->B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_NEG] THEN REWRITE_TAC[RESTRICTED_PRODUCT_RING] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    REMOVE_THEN "comp" (MP_TAC o SPECL [`x:(B->bool)->B`; `w:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `(x:(B->bool)->B) w`] CURVE_ORD_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:(B->bool)->B`; `y:(B->bool)->B`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN REWRITE_TAC[RESTRICTED_PRODUCT_RING] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    REMOVE_THEN "comp" (fun th ->
      MP_TAC(SPECL [`x:(B->bool)->B`; `w:B->bool`] th) THEN
      MP_TAC(SPECL [`y:(B->bool)->B`; `w:B->bool`] th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`)) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x:(B->bool)->B) w = ring_0 l` THEN
    ASM_SIMP_TAC[RING_ADD_LZERO] THEN
    ASM_CASES_TAC `(y:(B->bool)->B) w = ring_0 l` THEN
    ASM_SIMP_TAC[RING_ADD_RZERO] THEN
    ASM_CASES_TAC `ring_add l ((x:(B->bool)->B) w) (y w) = ring_0 l` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `(x:(B->bool)->B) w`; `(y:(B->bool)->B) w`]
      CURVE_ORD_ADD) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`c:A`; `x:(B->bool)->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. h c) IN
      ring_carrier (restricted_product_ring {w | curve_place (k,l) h w}
                     (\w. l) (\w. w))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
        `restricted_product_ring {w | curve_place (k,l) (h:A->B) w}
                     (\w. l) (\w. w)`;
        `\a. RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. h a)`;
        `c:A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN REWRITE_TAC[RESTRICTED_PRODUCT_RING] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    REMOVE_THEN "comp" (MP_TAC o SPECL [`x:(B->bool)->B`; `w:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_CASES_TAC `c:A = ring_0 k` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:A`;
                   `(x:(B->bool)->B) w`] CURVE_ORD_SMUL) THEN
    ASM_SIMP_TAC[]]);;

(* The constant families: with finitely many poles everywhere, the           *)
(* diagonal map of l into the repartitions is a ring homomorphism            *)
let CURVE_REPARTITION_DIAGONAL_HOMOMORPHISM = prove
 (`!k l (h:A->B) r.
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        (!x. x IN ring_carrier l
             ==> FINITE {w | curve_place (k,l) h w /\ ~(x IN w)})
        ==> ring_homomorphism (l,r)
             (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `{w | curve_place (k,l) (h:A->B) w}`;
                 `(\w. l):(B->bool)->B ring`; `(\w. w):(B->bool)->B->bool`;
                 `\x:B. RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                                  (\w. x)`]
    RING_HOMOMORPHISM_RESTRICTED_PRODUCT_COMPONENTWISE) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MESON_TAC[CURVE_PLACE_IMP]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  SIMP_TAC[RING_HOMOMORPHISM_ID] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:B->bool` THEN
  ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN ASM_REWRITE_TAC[]);;

(* Written-out form of CURVE_ADELE_DIAGONAL:                                 *)
(* When every element has finitely many poles (with principal divisors,      *)
(* or l finite over some k(x)), the constant families are                    *)
(* repartitions and a k-submodule                                            *)
let CURVE_ADELE_DIAGONAL_EXPLICIT = prove
 (`!k l (h:A->B) r m.
        field_extension (k,l) h /\
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        m = algebra_module (k,r)
             (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)) /\
        (!x. x IN ring_carrier l
             ==> FINITE {w | curve_place (k,l) h w /\ ~(x IN w)})
        ==> IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                  (ring_carrier l) SUBSET ring_carrier r /\
            submodule k m
             (IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                    (ring_carrier l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN(fun th -> DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP CURVE_REPARTITION_DIAGONAL_HOMOMORPHISM o
        CONJ th)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[ring_homomorphism] th]) THEN
  MP_TAC(ISPECL [`l:B ring`; `r:((B->bool)->B) ring`;
     `\x:B. RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. x)`;
     `ring_carrier l:B->bool`] SUBRING_OF_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[CARRIER_SUBRING_OF] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[subring_of; algebra_module; submodule; subgroup_of;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `y:(B->bool)->B`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(h:A->B) c` THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* Written-out form of CURVE_ADELE_BDD_MONO:                                 *)
(* A(D) is monotone in D                                                     *)
let CURVE_ADELE_BDD_MONO_EXPLICIT = prove
 (`!k l (h:A->B) r d1 d2.
        (!w. curve_place (k,l) h w ==> dest_frag d1 w <= dest_frag d2 w)
        ==> {a | a IN ring_carrier r /\
                 !w. curve_place (k,l) h w
                     ==> a w = ring_0 l \/
                         &0 <= curve_ord l w (a w) + dest_frag d1 w} SUBSET
            {a | a IN ring_carrier r /\
                 !w. curve_place (k,l) h w
                     ==> a w = ring_0 l \/
                         &0 <= curve_ord l w (a w) + dest_frag d2 w}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `a:(B->bool)->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`)) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[INT_ARITH `!x y z:int. y <= z /\ &0 <= x + y ==> &0 <= x + z`]);;

(* Written-out form of CURVE_ADELE_BDD_DIAGONAL:                             *)
(* A(D) meets the constant families in the image of L(D)                     *)
let CURVE_ADELE_BDD_DIAGONAL_EXPLICIT = prove
 (`!k l (h:A->B) r d.
        field_extension (k,l) h /\
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        (!x. x IN ring_carrier l
             ==> FINITE {w | curve_place (k,l) h w /\ ~(x IN w)})
        ==> {a | a IN ring_carrier r /\
                 !w. curve_place (k,l) h w
                     ==> a w = ring_0 l \/
                         &0 <= curve_ord l w (a w) + dest_frag d w} INTER
            IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                  (ring_carrier l) =
            IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                  (curve_lspace (k,l) h d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN(fun th ->
    DISCH_THEN(ASSUME_TAC o MATCH_MP CURVE_REPARTITION_DIAGONAL_HOMOMORPHISM o
        CONJ th)) THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN s ==> ((f:B->(B->bool)->B) x IN t <=> x IN u)) /\ u SUBSET s
    ==> t INTER IMAGE f s = IMAGE f u`) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; curve_lspace] THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[curve_lspace; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* Written-out form of CURVE_ADELE_BDD_EXISTS:                               *)
(* Every repartition lies in some A(D) with D >= D0                          *)
let CURVE_ADELE_BDD_EXISTS_EXPLICIT = prove
 (`!k l (h:A->B) r a d0.
        field_extension (k,l) h /\
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        a IN ring_carrier r /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> ?d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!w. curve_place (k,l) h w
                     ==> dest_frag d0 w <= dest_frag d w) /\
                a IN
                 {a | a IN ring_carrier r /\
                      !w. curve_place (k,l) h w
                          ==> a w = ring_0 l \/
                              &0 <= curve_ord l w (a w) + dest_frag d w}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_REPARTITION_CARRIER) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o REWRITE_RULE[th; IN_ELIM_THM] o
    check (free_in `a:(B->bool)->B` o concl))) THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `mk_frag (\w. if curve_place (k,l) (h:A->B) w
                 then max (dest_frag (d0:(B->bool)frag) w)
                          (--(curve_ord l w ((a:(B->bool)->B) w)))
                 else &0)` THEN
  SUBGOAL_THEN
   `dest_frag (mk_frag (\w. if curve_place (k,l) (h:A->B) w
                 then max (dest_frag (d0:(B->bool)frag) w)
                          (--(curve_ord l w ((a:(B->bool)->B) w)))
                 else &0)) =
    (\w. if curve_place (k,l) (h:A->B) w
                 then max (dest_frag (d0:(B->bool)frag) w)
                          (--(curve_ord l w ((a:(B->bool)->B) w)))
                 else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{w | curve_place (k,l) (h:A->B) w /\ ~((a:(B->bool)->B) w IN w)}
      UNION frag_support (d0:(B->bool)frag)` THEN
    ASM_REWRITE_TAC[FINITE_UNION; FINITE_FRAG_SUPPORT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; frag_support] THEN
    X_GEN_TAC `w:B->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `(a:(B->bool)->B) w`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_CASES_TAC `(a:(B->bool)->B) w IN w` THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    X_GEN_TAC `w:B->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* dim A(D2)/A(D1) (Stichtenoth 1.5.2(a))                                    *)
(* ------------------------------------------------------------------------- *)

(* A submodule modulo itself is trivial                                      *)
let QUOTIENT_MODULE_SELF_DIMENSION = prove
 (`!r (M:B group#(A->B->B)) s.
        field r /\ module r M /\ submodule r M s
        ==> finitely_generated_module r
             (quotient_module (submodule_generated r M s) s) /\
            module_dimension r
             (quotient_module (submodule_generated r M s) s) = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_DIMENSION_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module r (submodule_generated r (M:B group#(A->B->B)) s) /\
    submodule r (submodule_generated r M s) s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; SUBMODULE_GENERATED_OF_SUBMODULE]
       THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `s:B->bool`; `s:B->bool`]
      SUBMODULE_OF_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; trivial_group] THEN
  MP_TAC(ISPECL [`r:A ring`; `submodule_generated r (M:B group#(A->B->B)) s`;
                 `s:B->bool`] QUOTIENT_MODULE_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBMODULE_GENERATED] THEN
  CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]);;

(* Chain additivity: for submodules s1 <= s <= s2, M(s2)/s1 is finite        *)
(* dimensional when M(s)/s1 and M(s2)/s are, and its dimension is the sum    *)
let QUOTIENT_MODULE_CHAIN_DIMENSION = prove
 (`!r (M:B group#(A->B->B)) s1 s s2.
        field r /\ module r M /\
        submodule r M s1 /\ submodule r M s /\ submodule r M s2 /\
        s1 SUBSET s /\ s SUBSET s2 /\
        finitely_generated_module r
         (quotient_module (submodule_generated r M s) s1) /\
        finitely_generated_module r
         (quotient_module (submodule_generated r M s2) s)
        ==> finitely_generated_module r
             (quotient_module (submodule_generated r M s2) s1) /\
            module_dimension r
             (quotient_module (submodule_generated r M s2) s1) =
            module_dimension r
             (quotient_module (submodule_generated r M s) s1) +
            module_dimension r
             (quotient_module (submodule_generated r M s2) s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `s1:B->bool`; `s:B->bool`;
    `s2:B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`]
    SUBMODULE_GENERATED_OF_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s2:B->bool`]
    SUBMODULE_GENERATED_OF_SUBMODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  REPEAT(DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                               REWRITE_TAC[th])) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_NOETHERIAN_RING) THEN
  SUBGOAL_THEN `module r (subgroup_generated G s2,(e:A->B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (subgroup_generated G s2,(e:A->B->B)) s1 /\
    submodule r (subgroup_generated G s2,e) s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED] THEN
    ASM_MESON_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (s2:B->bool)`;
                 `e:A->B->B`; `s:B->bool`; `s1:B->bool`]
    THIRD_MODULE_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module r (quotient_module (subgroup_generated G s2,(e:A->B->B)) s1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (quotient_module (subgroup_generated G s2,(e:A->B->B)) s1)
      (IMAGE (right_coset (subgroup_generated G s2) s1) s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(subgroup_generated (G:B group) s2,(e:A->B->B))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (s2:B->bool)`;
                   `e:A->B->B`; `s1:B->bool`]
      MODULE_EPIMORPHISM_RIGHT_COSET) THEN
    ASM_SIMP_TAC[MODULE_EPIMORPHISM_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (quotient_module (subgroup_generated G s2,(e:A->B->B)) s) /\
    module r (quotient_module (subgroup_generated G s,(e:A->B->B)) s1) /\
    module r (quotient_module
               (quotient_module (subgroup_generated G s2,(e:A->B->B)) s1)
               (IMAGE (right_coset (subgroup_generated G s2) s1) s))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_OF_SUBGROUP_GENERATED;
                 SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_module (subgroup_generated G s2,(e:A->B->B)) s`;
    `quotient_module
      (quotient_module (subgroup_generated G s2,(e:A->B->B)) s1)
      (IMAGE (right_coset (subgroup_generated G s2) s1) s)`]
    MODULE_DIMENSION_ISOMORPHIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(subgroup_generated
      (FST(quotient_module (subgroup_generated G s2,(e:A->B->B)) s1))
      (IMAGE (right_coset (subgroup_generated G s2) s1) s),
     SND(quotient_module (subgroup_generated G s2,e) s1)) =
    quotient_module (subgroup_generated G s,e) s1`
  ASSUME_TAC THENL
   [REWRITE_TAC[quotient_module; FST; SND; PAIR_EQ;
                GROUP_SETMUL_SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`subgroup_generated G (s2:B->bool)`; `s:B->bool`;
                   `s1:B->bool`] QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (s2:B->bool)`;
                     `e:A->B->B`] MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(quotient_module (subgroup_generated G s2,(e:A->B->B)) s1)`;
    `SND(quotient_module (subgroup_generated G s2,(e:A->B->B)) s1)`;
    `IMAGE (right_coset (subgroup_generated G s2) s1) (s:B->bool)`]
   NOETHERIAN_MODULE_SUBMODULE_QUOTIENT) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `quotient_module (subgroup_generated G s2,(e:A->B->B)) s1`;
    `IMAGE (right_coset (subgroup_generated G s2) s1) (s:B->bool)`]
   MODULE_DIMENSION_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* A(D - P) inside A(D): the a with a(P) = 0 or ord_P a(P) + D(P) > 0        *)
let CURVE_ADELE_BDD_SUB_OF = prove
 (`!k l (h:A->B) (r:((B->bool)->B) ring) d p.
        curve_place (k,l) h p
        ==> {a | a IN ring_carrier r /\
                 !w. curve_place (k,l) h w
                     ==> a w = ring_0 l \/
                         &0 <= curve_ord l w (a w) +
                               dest_frag (frag_sub d (frag_of p)) w} =
            {a | a IN {a | a IN ring_carrier r /\
                           !w. curve_place (k,l) h w
                               ==> a w = ring_0 l \/
                                   &0 <= curve_ord l w (a w) +
                                         dest_frag d w} /\
                 (a p = ring_0 l \/
                  &0 < curve_ord l p (a p) + dest_frag d p)}`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `a:(B->bool)->B` THEN
  REWRITE_TAC[IN_ELIM_THM; DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  ASM_CASES_TAC `(a:(B->bool)->B) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(a:(B->bool)->B) v = ring_0 l` THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN INT_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `p:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(a:(B->bool)->B) p = ring_0 l` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `v:B->bool = p` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `(a:(B->bool)->B) p = ring_0 l` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(a:(B->bool)->B) p = ring_0 l \/
        &0 < curve_ord l p (a p) + dest_frag d p` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[INT_SUB_RZERO] THEN ASM_SIMP_TAC[]]]);;

(* The step D - P -> D: A(D)/A(D - P) has dimension deg P, through the map   *)
(* a |-> class of z a(P) in the residue field at P, ord_P z = D(P); it is    *)
(* onto, the family y / z at P and 0 elsewhere being in A(D)                 *)
let CURVE_ADELE_BDD_STEP = prove
 (`!k l (h:A->B) r m d p.
        field_extension (k,l) h /\
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        m = algebra_module (k,r)
             (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)) /\
        curve_place (k,l) h p /\ ~(curve_place_degree (k,l) h p = 0)
        ==> finitely_generated_module k
             (quotient_module
               (submodule_generated k m
                 {a | a IN ring_carrier r /\
                      !w. curve_place (k,l) h w
                          ==> a w = ring_0 l \/
                              &0 <= curve_ord l w (a w) + dest_frag d w})
               {a | a IN ring_carrier r /\
                    !w. curve_place (k,l) h w
                        ==> a w = ring_0 l \/
                            &0 <= curve_ord l w (a w) +
                                  dest_frag (frag_sub d (frag_of p)) w}) /\
            module_dimension k
             (quotient_module
               (submodule_generated k m
                 {a | a IN ring_carrier r /\
                      !w. curve_place (k,l) h w
                          ==> a w = ring_0 l \/
                              &0 <= curve_ord l w (a w) + dest_frag d w})
               {a | a IN ring_carrier r /\
                    !w. curve_place (k,l) h w
                        ==> a w = ring_0 l \/
                            &0 <= curve_ord l w (a w) +
                                  dest_frag (frag_sub d (frag_of p)) w}) =
            curve_place_degree (k,l) h p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC
   `s = {a | a IN ring_carrier r /\
             !w. curve_place (k,l) (h:A->B) w
                 ==> a w = ring_0 l \/
                     &0 <= curve_ord l w (a w) + dest_frag d w}` THEN
  ABBREV_TAC
   `t = {a | a IN ring_carrier r /\
             !w. curve_place (k,l) (h:A->B) w
                 ==> a w = ring_0 l \/
                     &0 <= curve_ord l w (a w) +
                           dest_frag (frag_sub d (frag_of p)) w}` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `module k (m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_REPARTITION_MODULE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B) ring`;
    `m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B))`;
    `d:(B->bool)frag`] CURVE_ADELE_BDD_SUBMODULE_EXPLICIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B) ring`;
    `m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B))`;
    `frag_sub d (frag_of (p:B->bool))`]
    CURVE_ADELE_BDD_SUBMODULE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B))`;
    `s:((B->bool)->B)->bool`] SUBMODULE_GENERATED_OF_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `FST(m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B))) =
    ring_additive_group r /\
    SND m = (\c x. ring_mul r
                    (RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                                 (\w. h c)) x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[algebra_module]; ALL_TAC] THEN
  ABBREV_TAC
   `mx = {y:B | y IN p /\ (y = ring_0 l \/ ~(ring_inv l y IN p))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l p) (mx:B->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
                   `mx:B->bool`] CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l p) = (p:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `mx:B->bool`]
    CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `mx:B->bool`]
    CURVE_PLACE_FINITE_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `mx:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
                 `dest_frag d (p:B->bool)`] CURVE_ORD_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a w. a IN ring_carrier r /\ curve_place (k,l) (h:A->B) w
          ==> (a:(B->bool)->B) w IN ring_carrier l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_REPARTITION_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN s ==> ring_mul l z ((a:(B->bool)->B) p) IN p`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:(B->bool)->B` THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `p:B->bool`)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:(B->bool)->B) p IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(a:(B->bool)->B) p = ring_0 l` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `z:B`;
                   `(a:(B->bool)->B) p`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (p:B->bool)`; `mx:B->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!y:B. y IN p
          ==> ring_coset (subring_generated l p) mx y IN
              ring_carrier(quotient_ring (subring_generated l p) (mx:B->bool))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated l (p:B->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:((B->bool)->B)->bool) subgroup_of ring_additive_group r /\
    (t:((B->bool)->B)->bool) subgroup_of ring_additive_group r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule k
       (m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B))) s` THEN
    UNDISCH_TAC
     `submodule k
       (m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B))) t` THEN
    ASM_REWRITE_TAC[SUBMODULE_GEN] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(B->bool)->B. x IN s ==> x IN ring_carrier r /\ x p IN ring_carrier l`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:(B->bool)->B.
      ring_add r x y p = ring_add l (x p) (y p) /\
      ring_mul r x y p = ring_mul l (x p) (y p)`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[RESTRICTED_PRODUCT_RING] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
     ((subgroup_generated (ring_additive_group r) s,
       (\c x. ring_mul r (RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                            (\w. h c)) (x:(B->bool)->B))),
      (FST(algebra_module (k,quotient_ring (subring_generated l p) mx)
            (ring_coset (subring_generated l p) mx o h)),
       SND(algebra_module (k,quotient_ring (subring_generated l p) mx)
            (ring_coset (subring_generated l p) mx o h))))
     (\a:(B->bool)->B.
        ring_coset (subring_generated l p) mx (ring_mul l z (a p)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_module; FST; SND; module_homomorphism;
                GROUP_HOMOMORPHISM; CONJUNCT2 SUBGROUP_GENERATED;
                RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                 FORALL_IN_IMAGE; o_THM] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN
       `(x:(B->bool)->B) p IN ring_carrier l /\
        (y:(B->bool)->B) p IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_LDISTRIB];
      SUBGOAL_THEN
       `(x:(B->bool)->B) p IN ring_carrier l /\
        (h:A->B) a IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `ring_mul l z (ring_mul l ((h:A->B) a) ((x:(B->bool)->B) p)) =
        ring_mul l (h a) (ring_mul l z (x p))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel
     (subgroup_generated (ring_additive_group r) s,
      FST(algebra_module (k,quotient_ring (subring_generated l p) mx)
           (ring_coset (subring_generated l p) mx o (h:A->B))))
     (\a:(B->bool)->B.
        ring_coset (subring_generated l p) mx (ring_mul l z (a p))) = t`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B) ring`;
                   `d:(B->bool)frag`; `p:B->bool`] CURVE_ADELE_BDD_SUB_OF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[group_kernel; algebra_module; FST; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; QUOTIENT_RING_0] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `a:(B->bool)->B` THEN
    ASM_CASES_TAC `(a:(B->bool)->B) IN s` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:(B->bool)->B) p IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (p:B->bool)`; `mx:B->bool`;
                   `ring_mul l z ((a:(B->bool)->B) p)`]
      RING_COSET_EQ_IDEAL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
                   `mx:B->bool`; `ring_mul l z ((a:(B->bool)->B) p)`]
      CURVE_PLACE_IDEAL_ORD) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `(a:(B->bool)->B) p = ring_0 l` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; FIELD_MUL_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `z:B`;
                   `(a:(B->bool)->B) p`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image
     (subgroup_generated (ring_additive_group r) s,
      FST(algebra_module (k,quotient_ring (subring_generated l p) mx)
           (ring_coset (subring_generated l p) mx o (h:A->B))))
     (\a:(B->bool)->B.
        ring_coset (subring_generated l p) mx (ring_mul l z (a p))) =
    group_carrier
     (FST(algebra_module (k,quotient_ring (subring_generated l p) mx)
           (ring_coset (subring_generated l p) mx o (h:A->B))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_image; algebra_module; FST; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; QUOTIENT_RING] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:B->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:(B->bool)->B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul l z ((a:(B->bool)->B) p)` THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l /\ ring_inv l z IN ring_carrier l /\
                  ~(ring_inv l z = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `RESTRICTION {w | curve_place (k,l) (h:A->B) w}
        (\w. if w = p then ring_mul l (ring_inv l z) y else ring_0 l)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_LID];
      ALL_TAC] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_REPARTITION_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN X_GEN_TAC `v:B->bool` THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_MUL; RING_0];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:B->bool}` THEN
        REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING;
                    RESTRICTION] THEN
        X_GEN_TAC `v:B->bool` THEN
        ASM_CASES_TAC `v:B->bool = p` THEN ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `curve_place (k,l) (h:A->B) v` THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN SIMP_TAC[]];
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_CASES_TAC `y:B = ring_0 l` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISJ2_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
                     `ring_inv l z:B`; `y:B`] CURVE_ORD_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `z:B`]
        CURVE_ORD_INV) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `y:B`]
        CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:((B->bool)->B)->bool) SUBSET s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B) ring`;
                   `d:(B->bool)frag`; `p:B->bool`] CURVE_ADELE_BDD_SUB_OF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_additive_group r,
     (\c x. ring_mul r (RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                          (\w. h c)) (x:(B->bool)->B))) = m`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[algebra_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (subgroup_generated (ring_additive_group r) s,
              (\c x. ring_mul r (RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                                   (\w. h c)) (x:(B->bool)->B))) /\
    submodule k (subgroup_generated (ring_additive_group r) s,
              (\c x. ring_mul r (RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                                   (\w. h c)) (x:(B->bool)->B))) t`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_additive_group (r:((B->bool)->B) ring)`;
     `\c x. ring_mul r (RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                          (\w. h c)) (x:(B->bool)->B)`;
     `s:((B->bool)->B)->bool`] SUBMODULE_OF_SUBGROUP_GENERATED) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_additive_group (r:((B->bool)->B) ring)`;
     `\c x. ring_mul r (RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                          (\w. h c)) (x:(B->bool)->B)`;
     `s:((B->bool)->B)->bool`] MODULE_SUBMODULE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (ring_additive_group r) (s:((B->bool)->B)->bool)`;
    `\c x. ring_mul r (RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                         (\w. h c)) (x:(B->bool)->B)`;
    `FST(algebra_module (k,quotient_ring (subring_generated l p) mx)
          (ring_coset (subring_generated l p) mx o (h:A->B)))`;
    `SND(algebra_module (k,quotient_ring (subring_generated l p) mx)
          (ring_coset (subring_generated l p) mx o (h:A->B)))`;
    `\a:(B->bool)->B.
       ring_coset (subring_generated l p) mx (ring_mul l z (a p))`]
   FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `quotient_ring (subring_generated (l:B ring) p) (mx:B->bool)`;
                 `ring_coset (subring_generated l p) mx o (h:A->B)`]
    FINITE_EXTENSION_MODULE_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `algebra_module (k,quotient_ring (subring_generated l p) mx)
          (ring_coset (subring_generated l p) mx o (h:A->B))`;
    `quotient_module
      (subgroup_generated (ring_additive_group r) (s:((B->bool)->B)->bool),
       (\c x. ring_mul r (RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                           (\w. h c)) (x:(B->bool)->B))) t`]
    MODULE_DIMENSION_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_ALGEBRA_MODULE;
               FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_ALGEBRA_MODULE;
               FIELD_EXTENSION_IMP_HOMOMORPHISM]);;

(* Written-out form of CURVE_ADELE_BDD_QUOTIENT_DIMENSION:                   *)
(* dim A(D2)/A(D1) = deg D2 - deg D1 for D1 <= D2 (Stichtenoth 1.5.2(a))     *)
let CURVE_ADELE_BDD_QUOTIENT_DIMENSION_EXPLICIT = prove
 (`!k l (h:A->B) r m d1 d2.
        field_extension (k,l) h /\
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        m = algebra_module (k,r)
             (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)) /\
        d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        d2 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d1 w <= dest_frag d2 w) /\
        (!w. w IN frag_support (frag_sub d2 d1)
             ==> ~(curve_place_degree (k,l) h w = 0))
        ==> finitely_generated_module k
             (quotient_module
               (submodule_generated k m
                 {a | a IN ring_carrier r /\
                      !w. curve_place (k,l) h w
                          ==> a w = ring_0 l \/
                              &0 <= curve_ord l w (a w) + dest_frag d2 w})
               {a | a IN ring_carrier r /\
                    !w. curve_place (k,l) h w
                        ==> a w = ring_0 l \/
                            &0 <= curve_ord l w (a w) + dest_frag d1 w}) /\
            &(module_dimension k
               (quotient_module
                 (submodule_generated k m
                   {a | a IN ring_carrier r /\
                        !w. curve_place (k,l) h w
                            ==> a w = ring_0 l \/
                                &0 <= curve_ord l w (a w) + dest_frag d2 w})
                 {a | a IN ring_carrier r /\
                      !w. curve_place (k,l) h w
                          ==> a w = ring_0 l \/
                              &0 <= curve_ord l w (a w) + dest_frag d1 w})) =
            curve_divisor_degree (k,l) h d2 -
            curve_divisor_degree (k,l) h d1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC))) THEN
  SPEC_TAC(`d2:(B->bool)frag`,`d2:(B->bool)frag`) THEN
  SPEC_TAC(`d1:(B->bool)frag`,`d1:(B->bool)frag`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `module k (m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_REPARTITION_MODULE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. submodule k
         (m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B)))
         {a | a IN ring_carrier r /\
              !w. curve_place (k,l) (h:A->B) w
                  ==> a w = ring_0 l \/
                      &0 <= curve_ord l w (a w) + dest_frag d w}`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `r:((B->bool)->B) ring`;
      `m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B))`;
      `d:(B->bool)frag`] CURVE_ADELE_BDD_SUBMODULE_EXPLICIT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n d1 d2.
      d1 IN group_carrier
             (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
      d2 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
      (!w. curve_place (k,l) h w ==> dest_frag d1 w <= dest_frag d2 w) /\
      (!w. w IN frag_support (frag_sub d2 d1)
           ==> ~(curve_place_degree (k,l) h w = 0)) /\
      isum (frag_support (frag_sub d2 d1)) (dest_frag (frag_sub d2 d1)) = &n
      ==> finitely_generated_module k
           (quotient_module
             (submodule_generated k m
               {a | a IN ring_carrier r /\
                    !w. curve_place (k,l) h w
                        ==> a w = ring_0 l \/
                            &0 <= curve_ord l w (a w) + dest_frag d2 w})
             {a | a IN ring_carrier r /\
                  !w. curve_place (k,l) h w
                      ==> a w = ring_0 l \/
                          &0 <= curve_ord l w (a w) + dest_frag d1 w}) /\
          &(module_dimension k
             (quotient_module
               (submodule_generated k m
                 {a | a IN ring_carrier r /\
                      !w. curve_place (k,l) h w
                          ==> a w = ring_0 l \/
                              &0 <= curve_ord l w (a w) + dest_frag d2 w})
               {a | a IN ring_carrier r /\
                    !w. curve_place (k,l) h w
                        ==> a w = ring_0 l \/
                            &0 <= curve_ord l w (a w) + dest_frag d1 w})) =
          curve_divisor_degree (k,l) h d2 - curve_divisor_degree (k,l) h d1`
  (LABEL_TAC "ind") THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    MAP_EVERY X_GEN_TAC [`d1:(B->bool)frag`; `d2:(B->bool)frag`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                   `d2:(B->bool)frag`] CURVE_DIVISOR_SUB_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `frag_sub d2 d1:(B->bool)frag = frag_0` THENL
     [FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (FRAG_MODULE
        `!x y:(B->bool)frag. frag_sub x y = frag_0 ==> x = y`)) THEN
      REWRITE_TAC[INT_SUB_REFL; INT_OF_NUM_EQ] THEN
      MATCH_MP_TAC QUOTIENT_MODULE_SELF_DIMENSION THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `~(frag_sub d2 d1:(B->bool)frag = frag_0)` THEN
    REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY; GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `p:B->bool`) THEN
    SUBGOAL_THEN
     `frag_support (frag_sub d2 d1) SUBSET
      {w | curve_place (k,l) (h:A->B) w}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`d2:(B->bool)frag`; `d1:(B->bool)frag`]
        FRAG_SUPPORT_SUB) THEN
      UNDISCH_TAC
       `(d1:(B->bool)frag) IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
      THEN
      UNDISCH_TAC
       `(d2:(B->bool)frag) IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
      THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) p /\ ~(curve_place_degree (k,l) h p = 0) /\
      &1 <= dest_frag (frag_sub d2 d1) p`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]] THEN
      UNDISCH_TAC `(p:B->bool) IN frag_support (frag_sub d2 d1)` THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:B->bool`) THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. &0 <= dest_frag (frag_sub (frag_sub d2 d1) (frag_of p))
                          (v:B->bool)`
    ASSUME_TAC THENL
     [X_GEN_TAC `v:B->bool` THEN
      UNDISCH_TAC `&1 <= dest_frag (frag_sub d2 d1) (p:B->bool)` THEN
      UNDISCH_TAC `!w:B->bool. &0 <= dest_frag (frag_sub d2 d1) w` THEN
      DISCH_THEN(MP_TAC o SPEC `v:B->bool`) THEN
      REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= isum (frag_support (frag_sub (frag_sub d2 d1) (frag_of p)))
                 (dest_frag (frag_sub (frag_sub d2 d1)
                                      (frag_of (p:B->bool))))`
    MP_TAC THENL
     [MATCH_MP_TAC ISUM_POS_LE THEN ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`frag_sub d2 d1:(B->bool)frag`; `p:B->bool`]
      FRAG_SUM_SUB_OF) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!w. curve_place (k,l) (h:A->B) w
           ==> dest_frag d1 w <= dest_frag (frag_sub d2 (frag_of p)) w) /\
      (!w. curve_place (k,l) (h:A->B) w
           ==> dest_frag (frag_sub d2 (frag_of p)) w <= dest_frag d2 w)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `v:B->bool` THEN DISCH_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool` o check (fun th ->
          free_in `dest_frag (d1:(B->bool)frag)` (concl th) &&
          is_forall (concl th))) THEN
        UNDISCH_TAC `&1 <= dest_frag (frag_sub d2 d1) (p:B->bool)` THEN
        REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
        COND_CASES_TAC THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_sub d2 (frag_of p) IN
      group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      /\
      (!w. w IN frag_support (frag_sub (frag_sub d2 d1) (frag_of p))
           ==> ~(curve_place_degree (k,l) h w = 0))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC
         `(d2:(B->bool)frag) IN
          group_carrier
           (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
        THEN
        REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
        MP_TAC(ISPECL [`d2:(B->bool)frag`; `frag_of(p:B->bool)`]
          FRAG_SUPPORT_SUB) THEN
        REWRITE_TAC[FRAG_SUPPORT_OF] THEN
        UNDISCH_TAC `curve_place (k,l) (h:A->B) p` THEN SET_TAC[];
        X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`frag_sub d2 d1:(B->bool)frag`; `frag_of(p:B->bool)`]
          FRAG_SUPPORT_SUB) THEN
        REWRITE_TAC[FRAG_SUPPORT_OF] THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `n - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`d1:(B->bool)frag`; `frag_sub d2 (frag_of p):(B->bool)frag`]) THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_sub (frag_sub d2 (frag_of p)) d1:(B->bool)frag =
      frag_sub (frag_sub d2 d1) (frag_of p)`] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[INT_OF_NUM_SUB]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `r:((B->bool)->B) ring`;
      `m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B))`;
      `d2:(B->bool)frag`; `p:B->bool`] CURVE_ADELE_BDD_STEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `m:((B->bool)->B) group#(A->((B->bool)->B)->((B->bool)->B))`;
      `{a | a IN ring_carrier r /\
            !w. curve_place (k,l) (h:A->B) w
                ==> a w = ring_0 l \/
                    &0 <= curve_ord l w (a w) + dest_frag d1 w}`;
      `{a | a IN ring_carrier r /\
            !w. curve_place (k,l) (h:A->B) w
                ==> a w = ring_0 l \/
                    &0 <= curve_ord l w (a w) +
                          dest_frag (frag_sub d2 (frag_of p)) w}`;
      `{a | a IN ring_carrier r /\
            !w. curve_place (k,l) (h:A->B) w
                ==> a w = ring_0 l \/
                    &0 <= curve_ord l w (a w) + dest_frag d2 w}`]
     QUOTIENT_MODULE_CHAIN_DIMENSION) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
          `r:((B->bool)->B) ring`; `d1:(B->bool)frag`;
          `frag_sub d2 (frag_of p):(B->bool)frag`]
          CURVE_ADELE_BDD_MONO_EXPLICIT);
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
          `r:((B->bool)->B) ring`; `frag_sub d2 (frag_of p):(B->bool)frag`;
          `d2:(B->bool)frag`] CURVE_ADELE_BDD_MONO_EXPLICIT)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF] THEN
    INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`d1:(B->bool)frag`; `d2:(B->bool)frag`] THEN
    STRIP_TAC THEN REMOVE_THEN "ind" MATCH_MP_TAC THEN
    EXISTS_TAC
     `num_of_int(isum (frag_support (frag_sub d2 d1))
                      (dest_frag (frag_sub d2 (d1:(B->bool)frag))))` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                   `d2:(B->bool)frag`] CURVE_DIVISOR_SUB_NONNEG) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Linear algebra for quotients of repartitions                              *)
(* ------------------------------------------------------------------------- *)

(* For submodules A1 <= A2 and C of M with A2/A1 finite dimensional and      *)
(* A2 INTER C the image of l2 under a linear f with preimage l1 of A1 in     *)
(* l2: (A2 + C)/(A1 + C) has dimension dim A2/A1 - (dim l2 - dim l1)         *)
let QUOTIENT_MODULE_SUM_DIMENSION = prove
 (`!k (M:B group#(A->B->B)) (N:C group#(A->C->C)) f a1 a2 c l1 l2
        (x1:int) x2.
        field k /\ module k M /\ module k N /\
        module_homomorphism k (N,M) f /\
        submodule k M a1 /\ submodule k M a2 /\ submodule k M c /\
        a1 SUBSET a2 /\ submodule k N l1 /\ submodule k N l2 /\
        l1 SUBSET l2 /\ IMAGE f l2 = a2 INTER c /\
        (!x. x IN l2 ==> (f x IN a1 <=> x IN l1)) /\
        finitely_generated_module k
         (quotient_module (submodule_generated k M a2) a1) /\
        &(module_dimension k
           (quotient_module (submodule_generated k M a2) a1)) = x2 - x1 /\
        finitely_generated_module k (submodule_generated k N l2)
        ==> finitely_generated_module k
             (quotient_module (submodule_generated k M (a2 UNION c))
                (module_span k M (a1 UNION c))) /\
            &(module_dimension k
               (quotient_module (submodule_generated k M (a2 UNION c))
                  (module_span k M (a1 UNION c)))) =
            (x2 - &(module_dimension k (submodule_generated k N l2))) -
            (x1 - &(module_dimension k (submodule_generated k N l1)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:C->B`; `a1:B->bool`; `a2:B->bool`; `c:B->bool`; `l1:C->bool`;
    `l2:C->bool`; `x1:int`; `x2:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_span k (G,e:A->B->B) a1 = a1 /\ module_span k (G,e) a2 = a2 /\
    module_span k (G,e) c = c /\ module_span k (H,e':A->C->C) l1 = l1 /\
    module_span k (H,e') l2 = l2`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[submodule_generated; th]) THEN
             REWRITE_TAC[submodule_generated; th] THEN
             STRIP_ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check
   (fun th -> is_eq(concl th) && type_of(lhs(concl th)) = `:int`)) THEN
  SUBGOAL_THEN
   `group_setmul G a2 (module_span k (G,e:A->B->B) (a1 UNION c)) =
    module_span k (G,e) (a2 UNION c) /\
    group_setmul G a1 c = module_span k (G,e) (a1 UNION c) /\
    a1 SUBSET module_span k (G,e) (a1 UNION c) /\
    c SUBSET module_span k (G,e) (a1 UNION c) /\
    submodule k (G,e) (module_span k (G,e) (a1 UNION c)) /\
    submodule k (G,e) (module_span k (G,e) (a2 UNION c))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `a2 UNION c:B->bool = a2 UNION (a1 UNION c)`
      SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MODULE_SPAN_UNION];
      ASM_SIMP_TAC[MODULE_SPAN_UNION];
      MP_TAC(ISPECL [`k:A ring`; `(G,e):B group#(A->B->B)`; `a1:B->bool`;
                     `a1 UNION c:B->bool`] MODULE_SPAN_MONO);
      MP_TAC(ISPECL [`k:A ring`; `(G,e):B group#(A->B->B)`; `c:B->bool`;
                     `a1 UNION c:B->bool`] MODULE_SPAN_MONO)] THEN
    ASM_REWRITE_TAC[SUBSET_UNION];
    ALL_TAC] THEN
  ABBREV_TAC `s1 = module_span k (G,e:A->B->B) (a1 UNION c)` THEN
  ABBREV_TAC `s2 = module_span k (G,e:A->B->B) (a2 UNION c)` THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `a2:B->bool`;
                 `s1:B->bool`] SECOND_MODULE_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module k (subgroup_generated G a2,e:A->B->B) /\
    submodule k (subgroup_generated G a2,e) a1 /\
    submodule k (subgroup_generated G a2,e) (a2 INTER s1) /\
    module k (subgroup_generated G s2,e) /\
    submodule k (subgroup_generated G s2,e) s1 /\
    a1 SUBSET a2 INTER s1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_OF_SUBGROUP_GENERATED;
                 SUBMODULE_INTER; INTER_SUBSET; SUBSET_INTER] THEN
    MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:B group) a2`;
                 `e:A->B->B`; `a2 INTER s1:B->bool`; `a1:B->bool`]
    THIRD_MODULE_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:B group) a2`;
                 `e:A->B->B`; `a1:B->bool`]
    MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module k (quotient_module (subgroup_generated (G:B group) a2,e) a1) /\
    submodule k (quotient_module (subgroup_generated G a2,e:A->B->B) a1)
     (IMAGE (right_coset (subgroup_generated G a2) a1) (a2 INTER s1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(subgroup_generated (G:B group) a2,e:A->B->B)` THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `quotient_module (subgroup_generated (G:B group) a2,e:A->B->B) a1`;
    `IMAGE (right_coset (subgroup_generated G a2) a1) (a2 INTER s1:B->bool)`]
   MODULE_DIMENSION_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `quotient_module
      (quotient_module (subgroup_generated (G:B group) a2,e:A->B->B) a1)
      (IMAGE (right_coset (subgroup_generated G a2) a1) (a2 INTER s1))`;
    `quotient_module (subgroup_generated (G:B group) a2,e:A->B->B)
      (a2 INTER s1)`]
   MODULE_DIMENSION_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `quotient_module (subgroup_generated (G:B group) a2,e:A->B->B)
      (a2 INTER s1)`;
    `quotient_module (subgroup_generated (G:B group) s2,e:A->B->B) s1`]
   MODULE_DIMENSION_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a1 subgroup_of subgroup_generated (G:B group) a2 /\
    a1 normal_subgroup_of subgroup_generated G a2 /\
    group_carrier (subgroup_generated G a2) = a2 /\
    group_carrier (subgroup_generated (H:C group) l2) = l2 /\
    a2 subgroup_of G /\ a1 subgroup_of G /\ l1 SUBSET group_carrier H /\
    l2 subgroup_of H`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:B group) a2`;
                   `e:A->B->B`] MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN DISCH_TAC THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_IMP_SUBSET;
                  CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (right_coset (subgroup_generated (G:B group) a2) a1)
          (a2 INTER s1) =
    IMAGE (right_coset (subgroup_generated G a2) a1) (IMAGE (f:C->B) l2)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC IMAGE_SUBSET THEN ASM SET_TAC[]] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_setmul G a1 c` MP_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[group_setmul; IN_ELIM_THM]] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC))) THEN
    REWRITE_TAC[IN_IMAGE; IN_INTER] THEN EXISTS_TAC `z:B` THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G /\ (z:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:B) IN a2` ASSUME_TAC THENL
     [SUBGOAL_THEN `z = group_mul G (group_inv G y) (group_mul G y z:B)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_INV;
                     GROUP_MUL_LID];
        ASM_SMT_TAC[subgroup_of; SUBSET]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subgroup_generated (G:B group) a2`; `a1:B->bool`;
                   `group_mul G y z:B`; `z:B`] RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[group_div; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
     ((subgroup_generated (H:C group) l2,e':A->C->C),
      quotient_module (subgroup_generated (G:B group) a2,e:A->B->B) a1)
     (right_coset (subgroup_generated G a2) a1 o (f:C->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(subgroup_generated (G:B group) a2,e:A->B->B)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `(subgroup_generated (H:C group) l2,e':A->C->C)`;
                   `(G:B group,e:A->B->B)`; `a2:B->bool`; `f:C->B`]
      MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(H:C group,e':A->C->C)`;
                     `(G:B group,e:A->B->B)`; `l2:C->bool`; `f:C->B`]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subgroup_generated (H:C group) l2`; `e':A->C->C`;
    `FST(quotient_module (subgroup_generated (G:B group) a2,e:A->B->B) a1)`;
    `SND(quotient_module (subgroup_generated (G:B group) a2,e:A->B->B) a1)`;
    `right_coset (subgroup_generated (G:B group) a2) a1 o (f:C->B)`]
   MODULE_DIMENSION_KERNEL_IMAGE) THEN
  ASM_SIMP_TAC[PAIR; MODULE_SUBMODULE] THEN
  SUBGOAL_THEN
   `group_kernel
     (subgroup_generated (H:C group) l2,
      FST(quotient_module (subgroup_generated (G:B group) a2,e:A->B->B) a1))
     (right_coset (subgroup_generated G a2) a1 o (f:C->B)) = l1`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; quotient_module; FST; o_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:C` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(x:C) IN l2` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC; ASM SET_TAC[]] THEN
    MP_TAC(ISPECL [`subgroup_generated (G:B group) a2`; `a1:B->bool`;
                   `(f:C->B) x`] RIGHT_COSET_EQ_SUBGROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `IMAGE (f:C->B) l2 = a2 INTER c` THEN
      UNDISCH_TAC `(x:C) IN l2` THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_image; IMAGE_o] THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC);;

(* A finitely generated module of dimension 0 is trivial                     *)
let FINITELY_GENERATED_MODULE_DIMENSION_0 = prove
 (`!k (M:B group#(A->B->B)).
        field k /\ module k M /\ finitely_generated_module k M /\
        module_dimension k M = 0
        ==> group_carrier(FST M) = {group_id(FST M)}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[CARD_EQ_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[SING_SUBSET; MODULE_SPAN_0] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET]);;

(* For t <= s with span s / span t of dimension 0, s lies in span t          *)
let QUOTIENT_MODULE_SPAN_ZERO = prove
 (`!k (M:B group#(A->B->B)) s t u (y:int) z.
        field k /\ module k M /\ t SUBSET s /\
        s SUBSET group_carrier(FST M) /\ u IN s /\ z = y
        ==> finitely_generated_module k
             (quotient_module (submodule_generated k M s)
                (module_span k M t)) /\
            &(module_dimension k
               (quotient_module (submodule_generated k M s)
                  (module_span k M t))) = z - y
            ==> u IN module_span k M t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; submodule_generated] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`; `t:B->bool`; `u:B`;
    `y:int`; `z:int`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[INT_SUB_REFL; INT_OF_NUM_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule k (G,e:A->B->B) (module_span k (G,e) s) /\
    module_span k (G,e) t SUBSET module_span k (G,e) s /\
    u IN module_span k (G,e) s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_SPAN_MONO] THEN
    ASM_MESON_TAC[MODULE_SPAN_SUPERSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(subgroup_generated G (module_span k (G,e) s),e:A->B->B)`;
    `module_span k (G,e:A->B->B) t`] QUOTIENT_MODULE_TRIVIAL) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_OF_SUBGROUP_GENERATED;
               SUBMODULE_MODULE_SPAN; FST] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `quotient_module (subgroup_generated G (module_span k (G,e) s),e:A->B->B)
      (module_span k (G,e) t)`] FINITELY_GENERATED_MODULE_DIMENSION_0) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_SUBMODULE;
               SUBMODULE_OF_SUBGROUP_GENERATED; SUBMODULE_MODULE_SPAN] THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN SUBST1_TAC THEN
  ASM_MESON_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBMODULE_IMP_SUBGROUP]);;

(* When span s is all of M, span s / span t is M / span t                    *)
let QUOTIENT_MODULE_SPAN_CARRIER = prove
 (`!k (M:B group#(A->B->B)) s t (y:int) z w.
        module_span k M s = group_carrier(FST M) /\ z - y = w
        ==> finitely_generated_module k
             (quotient_module (submodule_generated k M s)
                (module_span k M t)) /\
            &(module_dimension k
               (quotient_module (submodule_generated k M s)
                  (module_span k M t))) = z - y
            ==> finitely_generated_module k
                 (quotient_module M (module_span k M t)) /\
                &(module_dimension k
                   (quotient_module M (module_span k M t))) = w`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; submodule_generated] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Divisors and repartitions                                                 *)
(* ------------------------------------------------------------------------- *)

(* Two divisors have a common upper bound                                    *)
let CURVE_DIVISOR_UPPER_BOUND = prove
 (`!s d1 d2:A frag.
        d1 IN group_carrier(free_abelian_group s) /\
        d2 IN group_carrier(free_abelian_group s)
        ==> ?d. d IN group_carrier(free_abelian_group s) /\
                (!x. dest_frag d1 x <= dest_frag d x) /\
                (!x. dest_frag d2 x <= dest_frag d x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!c:A frag. c IN group_carrier(free_abelian_group s)
               ==> ?e. e IN group_carrier(free_abelian_group s) /\
                       !x. abs(dest_frag c x) <= dest_frag e x`
  MP_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `frag_0:A frag` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE; DEST_FRAG_0] THEN
      INT_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`x:A frag`; `y:A frag`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_TAC `ex:A frag`)
                        (X_CHOOSE_TAC `ey:A frag`)))) THEN
      EXISTS_TAC `frag_add ex ey:A frag` THEN
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; DEST_FRAG_SUB;
                   DEST_FRAG_ADD] THEN
      X_GEN_TAC `z:A` THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:A` o CONJUNCT2)) THEN
      INT_ARITH_TAC;
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXISTS_TAC `frag_of a:A frag` THEN
      ASM_REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; DEST_FRAG_OF] THEN
      GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `frag_sub d2 d1:A frag`) THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A frag` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `frag_add d1 e:A frag` THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; DEST_FRAG_ADD] THEN
    CONJ_TAC THEN X_GEN_TAC `x:A` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN REWRITE_TAC[DEST_FRAG_SUB] THEN
    INT_ARITH_TAC]);;

(* With principal divisors every element has finitely many poles             *)
let CURVE_POLES_FINITE_PRINCIPAL = prove
 (`!k l (h:A->B) x.
        curve_has_principal_divisors (k,l) h /\ x IN ring_carrier l
        ==> FINITE {w | curve_place (k,l) h w /\ ~(x IN w)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [MATCH_MP_TAC(MESON[FINITE_EMPTY]
     `(s:(B->bool)->bool) = {} ==> FINITE s`) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    MESON_TAC[CURVE_PLACE_IMP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{w | curve_place (k,l) (h:A->B) w /\ ~(curve_ord l w x = &0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_FINITE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((x:B) IN w)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[INT_LE_REFL]]);;

(* On a curve the support of a difference of divisors has nonzero degrees    *)
let CURVE_OVER_SUPPORT_DEGREE = prove
 (`!k l (h:A->B) d1 d2.
        curve_over (k,l) h /\
        d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        d2 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> !w. w IN frag_support (frag_sub d2 d1)
                ==> ~(curve_place_degree (k,l) h w = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP CURVE_OVER_IMP) THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN
  EXISTS_TAC `frag_sub d2 d1:(B->bool)frag` THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]);;

(* The constant families: x |-> (x)_w is k-linear from l to the repartitions *)
let CURVE_REPARTITION_DIAGONAL_MODULE_HOMOMORPHISM = prove
 (`!k l (h:A->B) r m.
        field_extension (k,l) h /\
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        m = algebra_module (k,r)
             (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)) /\
        (!x. x IN ring_carrier l
             ==> FINITE {w | curve_place (k,l) h w /\ ~(x IN w)})
        ==> module_homomorphism k (algebra_module (k,l) h,m)
             (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B)ring`;
                 `m:((B->bool)->B)group#(A->((B->bool)->B)->(B->bool)->B)`]
    CURVE_ADELE_DIAGONAL_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[algebra_module; module_homomorphism; group_homomorphism;
              RING_ADDITIVE_GROUP; CONJUNCT2 RESTRICTED_PRODUCT_RING] THEN
  SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* (A(D2)+K)/(A(D1)+K), A = A(D0) + K, Riemann's theorem (1.5.2(b)-1.5.4)    *)
(* ------------------------------------------------------------------------- *)

(* Written-out form of CURVE_ADELE_PRINCIPAL_QUOTIENT_DIMENSION:             *)
(* dim (A(D2) + K)/(A(D1) + K) = (deg D2 - ell D2) - (deg D1 - ell D1) for   *)
(* D1 <= D2 (Stichtenoth 1.5.2(b))                                           *)
let CURVE_ADELE_PRINCIPAL_QUOTIENT_DIMENSION_EXPLICIT = prove
 (`!k l (h:A->B) r m d1 d2.
        field_extension (k,l) h /\
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        m = algebra_module (k,r)
             (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)) /\
        (!x. x IN ring_carrier l
             ==> FINITE {w | curve_place (k,l) h w /\ ~(x IN w)}) /\
        d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        d2 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d1 w <= dest_frag d2 w) /\
        (!w. w IN frag_support (frag_sub d2 d1)
             ==> ~(curve_place_degree (k,l) h w = 0)) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d2))
        ==> finitely_generated_module k
             (quotient_module
               (submodule_generated k m
                 ({a | a IN ring_carrier r /\
                       !w. curve_place (k,l) h w
                           ==> a w = ring_0 l \/
                               &0 <= curve_ord l w (a w) + dest_frag d2 w}
                  UNION
                  IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                        (ring_carrier l)))
               (module_span k m
                 ({a | a IN ring_carrier r /\
                       !w. curve_place (k,l) h w
                           ==> a w = ring_0 l \/
                               &0 <= curve_ord l w (a w) + dest_frag d1 w}
                  UNION
                  IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                        (ring_carrier l)))) /\
            &(module_dimension k
               (quotient_module
                 (submodule_generated k m
                   ({a | a IN ring_carrier r /\
                         !w. curve_place (k,l) h w
                             ==> a w = ring_0 l \/
                                 &0 <= curve_ord l w (a w) + dest_frag d2 w}
                    UNION
                    IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                          (ring_carrier l)))
                 (module_span k m
                   ({a | a IN ring_carrier r /\
                         !w. curve_place (k,l) h w
                             ==> a w = ring_0 l \/
                                 &0 <= curve_ord l w (a w) + dest_frag d1 w}
                    UNION
                    IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                          (ring_carrier l))))) =
            (curve_divisor_degree (k,l) h d2 -
              &(module_dimension k
                 (submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h d2)))) -
            (curve_divisor_degree (k,l) h d1 -
              &(module_dimension k
                 (submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h d1))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B)ring`;
                 `m:((B->bool)->B)group#(A->((B->bool)->B)->(B->bool)->B)`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`]
    CURVE_ADELE_BDD_QUOTIENT_DIMENSION_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B)ring`;
                 `m:((B->bool)->B)group#(A->((B->bool)->B)->(B->bool)->B)`]
    CURVE_ADELE_DIAGONAL_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC QUOTIENT_MODULE_SUM_DIMENSION THEN
  EXISTS_TAC
   `\x:B. RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. x)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_REPARTITION_MODULE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    MATCH_MP_TAC CURVE_REPARTITION_DIAGONAL_MODULE_HOMOMORPHISM THEN
    EXISTS_TAC `r:((B->bool)->B)ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_ADELE_BDD_SUBMODULE_EXPLICIT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_ADELE_BDD_SUBMODULE_EXPLICIT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_ADELE_BDD_MONO_EXPLICIT THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE];
    ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE];
    MATCH_MP_TAC CURVE_LSPACE_MONO THEN ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_ADELE_BDD_DIAGONAL_EXPLICIT THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. x:B) IN
      ring_carrier r`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* Written-out form of CURVE_ADELE_EQ_REACHED:                               *)
(* Stichtenoth 1.5.3: A = A(D0) + K when D0 reaches the genus                *)
let CURVE_ADELE_EQ_REACHED_EXPLICIT = prove
 (`!k l (h:A->B) g d0.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1)
        ==> ring_carrier
             (restricted_product_ring {w | curve_place (k,l) h w}
               (\w. l) (\w. w)) =
            module_span k
              (algebra_module
                (k,restricted_product_ring {w | curve_place (k,l) h w}
                     (\w. l) (\w. w))
                (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)))
              ({a | a IN ring_carrier
                     (restricted_product_ring {w | curve_place (k,l) h w}
                       (\w. l) (\w. w)) /\
                    !w. curve_place (k,l) h w
                        ==> a w = ring_0 l \/
                            &0 <= curve_ord l w (a w) + dest_frag d0 w}
               UNION
               IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                     (ring_carrier l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> FINITE {w | curve_place (k,l) (h:A->B) w /\ ~(x IN w)}`
  ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_POLES_FINITE_PRINCIPAL]; ALL_TAC] THEN
  ABBREV_TAC
   `r = restricted_product_ring {w | curve_place (k,l) (h:A->B) w}
         (\w. l) (\w. w)` THEN
  ABBREV_TAC
   `m = algebra_module (k,r:((B->bool)->B)ring)
         (\a. RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. h a))` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B)ring`;
                 `m:((B->bool)->B)group#(A->((B->bool)->B)->(B->bool)->B)`]
    CURVE_ADELE_DIAGONAL_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_REPARTITION_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(m:((B->bool)->B)group#(A->((B->bool)->B)->(B->bool)->B)))
    = ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    ASM_SMT_TAC[SUBMODULE_MODULE_SPAN; SUBMODULE_GEN;
                  SUBGROUP_OF_IMP_SUBSET]] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `u:(B->bool)->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B)ring`;
                 `u:(B->bool)->B`; `d0:(B->bool)frag`]
    CURVE_ADELE_BDD_EXISTS_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h d))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `d:(B->bool)frag`]
    CURVE_GENUS_REACHED_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B)ring`;
                 `m:((B->bool)->B)group#(A->((B->bool)->B)->(B->bool)->B)`;
                 `d0:(B->bool)frag`; `d:(B->bool)frag`]
    CURVE_ADELE_PRINCIPAL_QUOTIENT_DIMENSION_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_OVER_SUPPORT_DEGREE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC QUOTIENT_MODULE_SPAN_ZERO THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(a:((B->bool)->B)->bool) SUBSET b ==> a UNION c SUBSET b UNION c`) THEN
    MATCH_MP_TAC CURVE_ADELE_BDD_MONO_EXPLICIT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[UNION_SUBSET] THEN SET_TAC[];
    ASM_REWRITE_TAC[IN_UNION]]);;

(* Written-out form of CURVE_SPECIALITY_FORMULA:                             *)
(* Riemann's theorem (Stichtenoth 1.5.4): when D0 reaches the genus g,       *)
(* A/(A(D) + K) is finite dimensional of dimension ell D - (deg D + 1 - g)   *)
(* for every D                                                               *)
let CURVE_SPECIALITY_FORMULA_EXPLICIT = prove
 (`!k l (h:A->B) r m g d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        r = restricted_product_ring {w | curve_place (k,l) h w}
             (\w. l) (\w. w) /\
        m = algebra_module (k,r)
             (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> finitely_generated_module k
             (quotient_module m
               (module_span k m
                 ({a | a IN ring_carrier r /\
                       !w. curve_place (k,l) h w
                           ==> a w = ring_0 l \/
                               &0 <= curve_ord l w (a w) + dest_frag d w}
                  UNION
                  IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                        (ring_carrier l)))) /\
            &(module_dimension k
               (quotient_module m
                 (module_span k m
                   ({a | a IN ring_carrier r /\
                         !w. curve_place (k,l) h w
                             ==> a w = ring_0 l \/
                                 &0 <= curve_ord l w (a w) + dest_frag d w}
                    UNION
                    IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                          (ring_carrier l))))) =
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) -
            (curve_divisor_degree (k,l) h d + &1 - g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
    STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> FINITE {w | curve_place (k,l) (h:A->B) w /\ ~(x IN w)}`
  ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_POLES_FINITE_PRINCIPAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`{w | curve_place (k,l) (h:A->B) w}`; `d0:(B->bool)frag`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_UPPER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h e))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `e:(B->bool)frag`]
    CURVE_GENUS_REACHED_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `e:(B->bool)frag`] CURVE_ADELE_EQ_REACHED_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_carrier(FST(m:((B->bool)->B)group#(A->((B->bool)->B)->(B->bool)->B)))
    = ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `r:((B->bool)->B)ring`;
                 `m:((B->bool)->B)group#(A->((B->bool)->B)->(B->bool)->B)`;
                 `d:(B->bool)frag`; `e:(B->bool)frag`]
    CURVE_ADELE_PRINCIPAL_QUOTIENT_DIMENSION_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_OVER_SUPPORT_DEGREE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC QUOTIENT_MODULE_SPAN_CARRIER THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* Written-out form of CURVE_H1_FINITE_REACHED                               *)
let CURVE_H1_FINITE_REACHED_EXPLICIT = prove
 (`!k l (h:A->B) g d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> finitely_generated_module k
             (quotient_module
               (algebra_module
                 (k,restricted_product_ring {w | curve_place (k,l) h w}
                      (\w. l) (\w. w))
                 (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)))
               (module_span k
                 (algebra_module
                   (k,restricted_product_ring {w | curve_place (k,l) h w}
                        (\w. l) (\w. w))
                   (\a. RESTRICTION {w | curve_place (k,l) h w} (\w. h a)))
                 ({a | a IN ring_carrier
                        (restricted_product_ring {w | curve_place (k,l) h w}
                          (\w. l) (\w. w)) /\
                       !w. curve_place (k,l) h w
                           ==> a w = ring_0 l \/
                               &0 <= curve_ord l w (a w) + dest_frag d w}
                  UNION
                  IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                        (ring_carrier l))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `restricted_product_ring {w | curve_place (k,l) (h:A->B) w}
      (\w. l) (\w. w)`;
    `algebra_module
      (k,restricted_product_ring {w | curve_place (k,l) (h:A->B) w}
           (\w. l) (\w. w))
      (\a. RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. h a))`;
    `g:int`; `d0:(B->bool)frag`; `d:(B->bool)frag`]
   CURVE_SPECIALITY_FORMULA_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* k(x) towers                                                               *)
(* ------------------------------------------------------------------------- *)

(* The subfield form of a k(x) tower: the composite map is a field           *)
(* extension, j(X) is transcendental over k, and l' is finite and separable  *)
(* over the subfield generated by j(X) and the image of k                    *)
let RATFUNC_TOWER_SUBFIELD = prove
 (`!(k:A ring) (l':C ring) j.
        field k /\ finite_extension (fraction_ring(poly_ring k (:1)),l') j /\
        separable_extension (fraction_ring(poly_ring k (:1)),l') j
        ==> field_extension (k,l')
             (j o ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y} o
                  poly_const k) /\
            transcendental_over (k,l')
             (j o ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y} o
                  poly_const k)
             (j(ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))) /\
            finite_extension
             (subfield_generated l'
               (j(ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y}
                   (poly_var k one)) INSERT
                IMAGE (j o ring_fractionate (poly_ring k (:1))
                            {y | ring_regular (poly_ring k (:1)) y} o
                           poly_const k)
                      (ring_carrier k)),l') I /\
            separable_extension
             (subfield_generated l'
               (j(ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y}
                   (poly_var k one)) INSERT
                IMAGE (j o ring_fractionate (poly_ring k (:1))
                            {y | ring_regular (poly_ring k (:1)) y} o
                           poly_const k)
                      (ring_carrier k)),l') I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `field (l':C ring) /\
    ring_monomorphism (fraction_ring(poly_ring (k:A ring) (:1)),l')
     (j:(((1->num)->A)#((1->num)->A)->bool)->C)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
     (subfield_generated l'
       ((j:(((1->num)->A)#((1->num)->A)->bool)->C)
         (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) INSERT
        IMAGE (j o ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
              (ring_carrier k))) =
    IMAGE j (ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`fraction_ring(poly_ring (k:A ring) (:1))`; `l':C ring`;
      `j:(((1->num)->A)#((1->num)->A)->bool)->C`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) INSERT
       IMAGE (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             (ring_carrier k)`]
     SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`]
     RATFUNC_SUBFIELD_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      REWRITE_TAC[IMAGE_CLAUSES; GSYM IMAGE_o]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:(((1->num)->A)#((1->num)->A)->bool)->C)
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) IN
    ring_carrier l'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over (k,l')
     ((j:(((1->num)->A)#((1->num)->A)->bool)->C) o
      ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
     (j(ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[transcendental_over] THEN
    MP_TAC(ISPECL
     [`ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `j:(((1->num)->A)#((1->num)->A)->bool)->C`; `k:A ring`;
      `fraction_ring(poly_ring (k:A ring) (:1))`; `l':C ring`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`]
     ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `ratfunc_place_infty (k:A ring)`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`]
     CURVE_ORD_TRANSCENDENTAL) THEN
    ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE_INFTY; RATFUNC_ORD_INFTY_X;
                 transcendental_over; INT_ARITH `~(-- &1:int = &0)`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN
    EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (fraction_ring(poly_ring (k:A ring) (:1)),
      subfield_generated l'
       ((j:(((1->num)->A)#((1->num)->A)->bool)->C)
         (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) INSERT
        IMAGE (j o ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
              (ring_carrier k))) j`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`j:(((1->num)->A)#((1->num)->A)->bool)->C`; `I:C->C`;
      `fraction_ring(poly_ring (k:A ring) (:1))`;
      `subfield_generated l'
        ((j:(((1->num)->A)#((1->num)->A)->bool)->C)
          (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) INSERT
         IMAGE (j o ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
               (ring_carrier (k:A ring)))`; `l':C ring`]
     FINITE_EXTENSION_EQ_IMAGE) THEN
    ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED];
    MP_TAC(ISPECL
     [`j:(((1->num)->A)#((1->num)->A)->bool)->C`; `I:C->C`;
      `fraction_ring(poly_ring (k:A ring) (:1))`;
      `subfield_generated l'
        ((j:(((1->num)->A)#((1->num)->A)->bool)->C)
          (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) INSERT
         IMAGE (j o ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
               (ring_carrier (k:A ring)))`; `l':C ring`]
     SEPARABLE_EXTENSION_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* The repartitions through the constants                                    *)
(* ------------------------------------------------------------------------- *)

(* The repartitions are the families with finitely many poles                *)
let CURVE_ADELE_SPACE_CARRIER = prove
 (`!k l (h:A->B).
        field_extension (k,l) h
        ==> group_carrier(FST(curve_adele_space (k,l) h)) =
            {a | a IN cartesian_product {w | curve_place (k,l) h w}
                        (\w. ring_carrier l) /\
                 FINITE {w | curve_place (k,l) h w /\ ~(a w IN w)}}`,
  REWRITE_TAC[curve_adele_space; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  MATCH_ACCEPT_TAC CURVE_REPARTITION_CARRIER);;

(* The repartitions are a k-module                                           *)
let CURVE_ADELE_SPACE_MODULE = prove
 (`!k l (h:A->B).
        field_extension (k,l) h
        ==> module k (curve_adele_space (k,l) h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP CURVE_REPARTITION_MODULE) THEN
  REWRITE_TAC[curve_adele_space]);;

(* A(D) is a k-submodule of the repartitions                                 *)
let CURVE_ADELE_BDD_SUBMODULE = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h
        ==> submodule k (curve_adele_space (k,l) h)
             (curve_adele_bdd (k,l) h d)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `restricted_product_ring {w | curve_place (k,l) (h:A->B) w}
      (\w. l) (\w. w)`;
    `curve_adele_space (k,l) (h:A->B)`; `d:(B->bool)frag`]
   CURVE_ADELE_BDD_SUBMODULE_EXPLICIT) THEN
  REWRITE_TAC[curve_adele_space; curve_adele_bdd]);;

(* When every element has finitely many poles (with principal divisors,      *)
(* or l finite over some k(x)), the constant families are                    *)
(* repartitions and a k-submodule                                            *)
let CURVE_ADELE_DIAGONAL = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\
        (!x. x IN ring_carrier l
             ==> FINITE {w | curve_place (k,l) h w /\ ~(x IN w)})
        ==> IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                  (ring_carrier l) SUBSET
            group_carrier(FST(curve_adele_space (k,l) h)) /\
            submodule k (curve_adele_space (k,l) h)
             (IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                    (ring_carrier l))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `restricted_product_ring {w | curve_place (k,l) (h:A->B) w}
      (\w. l) (\w. w)`;
    `curve_adele_space (k,l) (h:A->B)`]
   CURVE_ADELE_DIAGONAL_EXPLICIT) THEN
  REWRITE_TAC[curve_adele_space; ALGEBRA_MODULE; RING_ADDITIVE_GROUP]);;

(* A(D) is monotone in D                                                     *)
let CURVE_ADELE_BDD_MONO = prove
 (`!k l (h:A->B) d1 d2.
        (!w. curve_place (k,l) h w ==> dest_frag d1 w <= dest_frag d2 w)
        ==> curve_adele_bdd (k,l) h d1 SUBSET curve_adele_bdd (k,l) h d2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_adele_bdd] THEN
  MATCH_ACCEPT_TAC CURVE_ADELE_BDD_MONO_EXPLICIT);;

(* Stichtenoth 1.5.3: A = A(D0) + K when D0 reaches the genus                *)
let CURVE_ADELE_EQ_REACHED = prove
 (`!k l (h:A->B) g d0.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1)
        ==> group_carrier(FST(curve_adele_space (k,l) h)) =
            module_span k (curve_adele_space (k,l) h)
              (curve_adele_bdd (k,l) h d0 UNION
               IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                     (ring_carrier l))`,
  REWRITE_TAC[curve_adele_space; curve_adele_bdd; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP] THEN
  MATCH_ACCEPT_TAC CURVE_ADELE_EQ_REACHED_EXPLICIT);;

(* Riemann's theorem (Stichtenoth 1.5.4): when D0 reaches the genus g,       *)
(* A/(A(D) + K) is finite dimensional of dimension ell D - (deg D + 1 - g)   *)
(* for every D                                                               *)
let CURVE_SPECIALITY_FORMULA = prove
 (`!k l (h:A->B) g d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> finitely_generated_module k
             (quotient_module (curve_adele_space (k,l) h)
               (module_span k (curve_adele_space (k,l) h)
                 (curve_adele_bdd (k,l) h d UNION
                  IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                        (ring_carrier l)))) /\
            &(module_dimension k
               (quotient_module (curve_adele_space (k,l) h)
                 (module_span k (curve_adele_space (k,l) h)
                   (curve_adele_bdd (k,l) h d UNION
                    IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                          (ring_carrier l))))) =
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) -
            (curve_divisor_degree (k,l) h d + &1 - g)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `restricted_product_ring {w | curve_place (k,l) (h:A->B) w}
      (\w. l) (\w. w)`;
    `curve_adele_space (k,l) (h:A->B)`; `g:int`; `d0:(B->bool)frag`;
    `d:(B->bool)frag`]
   CURVE_SPECIALITY_FORMULA_EXPLICIT) THEN
  REWRITE_TAC[curve_adele_space; curve_adele_bdd]);;

let CURVE_H1_FINITE_REACHED = prove
 (`!k l (h:A->B) g d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> finitely_generated_module k
             (quotient_module (curve_adele_space (k,l) h)
               (module_span k (curve_adele_space (k,l) h)
                 (curve_adele_bdd (k,l) h d UNION
                  IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                        (ring_carrier l))))`,
  REWRITE_TAC[curve_adele_space; curve_adele_bdd] THEN
  MATCH_ACCEPT_TAC CURVE_H1_FINITE_REACHED_EXPLICIT);;

(* The index of speciality through the constants (the definition with its    *)
(* lets unfolded)                                                            *)
let CURVE_SPECIALITY_INDEX_ALT = prove
 (`!k l (h:A->B) d.
        curve_speciality_index (k,l) h d =
        if finitely_generated_module k
            (quotient_module (curve_adele_space (k,l) h)
              (module_span k (curve_adele_space (k,l) h)
                (curve_adele_bdd (k,l) h d UNION
                 IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                       (ring_carrier l))))
        then module_dimension k
            (quotient_module (curve_adele_space (k,l) h)
              (module_span k (curve_adele_space (k,l) h)
                (curve_adele_bdd (k,l) h d UNION
                 IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                       (ring_carrier l))))
        else 0`,
  REWRITE_TAC[curve_speciality_index; curve_adele_space; curve_adele_bdd] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The index of speciality                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_SPECIALITY_INDEX_REACHED = prove
 (`!k l (h:A->B) g d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> finitely_generated_module k
             (quotient_module (curve_adele_space (k,l) h)
               (module_span k (curve_adele_space (k,l) h)
                 (curve_adele_bdd (k,l) h d UNION
                  IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                        (ring_carrier l)))) /\
            &(curve_speciality_index (k,l) h d) =
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) -
            (curve_divisor_degree (k,l) h d + &1 - g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `d:(B->bool)frag`]
    CURVE_SPECIALITY_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CURVE_SPECIALITY_INDEX_ALT]);;

let CURVE_SPECIALITY_INDEX_ZERO = prove
 (`!k l (h:A->B) g d0.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1)
        ==> curve_speciality_index (k,l) h d0 = 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `d0:(B->bool)frag`]
    CURVE_SPECIALITY_INDEX_REACHED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o funpow 6 CONJUNCT2) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC);;

let CURVE_SPECIALITY_INDEX_MULTIPLE_ZERO = prove
 (`!k l (h:A->B) g d0 q.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        curve_place (k,l) h q
        ==> ?n. curve_speciality_index (k,l) h (frag_cmul (&n) (frag_of q)) =
                0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `q:B->bool`]
    CURVE_GENUS_REACHED_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `frag_cmul (&n) (frag_of(q:B->bool))`]
    CURVE_SPECIALITY_INDEX_ZERO) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_SPECIALITY_INDEX_GENUS = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        (?g d0.
         d0 IN group_carrier
                (free_abelian_group {w | curve_place (k,l) h w}) /\
         finitely_generated_module k
          (submodule_generated k (algebra_module (k,l) h)
            (curve_lspace (k,l) h d0)) /\
         curve_divisor_degree (k,l) h d0 -
         &(module_dimension k
            (submodule_generated k (algebra_module (k,l) h)
              (curve_lspace (k,l) h d0))) = g - &1 /\
         (!d. d IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
              finitely_generated_module k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))
              ==> curve_divisor_degree (k,l) h d -
                  &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h d))) <= g - &1))
        ==> ?g. !d. d IN group_carrier
                           (free_abelian_group {w | curve_place (k,l) h w})
                ==> finitely_generated_module k
                     (quotient_module (curve_adele_space (k,l) h)
                       (module_span k (curve_adele_space (k,l) h)
                         (curve_adele_bdd (k,l) h d UNION
                          IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w}
                                       (\w. x))
                                (ring_carrier l)))) /\
                    &(curve_speciality_index (k,l) h d) =
                    &(module_dimension k
                       (submodule_generated k (algebra_module (k,l) h)
                         (curve_lspace (k,l) h d))) -
                    (curve_divisor_degree (k,l) h d + &1 - g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `d0:(B->bool)frag`
    STRIP_ASSUME_TAC) o funpow 4 CONJUNCT2) THEN
  EXISTS_TAC `g:int` THEN X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `d:(B->bool)frag`]
    CURVE_SPECIALITY_INDEX_REACHED) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_SPECIALITY_INDEX_CURVE = prove
 (`!k l (h:A->B).
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h
        ==> ?g. !d. d IN group_carrier
                           (free_abelian_group {w | curve_place (k,l) h w})
                ==> finitely_generated_module k
                     (quotient_module (curve_adele_space (k,l) h)
                       (module_span k (curve_adele_space (k,l) h)
                         (curve_adele_bdd (k,l) h d UNION
                          IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w}
                                       (\w. x))
                                (ring_carrier l)))) /\
                    &(curve_speciality_index (k,l) h d) =
                    &(module_dimension k
                       (submodule_generated k (algebra_module (k,l) h)
                         (curve_lspace (k,l) h d))) -
                    (curve_divisor_degree (k,l) h d + &1 - g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_SPECIALITY_INDEX_GENUS THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CURVE_GENUS_EXISTS th]) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_IMP_FIELD_EXTENSION]);;
