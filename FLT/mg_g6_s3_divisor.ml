(* ========================================================================= *)
(* The bundle of a divisor of the residue curve on a two-chart model: the    *)
(* sections.                                                                 *)
(*                                                                           *)
(* In the setting g6_point_setting of FLT/mg_g6_s3_place.ml a bundle         *)
(* (l1,l1',l2,l2') of FLT/mg_lift_bundle1.ml has the sections of a           *)
(* function dv from the places of kb to the integers                         *)
(* (g6_divisor_sections) when: the four modules lie in every valuation ring  *)
(* of the family vert; at a place yp that holds jb the residue of an         *)
(* element of l1 has order at least -dv yp and that of an element of l1'     *)
(* order at least dv yp (or the residue is 0); the same for l2, l2' at the   *)
(* places that hold 1/jb; and l1, l1' (l2, l2') each hold an element of the  *)
(* chart that is 1 modulo h pu and the square of ea (of eb): g6_near_one.    *)
(*                                                                           *)
(* The chart pair has the sections of 0 (G6S_SECTIONS_UNIT); the inverse     *)
(* bundle those of -dv (G6S_SECTIONS_SWAP); the products of two bundles      *)
(* those of the sum (G6S_SECTIONS_MUL); the n-th power those of n dv         *)
(* (G6S_SECTIONS_POW); and the bundle of the ideal of a good place yp, which *)
(* LIFT_GOOD_IDEAL_CHARTS gives at the point of G6S_GOOD_POINT, those of     *)
(* the function that is -1 at yp and 0 elsewhere (G6S_SECTIONS_POINT).       *)
(* ========================================================================= *)

let mg_g6_s3_divisor_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_s3_place.ml";;

let mg_g6_s3_divisor_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Elements that are 1 modulo p and the square of e.              *)
(* ========================================================================= *)

let g6_near_one = new_definition
 `g6_near_one (f:B ring) (p:B) (e:B) (a:B->bool) (x:B) <=>
        ?al be. al IN a /\ be IN a /\
                ring_sub f x (ring_1 f) =
                ring_add f (ring_mul f p al)
                           (ring_mul f (ring_pow f e 2) be)`;;

let G6S_NEAR_ONE_1 = prove
 (`!(f:B ring) p e a.
        a subring_of f /\ p IN a /\ e IN a
        ==> g6_near_one f p e a (ring_1 f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  REWRITE_TAC[g6_near_one] THEN
  MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
  ASM_REWRITE_TAC[] THEN LFT_RING_WITH []);;

let G6S_NEAR_ONE_MUL = prove
 (`!(f:B ring) p e a x y.
        a subring_of f /\ p IN a /\ e IN a /\ x IN a /\ y IN a /\
        g6_near_one f p e a x /\ g6_near_one f p e a y
        ==> g6_near_one f p e a (ring_mul f x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[g6_near_one] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `al1:B` (X_CHOOSE_THEN `be1:B` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `al2:B` (X_CHOOSE_THEN `be2:B`
         STRIP_ASSUME_TAC)))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add f (ring_mul f al1 y) al2:B`;
    `ring_add f (ring_mul f be1 y) be2:B`] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC;
    LFT_MEM_TAC;
    LFT_RING_WITH
     [ASSUME
       `ring_sub f x (ring_1 f):B =
        ring_add f (ring_mul f p al1) (ring_mul f (ring_pow f e 2) be1)`;
      ASSUME
       `ring_sub f y (ring_1 f):B =
        ring_add f (ring_mul f p al2)
                   (ring_mul f (ring_pow f e 2) be2)`]]);;

let G6S_NEAR_ONE_POW = prove
 (`!(f:B ring) p e a x n.
        a subring_of f /\ p IN a /\ e IN a /\ x IN a /\
        g6_near_one f p e a x
        ==> g6_near_one f p e a (ring_pow f x n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [MATCH_MP_TAC G6S_NEAR_ONE_1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC G6S_NEAR_ONE_MUL THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_SUBRING_POW]]);;

(* ========================================================================= *)
(* Section 2. Spans, products and powers inside a subring, and the orders    *)
(* of their residues.                                                        *)
(* ========================================================================= *)

let G6S_SPAN_SUBSET_SUBRING = prove
 (`!r f (h:A->B) s v.
        v subring_of f /\ (!c. c IN ring_carrier r ==> h c IN v) /\
        s SUBSET v
        ==> ring_span (r,f) h s SUBSET v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MATCH_MP_TAC RING_SPAN_MINIMAL THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `(s:B->bool) SUBSET v` THEN SET_TAC[]);;

let G6S_SETMUL_SUBSET_SUBRING = prove
 (`!(f:B ring) s t v.
        v subring_of f /\ s SUBSET v /\ t SUBSET v
        ==> ring_setmul f s t SUBSET v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_setmul; SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL]);;

let G6S_SETPOW_SUBSET_SUBRING = prove
 (`!(f:B ring) s v i.
        v subring_of f /\ s SUBSET v ==> ring_setpow f s i SUBSET v`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_setpow] THENL
   [ASM_SIMP_TAC[SING_SUBSET; IN_SUBRING_1];
    MATCH_MP_TAC G6S_SETMUL_SUBSET_SUBRING THEN ASM_REWRITE_TAC[]]);;

(* The elements of w0 whose residue is 0 or has order at least n at the      *)
(* place yq: closed under the span over r.                                   *)
let G6S_ORD_SPAN = prove
 (`!(r:A ring) (f:B ring) (h:A->B) w0 (k0:C ring) (kb:D ring) (hc:C->D)
    (rs:B->D) yq s (n:int).
        w0 subring_of f /\
        ring_homomorphism (subring_generated f w0,kb) rs /\
        curve_place (k0,kb) hc yq /\
        (!c. c IN ring_carrier r ==> h c IN w0 /\ rs (h c) IN yq) /\
        (!y. y IN s
             ==> y IN w0 /\
                 (rs y = ring_0 kb \/ n <= curve_ord kb yq (rs y)))
        ==> !y. y IN ring_span (r,f) h s
                ==> y IN w0 /\
                    (rs y = ring_0 kb \/ n <= curve_ord kb yq (rs y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `kb:D ring`; `w0:B->bool`; `rs:B->D`]
    G6S_RESIDUE_MAP_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yq:D->bool`]
    CURVE_PLACE_NONUNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `s:B->bool`;
    `{y:B | y IN w0 /\
            ((rs:B->D) y = ring_0 kb \/ n <= curve_ord kb yq (rs y))}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`]
     CURVE_ORD_GE_ADD) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`c:A`; `x1:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yq:D->bool`;
      `(rs:B->D) ((h:A->B) c)`; `(rs:B->D) x1`; `&0:int`; `n:int`]
     CURVE_ORD_GE_MUL) THEN
    ASM_SIMP_TAC[INT_ADD_LID];
    ASM_SIMP_TAC[]]);;

let G6S_ORD_SETMUL = prove
 (`!(f:B ring) w0 (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) yq s1 s2
    (n1:int) (n2:int).
        w0 subring_of f /\
        ring_homomorphism (subring_generated f w0,kb) rs /\
        curve_place (k0,kb) hc yq /\
        (!y. y IN s1
             ==> y IN w0 /\
                 (rs y = ring_0 kb \/ n1 <= curve_ord kb yq (rs y))) /\
        (!y. y IN s2
             ==> y IN w0 /\
                 (rs y = ring_0 kb \/ n2 <= curve_ord kb yq (rs y)))
        ==> !y. y IN ring_setmul f s1 s2
                ==> y IN w0 /\
                    (rs y = ring_0 kb \/
                     n1 + n2 <= curve_ord kb yq (rs y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `kb:D ring`; `w0:B->bool`; `rs:B->D`]
    G6S_RESIDUE_MAP_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  X_GEN_TAC `y:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `x2:B`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`]
   CURVE_ORD_GE_MUL) THEN ASM_SIMP_TAC[]);;

let G6S_ORD_SETPOW = prove
 (`!(f:B ring) w0 (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) yq s
    (n:int).
        w0 subring_of f /\
        ring_homomorphism (subring_generated f w0,kb) rs /\
        curve_place (k0,kb) hc yq /\
        (!y. y IN s
             ==> y IN w0 /\
                 (rs y = ring_0 kb \/ n <= curve_ord kb yq (rs y)))
        ==> !i y. y IN ring_setpow f s i
                  ==> y IN w0 /\
                      (rs y = ring_0 kb \/
                       &i * n <= curve_ord kb yq (rs y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `kb:D ring`; `w0:B->bool`; `rs:B->D`]
    G6S_RESIDUE_MAP_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_setpow; IN_SING] THEN
  X_GEN_TAC `y:B` THENL
   [DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yq:D->bool`]
      CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    DISCH_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC;
                INT_ARITH `(i + &1) * n:int = n + i * n`] THEN
    MP_TAC(ISPECL
     [`f:B ring`; `w0:B->bool`; `k0:C ring`; `kb:D ring`; `hc:C->D`;
      `rs:B->D`; `yq:D->bool`; `s:B->bool`;
      `ring_setpow f (s:B->bool) i`; `n:int`; `&i * n:int`]
     G6S_ORD_SETMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Section 3. The sections of a function on the places.                      *)
(* ========================================================================= *)

let g6_divisor_sections = new_definition
 `g6_divisor_sections (f:B ring) (p:B) (a1:B->bool,a2:B->bool)
                      (vert:(B->bool)->bool) (k0:C ring,kb:D ring)
                      (hc:C->D) (rs:B->D) (jb:D) (ea:B,eb:B)
                      (dv:(D->bool)->int)
                      (l1:B->bool,l1':B->bool,l2:B->bool,l2':B->bool) <=>
        (!vw. vert vw
              ==> l1 SUBSET vw /\ l1' SUBSET vw /\
                  l2 SUBSET vw /\ l2' SUBSET vw) /\
        (!yp y. curve_place (k0,kb) hc yp /\ jb IN yp /\ y IN l1
                ==> rs y = ring_0 kb \/
                    --(dv yp) <= curve_ord kb yp (rs y)) /\
        (!yp y. curve_place (k0,kb) hc yp /\ jb IN yp /\ y IN l1'
                ==> rs y = ring_0 kb \/ dv yp <= curve_ord kb yp (rs y)) /\
        (!yp y. curve_place (k0,kb) hc yp /\ ring_inv kb jb IN yp /\
                y IN l2
                ==> rs y = ring_0 kb \/
                    --(dv yp) <= curve_ord kb yp (rs y)) /\
        (!yp y. curve_place (k0,kb) hc yp /\ ring_inv kb jb IN yp /\
                y IN l2'
                ==> rs y = ring_0 kb \/ dv yp <= curve_ord kb yp (rs y)) /\
        (?um um'. um IN l1 /\ um IN a1 /\ um' IN l1' /\ um' IN a1 /\
                  g6_near_one f p ea a1 um /\ g6_near_one f p ea a1 um') /\
        (?um um'. um IN l2 /\ um IN a2 /\ um' IN l2' /\ um' IN a2 /\
                  g6_near_one f p eb a2 um /\ g6_near_one f p eb a2 um')`;;

(* The inverse bundle has the sections of the negative function.             *)
let G6S_SECTIONS_SWAP = prove
 (`!(f:B ring) p a1 a2 vert (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D)
    jb ea eb dv l1 l1' l2 l2'.
        g6_divisor_sections f p (a1,a2) vert (k0,kb) hc rs jb (ea,eb)
                            dv (l1,l1',l2,l2')
        ==> g6_divisor_sections f p (a1,a2) vert (k0,kb) hc rs jb (ea,eb)
                                (\yp. --(dv yp)) (l1',l1,l2',l2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[g6_divisor_sections; INT_NEG_NEG] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `um1:B` (X_CHOOSE_THEN `um1':B` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `um2:B` (X_CHOOSE_THEN `um2':B`
         STRIP_ASSUME_TAC)))))))) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`um1':B`; `um1:B`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`um2':B`; `um2:B`] THEN ASM_REWRITE_TAC[]]);;

(* The clauses of g6_divisor_sections as labelled assumptions (labels        *)
(* tag ^ "v", "o1", "o1'", "o2", "o2'"), with the names given for the        *)
(* elements near one.                                                        *)
let G6S_SECTIONS_TAC (tag:string) (u1:term) (u1':term) (u2:term)
                     (u2':term) : thm_tactic =
  fun th ->
    (CONJUNCTS_THEN2 (LABEL_TAC (tag ^ "v"))
     (CONJUNCTS_THEN2 (LABEL_TAC (tag ^ "o1"))
      (CONJUNCTS_THEN2 (LABEL_TAC (tag ^ "o1'"))
       (CONJUNCTS_THEN2 (LABEL_TAC (tag ^ "o2"))
        (CONJUNCTS_THEN2 (LABEL_TAC (tag ^ "o2'"))
         (CONJUNCTS_THEN2
           (X_CHOOSE_THEN u1 (X_CHOOSE_THEN u1' STRIP_ASSUME_TAC))
           (X_CHOOSE_THEN u2 (X_CHOOSE_THEN u2' STRIP_ASSUME_TAC))))))))
    (REWRITE_RULE[g6_divisor_sections] th);;

let G6S_CHART_PLACES_ALL = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m)
        ==> (!yp x. curve_place (k0,kb) hc yp /\ jb IN yp /\ x IN a1
                    ==> rs x IN yp) /\
            (!yp x. curve_place (k0,kb) hc yp /\ ring_inv kb jb IN yp /\
                    x IN a2
                    ==> rs x IN yp)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`yp:D->bool`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL G6S_CHART_PLACES) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[]);;

(* The chart pair has the sections of the function 0.                        *)
let G6S_SECTIONS_UNIT = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m)
        ==> g6_divisor_sections f (h pu) (a1,a2) vert (k0,kb) hc rs jb
                                (ea,eb) (\yp. &0) (a1,a1,a2,a2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6S_CHART_PLACES_ALL) THEN
  G6S_SETUP_TAC THEN REWRITE_TAC[g6_divisor_sections; INT_NEG_0] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `vw:B->bool` THEN DISCH_TAC THEN
    G6S_VERT_TAC `vw:B->bool` THEN ASM_REWRITE_TAC[SUBSET];
    MAP_EVERY X_GEN_TAC [`yp:D->bool`; `y:B`] THEN STRIP_TAC THEN
    DISJ2_TAC THEN MATCH_MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`]
     CURVE_PLACE_ORD_NONNEG) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`yp:D->bool`; `y:B`] THEN STRIP_TAC THEN
    DISJ2_TAC THEN MATCH_MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`]
     CURVE_PLACE_ORD_NONNEG) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`yp:D->bool`; `y:B`] THEN STRIP_TAC THEN
    DISJ2_TAC THEN MATCH_MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`]
     CURVE_PLACE_ORD_NONNEG) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`yp:D->bool`; `y:B`] THEN STRIP_TAC THEN
    DISJ2_TAC THEN MATCH_MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`]
     CURVE_PLACE_ORD_NONNEG) THEN ASM_SIMP_TAC[];
    MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `ring_1 f:B`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC G6S_NEAR_ONE_1 THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `ring_1 f:B`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC G6S_NEAR_ONE_1 THEN ASM_REWRITE_TAC[]]);;

(* One order clause of a product: the clauses la and lb of the factors       *)
(* give the clause of the span of the products of s1 and s2 with the bound   *)
(* n1 + n2 (up to --a + --b = --(a + b)).                                    *)
let G6S_MUL_ORD_TAC (la:string) (lb:string) (s1:term) (s2:term)
                    (n1:term) (n2:term) : tactic =
  MAP_EVERY X_GEN_TAC [`yp:D->bool`; `y:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `w0:B->bool`; `k0:C ring`;
    `kb:D ring`; `hc:C->D`; `rs:B->D`; `yp:D->bool`;
    mk_comb(mk_comb(`ring_setmul (f:B ring)`,s1),s2);
    mk_binop `(+):int->int->int` n1 n2] G6S_ORD_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC G6S_ORD_SETMUL THEN
      MAP_EVERY EXISTS_TAC [`k0:C ring`; `hc:C->D`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `x:B` THEN
      DISCH_TAC THEN (CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THENL
       [USE_THEN la MATCH_MP_TAC; USE_THEN lb MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[INT_ARITH `--a + --b:int = --(a + b)`]];;

(* The products of two bundles have the sections of the sum.                 *)
let G6S_SECTIONS_MUL = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m
    dv1 dv2 l1 l1' l2 l2' n1 n1' n2 n2'.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        g6_divisor_sections f (h pu) (a1,a2) vert (k0,kb) hc rs jb
                            (ea,eb) dv1 (l1,l1',l2,l2') /\
        g6_divisor_sections f (h pu) (a1,a2) vert (k0,kb) hc rs jb
                            (ea,eb) dv2 (n1,n1',n2,n2')
        ==> g6_divisor_sections f (h pu) (a1,a2) vert (k0,kb) hc rs jb
             (ea,eb) (\yp. dv1 yp + dv2 yp)
             (ring_span (r,f) h (ring_setmul f l1 n1),
              ring_span (r,f) h (ring_setmul f l1' n1'),
              ring_span (r,f) h (ring_setmul f l2 n2),
              ring_span (r,f) h (ring_setmul f l2' n2'))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (G6S_SECTIONS_TAC "a" `ua1:B` `ua1':B` `ua2:B` `ua2':B`)
   (G6S_SECTIONS_TAC "b" `ub1:B` `ub1':B` `ub2:B` `ub2':B`))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6S_CHART_PLACES_ALL) THEN
  G6S_SETUP_TAC THEN
  USE_THEN "av" (MP_TAC o SPEC `w0:B->bool`) THEN
  USE_THEN "bv" (MP_TAC o SPEC `w0:B->bool`) THEN
  REWRITE_TAC[ASSUME `(vert:(B->bool)->bool) w0`; SUBSET] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[g6_divisor_sections] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `vw:B->bool` THEN DISCH_TAC THEN
    G6S_VERT_TAC `vw:B->bool` THEN
    USE_THEN "av" (MP_TAC o SPEC `vw:B->bool`) THEN
    USE_THEN "bv" (MP_TAC o SPEC `vw:B->bool`) THEN
    REWRITE_TAC[ASSUME `(vert:(B->bool)->bool) vw`] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC G6S_SPAN_SUBSET_SUBRING THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC G6S_SETMUL_SUBSET_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET];
    G6S_MUL_ORD_TAC "ao1" "bo1" `l1:B->bool` `n1:B->bool`
     `--(dv1 (yp:D->bool)):int` `--(dv2 (yp:D->bool)):int`;
    G6S_MUL_ORD_TAC "ao1'" "bo1'" `l1':B->bool` `n1':B->bool`
     `(dv1:(D->bool)->int) yp` `(dv2:(D->bool)->int) yp`;
    G6S_MUL_ORD_TAC "ao2" "bo2" `l2:B->bool` `n2:B->bool`
     `--(dv1 (yp:D->bool)):int` `--(dv2 (yp:D->bool)):int`;
    G6S_MUL_ORD_TAC "ao2'" "bo2'" `l2':B->bool` `n2':B->bool`
     `(dv1:(D->bool)->int) yp` `(dv2:(D->bool)->int) yp`;
    MAP_EVERY EXISTS_TAC
     [`ring_mul f ua1 ub1:B`; `ring_mul f ua1' ub1':B`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_IN_SETMUL THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC];
      LFT_MEM_TAC;
      MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_IN_SETMUL THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC];
      LFT_MEM_TAC;
      MATCH_MP_TAC G6S_NEAR_ONE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC G6S_NEAR_ONE_MUL THEN ASM_REWRITE_TAC[]];
    MAP_EVERY EXISTS_TAC
     [`ring_mul f ua2 ub2:B`; `ring_mul f ua2' ub2':B`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_IN_SETMUL THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC];
      LFT_MEM_TAC;
      MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_IN_SETMUL THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC];
      LFT_MEM_TAC;
      MATCH_MP_TAC G6S_NEAR_ONE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC G6S_NEAR_ONE_MUL THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Section 4. The bundle of a good place.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Three lemmas on one chart a. An ideal i of a that generates a maximal     *)
(* ideal x modulo p holds an element near one for every e outside x.         *)
(* ------------------------------------------------------------------------- *)

let G6S_POINT_NEAR_ONE = prove
 (`!(f:B ring) a x p e i.
        a subring_of f /\ maximal_ideal (subring_generated f a) x /\
        p IN a /\ e IN a /\ ~(e IN x) /\ ring_submodule f a i /\
        (!y. y IN x
             ==> ?c b. c IN i /\ b IN a /\
                       y = ring_add f c (ring_mul f p b))
        ==> ?um. um IN i /\ um IN a /\ g6_near_one f p e a um`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  LFT_SUBMODULE_TAC THEN
  SUBGOAL_THEN `~(ring_pow f (e:B) 2 IN x)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`e:B`; `e:B`] (ASSUME
     `!s t:B. s IN a /\ t IN a /\ ring_mul f s t IN x
              ==> s IN x \/ t IN x`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ring_mul f e e:B = ring_pow f e 2` SUBST1_TAC THENL
     [LFT_RING_WITH []; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `ring_pow f (e:B) 2` (ASSUME
   `!t:B. t IN a /\ ~(t IN x)
          ==> ?u m. u IN a /\ m IN x /\
                    ring_mul f t u = ring_add f (ring_1 f) m`)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `m0:B`
    STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC
   `!y:B. y IN x
          ==> ?c b. c IN i /\ b IN a /\
                    y = ring_add f c (ring_mul f p b)` THEN
  DISCH_THEN(MP_TAC o SPEC `m0:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `b:B`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(c:B) IN a` ASSUME_TAC THENL
   [SUBGOAL_THEN `c:B = ring_sub f m0 (ring_mul f p b)` SUBST1_TAC THENL
     [LFT_RING_WITH [ASSUME `m0:B = ring_add f c (ring_mul f p b)`];
      LFT_MEM_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `ring_neg f c:B` THEN REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC;
    LFT_MEM_TAC;
    REWRITE_TAC[g6_near_one] THEN
    MAP_EVERY EXISTS_TAC [`b:B`; `ring_neg f u:B`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      LFT_MEM_TAC;
      LFT_RING_WITH
       [ASSUME
         `ring_mul f (ring_pow f e 2) u:B = ring_add f (ring_1 f) m0`;
        ASSUME `m0:B = ring_add f c (ring_mul f p b)`]]]);;

(* The inverse i' of an invertible module i over a chart a lies in every     *)
(* valuation ring over a in which some element of i is a unit.               *)
let G6S_DUAL_IN_VALUATION = prove
 (`!r (f:B ring) (h:A->B) a i i' vw x.
        valuation_subring f vw /\ (!y. y IN a ==> y IN vw) /\
        chart_invertible (r,f) h a (i,i') /\
        x IN i /\ x IN vw /\ ~(x IN valuation_nonunits f vw)
        ==> !v. v IN i' ==> v IN vw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `v:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:B ring`; `vw:B->bool`; `valuation_nonunits (f:B ring) vw`]
   VALUATION_NONUNITS_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_submodule; SUBSET]) THEN
  SUBGOAL_THEN `(v:B) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:B = ring_0 f) /\ ring_inv f x IN vw`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `x:B`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `v:B = ring_mul f (ring_mul f x v) (ring_inv f x)`
  SUBST1_TAC THENL
   [LFT_RING_WITH [ASSUME `ring_mul f x (ring_inv f x):B = ring_1 f`];
    ASM_SIMP_TAC[]]);;

(* The residues of the inverse i' at a place yq of the chart: their orders   *)
(* are at least minus the order of the residue of any element of i.          *)
let G6S_DUAL_ORD = prove
 (`!r (f:B ring) (h:A->B) a i i' w0 (k0:C ring) (kb:D ring) (hc:C->D)
    (rs:B->D) yq x0 (n:int).
        w0 subring_of f /\
        ring_homomorphism (subring_generated f w0,kb) rs /\
        curve_place (k0,kb) hc yq /\ (!y. y IN a ==> rs y IN yq) /\
        chart_invertible (r,f) h a (i,i') /\ (!y. y IN i' ==> y IN w0) /\
        x0 IN i /\ x0 IN w0 /\ ~(rs x0 = ring_0 kb) /\
        curve_ord kb yq (rs x0) = n
        ==> !y. y IN i'
                ==> rs y = ring_0 kb \/ --n <= curve_ord kb yq (rs y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(rs:B->D) y = ring_0 kb` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `kb:D ring`; `w0:B->bool`; `rs:B->D`]
    G6S_RESIDUE_MAP_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yq:D->bool`]
    CURVE_PLACE_NONUNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  SUBGOAL_THEN `ring_mul kb ((rs:B->D) x0) (rs (y:B)) IN yq`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul kb ((rs:B->D) x0) (rs (y:B)) = rs (ring_mul f x0 y)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC(ASSUME `!y:B. y IN a ==> (rs:B->D) y IN yq`) THEN
      MATCH_MP_TAC(ASSUME
       `!x y:B. x IN i /\ y IN i' ==> ring_mul f x y IN a`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yq:D->bool`; `(rs:B->D) x0`;
    `(rs:B->D) y`] CURVE_ORD_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `ring_mul kb ((rs:B->D) x0) (rs (y:B))` (ASSUME
   `!x. x IN yq ==> &0 <= curve_ord kb (yq:D->bool) x`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bundle of the ideal of a good place yp (LIFT_GOOD_IDEAL_CHARTS at     *)
(* the point of G6S_GOOD_POINT), with its facts in terms of residues: on     *)
(* each chart the ideal lies in the centre of yp and generates it modulo     *)
(* h pu, and it holds an element whose residue has order 1 at yp.            *)
(* ------------------------------------------------------------------------- *)

let G6S_POINT_BUNDLE = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m yp.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        curve_place (k0,kb) hc yp /\ jb IN yp /\
        ~(rs ea IN valuation_nonunits kb yp)
        ==> ?i1 i1' i2 i2' z1 z2.
              lift_bundle (r,f) h (j,wj) (a1,a2) (i1,i1',i2,i2') /\
              (!y. y IN i1
                   ==> y IN a1 /\ rs y IN valuation_nonunits kb yp) /\
              (!y. y IN i2
                   ==> y IN a2 /\ rs y IN valuation_nonunits kb yp) /\
              (!y. y IN a1 /\ rs y IN valuation_nonunits kb yp
                   ==> ?c b. c IN i1 /\ b IN a1 /\
                             y = ring_add f c (ring_mul f (h pu) b)) /\
              (!y. y IN a2 /\ rs y IN valuation_nonunits kb yp
                   ==> ?c b. c IN i2 /\ b IN a2 /\
                             y = ring_add f c (ring_mul f (h pu) b)) /\
              z1 IN i1 /\ curve_ord kb yp (rs z1) = &1 /\
              z2 IN i2 /\ curve_ord kb yp (rs z2) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL G6S_GOOD_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL G6S_GOOD_POINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)] THEN
  G6S_SETUP_TAC THEN G6S_PLACE_TAC `yp:D->bool` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `wj:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`;
    `{a:B | a IN a1 /\ (rs:B->D) a IN valuation_nonunits kb yp}`; `z:B`]
   LIFT_GOOD_IDEAL_CHARTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LIFT_DATUM_IMP_CHARTS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `i1:B->bool` (X_CHOOSE_THEN `i1':B->bool`
   (X_CHOOSE_THEN `i2:B->bool` (X_CHOOSE_THEN `i2':B->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "ic") (CONJUNCTS_THEN2
           (LABEL_TAC "id") (LABEL_TAC "ie"))))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_bundle]) THEN
  SUBGOAL_THEN
   `(rs:B->D) z IN valuation_nonunits kb yp /\ ~(rs z = ring_0 kb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ASSUME
       `!x. x IN yp /\ &0 < curve_ord kb yp x
            ==> x IN valuation_nonunits (kb:D ring) yp`) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      DISCH_TAC THEN UNDISCH_TAC `curve_ord kb yp ((rs:B->D) z) = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. ~(ring_pow kb (jb:D) n IN valuation_nonunits kb yp)) /\
    (!n. ~(ring_pow kb (ring_inv kb (jb:D)) n IN
           valuation_nonunits kb yp))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow] THEN
    DISCH_TAC THENL
     [MP_TAC(SPECL [`jb:D`; `ring_pow kb (jb:D) n`]
       (G6S_PRIME_THM `yp:D->bool`));
      MP_TAC(SPECL
       [`ring_inv kb (jb:D)`; `ring_pow kb (ring_inv kb (jb:D)) n`]
       (G6S_PRIME_THM `yp:D->bool`))] THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN i1
          ==> y IN a1 /\ (rs:B->D) y IN valuation_nonunits kb yp`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "ic" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `b:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "ty" o AP_TERM `rs:B->D`)))))) THEN
    SUBGOAL_THEN `~((rs:B->D) t IN valuation_nonunits kb yp)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~((t:B) IN a1 /\ (rs:B->D) t IN valuation_nonunits kb yp)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`(rs:B->D) t`; `(rs:B->D) y`]
     (G6S_PRIME_THM `yp:D->bool`)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul kb ((rs:B->D) t) (rs (y:B)) =
        ring_mul kb (rs (b:B)) (rs (z:B))`
      SUBST1_TAC THENL
       [REMOVE_THEN "ty" MP_TAC THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN i2
          ==> y IN a2 /\ (rs:B->D) y IN valuation_nonunits kb yp`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN a2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    USE_THEN "ie" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [MAP_EVERY EXISTS_TAC [`y:B`; `ring_0 f:B`] THEN
      ASM_REWRITE_TAC[] THEN LFT_RING_WITH [];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`ring_pow kb (jb:D) e`; `(rs:B->D) y`]
     (G6S_PRIME_THM `yp:D->bool`)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC
       `(rs:B->D) (ring_mul f (ring_pow f j e) y) IN
        valuation_nonunits kb yp` THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN a2 /\ (rs:B->D) y IN valuation_nonunits kb yp
          ==> ?c b. c IN i2 /\ b IN a2 /\
                    y = ring_add f c (ring_mul f ((h:A->B) pu) b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    REMOVE_THEN "ie" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [SUBGOAL_THEN `?e. ring_mul f (ring_pow f j e) (y:B) IN a1`
      (X_CHOOSE_TAC `e:num`) THENL
       [UNDISCH_TAC
         `!y:B. y IN a12 ==> ?k. ring_mul f (ring_pow f j k) y IN a1` THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `e:num` THEN ASM_SIMP_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `?k. ring_mul f (ring_pow f wj k) (z:B) IN i2`
  (X_CHOOSE_TAC `k:num`) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord kb yp ((rs:B->D) (ring_mul f (ring_pow f wj k) z)) = &1`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(rs:B->D) (ring_mul f (ring_pow f wj k) z) =
      ring_mul kb (ring_pow kb (ring_inv kb jb) k) (rs z)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yp:D->bool`;
      `ring_pow kb (ring_inv kb (jb:D)) k`; `(rs:B->D) z`]
     CURVE_ORD_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`i1:B->bool`; `i1':B->bool`; `i2:B->bool`; `i2':B->bool`; `z:B`;
    `ring_mul f (ring_pow f wj k) (z:B)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Three tactics for the clauses of the bundle of a good place yp (the       *)
(* goals and assumptions are those of the proof of G6S_SECTIONS_POINT).      *)
(* G6S_POINT_VERT_TAC: the inverse of the ideal i of the chart a lies in     *)
(* the valuation ring vw of the family: in w0 the element z of i is a unit   *)
(* (its residue is not 0), in the others the element um of i near one.       *)
(* G6S_POINT_IDEAL_ORD_TAC: the order clause of the ideal.                   *)
(* G6S_POINT_DUAL_ORD_TAC: the order clause of its inverse (at yp by the     *)
(* element z of order 1, at another place by an element of the ideal whose   *)
(* residue is a unit there: G6S_PLACE_SEPARATE and the clause dl).           *)
(* ------------------------------------------------------------------------- *)

let G6S_POINT_VERT_TAC (a:term) (i:term) (z:term) (um:term)
                       (nr:term) : tactic =
  MATCH_MP_TAC G6S_DUAL_IN_VALUATION THEN
  ASM_CASES_TAC `vw:B->bool = w0` THENL
   [MAP_EVERY EXISTS_TAC [`r:A ring`; `f:B ring`; `h:A->B`; a; i; z] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_TAC THEN
      MP_TAC(SPEC z (ASSUME
       `!z. z IN valuation_nonunits (f:B ring) w0
            ==> (rs:B->D) z = ring_0 kb`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
    MAP_EVERY EXISTS_TAC [`r:A ring`; `f:B ring`; `h:A->B`; a; i; um] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ASSUME
     `!y:B. y IN vw /\
            ring_sub f y (ring_1 f) IN valuation_nonunits f vw
            ==> ~(y IN valuation_nonunits f vw)`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC nr THEN REWRITE_TAC[g6_near_one] THEN
    DISCH_THEN(X_CHOOSE_THEN `al:B` (X_CHOOSE_THEN `be:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       SUBST1_TAC)))) THEN
    MP_TAC(SPEC `vw:B->bool` (ASSUME
     `!vw. vert vw /\ ~(vw = w0)
           ==> (ea:B) IN valuation_nonunits f vw /\
               eb IN valuation_nonunits f vw`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    (let e = rand(rator(rator nr)) in
     SUBGOAL_THEN
      (mk_eq(list_mk_comb(`ring_pow:B ring->B->num->B`,[`f:B ring`; e; `2`]),
             list_mk_comb(`ring_mul:B ring->B->B->B`,[`f:B ring`; e; e])))
     SUBST1_TAC THENL [LFT_RING_WITH []; ALL_TAC] THEN
     SUBGOAL_THEN
      (list_mk_conj
        [`(al:B) IN vw`; `(be:B) IN vw`;
         list_mk_comb(`(IN):B->(B->bool)->bool`,[e; `vw:B->bool`])])
     STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]])];;

let G6S_POINT_IDEAL_ORD_TAC : tactic =
  MAP_EVERY X_GEN_TAC [`yq:D->bool`; `y:B`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `yq:D->bool = yp` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[INT_NEG_NEG] THEN
    MP_TAC(SPEC `(rs:B->D) y` (ASSUME
     `!x. x IN valuation_nonunits kb yp
          ==> x = ring_0 kb \/ &0 < curve_ord kb (yp:D->bool) x`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[INT_NEG_0] THEN DISJ2_TAC THEN
    MATCH_MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`]
     CURVE_PLACE_ORD_NONNEG) THEN ASM_SIMP_TAC[]];;

let G6S_POINT_DUAL_ORD_TAC (dl:string) (z:term) (a:term) (i:term)
                           (i':term) : tactic =
  MAP_EVERY X_GEN_TAC [`yq:D->bool`; `y:B`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `yq:D->bool = yp` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; a; i; i'; `w0:B->bool`;
      `k0:C ring`; `kb:D ring`; `hc:C->D`; `rs:B->D`; `yp:D->bool`; z;
      `&1:int`] G6S_DUAL_ORD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    ASSUME_TAC th THEN ASSUME_TAC(GSYM th)) THEN
  ASM_REWRITE_TAC[] THEN G6S_PLACE_TAC `yq:D->bool` THEN
  MP_TAC(ISPECL
   [`f:B ring`; a; `w0:B->bool`; `k0:C ring`; `kb:D ring`; `hc:C->D`;
    `rs:B->D`; `yp:D->bool`; `yq:D->bool`] G6S_PLACE_SEPARATE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:B` STRIP_ASSUME_TAC) THEN
  USE_THEN dl (MP_TAC o SPEC `y0:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `b:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "yc" o AP_TERM `rs:B->D`))))) THEN
  SUBGOAL_THEN `(rs:B->D) c = rs (y0:B)` ASSUME_TAC THENL
   [REMOVE_THEN "yc" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; a; i; i'; `w0:B->bool`;
    `k0:C ring`; `kb:D ring`; `hc:C->D`; `rs:B->D`; `yq:D->bool`; `c:B`;
    `&0:int`] G6S_DUAL_ORD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[INT_NEG_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]];;

(* The bundle of the ideal of a good place yp has the sections of the        *)
(* function that is -1 at yp and 0 at the other places.                      *)
let G6S_SECTIONS_POINT = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m yp.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        curve_place (k0,kb) hc yp /\ jb IN yp /\
        ~(rs ea IN valuation_nonunits kb yp)
        ==> ?i1 i1' i2 i2'.
              lift_bundle (r,f) h (j,wj) (a1,a2) (i1,i1',i2,i2') /\
              g6_divisor_sections f (h pu) (a1,a2) vert (k0,kb) hc rs jb
               (ea,eb) (\yq. if yq = yp then -- &1 else &0)
               (i1,i1',i2,i2')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL G6S_POINT_BUNDLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i1:B->bool` (X_CHOOSE_THEN `i1':B->bool`
   (X_CHOOSE_THEN `i2:B->bool` (X_CHOOSE_THEN `i2':B->bool`
     (X_CHOOSE_THEN `z1:B` (X_CHOOSE_THEN `z2:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c1")
         (CONJUNCTS_THEN2 (LABEL_TAC "c2") (CONJUNCTS_THEN2
           (LABEL_TAC "d1") (CONJUNCTS_THEN2 (LABEL_TAC "d2")
             STRIP_ASSUME_TAC))))))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`i1:B->bool`; `i1':B->bool`; `i2:B->bool`; `i2':B->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL G6S_GOOD_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL G6S_CENTRE_MAXIMAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6S_CHART_PLACES_ALL) THEN
  SUBGOAL_THEN
   `!ph:D. ph IN yp
           ==> (?c b:B. c IN a1 /\ b IN a1 /\
                        ~((rs:B->D) b IN valuation_nonunits kb yp) /\
                        ring_mul kb ph (rs b) = rs c) /\
               (?c b:B. c IN a2 /\ b IN a2 /\
                        ~((rs:B->D) b IN valuation_nonunits kb yp) /\
                        ring_mul kb ph (rs b) = rs c)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `ph:D` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL G6S_GOOD_PLACE_LOCAL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  G6S_SETUP_TAC THEN G6S_PLACE_TAC `yp:D->bool` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_bundle]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [chart_invertible] th)
    with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `~((rs:B->D) z1 = ring_0 kb) /\ ~((rs:B->D) z2 = ring_0 kb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `curve_ord kb yp ((rs:B->D) z1) = &1`;
      UNDISCH_TAC `curve_ord kb yp ((rs:B->D) z2) = &1`] THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a1:B->bool`;
    `{x:B | x IN a1 /\ (rs:B->D) x IN valuation_nonunits kb yp}`;
    `(h:A->B) pu`; `ea:B`; `i1:B->bool`] G6S_POINT_NEAR_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `um1:B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a2:B->bool`;
    `{x:B | x IN a2 /\ (rs:B->D) x IN valuation_nonunits kb yp}`;
    `(h:A->B) pu`; `eb:B`; `i2:B->bool`] G6S_POINT_NEAR_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `um2:B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `ring_1 f IN (i1':B->bool) /\ ring_1 f IN (i2':B->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CHART_INVERTIBLE_DUAL_MEM THENL
     [MAP_EVERY EXISTS_TAC
       [`r:A ring`; `f:B ring`; `h:A->B`; `a1:B->bool`; `i1:B->bool`];
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `f:B ring`; `h:A->B`; `a2:B->bool`; `i2:B->bool`]] THEN
    ASM_REWRITE_TAC[RING_1] THEN ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!vw. vert vw
         ==> (i1:B->bool) SUBSET vw /\ (i1':B->bool) SUBSET vw /\
             (i2:B->bool) SUBSET vw /\ (i2':B->bool) SUBSET vw`
  (LABEL_TAC "vv") THENL
   [X_GEN_TAC `vw:B->bool` THEN DISCH_TAC THEN
    G6S_VERT_TAC `vw:B->bool` THEN REWRITE_TAC[SUBSET] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      G6S_POINT_VERT_TAC `a1:B->bool` `i1:B->bool` `z1:B` `um1:B`
       `g6_near_one f ((h:A->B) pu) ea a1 (um1:B)`;
      ASM_SIMP_TAC[];
      G6S_POINT_VERT_TAC `a2:B->bool` `i2:B->bool` `z2:B` `um2:B`
       `g6_near_one f ((h:A->B) pu) eb a2 (um2:B)`];
    ALL_TAC] THEN
  USE_THEN "vv" (MP_TAC o SPEC `w0:B->bool`) THEN
  REWRITE_TAC[ASSUME `(vert:(B->bool)->bool) w0`; SUBSET] THEN
  STRIP_TAC THEN
  REWRITE_TAC[g6_divisor_sections] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    G6S_POINT_IDEAL_ORD_TAC;
    G6S_POINT_DUAL_ORD_TAC "d1" `z1:B` `a1:B->bool` `i1:B->bool`
     `i1':B->bool`;
    G6S_POINT_IDEAL_ORD_TAC;
    G6S_POINT_DUAL_ORD_TAC "d2" `z2:B` `a2:B->bool` `i2:B->bool`
     `i2':B->bool`;
    MAP_EVERY EXISTS_TAC [`um1:B`; `ring_1 f:B`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC G6S_NEAR_ONE_1 THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`um2:B`; `ring_1 f:B`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC G6S_NEAR_ONE_1 THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 5. Powers.                                                        *)
(* ========================================================================= *)

(* One order clause of the n-th power: the clause la of the bundle gives     *)
(* the clause of the span of the n-fold products of s1 with the bound        *)
(* &n * n1 (up to x * --y = --(x * y)).                                      *)
let G6S_POW_ORD_TAC (la:string) (s1:term) (n1:term) : tactic =
  MAP_EVERY X_GEN_TAC [`yp:D->bool`; `y:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `w0:B->bool`; `k0:C ring`;
    `kb:D ring`; `hc:C->D`; `rs:B->D`; `yp:D->bool`;
    mk_comb(mk_comb(`ring_setpow (f:B ring)`,s1),`n:num`);
    mk_binop `( * ):int->int->int` `&n:int` n1] G6S_ORD_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`f:B ring`; `w0:B->bool`; `k0:C ring`; `kb:D ring`; `hc:C->D`;
        `rs:B->D`; `yp:D->bool`; s1; n1] G6S_ORD_SETPOW) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[]; USE_THEN la MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        DISCH_THEN(ACCEPT_TAC o SPEC `n:num`)]];
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[INT_MUL_RNEG]];;

(* The n-th power of a bundle has the sections of n times the function.      *)
let G6S_SECTIONS_POW = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m
    dv l1 l1' l2 l2'.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        g6_divisor_sections f (h pu) (a1,a2) vert (k0,kb) hc rs jb
                            (ea,eb) dv (l1,l1',l2,l2')
        ==> !n. g6_divisor_sections f (h pu) (a1,a2) vert (k0,kb) hc rs jb
                 (ea,eb) (\yp. &n * dv yp)
                 (ring_span (r,f) h (ring_setpow f l1 n),
                  ring_span (r,f) h (ring_setpow f l1' n),
                  ring_span (r,f) h (ring_setpow f l2 n),
                  ring_span (r,f) h (ring_setpow f l2' n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (G6S_SECTIONS_TAC "a" `ua1:B` `ua1':B` `ua2:B` `ua2':B`)) THEN
  X_GEN_TAC `n:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6S_CHART_PLACES_ALL) THEN
  G6S_SETUP_TAC THEN
  USE_THEN "av" (MP_TAC o SPEC `w0:B->bool`) THEN
  REWRITE_TAC[ASSUME `(vert:(B->bool)->bool) w0`; SUBSET] THEN
  STRIP_TAC THEN
  REWRITE_TAC[g6_divisor_sections] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `vw:B->bool` THEN DISCH_TAC THEN
    G6S_VERT_TAC `vw:B->bool` THEN
    USE_THEN "av" (MP_TAC o SPEC `vw:B->bool`) THEN
    REWRITE_TAC[ASSUME `(vert:(B->bool)->bool) vw`] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC G6S_SPAN_SUBSET_SUBRING THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC G6S_SETPOW_SUBSET_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET];
    G6S_POW_ORD_TAC "ao1" `l1:B->bool` `--(dv (yp:D->bool)):int`;
    G6S_POW_ORD_TAC "ao1'" `l1':B->bool` `(dv:(D->bool)->int) yp`;
    G6S_POW_ORD_TAC "ao2" `l2:B->bool` `--(dv (yp:D->bool)):int`;
    G6S_POW_ORD_TAC "ao2'" `l2':B->bool` `(dv:(D->bool)->int) yp`;
    MAP_EVERY EXISTS_TAC [`ring_pow f ua1 n:B`; `ring_pow f ua1' n:B`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POW_IN_SETPOW THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC];
      LFT_MEM_TAC;
      MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POW_IN_SETPOW THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC];
      LFT_MEM_TAC;
      MATCH_MP_TAC G6S_NEAR_ONE_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC G6S_NEAR_ONE_POW THEN ASM_REWRITE_TAC[]];
    MAP_EVERY EXISTS_TAC [`ring_pow f ua2 n:B`; `ring_pow f ua2' n:B`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POW_IN_SETPOW THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC];
      LFT_MEM_TAC;
      MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POW_IN_SETPOW THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC];
      LFT_MEM_TAC;
      MATCH_MP_TAC G6S_NEAR_ONE_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC G6S_NEAR_ONE_POW THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Section 6. The bundle of a divisor with support in the good places.       *)
(* ========================================================================= *)

(* By induction over the divisor (FRAG_INDUCTION): the chart pair for 0,     *)
(* the inverse of the bundle of the ideal for a good place, and for a        *)
(* difference the product with the inverse (LIFT_BUNDLE_UNIT,                *)
(* LIFT_BUNDLE_SWAP, LIFT_BUNDLE_MUL of FLT/mg_g6_s3_alg.ml).                *)
let G6S_DIVISOR_BUNDLE = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m d.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        (!yp. ~(dest_frag d yp = &0)
              ==> curve_place (k0,kb) hc yp /\ jb IN yp /\
                  ~(rs ea IN valuation_nonunits kb yp))
        ==> ?l1 l1' l2 l2'.
              lift_bundle (r,f) h (j,wj) (a1,a2) (l1,l1',l2,l2') /\
              g6_divisor_sections f (h pu) (a1,a2) vert (k0,kb) hc rs jb
               (ea,eb) (dest_frag d) (l1,l1',l2,l2')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lift_datum (r,f) (h:A->B) pu (j,wj) (a1,a2,a12)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `g6_point_setting (r,f) (h:A->B) pu (j,wj) (a1,a2,a12) w0 vert
                       (k0:C ring,kb:D ring) hc rs jb (ea,eb,m)` THEN
    SIMP_TAC[g6_point_setting];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\d:(D->bool)frag.
        ?l1 l1' l2 l2'.
          lift_bundle (r,f) (h:A->B) (j,wj) (a1,a2) (l1,l1',l2,l2') /\
          g6_divisor_sections f (h pu) (a1,a2) vert (k0:C ring,kb:D ring)
           hc (rs:B->D) jb (ea,eb) (dest_frag d) (l1,l1',l2,l2')`;
    `{yp | curve_place (k0:C ring,kb:D ring) hc yp /\ jb IN yp /\
           ~((rs:B->D) ea IN valuation_nonunits kb yp)}`]
   FRAG_INDUCTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[frag_support; SUBSET; IN_ELIM_THM]] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`a1:B->bool`; `a1:B->bool`; `a2:B->bool`; `a2:B->bool`] THEN
    REWRITE_TAC[DEST_FRAG_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIFT_BUNDLE_UNIT THEN
      MAP_EVERY EXISTS_TAC [`pu:A`; `a12:B->bool`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC G6S_SECTIONS_UNIT THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `j:B`; `wj:B`; `a12:B->bool`; `w0:B->bool`; `m:num`] THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `yp:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL G6S_SECTIONS_POINT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i1:B->bool` (X_CHOOSE_THEN `i1':B->bool`
     (X_CHOOSE_THEN `i2:B->bool` (X_CHOOSE_THEN `i2':B->bool`
       STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`i1':B->bool`; `i1:B->bool`; `i2':B->bool`; `i2:B->bool`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LIFT_BUNDLE_SWAP THEN
      MAP_EVERY EXISTS_TAC [`pu:A`; `a12:B->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP G6S_SECTIONS_SWAP) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[DEST_FRAG_OF; FUN_EQ_THM] THEN X_GEN_TAC `yq:D->bool` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c1:(D->bool)frag`; `c2:(D->bool)frag`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `l1:B->bool` (X_CHOOSE_THEN `l1':B->bool`
     (X_CHOOSE_THEN `l2:B->bool` (X_CHOOSE_THEN `l2':B->bool`
       STRIP_ASSUME_TAC))))
   (X_CHOOSE_THEN `n1:B->bool` (X_CHOOSE_THEN `n1':B->bool`
     (X_CHOOSE_THEN `n2:B->bool` (X_CHOOSE_THEN `n2':B->bool`
       STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_span (r,f) (h:A->B) (ring_setmul f l1 n1')`;
    `ring_span (r,f) (h:A->B) (ring_setmul f l1' n1)`;
    `ring_span (r,f) (h:A->B) (ring_setmul f l2 n2')`;
    `ring_span (r,f) (h:A->B) (ring_setmul f l2' n2)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LIFT_BUNDLE_MUL THEN
    MAP_EVERY EXISTS_TAC [`pu:A`; `a12:B->bool`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LIFT_BUNDLE_SWAP THEN
    MAP_EVERY EXISTS_TAC [`pu:A`; `a12:B->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S_SECTIONS_SWAP o check (fun th ->
    can (find_term (fun t -> t = `c2:(D->bool)frag`)) (concl th))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `wj:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `w0:B->bool`; `vert:(B->bool)->bool`;
    `k0:C ring`; `kb:D ring`; `hc:C->D`; `rs:B->D`; `jb:D`; `ea:B`; `eb:B`;
    `m:num`; `dest_frag (c1:(D->bool)frag)`;
    `\yp:D->bool. --(dest_frag (c2:(D->bool)frag) yp)`;
    `l1:B->bool`; `l1':B->bool`; `l2:B->bool`; `l2':B->bool`;
    `n1':B->bool`; `n1:B->bool`; `n2':B->bool`; `n2:B->bool`]
   G6S_SECTIONS_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[DEST_FRAG_SUB; FUN_EQ_THM] THEN INT_ARITH_TAC);;

the_interface := mg_g6_s3_divisor_saved_interface;;
type_invention_error := mg_g6_s3_divisor_saved_tie;;
