(* ========================================================================= *)
(* Valuation subrings and automorphisms; the Gauss ring over a base is       *)
(* discrete. General lemmas for the geometry of the theorem ML_G6.           *)
(*                                                                           *)
(* Section 1 (valuation theory). An automorphism s of a field with a         *)
(* valuation subring v whose nonunits are the multiples of t and whose       *)
(* nonzero elements are powers of t times units: if s fixes t, is the        *)
(* identity on the residues (s z - z is a nonunit for z in v), and its n-th  *)
(* iterate is the identity for an n prime to a number p that is a nonunit,   *)
(* then s is the identity (VALUATION_SUBRING_TAME_AUTOMORPHISM_TRIVIAL: for  *)
(* s z - z = t^j y with a unit y the i-th iterate is z + i t^j y modulo      *)
(* t^(j+1), so n y is a nonunit). An automorphism f of the field that maps   *)
(* v onto itself induces an automorphism of the image of v under a residue   *)
(* homomorphism (VALUATION_RESIDUE_AUTOMORPHISM).                            *)
(*                                                                           *)
(* Section 2. The Gauss ring of a subfield of k((t)) over a base (k,w) with  *)
(* uniformizer u: every nonzero element is a power of the constant u times   *)
(* a unit (LAURENT_GAUSS_RING_UNIFORMIZER_POWER: divide the numerator of a   *)
(* presentation by the least power of u among its coefficients), so the      *)
(* Gauss ring is a discrete valuation ring when it is a valuation subring    *)
(* (LAURENT_GAUSS_RING_DVR), in particular on the field of q-expansions of   *)
(* any set of matrices (QEXP_FUNCTION_FIELD_C_GAUSS_RING_DVR).               *)
(*                                                                           *)
(* The file needs FLT/mg_g6_gauss_bc.ml. The texts are read under            *)
(* prioritize_num with type_invention_error on; the interface is restored    *)
(* at the end.                                                               *)
(* ========================================================================= *)

let mg_g6_gauss_dgb1_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_bc.ml";;
type_invention_error := mg_g6_gauss_dgb1_saved_tie;;

let mg_g6_gauss_dgb1_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Automorphisms and valuation subrings.                          *)
(* ========================================================================= *)

(* Ring identities of the proof of the tame lemma.                           *)
let G6B_TAME_STEP_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r z0 sz0 tj t y sy c' n1 sc:A.
        ring_sub r sz0 z0 = ring_mul r tj y /\
        ring_sub r sy y = ring_mul r t c'
        ==> ring_add r
              (ring_add r sz0 (ring_mul r n1 (ring_mul r tj sy)))
              (ring_mul r (ring_mul r tj t) sc) =
            ring_add r
              (ring_add r z0
                (ring_mul r (ring_add r n1 (ring_1 r)) (ring_mul r tj y)))
              (ring_mul r (ring_mul r tj t)
                          (ring_add r (ring_mul r n1 c') sc))`);;

let G6B_TAME_END_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r z0 tj t y n1 c:A.
        ring_add r (ring_add r z0 (ring_mul r n1 (ring_mul r tj y)))
                   (ring_mul r (ring_mul r tj t) c) = z0
        ==> ring_mul r tj (ring_add r (ring_mul r n1 y) (ring_mul r t c)) =
            ring_0 r`);;

let G6B_TAME_NEG_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r a b:A. ring_add r a b = ring_0 r ==> a = ring_sub r (ring_0 r) b`);;

let G6B_TAME_INV_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r n1 y iy:A.
        ring_mul r y iy = ring_1 r ==> ring_mul r (ring_mul r n1 y) iy = n1`);;

let G6B_TAME_BEZOUT_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r n1 a1 p1 b1:A.
        ring_mul r n1 a1 = ring_add r (ring_mul r p1 b1) (ring_1 r)
        ==> ring_1 r = ring_sub r (ring_mul r n1 a1) (ring_mul r p1 b1)`);;

(* An automorphism of order prime to the residue characteristic that fixes   *)
(* a uniformizer and is the identity on the residue field is the identity.   *)
let VALUATION_SUBRING_TAME_AUTOMORPHISM_TRIVIAL = prove
 (`!(l:A ring) v t p n s.
        valuation_subring l v /\ t IN v /\
        valuation_nonunits l v = {ring_mul l t x | x IN v} /\
        (!z. z IN v /\ ~(z = ring_0 l)
             ==> ?j y. y IN v /\ ~(y IN valuation_nonunits l v) /\
                       z = ring_mul l (ring_pow l t j) y) /\
        ring_of_num l p IN valuation_nonunits l v /\ coprime(n,p) /\
        ring_automorphism l s /\ s t = t /\
        (!z. z IN v
             ==> s z IN v /\
                 ring_sub l (s z) z IN valuation_nonunits l v) /\
        (!x. x IN ring_carrier l ==> ITER n s x = x)
        ==> !x. x IN ring_carrier l ==> s x = x`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "vl tv mt sep pm cop aut st res it" THEN
  SUBGOAL_THEN
   `(!x:A. x IN v ==> ring_mul l t x IN valuation_nonunits l v) /\
    (!z:A. z IN valuation_nonunits l v
           ==> ?x. x IN v /\ z = ring_mul l t x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "mt1") (LABEL_TAC "mt2")) THENL
   [USE_THEN "mt" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    REMOVE_THEN "mt" (K ALL_TAC)] THEN
  USE_THEN "vl" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  USE_THEN "vl" (fun th ->
    let cs = CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["msub",1; "m0",2; "m1",3; "madd",4; "mmul",5; "munit",6; "mout",7]) THEN
  SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier l` (LABEL_TAC "vc") THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN valuation_nonunits l v ==> x IN v`
  (LABEL_TAC "mv") THENL
   [USE_THEN "msub" MP_TAC THEN REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l) (s:A->A)` (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  USE_THEN "hom" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [ring_homomorphism] th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["himg",0; "hadd",4; "hmul",5]) THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier l ==> s x IN ring_carrier l`
  (LABEL_TAC "sc") THENL
   [USE_THEN "himg" MP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (s:A->A) (ring_of_num l i) = ring_of_num l i`
  (LABEL_TAC "snum") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_NUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (s:A->A) (ring_pow l t j) = ring_pow l t j`
  (LABEL_TAC "spow") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `l:A ring`; `s:A->A`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`t:A`; `j:num`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z0:A. z0 IN v /\ ~(s z0 = z0)
           ==> ring_of_num l n IN valuation_nonunits l v`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `z0:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(z0:A) IN ring_carrier l /\ (s:A->A) z0 IN ring_carrier l /\
      ring_sub l (s z0) z0 IN valuation_nonunits l v`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "sep" (MP_TAC o SPEC `ring_sub l ((s:A->A) z0) z0`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `y:A`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dl"))))) THEN
    SUBGOAL_THEN
     `(y:A) IN ring_carrier l /\ ring_pow l (t:A) j IN ring_carrier l /\
      ring_pow l t j IN v /\ (t:A) IN ring_carrier l /\
      (s:A->A) y IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; IN_SUBRING_POW]; ALL_TAC] THEN
    USE_THEN "res" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "mt2" (MP_TAC o SPEC `ring_sub l ((s:A->A) y) y`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':A`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dy"))) THEN
    SUBGOAL_THEN `(c':A) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow l (t:A) j = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((s:A->A) z0 = z0)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:A ring`; `(s:A->A) z0`; `z0:A`] RING_SUB_EQ_0) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. ?c:A. c IN v /\
                ITER i s z0 =
                ring_add l
                 (ring_add l z0
                   (ring_mul l (ring_of_num l i)
                               (ring_mul l (ring_pow l t j) y)))
                 (ring_mul l (ring_mul l (ring_pow l t j) t) c)`
    (LABEL_TAC "iter") THENL
     [INDUCT_TAC THENL
       [EXISTS_TAC `ring_0 l:A` THEN
        ASM_SIMP_TAC[ITER; RING_OF_NUM_0; IN_SUBRING_0; RING_MUL_LZERO;
                     RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL];
        ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `c:A`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
      EXISTS_TAC
       `ring_add l (ring_mul l (ring_of_num l i) c') ((s:A->A) c)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_NUM];
        ALL_TAC] THEN
      REWRITE_TAC[ITER; ring_of_num] THEN USE_THEN "ih" SUBST1_TAC THEN
      SUBGOAL_THEN
       `(c:A) IN ring_carrier l /\
        ring_mul l (ring_pow l t j) (y:A) IN ring_carrier l /\
        ring_mul l (ring_pow l t j) (t:A) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l (ring_of_num l i) (ring_mul l (ring_pow l t j) (y:A)) IN
        ring_carrier l /\
        ring_mul l (ring_mul l (ring_pow l t j) t) (c:A) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_add l z0
         (ring_mul l (ring_of_num l i) (ring_mul l (ring_pow l t j) (y:A)))
        IN ring_carrier l`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(s:A->A)
        (ring_add l
          (ring_add l z0
            (ring_mul l (ring_of_num l i) (ring_mul l (ring_pow l t j) y)))
          (ring_mul l (ring_mul l (ring_pow l t j) t) c)) =
        ring_add l
          (ring_add l (s z0)
            (ring_mul l (ring_of_num l i)
                        (ring_mul l (ring_pow l t j) (s y))))
          (ring_mul l (ring_mul l (ring_pow l t j) t) (s c))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`l:A ring`; `z0:A`; `(s:A->A) z0`; `ring_pow l (t:A) j`; `t:A`;
        `y:A`; `(s:A->A) y`; `c':A`; `ring_of_num l i:A`; `(s:A->A) c`]
       G6B_TAME_STEP_LEMMA) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_OF_NUM]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    USE_THEN "iter" (X_CHOOSE_THEN `c:A`
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) o SPEC `n:num`) THEN
    USE_THEN "it" (MP_TAC o SPEC `z0:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(LABEL_TAC "eq" o SYM) THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:A ring`; `z0:A`; `ring_pow l (t:A) j`; `t:A`; `y:A`;
      `ring_of_num l n:A`; `c:A`] G6B_TAME_END_LEMMA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_ADD; RING_MUL; RING_OF_NUM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:A ring`; `ring_mul l (ring_of_num l n) (y:A)`;
      `ring_mul l t (c:A)`] G6B_TAME_NEG_LEMMA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN
       `ring_mul l (ring_of_num l n) (y:A) IN valuation_nonunits l v`
      ASSUME_TAC THENL
       [SUBST1_TAC th THEN
        USE_THEN "madd" (MP_TAC o SPECL
         [`ring_0 l:A`; `ring_mul l t (c:A)`]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC]) THEN
    USE_THEN "munit" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "mmul" (MP_TAC o SPECL
     [`ring_inv l (y:A)`; `ring_mul l (ring_of_num l n) (y:A)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC G6B_TAME_INV_LEMMA THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num l n:A IN valuation_nonunits l v)`
  (LABEL_TAC "nn") THENL
   [ASM_CASES_TAC `n = 0` THENL
     [REMOVE_THEN "cop" MP_TAC THEN ASM_REWRITE_TAC[COPRIME_0] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[RING_OF_NUM_1];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `p:num`] COPRIME_BEZOUT_ALT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (MP_TAC o AP_TERM `ring_of_num (l:A ring)`))) THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:A ring`; `ring_of_num l n:A`; `ring_of_num l a:A`;
      `ring_of_num l p:A`; `ring_of_num l b:A`] G6B_TAME_BEZOUT_LEMMA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM]; DISCH_TAC] THEN
    USE_THEN "m1" MP_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    USE_THEN "madd" (MP_TAC o SPECL
     [`ring_mul l (ring_of_num l n) (ring_of_num l a):A`;
      `ring_mul l (ring_of_num l p) (ring_of_num l b):A`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[IN_SUBRING_NUM]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN v ==> s z = z` (LABEL_TAC "fixv") THENL
   [USE_THEN "key" (fun k -> USE_THEN "nn" (fun nn -> MESON_TAC[k; nn]));
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:A) IN v` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "mout" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l (x:A) IN v /\ ring_inv l (ring_inv l x) = x`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `l:A ring`; `s:A->A`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ring_inv l (x:A)`) THEN
  ASM_SIMP_TAC[RING_INV]);;

(* An automorphism f of a field that maps a valuation subring v onto itself  *)
(* induces an automorphism of the image of v under a residue homomorphism    *)
(* res (a homomorphism of v with kernel the nonunits): sg (res z) =          *)
(* res (f z). It is the identity outside the image.                          *)
let VALUATION_RESIDUE_AUTOMORPHISM = prove
 (`!(l:A ring) v (m:B ring) res f.
        valuation_subring l v /\
        ring_homomorphism (subring_generated l v,m) res /\
        (!z. z IN v ==> (res z = ring_0 m <=> z IN valuation_nonunits l v)) /\
        ring_automorphism l f /\
        (!z. z IN ring_carrier l ==> (f z IN v <=> z IN v))
        ==> ?sg. sg permutes IMAGE res v /\
                 ring_automorphism (subring_generated m (IMAGE res v)) sg /\
                 (!z. z IN v ==> sg (res z) = res (f z))`,
  REPEAT GEN_TAC THEN INTRO_TAC "vl hres ker aut fv" THEN
  USE_THEN "vl" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier l` (LABEL_TAC "vc") THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l (v:A->bool)) = v`
  (LABEL_TAC "cv") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  USE_THEN "hres" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["rc",0; "r1",2; "rneg",3; "radd",4; "rmul",5]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l) (f:A->A) /\ ring_monomorphism (l,l) f /\
    IMAGE f (ring_carrier l) = ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                  RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [ring_homomorphism] th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["fimg",0; "f1",2; "fadd",4; "fmul",5]) THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier l ==> f x IN ring_carrier l`
  (LABEL_TAC "fc") THENL
   [USE_THEN "fimg" MP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN v /\ y IN v
            ==> (res:A->B) (ring_sub l x y) = ring_sub m (res x) (res y)`
  (LABEL_TAC "rsub") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN v /\ y IN v
            ==> ((res:A->B) x = res y <=>
                 ring_sub l x y IN valuation_nonunits l v)`
  (LABEL_TAC "eqk") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:B ring`; `(res:A->B) x`; `(res:A->B) y`]
      RING_SUB_EQ_0) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "rsub" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ker" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN v
          ==> (f z IN valuation_nonunits l v <=>
               z IN valuation_nonunits l v)`
  (LABEL_TAC "fm") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `ring_inv l ((f:A->A) z) = f (ring_inv l z) /\
      (f z = ring_0 l <=> z = ring_0 l)`
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`l:A ring`; `l:A ring`; `f:A->A`]
          FIELD_HOMOMORPHISM_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[RING_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z':A. z IN v /\ z' IN v /\ (res:A->B) z = res z'
             ==> res (f z) = res (f z')`
  (LABEL_TAC "wd") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) z IN v /\ f z' IN v /\ ring_sub l z z' IN v /\
      z IN ring_carrier l /\ z' IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
    USE_THEN "eqk" (MP_TAC o SPECL [`(f:A->A) z`; `(f:A->A) z'`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `l:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z:A`; `z':A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "fm" (MP_TAC o SPEC `ring_sub l (z:A) z'`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "eqk" (MP_TAC o SPECL [`z:A`; `z':A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. a IN v /\ b IN v /\ (res:A->B) (f a) = res (f b)
            ==> res a = res b`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) a IN v /\ f b IN v /\ ring_sub l a b IN v /\
      a IN ring_carrier l /\ b IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
    USE_THEN "eqk" (MP_TAC o SPECL [`a:A`; `b:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "fm" (MP_TAC o SPEC `ring_sub l (a:A) b`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`l:A ring`; `l:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "eqk" (MP_TAC o SPECL [`(f:A->A) a`; `(f:A->A) b`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN v ==> ?z1. z1 IN v /\ f z1 = z`
  (LABEL_TAC "fsur") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:A) IN IMAGE (f:A->A) (ring_carrier l)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z1:A`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `z1:A` THEN REWRITE_TAC[] THEN
    USE_THEN "fv" (MP_TAC o SPEC `z1:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `sg = \x:B. if x IN IMAGE (res:A->B) v
               then res ((f:A->A) (@z. z IN v /\ res z = x)) else x` THEN
  SUBGOAL_THEN `!z:A. z IN v ==> (sg:B->B) (res z) = res (f z)`
  (LABEL_TAC "sgres") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN EXPAND_TAC "sg" THEN
    SUBGOAL_THEN `(res:A->B) z IN IMAGE res v`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "wd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. (sg:B->B) x IN IMAGE (res:A->B) v <=> x IN IMAGE res v`
  (LABEL_TAC "sgin") THENL
   [X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN IMAGE (res:A->B) v` THEN
    ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `z:A`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) o
        GEN_REWRITE_RULE I [IN_IMAGE]) THEN
      USE_THEN "sgres" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      USE_THEN "fv" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "sg" THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sg:B->B) permutes IMAGE (res:A->B) v`
  (LABEL_TAC "perm") THENL
   [REWRITE_TAC[permutes] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "sg" THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    ASM_CASES_TAC `(y:B) IN IMAGE (res:A->B) v` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `z0:A`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) o
        GEN_REWRITE_RULE I [IN_IMAGE]) THEN
      CONJ_TAC THENL
       [USE_THEN "fsur" (MP_TAC o SPEC `z0:A`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `z1:A`
          (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
        EXISTS_TAC `(res:A->B) z1` THEN
        USE_THEN "sgres" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
      SUBGOAL_THEN
       `(x1:B) IN IMAGE (res:A->B) v /\ x2 IN IMAGE res v` MP_TAC THENL
       [USE_THEN "sgin" (fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
        USE_THEN "e1" SUBST1_TAC THEN USE_THEN "e2" SUBST1_TAC THEN
        CONJ_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `a1:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
       (X_CHOOSE_THEN `b1:A`
         (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sgres" (MP_TAC o SPEC `a1:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "sgres" (MP_TAC o SPEC `b1:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "e1" SUBST1_TAC THEN USE_THEN "e2" SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `y:B` THEN EXPAND_TAC "sg" THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
    SUBGOAL_THEN
     `~((x1:B) IN IMAGE (res:A->B) v) /\ ~(x2 IN IMAGE res v)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "sgin" (fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
      USE_THEN "e1" SUBST1_TAC THEN USE_THEN "e2" SUBST1_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "e1" MP_TAC THEN USE_THEN "e2" MP_TAC THEN
    EXPAND_TAC "sg" THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `IMAGE (res:A->B) v subring_of m` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated l (v:A->bool)`; `m:B ring`; `res:A->B`;
      `ring_carrier(subring_generated l (v:A->bool))`]
      SUBRING_OF_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (subring_generated m (IMAGE (res:A->B) v)) = IMAGE res v`
  (LABEL_TAC "ci") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated m (IMAGE (res:A->B) v),
      subring_generated m (IMAGE res v)) (sg:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM; CONJUNCT2 SUBRING_GENERATED] THEN
    USE_THEN "ci" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "perm" (fun th ->
      REWRITE_TAC[MATCH_MP PERMUTES_IMAGE th; SUBSET_REFL]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE_2] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "r1" (fun th -> REWRITE_TAC[GSYM th]) THEN
      SUBGOAL_THEN `ring_1 l:A IN v` ASSUME_TAC THENL
       [ASM_SIMP_TAC[IN_SUBRING_1]; ALL_TAC] THEN
      USE_THEN "sgres" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `ring_1 l:A IN v`)]) THEN
      USE_THEN "f1" (fun th -> REWRITE_TAC[th]);
      MAP_EVERY X_GEN_TAC [`a2:A`; `b2:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(f:A->A) a2 IN v /\ f b2 IN v /\ a2 IN ring_carrier l /\
        b2 IN ring_carrier l /\ ring_add l a2 b2 IN v`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_ADD]; ALL_TAC] THEN
      USE_THEN "radd" (MP_TAC o SPECL [`a2:A`; `b2:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "sgres" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(a2:A) IN v`);
                    MATCH_MP th (ASSUME `(b2:A) IN v`);
                    MATCH_MP th (ASSUME `ring_add l (a2:A) b2 IN v`)]) THEN
      USE_THEN "fadd" (MP_TAC o SPECL [`a2:A`; `b2:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "radd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`a2:A`; `b2:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(f:A->A) a2 IN v /\ f b2 IN v /\ a2 IN ring_carrier l /\
        b2 IN ring_carrier l /\ ring_mul l a2 b2 IN v`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
      USE_THEN "rmul" (MP_TAC o SPECL [`a2:A`; `b2:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "sgres" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(a2:A) IN v`);
                    MATCH_MP th (ASSUME `(b2:A) IN v`);
                    MATCH_MP th (ASSUME `ring_mul l (a2:A) b2 IN v`)]) THEN
      USE_THEN "fmul" (MP_TAC o SPECL [`a2:A`; `b2:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "rmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "perm" (fun th ->
    REWRITE_TAC[MATCH_MP PERMUTES_IMAGE th;
                MATCH_MP PERMUTES_INJECTIVE th]) THEN
  SIMP_TAC[]);;

(* ========================================================================= *)
(* Section 2. The Gauss ring over a base is discrete.                        *)
(* ========================================================================= *)

(* Over a base every nonzero element of w is a power of the uniformizer      *)
(* times a unit of w.                                                        *)
let GAUSS_BASE_UNIFORMIZER_POWER = prove
 (`!(k:A ring) w u a.
        gauss_base (k,w) u /\ a IN w /\ ~(a = ring_0 k)
        ==> ?n e. e IN w /\ ~(e IN valuation_nonunits k w) /\
                  a = ring_mul k (ring_pow k u n) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GAUSS_BASE_UNIFORMIZER_NONZERO) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th) in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 2 cs; el 3 cs; el 4 cs]) THEN
  SUBGOAL_THEN `(w:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_irreducible (subring_generated k (w:A->bool)) (u:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (w:A->bool)`; `u:A`]
      RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[DVR]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    SUBGOAL_THEN
     `ideal_generated (subring_generated k w) {u:A} =
      valuation_nonunits k w`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> SUBST1_TAC
       (el 5 (CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th)))) THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_SING;
                   CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[ring_divides; EXTENSION; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED] THEN
      ASM_MESON_TAC[IN_SUBRING_MUL];
      MATCH_MP_TAC VALUATION_NONUNITS_MAXIMAL_IDEAL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (w:A->bool)`; `u:A`; `a:A`]
    DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
               RING_UNIT_SUBRING_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:A` THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
  ASM_MESON_TAC[FIELD_UNIT]);;

(* Every nonzero element of the Gauss ring of a subfield that contains the   *)
(* constant u is a power of the constant u times an element of the Gauss     *)
(* ring that is not a nonunit: divide the numerator of a presentation by     *)
(* the least power of u that occurs in its coefficients.                     *)
let LAURENT_GAUSS_RING_UNIFORMIZER_POWER = prove
 (`!(k:A ring) w u s z.
        gauss_base (k,w) u /\
        laurent_const k u IN
        ring_carrier(subfield_generated (laurent_field k) s) /\
        z IN laurent_gauss_ring (k,w)
               (subfield_generated (laurent_field k) s) /\
        ~(z = ring_0 (laurent_field k))
        ==> ?j y. y IN laurent_gauss_ring (k,w)
                         (subfield_generated (laurent_field k) s) /\
                  ~(y IN valuation_nonunits
                           (subfield_generated (laurent_field k) s)
                           (laurent_gauss_ring (k,w)
                             (subfield_generated (laurent_field k) s))) /\
                  z = ring_mul (laurent_field k)
                        (ring_pow (laurent_field k) (laurent_const k u) j) y`,
  REPEAT GEN_TAC THEN INTRO_TAC "gb cu zw z0" THEN
  USE_THEN "gb" (ASSUME_TAC o MATCH_MP GAUSS_BASE_UNIFORMIZER_NONZERO) THEN
  USE_THEN "gb" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th) in
    MAP_EVERY ASSUME_TAC [el 2 cs; el 4 cs]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  MP_TAC(ISPEC `k:A ring` LRF_EMBED) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `fn = subfield_generated (laurent_field (k:A ring)) s` THEN
  SUBGOAL_THEN
   `field fn /\ ring_carrier fn subfield_of laurent_field (k:A ring) /\
    ring_0 fn = ring_0 (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fn" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; SUBFIELD_SUBFIELD_GENERATED;
                 CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier fn ==> x IN ring_carrier (laurent_field (k:A ring))`
  (LABEL_TAC "fnc") THENL
   [EXPAND_TAC "fn" THEN
    REWRITE_TAC[GSYM SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  USE_THEN "zw" (MP_TAC o REWRITE_RULE[LAURENT_GAUSS_RING; IN_ELIM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:(1->num)->A` (X_CHOOSE_THEN `y:(1->num)->A`
     (LABEL_TAC "pres")))) THEN
  USE_THEN "pres" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[laurent_gauss_presentation] th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["xp",0; "xw",1; "yp",2; "yw",3; "yu",4; "zy",5]) THEN
  SUBGOAL_THEN
   `(z:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?i. ~(coeff i (x:(1->num)->A) = ring_0 k)`
  (LABEL_TAC "xn") THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `x:(1->num)->A = poly_0 k` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN ASM_REWRITE_TAC[COEFF_POLY_0];
      ALL_TAC] THEN
    REMOVE_THEN "zy" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
    MP_TAC(ISPECL
     [`powser_ring (k:A ring) (:1)`; `laurent_field (k:A ring)`;
      `laurent_embed (k:A ring)`; `y:(1->num)->A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[CONJUNCT2 POWSER_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "yu" MP_TAC THEN REWRITE_TAC[COEFF_POLY_0] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC
     [el 2 (CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th))]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j i e. e IN w /\ ~(e IN valuation_nonunits k w) /\
            coeff i (x:(1->num)->A) = ring_mul k (ring_pow k u j) e`
  MP_TAC THENL
   [USE_THEN "xn" (X_CHOOSE_TAC `i:num`) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `u:A`; `coeff i (x:(1->num)->A)`]
     GAUSS_BASE_UNIFORMIZER_POWER) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `i0:num` (X_CHOOSE_THEN `e0:A`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c0")))))
    (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\ ring_pow k u j0 IN ring_carrier k /\
    ring_pow k (u:A) j0 IN w /\ ~(ring_pow k u j0 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; IN_SUBRING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `x' = \m:1->num. ring_div k ((x:(1->num)->A) m) (ring_pow k u j0)` THEN
  SUBGOAL_THEN
   `!i. coeff i (x':(1->num)->A) IN w /\
        coeff i (x:(1->num)->A) =
        ring_mul k (ring_pow k u j0) (coeff i x')`
  (LABEL_TAC "xx") THENL
   [X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `coeff i (x:(1->num)->A) = ring_0 k` THENL
     [SUBGOAL_THEN `coeff i (x':(1->num)->A) = ring_0 k` SUBST1_TAC THENL
       [EXPAND_TAC "x'" THEN REWRITE_TAC[COEFF] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[COEFF]) THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
        ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL_RZERO]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `u:A`; `coeff i (x:(1->num)->A)`]
     GAUSS_BASE_UNIFORMIZER_POWER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `e:A`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ce"))))) THEN
    SUBGOAL_THEN `j0 <= j` MP_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      USE_THEN "min" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `e:A`] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ce" ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k u d) (e:A) IN w /\
      coeff i (x:(1->num)->A) =
      ring_mul k (ring_pow k u j0) (ring_mul k (ring_pow k u d) e)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cx")) THENL
     [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW; RING_POW_ADD;
                   RING_MUL_ASSOC; RING_POW];
      REMOVE_THEN "ce" (K ALL_TAC)] THEN
    SUBGOAL_THEN
     `coeff i (x':(1->num)->A) = ring_mul k (ring_pow k u d) e`
    SUBST1_TAC THENL
     [EXPAND_TAC "x'" THEN REWRITE_TAC[COEFF] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[COEFF]) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_MUL; RING_POW];
      ASM_REWRITE_TAC[] THEN USE_THEN "cx" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x':(1->num)->A) IN ring_carrier(powser_ring k (:1)) /\
    laurent_embed k (x:(1->num)->A) =
    ring_mul (laurent_field k) (laurent_const k (ring_pow k u j0))
             (laurent_embed k x')`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `x = poly_mul k (poly_const k (ring_pow k u j0)) (x':(1->num)->A)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL
     [REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `ring_pow k (u:A) j0`; `x':(1->num)->A`; `d:num`]
       COEFF_POLY_LMUL) THEN
      ASM_SIMP_TAC[RING_POWERSERIES_COEFF];
      ASM_SIMP_TAC[laurent_const; POWSER_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field k) (laurent_const k (u:A)) j0 =
    laurent_const k (ring_pow k u j0)`
  (LABEL_TAC "cpow") THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`k:A ring`; `laurent_field (k:A ring)`; `laurent_const (k:A ring)`]
     RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k (ring_pow k (u:A) j0) IN
    ring_carrier (laurent_field k) /\
    ~(laurent_const k (ring_pow k u j0) = ring_0 (laurent_field k)) /\
    laurent_const k (ring_pow k u j0) IN ring_carrier fn`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_CONST_EQ_0] THEN
    USE_THEN "cpow" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBFIELD_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `zq = ring_div (laurent_field k)
           (z:((1->num)->A)#((1->num)->A)->bool)
           (laurent_const k (ring_pow k (u:A) j0))` THEN
  SUBGOAL_THEN
   `zq IN ring_carrier fn /\
    zq IN ring_carrier (laurent_field (k:A ring)) /\
    ring_mul (laurent_field k) (laurent_const k (ring_pow k (u:A) j0)) zq =
    z`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "zq" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_DIV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_DIV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FIELD_DIV_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_gauss_presentation (k,w) zq (x':(1->num)->A,y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[laurent_gauss_presentation] THEN REPEAT CONJ_TAC THEN
    TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_field (k:A ring)`;
      `laurent_const k (ring_pow k (u:A) j0)`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i. ~(coeff i (x':(1->num)->A) IN valuation_nonunits k w)`
  ASSUME_TAC THENL
   [EXISTS_TAC `i0:num` THEN
    REMOVE_THEN "c0" (fun c0 -> USE_THEN "xx" (fun xx ->
      MP_TAC(TRANS (SYM c0) (CONJUNCT2(SPEC `i0:num` xx))))) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `coeff i0 (x':(1->num)->A) = e0` SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k (u:A) j0`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `zq:((1->num)->A)#((1->num)->A)->bool`;
    `x':(1->num)->A`; `y:(1->num)->A`] LAURENT_GAUSS_PRESENTATION_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_inv fn zq = ring_inv (laurent_field (k:A ring)) zq /\
    ring_inv (laurent_field k) zq IN ring_carrier fn`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "fn" THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`j0:num`; `zq:((1->num)->A)#((1->num)->A)->bool`] THEN
  USE_THEN "cpow" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[valuation_nonunits; LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`x':(1->num)->A`; `y:(1->num)->A`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`y:(1->num)->A`; `x':(1->num)->A`] THEN
    ASM_REWRITE_TAC[]]);;

let G6B_DVR_INV_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r z iz tj y iy:A.
        ring_mul r z iz = ring_1 r /\ iz = ring_mul r tj y /\
        ring_mul r y iy = ring_1 r
        ==> ring_mul r z tj = iy`);;

(* The Gauss ring over a base is a discrete valuation ring on every subfield *)
(* that contains the constant u and on which it is a valuation subring.      *)
let LAURENT_GAUSS_RING_DVR = prove
 (`!(k:A ring) w u s.
        gauss_base (k,w) u /\
        laurent_const k u IN
        ring_carrier(subfield_generated (laurent_field k) s) /\
        valuation_subring (subfield_generated (laurent_field k) s)
          (laurent_gauss_ring (k,w) (subfield_generated (laurent_field k) s))
        ==> DVR(subring_generated (subfield_generated (laurent_field k) s)
                  (laurent_gauss_ring (k,w)
                    (subfield_generated (laurent_field k) s)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "gb cu vs" THEN
  USE_THEN "gb" (ASSUME_TAC o MATCH_MP GAUSS_BASE_UNIFORMIZER_NONZERO) THEN
  USE_THEN "gb" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th) in
    MAP_EVERY ASSUME_TAC [el 2 cs; el 4 cs]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  SUBGOAL_THEN `(u:A) IN valuation_nonunits k w` ASSUME_TAC THENL
   [USE_THEN "gb" (fun th -> REWRITE_TAC
     [el 5 (CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th))]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_1 k:A` THEN
    ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN valuation_nonunits k w ==> ?d. d IN w /\ a = ring_mul k u d`
  ASSUME_TAC THENL
   [USE_THEN "gb" (fun th -> REWRITE_TAC
     [el 5 (CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th))]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] VALUATION_RESIDUE_MAP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kf:(A->bool)ring` (X_CHOOSE_THEN `pr:A->A->bool`
    (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:(A->bool)ring`; `pr:A->A->bool`;
    `s:(((1->num)->A)#((1->num)->A)->bool)->bool`; `u:A`]
    LAURENT_GAUSS_RING_NONUNITS_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `u:A`;
    `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    LAURENT_GAUSS_RING_UNIFORMIZER_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fn = subfield_generated (laurent_field (k:A ring)) s` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:A ring,w) fn` THEN
  DISCH_THEN(LABEL_TAC "pw") THEN
  SUBGOAL_THEN `field (fn:(((1->num)->A)#((1->num)->A)->bool)ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fn" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  USE_THEN "vs" (fun th ->
    let cs = CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs)) ["wsub",0; "wunit",6]) THEN
  USE_THEN "vs" (LABEL_TAC "vtot" o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `!x. x IN w0
        ==> x IN ring_carrier (fn:(((1->num)->A)#((1->num)->A)->bool)ring)`
  (LABEL_TAC "w0c") THENL
   [USE_THEN "wsub" (MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN w0 /\ ~(z = ring_0 fn)
        ==> ?j y. y IN w0 /\ ~(y IN valuation_nonunits fn w0) /\
                  z = ring_mul fn (ring_pow fn (laurent_const k (u:A)) j) y`
  (LABEL_TAC "pf") THENL
   [EXPAND_TAC "fn" THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED;
                RING_POW_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "pw" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `laurent_const k (u:A) IN w0 /\ ~(laurent_const k u = ring_0 fn)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "w0" THEN REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC
       [`poly_const k (u:A):(1->num)->A`; `poly_1 k:(1->num)->A`] THEN
      MATCH_MP_TAC LAURENT_GAUSS_PRESENTATION_CONST THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "fn" THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[LAURENT_CONST_EQ_0]];
    ALL_TAC] THEN
  DISCH_THEN(fun nu ->
    SUBGOAL_THEN `laurent_const k (u:A) IN valuation_nonunits fn w0`
    MP_TAC THENL
     [SUBST1_TAC nu THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `ring_1 fn:((1->num)->A)#((1->num)->A)->bool` THEN
      ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID];
      ALL_TAC]) THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC VALUATION_SUBRING_POWERS_DVR THEN
  MAP_EVERY EXISTS_TAC [`laurent_const k (u:A)`; `1`] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW_1] THEN
  ASM_CASES_TAC `(z:((1->num)->A)#((1->num)->A)->bool) IN w0` THENL
   [USE_THEN "pf" (MP_TAC o SPEC
     `z:((1->num)->A)#((1->num)->A)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num`
     (X_CHOOSE_THEN `y:((1->num)->A)#((1->num)->A)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    USE_THEN "wunit" (MP_TAC o SPEC
     `y:((1->num)->A)#((1->num)->A)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    DISCH_THEN(fun zeq ->
      MAP_EVERY EXISTS_TAC
       [`j:num`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
      ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN ACCEPT_TAC zeq);
    ALL_TAC] THEN
  USE_THEN "vtot" (MP_TAC o SPEC `z:((1->num)->A)#((1->num)->A)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv fn (z:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier fn /\
    ~(ring_inv fn z = ring_0 fn) /\
    ring_mul fn z (ring_inv fn z) = ring_1 fn`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_INV_EQ_0; FIELD_MUL_RINV]; ALL_TAC] THEN
  USE_THEN "pf" (MP_TAC o SPEC
   `ring_inv fn (z:((1->num)->A)#((1->num)->A)->bool)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`
   (X_CHOOSE_THEN `y:((1->num)->A)#((1->num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  USE_THEN "wunit" (MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier fn /\
    ring_inv fn y IN ring_carrier fn /\
    ring_mul fn y (ring_inv fn y) = ring_1 fn /\
    ring_inv fn (ring_inv fn y) = y`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV] THEN MATCH_MP_TAC RING_INV_INV THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  DISCH_THEN(fun ieq ->
    MAP_EVERY EXISTS_TAC
     [`j:num`; `ring_inv fn (y:((1->num)->A)#((1->num)->A)->bool)`] THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    MATCH_MP_TAC G6B_DVR_INV_LEMMA THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv fn (z:((1->num)->A)#((1->num)->A)->bool)`;
      `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    REPEAT CONJ_TAC THEN TRY(ACCEPT_TAC ieq) THEN ASM_SIMP_TAC[RING_POW]));;

(* The form for the fields of q-expansions.                                  *)
let QEXP_FUNCTION_FIELD_C_GAUSS_RING_DVR = prove
 (`!(k:A ring) w u G.
        gauss_base (k,w) u
        ==> DVR(subring_generated (qexp_function_field_c k G)
                  (laurent_gauss_ring (k,w) (qexp_function_field_c k G)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th) in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 2 cs; el 3 cs; el 4 cs]) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `G:mat2->bool`]
    QEXP_FUNCTION_FIELD_C_GAUSS_VALUATION_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  DISCH_TAC THEN MATCH_MP_TAC LAURENT_GAUSS_RING_DVR THEN
  EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LAURENT_CONST];
    REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_g6_gauss_dgb1_saved_interface;;
type_invention_error := mg_g6_gauss_dgb1_saved_tie;;
