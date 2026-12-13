(* ========================================================================= *)
(* Points of an algebra over a discrete valuation ring.                      *)
(*                                                                           *)
(* Setting: O is a discrete valuation ring, R an O-algebra with structure    *)
(* map hR : O -> R, and chi j : R -> pa j (j < n) are finitely many          *)
(* homomorphisms of O-algebras ("points") into O-algebras pa j with          *)
(* structure maps ha j. The points are jointly injective and have a          *)
(* conductor a0 <> 0 in O: for every family y j in pa j some element of R    *)
(* has the values ha j a0 * y j. This is the situation of a reduced finite   *)
(* flat local O-algebra and its homomorphisms to discrete valuation rings    *)
(* finite over O, such as a local Hecke algebra with its eigensystems; no    *)
(* Hecke ring occurs in the statements.                                      *)
(*                                                                           *)
(* Section A (a free algebra over a domain). Let P be an integral domain,    *)
(* free over O with basis w 0, ..., w (n - 1), n <> 0, in which every        *)
(* nonzero element divides the image of a nonzero element of O. The form     *)
(* (x,y) |-> coordinate 0 of x * y is nondegenerate                          *)
(* (MLDP_FORM_NONDEGENERATE, MLDP_FORM_SEPARATES), its Gram determinant is   *)
(* not zero (MLDP_FORM_DET_NONZERO: a column relation over a field of        *)
(* fractions, denominators cleared), there is a dual basis up to a nonzero   *)
(* scalar d (MLDP_DUAL_BASIS: the adjugate), and therefore a family c k in   *)
(* P that is a common eigenvector of the matrices of multiplication,         *)
(*   sum_i mul_matrix x j i * c i = x * c j,                                 *)
(* and is linearly independent over O (MLDP_FREE_BASIS_DUAL_EIGENVECTOR).    *)
(* The divisibility hypothesis holds for an injective homomorphism of        *)
(* discrete valuation rings that reflects units (MLDP_DVR_DIVIDES_SCALAR);   *)
(* a finite algebra over a principal ideal domain that is a domain, with     *)
(* injective structure map, is free (MLDP_FINITE_ALGEBRA_FREE_BASIS).        *)
(*                                                                           *)
(* Section B (the component at a point). MLDP_POINT_EXTRACTION: let the ring *)
(* pa i of the point i be a discrete valuation ring, finite over O, with     *)
(* ha i injective and reflecting units. Then there are a basis w of pa i     *)
(* over O, elements te k of R with chi i (te k) = ha i a0 * w k that vanish  *)
(* at the other points, and c k in pa i such that for every O-linear         *)
(* functional ev on R (values in O, additive, ev (hR a * x) = a * ev x)      *)
(*   sum_k c k * ha i (ev (r * te k)) =                                      *)
(*   chi i r * sum_k c k * ha i (ev (te k))            for all r in R,       *)
(* and if sum_k c k * ha i (ev (te k)) = 0 then ev vanishes on every element *)
(* of R that vanishes at the points other than i. With ev = \t. f (s t x),   *)
(* x in an R-module with action s and f an O-linear form on it               *)
(* (MLDP_MODULE_FUNCTIONAL), this is the extraction of an eigenvector with   *)
(* the eigenvalues chi i, with coefficients in pa i, from a module on which  *)
(* the component at i does not vanish. MLDP_POINTS_SUPPORT: a functional     *)
(* that vanishes on all elements supported at one point vanishes on a0 * R.  *)
(*                                                                           *)
(* Section C (elements given by approximations). MLDP_POINT_CLOSED: the      *)
(* image of a Noetherian local ring in a finite algebra is closed for the    *)
(* topology of the maximal ideal (Krull's intersection theorem for the       *)
(* cokernel). MLDP_POINTS_ELEMENT_OF_APPROXIMATIONS: let hh j : pa j -> b j  *)
(* be finite, injective and unit-reflecting into domains, pi0 a nonunit of   *)
(* O, and y j in b j; if for every N some element of R has the values y j    *)
(* modulo pi0^N at all points at once, then one element u of R has           *)
(* hh j (chi j u) = y j for all j (each y j lies in pa j by closedness; the  *)
(* difference to an approximation of high order is divisible by a0 at every  *)
(* point, and the conductor gives the correction). MLDP_POINTS_ELEMENT_      *)
(* EXTEND: the value of such an element at one more homomorphism ph of R     *)
(* into a Noetherian local domain is given by approximations in the same     *)
(* way (ph (hR a0) * (ph u - yx) lies in every power of the maximal ideal).  *)
(*                                                                           *)
(* The needs lines: Library/ring_det.ml (ring_det, ring_cofactor,            *)
(* free_basis, basis_coordinates, mul_matrix: RING_DET_ADJUGATE_ROWS,        *)
(* MUL_MATRIX_EXPAND), Library/pidmodules.ml (PID_TORSION_FREE_FREE),        *)
(* ANT/dedekind_struct.ml (DVR, DVR_IDEAL_MAXIMAL_POW, DVR_DIVIDES_TOTAL),   *)
(* FLT/commringfacts.ml (KRULL_INTERSECTION_JACOBSON_SUBMODULE; with         *)
(* it Algebra/completion.ml: KRULL_INTERSECTION_RING_LOCAL_IDEAL).           *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 25 theorems of this file are kept.  *)

let ml_p_dvrpoints_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Library/pidmodules.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := false;;
needs "FLT/commringfacts.ml";;

let ml_p_dvrpoints_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* ASM_SIMP_TAC in which an assumption that is a (conditional) equation with *)
(* a quantified variable at the head of its left-hand side, such as          *)
(* "!z. z IN ring_carrier R /\ ... ==> z = ring_0 R", is used only to prove  *)
(* its own instances: as a conditional rewrite it would match every term of  *)
(* its type.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MLDP_ASM_SIMP_TAC =
  let rec safe ctm tm =
    let tm' = snd(strip_forall tm) in
    if is_imp tm' then safe ctm (rand tm')
    else if is_conj tm' then safe ctm (lhand tm') && safe ctm (rand tm')
    else if is_eq tm' then
      let hd = fst(strip_comb(lhs tm')) in
      not(is_var hd) || vfree_in hd ctm
    else true in
  fun ths ->
    ASSUM_LIST(fun asl ->
      SIMP_TAC(map (fun th -> if safe (concl th) (concl th) then th
                              else EQT_INTRO(SPEC_ALL th)) asl @ ths));;

(* ========================================================================= *)
(* Section A. A free algebra over an integral domain: the dual basis for the *)
(* form lambda(x y), lambda the first coordinate, and a common eigenvector   *)
(* of the matrices of multiplication.                                        *)
(* ========================================================================= *)

let MLDP_MUL_LCOMM = RING_RULE
 `!r (x:A) a y.
        x IN ring_carrier r /\ a IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r x (ring_mul r a y) = ring_mul r a (ring_mul r x y)`;;

(* ------------------------------------------------------------------------- *)
(* Coordinates of x times a combination (of any family y, of the basis).     *)
(* ------------------------------------------------------------------------- *)

let MLDP_COORD_MUL_SUM = prove
 (`!(O:A ring) (P:B ring) (h:A->B) n w x (v:num->A) (y:num->B) i.
        ring_homomorphism (O,P) h /\ free_basis (O,P) h n w /\
        x IN ring_carrier P /\
        (!j. j < n ==> v j IN ring_carrier O /\ y j IN ring_carrier P)
        ==> basis_coordinates (O,P) h n w
              (ring_mul P x
                (ring_sum P {j | j < n} (\j. ring_mul P (h (v j)) (y j)))) i =
            ring_sum O {j | j < n}
              (\j. ring_mul O (v j)
                     (basis_coordinates (O,P) h n w
                        (ring_mul P x (y j)) i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j < n ==> (h:A->B) (v j) IN ring_carrier P /\
                  (y:num->B) j IN ring_carrier P`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul P x
     (ring_sum P {j | j < n} (\j. ring_mul P ((h:A->B) (v j)) (y j))) =
    ring_sum P {j | j < n}
     (\j. ring_mul P (h (v j)) (ring_mul P x ((y:num->B) j)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`P:B ring`; `\j:num. ring_mul P ((h:A->B) (v j)) ((y:num->B) j)`;
      `x:B`; `{j:num | j < n}`] RING_SUM_LMUL) THEN
    MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLDP_MUL_LCOMM THEN MLDP_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `O:A ring`; `P:B ring`; `n:num`; `w:num->B`;
    `{j:num | j < n}`; `v:num->A`;
    `\j:num. ring_mul P x ((y:num->B) j)`; `i:num`]
   BASIS_COORDINATES_SUM) THEN
  MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL]);;

let MLDP_COORD_MUL_EXPAND = prove
 (`!(O:A ring) (P:B ring) (h:A->B) n w x b i.
        ring_homomorphism (O,P) h /\ free_basis (O,P) h n w /\
        x IN ring_carrier P /\ b IN ring_carrier P
        ==> basis_coordinates (O,P) h n w (ring_mul P x b) i =
            ring_sum O {j | j < n}
              (\j. ring_mul O (basis_coordinates (O,P) h n w b j)
                     (basis_coordinates (O,P) h n w
                        (ring_mul P x (w j)) i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`O:A ring`; `P:B ring`; `h:A->B`; `n:num`; `w:num->B`; `x:B`;
    `basis_coordinates (O,P) (h:A->B) n w b`; `w:num->B`; `i:num`]
   MLDP_COORD_MUL_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[FREE_BASIS_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `O:A ring`; `P:B ring`; `n:num`; `w:num->B`; `b:B`]
    BASIS_COORDINATES_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The form lambda(x y) is nondegenerate when every nonzero element of P     *)
(* divides a nonzero scalar: lambda(a P) = 0 forces a = 0.                   *)
(* ------------------------------------------------------------------------- *)

let MLDP_FORM_NONDEGENERATE = prove
 (`!(O:A ring) (P:B ring) (h:A->B) n w a.
        integral_domain P /\ ring_homomorphism (O,P) h /\
        free_basis (O,P) h n w /\ ~(n = 0) /\
        (!x. x IN ring_carrier P /\ ~(x = ring_0 P)
             ==> ?y c. y IN ring_carrier P /\ c IN ring_carrier O /\
                       ~(c = ring_0 O) /\ ring_mul P x y = h c) /\
        a IN ring_carrier P /\
        (!i. i < n
             ==> basis_coordinates (O,P) h n w (ring_mul P (w i) a) 0 =
                 ring_0 O)
        ==> a = ring_0 P`,
  INTRO_TAC "!O P h n w a; dom hom fb nz div ain orth" THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  USE_THEN "div" (MP_TAC o SPEC `a:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  USE_THEN "fb" (ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN `(w:num->B) 0 IN ring_carrier P` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `b:B = ring_mul P y (w 0)` THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier P` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `basis_coordinates (O,P) (h:A->B) n w (ring_mul P a b) 0 = c`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_mul P (a:B) b = ring_mul P ((h:A->B) c) (w 0)`
    SUBST1_TAC THENL
     [EXPAND_TAC "b" THEN
      UNDISCH_THEN `ring_mul P (a:B) y = (h:A->B) c` (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `O:A ring`; `P:B ring`; `n:num`; `w:num->B`;
                   `c:A`; `(w:num->B) 0`; `0`] BASIS_COORDINATES_LMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `O:A ring`; `P:B ring`; `n:num`; `w:num->B`;
                   `0`; `0`] BASIS_COORDINATES_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_RID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `basis_coordinates (O,P) (h:A->B) n w (ring_mul P a b) 0 = ring_0 O`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`O:A ring`; `P:B ring`; `h:A->B`; `n:num`; `w:num->B`; `a:B`; `b:B`;
      `0`] MLDP_COORD_MUL_EXPAND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul P (a:B) (w (j:num)) = ring_mul P (w j) a`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN MLDP_ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "orth" (fun th -> MLDP_ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN
    MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let MLDP_FORM_SEPARATES = prove
 (`!(O:A ring) (P:B ring) (h:A->B) n w p q.
        integral_domain P /\ ring_homomorphism (O,P) h /\
        free_basis (O,P) h n w /\ ~(n = 0) /\
        (!x. x IN ring_carrier P /\ ~(x = ring_0 P)
             ==> ?y c. y IN ring_carrier P /\ c IN ring_carrier O /\
                       ~(c = ring_0 O) /\ ring_mul P x y = h c) /\
        p IN ring_carrier P /\ q IN ring_carrier P /\
        (!i. i < n
             ==> basis_coordinates (O,P) h n w (ring_mul P (w i) p) 0 =
                 basis_coordinates (O,P) h n w (ring_mul P (w i) q) 0)
        ==> p = q`,
  INTRO_TAC "!O P h n w p q; dom hom fb nz div pin qin eq" THEN
  MP_TAC(ISPECL [`P:B ring`; `p:B`; `q:B`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MLDP_FORM_NONDEGENERATE THEN
  MAP_EVERY EXISTS_TAC [`O:A ring`; `h:A->B`; `n:num`; `w:num->B`] THEN
  MLDP_ASM_SIMP_TAC[RING_SUB] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "fb" (ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN `(w:num->B) i IN ring_carrier P` ASSUME_TAC THENL
   [MLDP_ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `O:A ring`; `P:B ring`; `n:num`; `w:num->B`;
    `ring_mul P ((w:num->B) i) q`;
    `ring_mul P ((w:num->B) i) (ring_sub P p q)`; `0`]
   BASIS_COORDINATES_ADD) THEN
  MLDP_ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
  SUBGOAL_THEN
   `ring_add P (ring_mul P ((w:num->B) i) q)
               (ring_mul P (w i) (ring_sub P p q)) =
    ring_mul P (w i) p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r (x:B) p q.
        x IN ring_carrier r /\ p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_add r (ring_mul r x q) (ring_mul r x (ring_sub r p q)) =
            ring_mul r x p`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "eq" (fun th -> MLDP_ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC(RING_RULE
   `!r (x:A) y. x IN ring_carrier r /\ y IN ring_carrier r
                ==> x = ring_add r x y ==> y = ring_0 r`) THEN
  CONJ_TAC THEN MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN
  MLDP_ASM_SIMP_TAC[RING_MUL; RING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* The Gram determinant of the form is not zero: over a field of fractions   *)
(* (kq,u) of O a vanishing determinant gives a dependency of the columns,    *)
(* which after clearing the denominators contradicts the nondegeneracy.      *)
(* ------------------------------------------------------------------------- *)

let MLDP_FORM_DET_NONZERO_AUX = prove
 (`!(O:A ring) (P:B ring) (h:A->B) n w (kq:C ring) (u:A->C).
        integral_domain P /\ ring_homomorphism (O,P) h /\
        free_basis (O,P) h n w /\ ~(n = 0) /\
        (!x. x IN ring_carrier P /\ ~(x = ring_0 P)
             ==> ?y c. y IN ring_carrier P /\ c IN ring_carrier O /\
                       ~(c = ring_0 O) /\ ring_mul P x y = h c) /\
        field_of_fractions (O,kq) u
        ==> ~(ring_det O {i | i < n}
               (\i j. basis_coordinates (O,P) h n w
                        (ring_mul P (w i) (w j)) 0) = ring_0 O)`,
  INTRO_TAC "!O P h n w kq u; dom hom fb nz div fof" THEN
  ABBREV_TAC
   `gm = \i j. basis_coordinates (O,P) (h:A->B) n w
                 (ring_mul P (w i) (w j)) 0` THEN
  USE_THEN "fb" (ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  USE_THEN "fof" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions])
  THEN
  SUBGOAL_THEN
   `ring_homomorphism (O,kq) (u:A->C) /\
    (!a. a IN ring_carrier O ==> u a IN ring_carrier kq) /\
    u (ring_0 O) = ring_0 kq`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n ==> (gm:num->num->A) i j IN ring_carrier O`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "gm" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN MLDP_ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`O:A ring`; `kq:C ring`; `u:A->C`; `{i:num | i < n}`;
                 `gm:num->num->A`] RING_DET_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `?c:num->C.
        (!j. j < n ==> c j IN ring_carrier kq) /\
        (?j. j < n /\ ~(c j = ring_0 kq)) /\
        (!i. i < n
             ==> ring_sum kq {i | i < n}
                   (\j. ring_mul kq ((u:A->C) ((gm:num->num->A) i j)) (c j)) =
                 ring_0 kq)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`kq:C ring`; `{i:num | i < n}`;
                   `\i j. (u:A->C) ((gm:num->num->A) i j)`]
      RING_DET_EQ_0_COLUMNS) THEN
    MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ck:num->C` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC)
                    (LABEL_TAC "rel")))) THEN
  MP_TAC(ISPECL [`O:A ring`; `kq:C ring`; `u:A->C`; `ck:num->C`;
                 `{i:num | i < n}`] FRACTION_FIELD_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->A` (LABEL_TAC "vv")) THEN
  SUBGOAL_THEN `!i. i < n ==> (v:num->A) i IN ring_carrier O` ASSUME_TAC
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_sum O {j | j < n}
              (\j. ring_mul O ((gm:num->num->A) i j) (v j)) = ring_0 O`
  (LABEL_TAC "kern") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`O:A ring`; `kq:C ring`; `u:A->C`;
      `ring_sum O {j | j < n}
         (\j. ring_mul O ((gm:num->num->A) i j) (v j))`]
     RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`\j:num. ring_mul O ((gm:num->num->A) i j) (v j)`; `{j:num | j < n}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism (O,kq) (u:A->C)`))) THEN
    MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum kq {j | j < n}
        (\j. ring_mul kq ((u:A->C) d)
               (ring_mul kq (u ((gm:num->num->A) i j)) (ck j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(gm:num->num->A) i j`; `(v:num->A) j`]
       (MATCH_MP RING_HOMOMORPHISM_MUL
         (ASSUME `ring_homomorphism (O,kq) (u:A->C)`))) THEN
      ANTS_TAC THENL [MLDP_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "vv" (MP_TAC o C MATCH_MP (ASSUME `j:num < n`)) THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC MLDP_MUL_LCOMM THEN MLDP_ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`kq:C ring`;
        `\j:num. ring_mul kq ((u:A->C) ((gm:num->num->A) i j)) (ck j)`;
        `(u:A->C) d`; `{j:num | j < n}`] RING_SUM_LMUL) THEN
      MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "rel" (SUBST1_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN MLDP_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v:num->A) j0 = ring_0 O)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "vv" (MP_TAC o C MATCH_MP (ASSUME `j0:num < n`)) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    MLDP_ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum P {j | j < n} (\j. ring_mul P ((h:A->B) (v j)) (w j)) =
    ring_0 P`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLDP_FORM_NONDEGENERATE THEN
    MAP_EVERY EXISTS_TAC [`O:A ring`; `h:A->B`; `n:num`; `w:num->B`] THEN
    ASM_REWRITE_TAC[RING_SUM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`O:A ring`; `P:B ring`; `h:A->B`; `n:num`; `w:num->B`;
      `(w:num->B) i`; `v:num->A`; `w:num->B`; `0`] MLDP_COORD_MUL_SUM) THEN
    ANTS_TAC THENL [MLDP_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "kern" (SUBST1_TAC o SYM o C MATCH_MP (ASSUME `i:num < n`)) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXPAND_TAC "gm" THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN MLDP_ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN MLDP_ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  UNDISCH_TAC `~((v:num->A) j0 = ring_0 O)` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `O:A ring`; `P:B ring`; `n:num`; `w:num->B`;
                 `v:num->A`] FREE_BASIS_INDEPENDENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MLDP_FORM_DET_NONZERO = prove
 (`!(O:A ring) (P:B ring) (h:A->B) n w.
        integral_domain P /\ ring_homomorphism (O,P) h /\
        free_basis (O,P) h n w /\ ~(n = 0) /\
        (!x. x IN ring_carrier P /\ ~(x = ring_0 P)
             ==> ?y c. y IN ring_carrier P /\ c IN ring_carrier O /\
                       ~(c = ring_0 O) /\ ring_mul P x y = h c)
        ==> ~(ring_det O {i | i < n}
               (\i j. basis_coordinates (O,P) h n w
                        (ring_mul P (w i) (w j)) 0) = ring_0 O)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`O:A ring`; `P:B ring`; `h:A->B`; `n:num`; `w:num->B`;
    `fraction_ring (O:A ring)`;
    `ring_fractionate (O:A ring) {a | ring_regular O a}`]
   MLDP_FORM_DET_NONZERO_AUX) THEN
  ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MONOMORPHIC_PREIMAGE THEN
  MAP_EVERY EXISTS_TAC [`P:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FREE_BASIS_MONOMORPHISM THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `w:num->B`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The dual basis, up to the factor d = the Gram determinant: elements c k   *)
(* of P with lambda(w j * c k) = d if j = k and 0 otherwise (cofactors).     *)
(* ------------------------------------------------------------------------- *)

let MLDP_DUAL_BASIS = prove
 (`!(O:A ring) (P:B ring) (h:A->B) n w.
        integral_domain P /\ ring_homomorphism (O,P) h /\
        free_basis (O,P) h n w /\ ~(n = 0) /\
        (!x. x IN ring_carrier P /\ ~(x = ring_0 P)
             ==> ?y c. y IN ring_carrier P /\ c IN ring_carrier O /\
                       ~(c = ring_0 O) /\ ring_mul P x y = h c)
        ==> ?d c. d IN ring_carrier O /\ ~(d = ring_0 O) /\
                  (!k. k < n ==> c k IN ring_carrier P) /\
                  (!j k. j < n /\ k < n
                         ==> basis_coordinates (O,P) h n w
                               (ring_mul P (w j) (c k)) 0 =
                             if j = k then d else ring_0 O)`,
  INTRO_TAC "!O P h n w; dom hom fb nz div" THEN
  MP_TAC(ISPECL [`O:A ring`; `P:B ring`; `h:A->B`; `n:num`; `w:num->B`]
    MLDP_FORM_DET_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `gm = \i j. basis_coordinates (O,P) (h:A->B) n w
                 (ring_mul P (w i) (w j)) 0` THEN
  DISCH_TAC THEN
  EXISTS_TAC `ring_det O {i | i < n} (gm:num->num->A)` THEN
  EXISTS_TAC
   `\k. ring_sum P {l | l < n}
          (\l. ring_mul P
                 ((h:A->B) (ring_cofactor O {i | i < n}
                              (gm:num->num->A) k l)) (w l))` THEN
  ASM_REWRITE_TAC[RING_DET; RING_SUM] THEN
  USE_THEN "fb" (ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n ==> (gm:num->num->A) i j IN ring_carrier O`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "gm" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN MLDP_ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`O:A ring`; `P:B ring`; `h:A->B`; `n:num`; `w:num->B`; `(w:num->B) j`;
    `\l:num. ring_cofactor O {i | i < n} (gm:num->num->A) k l`;
    `w:num->B`; `0`] MLDP_COORD_MUL_SUM) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [MLDP_ASM_SIMP_TAC[RING_COFACTOR]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`O:A ring`; `{i:num | i < n}`; `gm:num->num->A`;
                 `j:num`; `k:num`] RING_DET_ADJUGATE_ROWS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN EXPAND_TAC "gm" THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN
  REWRITE_TAC[RING_COFACTOR] THEN
  MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN MLDP_ASM_SIMP_TAC[RING_MUL]);;

let MLDP_DUAL_COORD = prove
 (`!(O:A ring) (P:B ring) (h:A->B) n w d c v l.
        ring_homomorphism (O,P) h /\ free_basis (O,P) h n w /\
        d IN ring_carrier O /\
        (!k. k < n ==> c k IN ring_carrier P) /\
        (!j k. j < n /\ k < n
               ==> basis_coordinates (O,P) h n w
                     (ring_mul P (w j) (c k)) 0 =
                   if j = k then d else ring_0 O) /\
        (!i. i < n ==> v i IN ring_carrier O) /\ l < n
        ==> basis_coordinates (O,P) h n w
              (ring_mul P (w l)
                 (ring_sum P {i | i < n} (\i. ring_mul P (h (v i)) (c i))))
              0 =
            ring_mul O (v l) d`,
  INTRO_TAC "!O P h n w d c v l; hom fb din cin dual vin ln" THEN
  USE_THEN "fb" (ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`O:A ring`; `P:B ring`; `h:A->B`; `n:num`; `w:num->B`; `(w:num->B) l`;
    `v:num->A`; `c:num->B`; `0`] MLDP_COORD_MUL_SUM) THEN
  ANTS_TAC THENL [MLDP_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum O {i | i < n}
      (\i. if i = l then ring_mul O ((v:num->A) l) d else ring_0 O)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "dual" (fun th -> MLDP_ASM_SIMP_TAC[th]) THEN
    ASM_CASES_TAC `i:num = l` THENL
     [ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~(l:num = i)` (fun th -> ASM_REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN MLDP_ASM_SIMP_TAC[]];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    MLDP_ASM_SIMP_TAC[RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The common eigenvector. For a free basis w of an integral domain P over O *)
(* (every nonzero element of P dividing a nonzero scalar) there are c k in P *)
(* with M(x) c = x c for the matrix M(x) of multiplication by x (mul_matrix: *)
(* x * w i = sum_j M(x) j i * w j), and the c k are independent over O.      *)
(* ------------------------------------------------------------------------- *)

let MLDP_FREE_BASIS_DUAL_EIGENVECTOR = prove
 (`!(O:A ring) (P:B ring) (h:A->B) n w.
        integral_domain P /\ ring_homomorphism (O,P) h /\
        free_basis (O,P) h n w /\ ~(n = 0) /\
        (!x. x IN ring_carrier P /\ ~(x = ring_0 P)
             ==> ?y c. y IN ring_carrier P /\ c IN ring_carrier O /\
                       ~(c = ring_0 O) /\ ring_mul P x y = h c)
        ==> ?c. (!k. k < n ==> c k IN ring_carrier P) /\
                (!x j. x IN ring_carrier P /\ j < n
                       ==> ring_sum P {i | i < n}
                             (\i. ring_mul P
                                    (h (mul_matrix (O,P) h n w x j i))
                                    (c i)) =
                           ring_mul P x (c j)) /\
                (!v. (!i. i < n ==> v i IN ring_carrier O) /\
                     ring_sum P {i | i < n}
                       (\i. ring_mul P (h (v i)) (c i)) = ring_0 P
                     ==> !i. i < n ==> v i = ring_0 O)`,
  INTRO_TAC "!O P h n w; dom hom fb nz div" THEN
  MP_TAC(ISPECL [`O:A ring`; `P:B ring`; `h:A->B`; `n:num`; `w:num->B`]
    MLDP_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `c:num->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dual")))))) THEN
  EXISTS_TAC `c:num->B` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "fb" (ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN `integral_domain (O:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MONOMORPHIC_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC [`P:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FREE_BASIS_MONOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `w:num->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v l. (!i. i < n ==> v i IN ring_carrier O) /\ l < n
          ==> basis_coordinates (O,P) (h:A->B) n w
               (ring_mul P (w l)
                 (ring_sum P {i | i < n}
                    (\i. ring_mul P (h (v i)) (c i)))) 0 =
              ring_mul O (v l) d`
  (LABEL_TAC "dc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLDP_DUAL_COORD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MLDP_FORM_SEPARATES THEN
    MAP_EVERY EXISTS_TAC
     [`O:A ring`; `P:B ring`; `h:A->B`; `n:num`; `w:num->B`] THEN
    MLDP_ASM_SIMP_TAC[RING_SUM; RING_MUL] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i k. i < n /\ k < n
            ==> mul_matrix (O,P) (h:A->B) n w x i k IN ring_carrier O`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MUL_MATRIX_IN_CARRIER THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "dc" (MP_TAC o SPECL
     [`\i:num. mul_matrix (O,P) (h:A->B) n w x j i`; `l:num`]) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [MLDP_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_mul P ((w:num->B) l) (ring_mul P x (c (j:num))) =
      ring_mul P (c j)
       (ring_sum P {i | i < n}
          (\i. ring_mul P ((h:A->B) (mul_matrix (O,P) h n w x i l)) (w i)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `O:A ring`; `P:B ring`; `n:num`; `w:num->B`;
                     `x:B`; `l:num`] MUL_MATRIX_EXPAND) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!r (a:B) x y.
          a IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
          ==> ring_mul r a (ring_mul r x y) = ring_mul r y (ring_mul r x a)`)
      THEN MLDP_ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`O:A ring`; `P:B ring`; `h:A->B`; `n:num`; `w:num->B`; `(c:num->B) j`;
      `\i:num. mul_matrix (O,P) (h:A->B) n w x i l`; `w:num->B`; `0`]
     MLDP_COORD_MUL_SUM) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [MLDP_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_sum O {i | i < n}
        (\i. if i = j
             then ring_mul O (mul_matrix (O,P) (h:A->B) n w x j l) d
             else ring_0 O)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul P ((c:num->B) j) (w (i:num)) = ring_mul P (w i) (c j)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN MLDP_ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "dual" (fun th -> MLDP_ASM_SIMP_TAC[th]) THEN
      ASM_CASES_TAC `i:num = j` THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
        MLDP_ASM_SIMP_TAC[]];
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
      MLDP_ASM_SIMP_TAC[RING_MUL]];
    X_GEN_TAC `v:num->A` THEN STRIP_TAC THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "dc" (fun th -> MP_TAC(MATCH_MP th (CONJ
     (ASSUME `!i. i < n ==> (v:num->A) i IN ring_carrier O`)
     (ASSUME `l:num < n`)))) THEN
    ASM_REWRITE_TAC[] THEN MLDP_ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    MP_TAC(ISPECL [`h:A->B`; `O:A ring`; `P:B ring`; `n:num`; `w:num->B`;
                   `0`] BASIS_COORDINATES_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    MLDP_ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two hypotheses at a point: for an injective, unit-reflecting          *)
(* homomorphism h of a discrete valuation ring O into a discrete valuation   *)
(* ring P every nonzero element of P divides a nonzero scalar (a power of a  *)
(* nonzero non-unit of O); a finite torsion-free algebra over a principal    *)
(* ideal domain that is an integral domain has a free basis, not empty.      *)
(* ------------------------------------------------------------------------- *)

let MLDP_DVR_DIVIDES_SCALAR = prove
 (`!(O:A ring) (P:B ring) (h:A->B).
        DVR O /\ DVR P /\ ring_homomorphism (O,P) h /\
        (!c. c IN ring_carrier O /\ h c = ring_0 P ==> c = ring_0 O) /\
        (!c. c IN ring_carrier O /\ ring_unit P (h c) ==> ring_unit O c)
        ==> !x. x IN ring_carrier P /\ ~(x = ring_0 P)
                ==> ?y c. y IN ring_carrier P /\ c IN ring_carrier O /\
                          ~(c = ring_0 O) /\ ring_mul P x y = h c`,
  INTRO_TAC "!O P h; dvo dvp hom inj refl" THEN
  SUBGOAL_THEN
   `integral_domain (O:A ring) /\ ~field O /\
    integral_domain (P:B ring) /\ local_ring P`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "dvo" MP_TAC THEN USE_THEN "dvp" MP_TAC THEN
    REWRITE_TAC[DVR] THEN MESON_TAC[PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c0:A. c0 IN ring_carrier O /\ ~(c0 = ring_0 O) /\ ~ring_unit O c0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~field (O:A ring)` THEN
    REWRITE_TAC[FIELD_EQ_ALL_UNITS] THEN
    UNDISCH_TAC `integral_domain (O:A ring)` THEN
    REWRITE_TAC[integral_domain] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:B->bool` o MATCH_MP (MESON[local_ring]
   `local_ring (r:B ring) ==> ?j. maximal_ideal r j`)) THEN
  SUBGOAL_THEN `(h:A->B) c0 IN (m:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:B ring`; `m:B->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`P:B ring`; `m:B->bool`; `ideal_generated P {x:B}`]
    DVR_IDEAL_MAXIMAL_POW) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ANTS_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
     `s = {a} ==> !y:B. y IN s ==> y = a`)) THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  MP_TAC(ISPECL [`P:B ring`; `m:B->bool`; `(h:A->B) c0`; `e:num`]
    RING_POW_IN_IDEAL_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN `ideal_generated P {x:B} = ideal_pow P m e`
   (SUBST1_TAC o SYM) THEN
  MLDP_ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)
  THEN
  MAP_EVERY EXISTS_TAC [`y:B`; `ring_pow O (c0:A) e`] THEN
  MLDP_ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN
  FIRST_ASSUM(fun th ->
    MLDP_ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]));;

let MLDP_FINITE_ALGEBRA_FREE_BASIS = prove
 (`!(O:A ring) (P:B ring) (h:A->B).
        PID O /\ integral_domain P /\ finite_algebra (O,P) h /\
        (!c. c IN ring_carrier O /\ h c = ring_0 P ==> c = ring_0 O)
        ==> ?n w. free_basis (O,P) h n w /\ ~(n = 0)`,
  INTRO_TAC "!O P h; pid dom fin inj" THEN
  USE_THEN "fin" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [finite_algebra]) THEN
  USE_THEN "pid" (ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier O /\ x IN ring_carrier P /\
          ring_mul P ((h:A->B) c) x = ring_0 P
          ==> c = ring_0 O \/ x = ring_0 P`
  (LABEL_TAC "tf") THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_torsion (O:A ring) (algebra_module (O,P) (h:A->B)) =
    {group_id (FST (algebra_module (O,P) h))}`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_module; module_torsion; FST; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
      REMOVE_THEN "tf" (MP_TAC o SPECL [`a:A`; `x:B`]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
      EXISTS_TAC `ring_1 (O:A ring)` THEN REWRITE_TAC[RING_1] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `integral_domain (O:A ring)` THEN
        SIMP_TAC[integral_domain];
        MATCH_MP_TAC RING_MUL_RZERO THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `O:A ring` THEN ASM_REWRITE_TAC[RING_1]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:A ring`; `FST(algebra_module (O,P) (h:A->B))`;
                 `SND(algebra_module (O,P) (h:A->B))`]
    PID_TORSION_FREE_FREE) THEN
  ASM_REWRITE_TAC[PAIR] THEN MLDP_ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`O:A ring`; `P:B ring`; `h:A->B`; `b:B->bool`]
    FREE_BASIS_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w:num->B`) THEN
  MAP_EVERY EXISTS_TAC [`CARD (b:B->bool)`; `w:num->B`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 P:B` o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [free_basis]) THEN
  ASM_REWRITE_TAC[RING_1; LT; EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
  UNDISCH_TAC `integral_domain (P:B ring)` THEN
  REWRITE_TAC[integral_domain] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* Section B. Finitely many points chi j : R -> pa j of an O-algebra R,      *)
(* jointly injective, with a conductor a0 (every tuple a0 * y is the tuple   *)
(* of the images of one element of R): the elements supported at one point, *)
(* and the extraction of the component of an O-linear functional at a point. *)
(* ========================================================================= *)

let MLDP_POINTS_COMPONENT = prove
 (`!(O:A ring) (R:X ring) n (pa:num->P ring) (ha:num->A->P)
    (chi:num->X->P) a0 i te.
        (!j. j < n ==> ring_homomorphism (O,pa j) (ha j)) /\
        a0 IN ring_carrier O /\
        (!y. (!j. j < n ==> y j IN ring_carrier (pa j))
             ==> ?x. x IN ring_carrier R /\
                     !j. j < n
                         ==> chi j x = ring_mul (pa j) (ha j a0) (y j)) /\
        i < n /\ te IN ring_carrier (pa i)
        ==> ?x. x IN ring_carrier R /\
                chi i x = ring_mul (pa i) (ha i a0) te /\
                !j. j < n /\ ~(j = i) ==> chi j x = ring_0 (pa j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cond") STRIP_ASSUME_TAC))) THEN
  USE_THEN "cond" (MP_TAC o SPEC
   `\j:num. if j = i then (te:P) else ring_0 (pa j)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:X` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "val")) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "val" (MP_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    USE_THEN "val" (MP_TAC o C MATCH_MP (ASSUME `j:num < n`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_RZERO THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `O:A ring` THEN
    MLDP_ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An O-linear functional ev on R (additive, ev (hR a * x) = a * ev x, with  *)
(* values in O) commutes with finite O-combinations.                         *)
(* ------------------------------------------------------------------------- *)

let MLDP_FUNCTIONAL_SUM = prove
 (`!(O:A ring) (R:X ring) (hR:A->X) (ev:X->A) (k:K->bool) c t.
        ring_homomorphism (O,R) hR /\
        (!x. x IN ring_carrier R ==> ev x IN ring_carrier O) /\
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R
               ==> ev (ring_add R x y) = ring_add O (ev x) (ev y)) /\
        (!a x. a IN ring_carrier O /\ x IN ring_carrier R
               ==> ev (ring_mul R (hR a) x) = ring_mul O a (ev x)) /\
        FINITE k /\
        (!i. i IN k ==> c i IN ring_carrier O /\ t i IN ring_carrier R)
        ==> ev (ring_sum R k (\i. ring_mul R (hR (c i)) (t i))) =
            ring_sum O k (\i. ring_mul O (c i) (ev (t i)))`,
  REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!a. a IN ring_carrier O ==> (hR:A->X) a IN ring_carrier R`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(ev:X->A) (ring_0 R) = ring_0 O` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `ring_0 R:X` o
      C MATCH_MP (ISPEC `O:A ring` RING_0) o SPEC `ring_0 O:A`) THEN
    SIMP_TAC[RING_0; RING_MUL_RZERO; RING_MUL_LZERO;
     ASSUME `!a. a IN ring_carrier O ==> (hR:A->X) a IN ring_carrier R`;
     ASSUME `!x. x IN ring_carrier R ==> (ev:X->A) x IN ring_carrier O`];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  MLDP_ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`c:K->A`; `t:K->X`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  MLDP_ASM_SIMP_TAC[RING_MUL; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Jointly injective points: equal images at all points give equal elements. *)
(* ------------------------------------------------------------------------- *)

let MLDP_POINTS_EQ = prove
 (`!(R:X ring) n (pa:num->P ring) (chi:num->X->P) x y.
        (!j. j < n ==> ring_homomorphism (R,pa j) (chi j)) /\
        (!z. z IN ring_carrier R /\ (!j. j < n ==> chi j z = ring_0 (pa j))
             ==> z = ring_0 R) /\
        x IN ring_carrier R /\ y IN ring_carrier R /\
        (!j. j < n ==> chi j x = chi j y)
        ==> x = y`,
  INTRO_TAC "!R n pa chi x y; hom inj xin yin eq" THEN
  MP_TAC(ISPECL [`R:X ring`; `x:X`; `y:X`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "inj" MATCH_MP_TAC THEN MLDP_ASM_SIMP_TAC[RING_SUB] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "hom" (ASSUME_TAC o C MATCH_MP (ASSUME `j:num < n`)) THEN
  FIRST_ASSUM(fun th ->
    MLDP_ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  USE_THEN "eq" (SUBST1_TAC o C MATCH_MP (ASSUME `j:num < n`)) THEN
  MATCH_MP_TAC RING_SUB_REFL THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `R:X ring` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Elements supported at the point i. Let te k be elements of R with         *)
(* chi i (te k) = a0 * w k and chi j (te k) = 0 for j <> i. An element x of  *)
(* R with chi i x = a0 * sum_k v k * w k and chi j x = 0 for j <> i is the   *)
(* combination sum_k v k * te k.                                             *)
(* ------------------------------------------------------------------------- *)

let MLDP_POINTS_COMBINATION = prove
 (`!(O:A ring) (R:X ring) (hR:A->X) n (pa:num->P ring) ha chi a0 i m w te
    v x.
        ring_homomorphism (O,R) hR /\
        (!j. j < n
             ==> ring_homomorphism (O,pa j) (ha j) /\
                 ring_homomorphism (R,pa j) (chi j) /\
                 (!c. c IN ring_carrier O ==> chi j (hR c) = ha j c)) /\
        (!z. z IN ring_carrier R /\ (!j. j < n ==> chi j z = ring_0 (pa j))
             ==> z = ring_0 R) /\
        a0 IN ring_carrier O /\ i < n /\
        (!k. k < m
             ==> w k IN ring_carrier (pa i) /\ te k IN ring_carrier R /\
                 chi i (te k) = ring_mul (pa i) (ha i a0) (w k) /\
                 (!j. j < n /\ ~(j = i) ==> chi j (te k) = ring_0 (pa j))) /\
        (!k. k < m ==> v k IN ring_carrier O) /\
        x IN ring_carrier R /\
        chi i x =
        ring_mul (pa i) (ha i a0)
          (ring_sum (pa i) {k | k < m}
             (\k. ring_mul (pa i) (ha i (v k)) (w k))) /\
        (!j. j < n /\ ~(j = i) ==> chi j x = ring_0 (pa j))
        ==> x = ring_sum R {k | k < m} (\k. ring_mul R (hR (v k)) (te k))`,
  INTRO_TAC "!O R hR n pa ha chi a0 i m w te v x; \
             hom pts inj a0in iln tek vin xin xi xj" THEN
  SUBGOAL_THEN
   `!k. k < m ==> (hR:A->X) (v k) IN ring_carrier R /\
                  (te:num->X) k IN ring_carrier R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC MLDP_POINTS_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`R:X ring`; `n:num`; `pa:num->P ring`; `chi:num->X->P`] THEN
  MLDP_ASM_SIMP_TAC[RING_SUM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "pts" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `j:num < n`)) THEN
  MP_TAC(ISPECL
   [`\k:num. ring_mul R ((hR:A->X) (v k)) (te k)`; `{k:num | k < m}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
     `ring_homomorphism (R,(pa:num->P ring) j) ((chi:num->X->P) j)`))) THEN
  MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN
   `!k. k < m
        ==> (chi:num->X->P) j (ring_mul R ((hR:A->X) (v k)) (te k)) =
            ring_mul (pa j) (ha j (v k)) (chi j (te k))`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(hR:A->X) (v (k:num))`; `(te:num->X) k`]
     (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
       `ring_homomorphism (R,(pa:num->P ring) j) ((chi:num->X->P) j)`)))
    THEN MLDP_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `j:num = i` THENL
   [UNDISCH_THEN `j:num = i` SUBST_ALL_TAC THEN
    USE_THEN "xi" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`(pa:num->P ring) i`;
      `\k:num. ring_mul (pa i) ((ha:num->A->P) i (v k)) ((w:num->P) k)`;
      `(ha:num->A->P) i a0`; `{k:num | k < m}`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN MLDP_ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MLDP_MUL_LCOMM THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    USE_THEN "xj" (fun th -> MLDP_ASM_SIMP_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MLDP_ASM_SIMP_TAC[] THEN
    USE_THEN "tek" (MP_TAC o C MATCH_MP (ASSUME `k:num < m`)) THEN
    DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
    THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* THE EXTRACTION AT A POINT. At a point i whose ring pa i is a discrete     *)
(* valuation ring, finite over O (ha i injective and unit-reflecting), there *)
(* are a free basis w of pa i over O, elements te k of R supported at i with *)
(* chi i (te k) = a0 * w k, and c k in pa i, such that for every O-linear    *)
(* functional ev on R the element                                            *)
(*        ext ev = sum_k c k * ha i (ev (te k))       of pa i                *)
(* is semilinear: ext (ev (r * -)) = chi i r * ext ev; and ext ev = 0 only   *)
(* if ev vanishes on every element of R supported at i.                      *)
(* (For a module G over R, an element x of G and an O-linear functional f on *)
(* G take ev t = f (t x): MLDP_MODULE_FUNCTIONAL.)                           *)
(* ------------------------------------------------------------------------- *)

let MLDP_POINT_EXTRACTION = prove
 (`!(O:A ring) (R:X ring) (hR:A->X) n (pa:num->P ring) ha chi a0 i.
        DVR O /\ ring_homomorphism (O,R) hR /\
        (!j. j < n
             ==> ring_homomorphism (O,pa j) (ha j) /\
                 ring_homomorphism (R,pa j) (chi j) /\
                 (!c. c IN ring_carrier O ==> chi j (hR c) = ha j c)) /\
        (!z. z IN ring_carrier R /\ (!j. j < n ==> chi j z = ring_0 (pa j))
             ==> z = ring_0 R) /\
        a0 IN ring_carrier O /\ ~(a0 = ring_0 O) /\
        (!y. (!j. j < n ==> y j IN ring_carrier (pa j))
             ==> ?x. x IN ring_carrier R /\
                     !j. j < n
                         ==> chi j x = ring_mul (pa j) (ha j a0) (y j)) /\
        i < n /\ DVR (pa i) /\ finite_algebra (O,pa i) (ha i) /\
        (!c. c IN ring_carrier O /\ ha i c = ring_0 (pa i)
             ==> c = ring_0 O) /\
        (!c. c IN ring_carrier O /\ ring_unit (pa i) (ha i c)
             ==> ring_unit O c)
        ==> ?m w te c.
              free_basis (O,pa i) (ha i) m w /\ ~(m = 0) /\
              (!k. k < m
                   ==> te k IN ring_carrier R /\
                       c k IN ring_carrier (pa i) /\
                       chi i (te k) = ring_mul (pa i) (ha i a0) (w k) /\
                       (!j. j < n /\ ~(j = i)
                            ==> chi j (te k) = ring_0 (pa j))) /\
              (!ev r.
                   (!x. x IN ring_carrier R ==> ev x IN ring_carrier O) /\
                   (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                          ==> ev (ring_add R x y) =
                              ring_add O (ev x) (ev y)) /\
                   (!a x. a IN ring_carrier O /\ x IN ring_carrier R
                          ==> ev (ring_mul R (hR a) x) =
                              ring_mul O a (ev x)) /\
                   r IN ring_carrier R
                   ==> ring_sum (pa i) {k | k < m}
                         (\k. ring_mul (pa i) (c k)
                                (ha i (ev (ring_mul R r (te k))))) =
                       ring_mul (pa i) (chi i r)
                         (ring_sum (pa i) {k | k < m}
                            (\k. ring_mul (pa i) (c k)
                                   (ha i (ev (te k)))))) /\
              (!ev r.
                   (!x. x IN ring_carrier R ==> ev x IN ring_carrier O) /\
                   (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                          ==> ev (ring_add R x y) =
                              ring_add O (ev x) (ev y)) /\
                   (!a x. a IN ring_carrier O /\ x IN ring_carrier R
                          ==> ev (ring_mul R (hR a) x) =
                              ring_mul O a (ev x)) /\
                   ring_sum (pa i) {k | k < m}
                     (\k. ring_mul (pa i) (c k) (ha i (ev (te k)))) =
                   ring_0 (pa i) /\
                   r IN ring_carrier R /\
                   (!j. j < n /\ ~(j = i) ==> chi j r = ring_0 (pa j))
                   ==> ev r = ring_0 O)`,
  INTRO_TAC "!O R hR n pa ha chi a0 i; \
             dvo hom pts inj a0in a0nz cond iln dvi fin inji refl" THEN
  USE_THEN "pts" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
  SUBGOAL_THEN
   `PID (O:A ring) /\ integral_domain O /\
    integral_domain ((pa:num->P ring) i)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "dvo" MP_TAC THEN USE_THEN "dvi" MP_TAC THEN
    REWRITE_TAC[DVR] THEN MESON_TAC[PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:A ring`; `(pa:num->P ring) i`; `(ha:num->A->P) i`]
    MLDP_FINITE_ALGEBRA_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `w:num->P`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`O:A ring`; `(pa:num->P ring) i`; `(ha:num->A->P) i`]
    MLDP_DVR_DIVIDES_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "div") THEN
  MP_TAC(ISPECL [`O:A ring`; `(pa:num->P ring) i`; `(ha:num->A->P) i`;
                 `m:num`; `w:num->P`] MLDP_FREE_BASIS_DUAL_EIGENVECTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->P` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "eig") (LABEL_TAC "ind")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier O ==> (hR:A->X) a IN ring_carrier R) /\
    (!a. a IN ring_carrier O
         ==> (ha:num->A->P) i a IN ring_carrier (pa i)) /\
    (!x. x IN ring_carrier R
         ==> (chi:num->X->P) i x IN ring_carrier (pa i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?te. !k. k < m
             ==> te k IN ring_carrier R /\
                 (chi:num->X->P) i (te k) =
                 ring_mul (pa i) (ha i (a0:A)) (w k) /\
                 (!j. j < n /\ ~(j = i) ==> chi j (te k) = ring_0 (pa j))`
  (X_CHOOSE_THEN `te:num->X` (LABEL_TAC "tek")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLDP_POINTS_COMPONENT THEN
    EXISTS_TAC `O:A ring` THEN MLDP_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k < m ==> (te:num->X) k IN ring_carrier R` ASSUME_TAC
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v x. (!k. k < m ==> v k IN ring_carrier O) /\
          x IN ring_carrier R /\
          (chi:num->X->P) i x =
          ring_mul (pa i) (ha i a0)
            (ring_sum (pa i) {k | k < m}
               (\k. ring_mul (pa i) (ha i (v k)) (w k))) /\
          (!j. j < n /\ ~(j = i) ==> chi j x = ring_0 (pa j))
          ==> x = ring_sum R {k | k < m}
                    (\k. ring_mul R ((hR:A->X) (v k)) (te k))`
  (LABEL_TAC "comb") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLDP_POINTS_COMBINATION THEN
    MAP_EVERY EXISTS_TAC
     [`O:A ring`; `n:num`; `pa:num->P ring`; `ha:num->A->P`;
      `chi:num->X->P`; `a0:A`; `i:num`; `w:num->P`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "tek" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `k:num < m`)) THEN
    MLDP_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `w:num->P`; `te:num->X`; `c:num->P`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "tek" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `k:num < m`)) THEN
    MLDP_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`ev:X->A`; `r:X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l1") (CONJUNCTS_THEN2
     (LABEL_TAC "l2") (CONJUNCTS_THEN2 (LABEL_TAC "l3") ASSUME_TAC))) THEN
    SUBGOAL_THEN `(chi:num->X->P) i r IN ring_carrier (pa i)` ASSUME_TAC
    THENL [MLDP_ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `th = (chi:num->X->P) i r` THEN
    ABBREV_TAC
     `mm = mul_matrix (O,(pa:num->P ring) i) ((ha:num->A->P) i) m w th`
    THEN
    SUBGOAL_THEN
     `(!j k. k < m ==> (mm:num->num->A) j k IN ring_carrier O) /\
      (!k. k < m ==> (ev:X->A) ((te:num->X) k) IN ring_carrier O) /\
      (!k. k < m
           ==> (ha:num->A->P) i ((ev:X->A) ((te:num->X) k)) IN
               ring_carrier (pa i))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
      REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN EXPAND_TAC "mm" THEN
        MATCH_MP_TAC MUL_MATRIX_IN_CARRIER THEN ASM_REWRITE_TAC[];
        MLDP_ASM_SIMP_TAC[];
        MLDP_ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j k. k < m
            ==> (ha:num->A->P) i ((mm:num->num->A) j k) IN
                ring_carrier (pa i)`
    ASSUME_TAC THENL [MLDP_ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k < m
          ==> (ha:num->A->P) i ((ev:X->A) (ring_mul R r (te k))) =
              ring_sum (pa i) {j | j < m}
                (\j. ring_mul (pa i) (ha i ((mm:num->num->A) j k))
                                     (ha i (ev (te j))))`
    (LABEL_TAC "exp") THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul R r ((te:num->X) k) =
        ring_sum R {j | j < m}
          (\j. ring_mul R ((hR:A->X) ((mm:num->num->A) j k)) (te j))`
      SUBST1_TAC THENL
       [USE_THEN "comb" (MP_TAC o SPECL
         [`\j:num. (mm:num->num->A) j k`;
          `ring_mul R r ((te:num->X) k)`]) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "tek" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `k:num < m`)) THEN
        REPEAT CONJ_TAC THENL
         [MLDP_ASM_SIMP_TAC[];
          MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`r:X`; `(te:num->X) k`]
           (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
             `ring_homomorphism (R,(pa:num->P ring) i)
                                ((chi:num->X->P) i)`))) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          MP_TAC(ISPECL
           [`(ha:num->A->P) i`; `O:A ring`; `(pa:num->P ring) i`; `m:num`;
            `w:num->P`; `th:P`; `k:num`] MUL_MATRIX_EXPAND) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC MLDP_MUL_LCOMM THEN MLDP_ASM_SIMP_TAC[];
          X_GEN_TAC `j:num` THEN STRIP_TAC THEN
          USE_THEN "pts" (STRIP_ASSUME_TAC o C MATCH_MP
            (ASSUME `j:num < n`)) THEN
          MP_TAC(ISPECL [`r:X`; `(te:num->X) k`]
           (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
             `ring_homomorphism (R,(pa:num->P ring) j)
                                ((chi:num->X->P) j)`))) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `(te:num->X) k`)) (concl th))) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC RING_MUL_RZERO THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `R:X ring` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`O:A ring`; `R:X ring`; `hR:A->X`; `ev:X->A`; `{j:num | j < m}`;
        `\j:num. (mm:num->num->A) j k`; `te:num->X`]
       MLDP_FUNCTIONAL_SUM) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`\j:num. ring_mul O ((mm:num->num->A) j k) ((ev:X->A) (te j))`;
        `{j:num | j < m}`]
       (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
         `ring_homomorphism (O,(pa:num->P ring) i) ((ha:num->A->P) i)`)))
      THEN
      MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
        `ring_homomorphism (O,(pa:num->P ring) i) ((ha:num->A->P) i)`))
      THEN MLDP_ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (pa i) {k | k < m}
        (\k. ring_sum (pa i) {j | j < m}
               (\j. ring_mul (pa i)
                      (ring_mul (pa i)
                         ((ha:num->A->P) i ((mm:num->num->A) j k)) (c k))
                      (ha i ((ev:X->A) (te j)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "exp" (SUBST1_TAC o C MATCH_MP (ASSUME `k:num < m`)) THEN
      MP_TAC(ISPECL
       [`(pa:num->P ring) i`;
        `\j:num. ring_mul (pa i) ((ha:num->A->P) i ((mm:num->num->A) j k))
                                 (ha i ((ev:X->A) (te j)))`;
        `(c:num->P) k`; `{j:num | j < m}`] RING_SUM_LMUL) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!r (c:P) a e.
          c IN ring_carrier r /\ a IN ring_carrier r /\ e IN ring_carrier r
          ==> ring_mul r c (ring_mul r a e) = ring_mul r (ring_mul r a c) e`)
      THEN MLDP_ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (pa i) {j | j < m}
        (\j. ring_sum (pa i) {k | k < m}
               (\k. ring_mul (pa i)
                      (ring_mul (pa i)
                         ((ha:num->A->P) i ((mm:num->num->A) j k)) (c k))
                      (ha i ((ev:X->A) (te j)))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`(pa:num->P ring) i`;
        `\(k:num) (j:num).
            ring_mul (pa i)
              (ring_mul (pa i)
                 ((ha:num->A->P) i ((mm:num->num->A) j k)) (c k))
              (ha i ((ev:X->A) (te j)))`;
        `{k:num | k < m}`; `{j:num | j < m}`] RING_SUM_SWAP) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (pa i) {j | j < m}
        (\j. ring_mul (pa i) th
               (ring_mul (pa i) ((c:num->P) j)
                                ((ha:num->A->P) i ((ev:X->A) (te j)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`(pa:num->P ring) i`;
        `\k:num. ring_mul (pa i)
                   ((ha:num->A->P) i ((mm:num->num->A) j k)) (c k)`;
        `(ha:num->A->P) i ((ev:X->A) (te (j:num)))`; `{k:num | k < m}`]
       RING_SUM_RMUL) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "eig" (fun eth -> MP_TAC(MATCH_MP eth (CONJ
       (ASSUME `(th:P) IN ring_carrier ((pa:num->P ring) i)`)
       (ASSUME `j:num < m`)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      MLDP_ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`(pa:num->P ring) i`;
        `\j:num. ring_mul (pa i) ((c:num->P) j)
                                 ((ha:num->A->P) i ((ev:X->A) (te j)))`;
        `th:P`; `{j:num | j < m}`] RING_SUM_LMUL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`ev:X->A`; `r:X`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l1") (CONJUNCTS_THEN2
   (LABEL_TAC "l2") (CONJUNCTS_THEN2 (LABEL_TAC "l3") (CONJUNCTS_THEN2
     (LABEL_TAC "ext0") (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rj"))))))
  THEN
  SUBGOAL_THEN `!k. k < m ==> (ev:X->A) ((te:num->X) k) IN ring_carrier O`
  ASSUME_TAC THENL [MLDP_ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. k < m ==> (ev:X->A) ((te:num->X) k) = ring_0 O`
  (LABEL_TAC "evz") THENL
   [USE_THEN "ind" (MP_TAC o SPEC `\k:num. (ev:X->A) ((te:num->X) k)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ext0" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN MLDP_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:num->X->P) i r IN ring_carrier (pa i)` ASSUME_TAC
  THENL [MLDP_ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `th = (chi:num->X->P) i r` THEN
  ABBREV_TAC
   `cr = basis_coordinates (O,(pa:num->P ring) i) ((ha:num->A->P) i) m w th`
  THEN
  SUBGOAL_THEN `!k. k < m ==> (cr:num->A) k IN ring_carrier O` ASSUME_TAC
  THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "cr" THEN
    MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "comb" (MP_TAC o SPECL
   [`cr:num->A`; `ring_mul R ((hR:A->X) a0) r`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_MUL THEN MLDP_ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`(hR:A->X) a0`; `r:X`]
       (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
         `ring_homomorphism (R,(pa:num->P ring) i) ((chi:num->X->P) i)`)))
      THEN
      ANTS_TAC THENL [MLDP_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`(ha:num->A->P) i`; `O:A ring`; `(pa:num->P ring) i`; `m:num`;
        `w:num->P`; `th:P`] BASIS_COORDINATES_EXPAND) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MLDP_ASM_SIMP_TAC[];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      USE_THEN "pts" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `j:num < n`)) THEN
      MP_TAC(ISPECL [`(hR:A->X) a0`; `r:X`]
       (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
         `ring_homomorphism (R,(pa:num->P ring) j) ((chi:num->X->P) j)`)))
      THEN
      ANTS_TAC THENL [MLDP_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "rj" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:X ring` THEN MLDP_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `ev:X->A`) THEN
  USE_THEN "l3" (fun lth -> REWRITE_TAC[MATCH_MP lth (CONJ
    (ASSUME `(a0:A) IN ring_carrier O`)
    (ASSUME `(r:X) IN ring_carrier R`))]) THEN
  MP_TAC(ISPECL
   [`O:A ring`; `R:X ring`; `hR:A->X`; `ev:X->A`; `{k:num | k < m}`;
    `cr:num->A`; `te:num->X`] MLDP_FUNCTIONAL_SUM) THEN
  ANTS_TAC THENL
   [MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sum O {k | k < m}
      (\k. ring_mul O ((cr:num->A) k) ((ev:X->A) ((te:num->X) k))) =
    ring_0 O`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    USE_THEN "evz" (SUBST1_TAC o C MATCH_MP (ASSUME `k:num < m`)) THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN MLDP_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ev:X->A) r IN ring_carrier O` ASSUME_TAC THENL
   [MLDP_ASM_SIMP_TAC[]; ALL_TAC] THEN
  MLDP_ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The points together: an O-linear functional on R that vanishes on every   *)
(* element supported at one point vanishes on a0 * R (a0 * x is the sum of   *)
(* its components, each supported at one point).                             *)
(* ------------------------------------------------------------------------- *)

let MLDP_POINTS_SUPPORT = prove
 (`!(O:A ring) (R:X ring) (hR:A->X) n (pa:num->P ring) ha chi a0 ev x.
        ring_homomorphism (O,R) hR /\
        (!j. j < n
             ==> ring_homomorphism (O,pa j) (ha j) /\
                 ring_homomorphism (R,pa j) (chi j) /\
                 (!c. c IN ring_carrier O ==> chi j (hR c) = ha j c)) /\
        (!z. z IN ring_carrier R /\ (!j. j < n ==> chi j z = ring_0 (pa j))
             ==> z = ring_0 R) /\
        a0 IN ring_carrier O /\
        (!y. (!j. j < n ==> y j IN ring_carrier (pa j))
             ==> ?x. x IN ring_carrier R /\
                     !j. j < n
                         ==> chi j x = ring_mul (pa j) (ha j a0) (y j)) /\
        (!x. x IN ring_carrier R ==> ev x IN ring_carrier O) /\
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R
               ==> ev (ring_add R x y) = ring_add O (ev x) (ev y)) /\
        (!a x. a IN ring_carrier O /\ x IN ring_carrier R
               ==> ev (ring_mul R (hR a) x) = ring_mul O a (ev x)) /\
        x IN ring_carrier R /\
        (!i r. i < n /\ r IN ring_carrier R /\
               (!j. j < n /\ ~(j = i) ==> chi j r = ring_0 (pa j))
               ==> ev r = ring_0 O)
        ==> ev (ring_mul R (hR a0) x) = ring_0 O`,
  INTRO_TAC "!O R hR n pa ha chi a0 ev x; \
             hom pts inj a0in cond l1 l2 l3 xin van" THEN
  SUBGOAL_THEN
   `?e. !i. i < n
            ==> e i IN ring_carrier R /\
                (chi:num->X->P) i (e i) =
                ring_mul (pa i) (ha i (a0:A)) (ring_1 (pa i)) /\
                (!j. j < n /\ ~(j = i) ==> chi j (e i) = ring_0 (pa j))`
  (X_CHOOSE_THEN `e:num->X` (LABEL_TAC "ei")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLDP_POINTS_COMPONENT THEN EXISTS_TAC `O:A ring` THEN
    MLDP_ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier O ==> (hR:A->X) a IN ring_carrier R) /\
    (!i. i < n ==> (e:num->X) i IN ring_carrier R) /\
    (!i. i < n ==> ring_mul R ((e:num->X) i) x IN ring_carrier R)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[];
      MLDP_ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ ~(j = i)
          ==> (chi:num->X->P) j (ring_mul R ((e:num->X) i) x) =
              ring_0 (pa j)`
  (LABEL_TAC "sup") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "pts" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `j:num < n`)) THEN
    MP_TAC(ISPECL [`(e:num->X) i`; `x:X`]
     (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
       `ring_homomorphism (R,(pa:num->P ring) j) ((chi:num->X->P) j)`)))
    THEN
    ANTS_TAC THENL [MLDP_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ei" (MP_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
    DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `R:X ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul R ((hR:A->X) a0) x =
    ring_sum R {i | i < n}
      (\i. ring_mul R (hR (ring_1 O)) (ring_mul R ((e:num->X) i) x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MLDP_POINTS_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`R:X ring`; `n:num`; `pa:num->P ring`; `chi:num->X->P`] THEN
    MLDP_ASM_SIMP_TAC[RING_SUM; RING_MUL] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `j:num < n`)) THEN
    SUBGOAL_THEN
     `(!z. z IN ring_carrier R
           ==> (chi:num->X->P) j z IN ring_carrier (pa j)) /\
      (ha:num->A->P) j a0 IN ring_carrier (pa j)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MLDP_ASM_SIMP_TAC[RING_1; RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
      `ring_homomorphism (R,(pa:num->P ring) j) ((chi:num->X->P) j)`)] THEN
    MP_TAC(ISPECL
     [`\i:num. ring_mul R ((hR:A->X) (ring_1 O)) (ring_mul R (e i) x)`;
      `{i:num | i < n}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
       `ring_homomorphism (R,(pa:num->P ring) j) ((chi:num->X->P) j)`)))
    THEN
    MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_1] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (pa j) {i | i < n}
        (\i. if i = j
             then ring_mul (pa j) ((ha:num->A->P) j a0)
                                  ((chi:num->X->P) j x)
             else ring_0 (pa j))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
      MLDP_ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(chi:num->X->P) j
        (ring_mul R ((hR:A->X) (ring_1 O)) (ring_mul R ((e:num->X) i) x)) =
      ring_mul (pa j) (chi j (e i)) (chi j x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
        `ring_homomorphism (O:A ring,R:X ring) hR`)] THEN
      MLDP_ASM_SIMP_TAC[RING_MUL_LID] THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
        `ring_homomorphism (R,(pa:num->P ring) j) ((chi:num->X->P) j)`)) THEN
      MLDP_ASM_SIMP_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [UNDISCH_THEN `i:num = j` SUBST_ALL_TAC THEN
      USE_THEN "ei" (MP_TAC o C MATCH_MP (ASSUME `j:num < n`)) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_RID THEN ASM_REWRITE_TAC[];
      USE_THEN "ei" (MP_TAC o C MATCH_MP (ASSUME `i:num < n`)) THEN
      DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LZERO THEN
      MLDP_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:A ring`; `R:X ring`; `hR:A->X`; `ev:X->A`; `{i:num | i < n}`;
    `\i:num. ring_1 (O:A ring)`; `\i:num. ring_mul R ((e:num->X) i) x`]
   MLDP_FUNCTIONAL_SUM) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MLDP_ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ev:X->A) (ring_mul R ((e:num->X) i) x) = ring_0 O`
  SUBST1_TAC THENL
   [USE_THEN "van" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
    MLDP_ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_MUL_RZERO THEN REWRITE_TAC[RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* A module G over R, an element x of G and an O-linear functional f on G    *)
(* give the O-linear functional t |-> f (t x) on R.                          *)
(* ------------------------------------------------------------------------- *)

let MLDP_MODULE_FUNCTIONAL = prove
 (`!(O:A ring) (R:X ring) (hR:A->X) (G:M group) (s:X->M->M) (f:M->A) x.
        module R (G,s) /\ ring_homomorphism (O,R) hR /\
        x IN group_carrier G /\
        (!y. y IN group_carrier G ==> f y IN ring_carrier O) /\
        (!y z. y IN group_carrier G /\ z IN group_carrier G
               ==> f (group_mul G y z) = ring_add O (f y) (f z)) /\
        (!a y. a IN ring_carrier O /\ y IN group_carrier G
               ==> f (s (hR a) y) = ring_mul O a (f y))
        ==> (!t. t IN ring_carrier R ==> f (s t x) IN ring_carrier O) /\
            (!t u. t IN ring_carrier R /\ u IN ring_carrier R
                   ==> f (s (ring_add R t u) x) =
                       ring_add O (f (s t x)) (f (s u x))) /\
            (!a t. a IN ring_carrier O /\ t IN ring_carrier R
                   ==> f (s (ring_mul R (hR a) t) x) =
                       ring_mul O a (f (s t x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [MODULE_SMUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL]) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier O ==> (hR:A->X) a IN ring_carrier R`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MLDP_ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Section C. Elements of R given by approximations. Each point ring pa j    *)
(* has an injective, unit-reflecting homomorphism hh j into a domain b j,    *)
(* finite over pa j. A tuple y j in b j that the images of elements of R     *)
(* approximate modulo every power of a non-unit pi0 of O is the tuple of the *)
(* images of ONE element of R (the image of pa j is closed in b j: Krull;    *)
(* divisibility descends to pa j; the conductor), and that element has the   *)
(* approximated value at every further homomorphism of R into a local        *)
(* Noetherian domain.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Division descends along an injective unit-reflecting homomorphism of a    *)
(* discrete valuation ring into an integral domain (the statement of         *)
(* DVR_DIVIDES_DESCENT of FLT/ml_p_refine_trace.ml, proved here again        *)
(* so that this file does not need that one).                                *)
(* ------------------------------------------------------------------------- *)

let MLDP_DVR_DIVIDES_DESCENT = prove
 (`!(a:A ring) (b:C ring) (hh:A->C) x c y.
        DVR a /\ integral_domain b /\ ring_homomorphism(a,b) hh /\
        (!z. z IN ring_carrier a /\ hh z = ring_0 b ==> z = ring_0 a) /\
        (!z. z IN ring_carrier a /\ ring_unit b (hh z) ==> ring_unit a z) /\
        x IN ring_carrier a /\ c IN ring_carrier a /\ y IN ring_carrier b /\
        hh x = ring_mul b (hh c) y
        ==> ring_divides a c x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN MP_TAC(last ths)) THEN
  MP_TAC(ISPECL [`a:A ring`; `c:A`; `x:A`] DVR_DIVIDES_TOTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) MP_TAC) THEN
  REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `(hh:A->C) x IN ring_carrier b /\ hh m IN ring_carrier b /\
    hh(ring_mul a x m) = ring_mul b (hh x) (hh m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `ring_unit a (m:A)` THENL
   [DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `m':A` THEN STRIP_TAC THEN
    MLDP_ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x:A = ring_0 a`
   (fun th -> EXISTS_TAC `ring_0 a:A` THEN
     MLDP_ASM_SIMP_TAC[th; RING_0; RING_MUL_LZERO; RING_MUL_RZERO]) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `x:A` o check (fun th ->
    can (find_term (fun t -> t = `ring_0 a:A`)) (concl th) &&
    is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit b ((hh:A->C) m)` MP_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`b:C ring`; `(hh:A->C) x`]
    INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
  MLDP_ASM_SIMP_TAC[RING_MUL; RING_1; RING_MUL_RID; RING_MUL_ASSOC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The value of that element at a further homomorphism ph of R into a local  *)
(* Noetherian integral domain bx (with ph pi0 in the maximal ideal and ph a0 *)
(* not zero): if the approximations of u at the points can be chosen so that *)
(* their images under ph approximate yx, then ph u = yx.                     *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_dvrpoints_saved_interface;;
type_invention_error := ml_p_dvrpoints_saved_tie;;
