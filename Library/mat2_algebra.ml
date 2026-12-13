(* ========================================================================= *)
(* The quadratic algebra r + r c of a 2 x 2 matrix c over a commutative ring *)
(* r, as a ring of matrices: its components, the centralizer of a regular    *)
(* semisimple matrix, units, the field case, and the extension of scalars    *)
(* along a finite Galois extension of fields.                                *)
(*                                                                           *)
(*   mat2_algebra r c   For a ring r and a 2 x 2 matrix c over r: the        *)
(*                      commutative r-algebra r + r c inside the 2 x 2       *)
(*                      matrices, as a ring on the type A^2^2. Its carrier   *)
(*                      is the set of the a 1 + b c with a, b in r (1 the    *)
(*                      unit matrix); its operations are those of matrices:  *)
(*                      zero the scalar matrix of 0, one the unit matrix,    *)
(*                      negation entrywise, ring_matrix_add and              *)
(*                      ring_matrix_mul.                                     *)
(*                                                                           *)
(* The carrier is closed under products because c^2 = tr(c) c - det(c) for   *)
(* a 2 x 2 matrix (Cayley and Hamilton), so for EVERY matrix c over r this   *)
(* is a ring with these components (MAT2_ALGEBRA; the hypothesis is          *)
(* ring_matrix r c, and without it the ring is not the intended one). Over a *)
(* field k, for c whose characteristic polynomial has no root in k, it is    *)
(* the quadratic extension k[c] of k. In the statements a 1 + b c is written *)
(*   ring_matrix_add r (ring_matrix_scalar r a)                              *)
(*                     (ring_matrix_mul r (ring_matrix_scalar r b) c),       *)
(* and two conditions on c are written out (no constant is defined for       *)
(* them):                                                                    *)
(*   regular semisimple  the discriminant tr(c)^2 - 4 det(c) is a unit of r, *)
(*                       ring_unit r (ring_sub r                             *)
(*                         (ring_pow r (ring_matrix_trace r c) 2)            *)
(*                         (ring_mul r (ring_of_num r 4)                     *)
(*                                     (ring_matrix_det r c)));              *)
(*   elliptic            c is invertible and its characteristic polynomial   *)
(*                       X^2 - tr(c) X + det(c) has no root in k: c IN       *)
(*                       group_carrier(general_linear_group k) and there are *)
(*                       no a, b in k with tr(c) = a + b and det(c) = a b.   *)
(*                                                                           *)
(* Results, in the order of the file:                                        *)
(*   RING_MATRIX_ADD_MAT2: the sum of two matrices written with ring_mat2.   *)
(*     RING_MAT2_NORM_TAC, RING_MAT2_EQ_TAC: tactics that reduce an identity *)
(*     between 2 x 2 matrices to its four entries, which RING_TAC proves.    *)
(*   MAT2_ALGEBRA_DET, MAT2_ALGEBRA_MUL, MAT2_ALGEBRA_SPAN_CLAUSES:          *)
(*       det(a 1 + b c) = a^2 + a b tr(c) + b^2 det(c),                      *)
(*       (a1 1 + b1 c) (a2 1 + b2 c) =                                       *)
(*       (a1 a2 - b1 b2 det(c)) 1 + (a1 b2 + a2 b1 + b1 b2 tr(c)) c,         *)
(*     and 0 1 + 0 c = 0, 0 1 + 1 c = c.                                     *)
(*   RING_MATRIX_ADJUGATE_MUL_2: x (tr(x) 1 - x) = det(x) 1.                 *)
(*   GL2_REGULAR_SEMISIMPLE_CENTRALIZER: over ANY commutative ring, if c is  *)
(*     regular semisimple, every matrix that commutes with c is a 1 + b c.   *)
(*   RING_MATRIX_CENTRALIZER_COMPANION_2: the same for c conjugate to a      *)
(*     companion matrix [0 -d; 1 t] (a cyclic matrix; it need not be         *)
(*     semisimple); from RING_MATRIX_COMMUTING_COMPANION_2 (the companion    *)
(*     matrix itself) and RING_MATRIX_CONJUGATION_CLAUSES (for N x N         *)
(*     matrices p, q with p q = q p = 1 the map m |-> (q m) p respects       *)
(*     products, sums and scalar matrices).                                  *)
(*   GL2_ELLIPTIC_REGULAR_SEMISIMPLE: over a field of characteristic not 2   *)
(*     an elliptic matrix is regular semisimple.                             *)
(*   MAT2_ALGEBRA, MAT2_ALGEBRA_IN_CARRIER: the components of the ring       *)
(*     mat2_algebra r c for every 2 x 2 matrix c over r; c lies in it, and   *)
(*     its elements are matrices over r (MAT2_ALGEBRA_MAT2: the same for c   *)
(*     written with ring_mat2).                                              *)
(*   MAT2_ALGEBRA_SCALAR: the scalar matrices embed r (a ring monomorphism). *)
(*   MAT2_ALGEBRA_MAP: a ring homomorphism j from r to r' induces,           *)
(*     entrywise, a ring homomorphism from mat2_algebra r c to               *)
(*     mat2_algebra r' (ring_matrix_map j c).                                *)
(*   MAT2_ALGEBRA_CENTRALIZER: for regular semisimple c the carrier is the   *)
(*     set of the matrices over r that commute with c.                       *)
(*   MAT2_ALGEBRA_UNIT: the units are the elements that are invertible as    *)
(*     matrices (the inverse of x is (tr(x) 1 - x) / det(x)).                *)
(*   MAT2_ALGEBRA_FIELD, MAT2_ALGEBRA_FREE_BASIS: for a field k and an       *)
(*     elliptic c, mat2_algebra k c is a field with the basis 1, c over k    *)
(*     along the scalar embedding, a finite extension of degree 2            *)
(*     (FIELD_QUADRATIC_FORM_ANISOTROPIC, MAT2_ALGEBRA_DET_EQ_0: the binary  *)
(*     form det(a 1 + b c) has no nontrivial zero).                          *)
(*   MAT2_ALGEBRA_GALOIS_EXTENSION: for a finite Galois extension (k,l) h of *)
(*     fields and c elliptic over k whose image h(c) is elliptic over l,     *)
(*     mat2_algebra l (h c) over mat2_algebra k c (along the entrywise h) is *)
(*     finite Galois of the same degree, and sending f to the entrywise f on *)
(*     the larger algebra (the identity off its carrier) is an isomorphism   *)
(*     of the Galois groups (MAT2_ALGEBRA_GALOIS_GROUP_MAP,                  *)
(*     MAT2_ALGEBRA_IN_GALOIS_GROUP, MAT2_ALGEBRA_EXTENSION_DEGREE).         *)
(*                                                                           *)
(* Method. Identities between 2 x 2 matrices are reduced to their entries    *)
(* (RING_MAT2_NORM_TAC, by the theorems on ring_mat2 of                      *)
(* Library/matrix_groups.ml) and proved by RING_TAC; the ring axioms of      *)
(* mat2_algebra are thirteen such identities, through ring_tybij. The        *)
(* centralizer needs no localisation: with E = 2 tr(x c) - tr(c) tr(x) and   *)
(* F = (tr(c)^2 - 2 det(c)) tr(x) - tr(c) tr(x c) the commutation equations  *)
(* give D x = F 1 + E c for the discriminant D, entry by entry, and one      *)
(* divides by D; this covers products of fields, where no entry of c need be *)
(* a unit. The Galois statement needs no fixed field: the degree comes from  *)
(* the tower law through k (both algebras have degree 2 over their fields of *)
(* scalars), the entrywise maps are [l:k] distinct automorphisms (look at    *)
(* the scalar matrices), and a finite extension with as many automorphisms   *)
(* as its degree is Galois (CARD_GALOIS_GROUP_LE, GALOIS_EXTENSION_EQ_CARD). *)
(*                                                                           *)
(* type_invention_error is switched off around the needs lines (library      *)
(* files that invent type variables do not load otherwise when the caller    *)
(* has it on) and is on for the text of this file; the value on entry is put *)
(* back at the end. The file sets the numeral priority to num after its      *)
(* needs lines and restores the interface of the caller at the end.          *)
(* ========================================================================= *)

let mat2_algebra_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/matrix_groups.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := true;;

let mat2_algebra_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The definition. For a matrix c that is not a matrix over r (ring_matrix r *)
(* c fails) the tuple need not satisfy the ring axioms, and mat2_algebra r c *)
(* is then not the ring with these components: the theorems on mat2_algebra  *)
(* below assume ring_matrix r c.                                             *)
(* ------------------------------------------------------------------------- *)

let mat2_algebra = new_definition
 `mat2_algebra (r:A ring) (c:A^2^2) =
    ring({x | ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x = ring_matrix_add r (ring_matrix_scalar r a)
                          (ring_matrix_mul r (ring_matrix_scalar r b) c)},
         ring_matrix_scalar r (ring_0 r),
         ring_matrix_1 r,
         ring_matrix_map (ring_neg r),
         ring_matrix_add r,
         ring_matrix_mul r)`;;

(* ------------------------------------------------------------------------- *)
(* Two by two matrices written with ring_mat2: sums, and a tactic that       *)
(* normalises products, sums, scalar matrices, entrywise images,             *)
(* determinants and traces of such matrices by the theorems *_MAT2 of        *)
(* Library/matrix_groups.ml, so that an identity between 2 x 2 matrices      *)
(* over a ring becomes four identities between the entries (RING_TAC).       *)
(* The entries must be known to lie in the carrier (assumptions).            *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_ADD_MAT2 = prove
 (`!(r:A ring) a b c d a' b' c' d'.
        ring_matrix_add r (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
        ring_mat2 (ring_add r a a') (ring_add r b b')
                  (ring_add r c c') (ring_add r d d')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2;
           ARITH]);;

let RING_MAT2_NORM_TAC =
  let rw th =
    REPEAT(W(fun (asl,w) ->
      let t = find_term (can (PART_MATCH (lhand o rand) th)) w in
      MP_TAC(PART_MATCH (lhand o rand) th t) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN RING_CARRIER_TAC THEN NO_TAC;
        DISCH_THEN SUBST1_TAC])) in
  REPEAT(CHANGED_TAC
   (REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MATRIX_1_MAT2;
                RING_MATRIX_MAP_MAT2; RING_MATRIX_ADD_MAT2] THEN
    rw RING_MATRIX_MUL_MAT2 THEN rw RING_MATRIX_DET_MAT2 THEN
    rw RING_MATRIX_TRACE_MAT2));;

let RING_MAT2_EQ_TAC =
  RING_MAT2_NORM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC;;

(* ------------------------------------------------------------------------- *)
(* The matrices a 1 + b c for a 2 x 2 matrix c over a ring: determinant,     *)
(* products (from c^2 = tr(c) c - det(c), Cayley and Hamilton), and the      *)
(* adjugate identity x (tr(x) 1 - x) = det(x) 1.                             *)
(* ------------------------------------------------------------------------- *)

let MAT2_ALGEBRA_DET = prove
 (`!(r:A ring) (c:A^2^2) a b.
        ring_matrix r c /\ a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_matrix_det r
              (ring_matrix_add r (ring_matrix_scalar r a)
                 (ring_matrix_mul r (ring_matrix_scalar r b) c)) =
            ring_add r (ring_mul r a a)
              (ring_add r
                 (ring_mul r (ring_mul r a b) (ring_matrix_trace r c))
                 (ring_mul r (ring_mul r b b) (ring_matrix_det r c)))`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
  RING_MAT2_NORM_TAC THEN RING_TAC);;

let MAT2_ALGEBRA_MUL = prove
 (`!(r:A ring) (c:A^2^2) a1 b1 a2 b2.
        ring_matrix r c /\
        a1 IN ring_carrier r /\ b1 IN ring_carrier r /\
        a2 IN ring_carrier r /\ b2 IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_matrix_add r (ring_matrix_scalar r a1)
                 (ring_matrix_mul r (ring_matrix_scalar r b1) c))
              (ring_matrix_add r (ring_matrix_scalar r a2)
                 (ring_matrix_mul r (ring_matrix_scalar r b2) c)) =
            ring_matrix_add r
              (ring_matrix_scalar r
                (ring_sub r (ring_mul r a1 a2)
                   (ring_mul r (ring_mul r b1 b2) (ring_matrix_det r c))))
              (ring_matrix_mul r
                (ring_matrix_scalar r
                  (ring_add r
                     (ring_add r (ring_mul r a1 b2) (ring_mul r a2 b1))
                     (ring_mul r (ring_mul r b1 b2)
                        (ring_matrix_trace r c))))
                c)`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
  RING_MAT2_EQ_TAC);;

let RING_MATRIX_ADJUGATE_MUL_2 = prove
 (`!(r:A ring) (x:A^2^2).
        ring_matrix r x
        ==> ring_matrix_mul r x
              (ring_matrix_add r
                 (ring_matrix_scalar r (ring_matrix_trace r x))
                 (ring_matrix_map (ring_neg r) x)) =
            ring_matrix_scalar r (ring_matrix_det r x)`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
  RING_MAT2_EQ_TAC);;

let MAT2_ALGEBRA_SPAN_CLAUSES = prove
 (`!(r:A ring) (c:A^2^2).
        ring_matrix r c
        ==> ring_matrix_add r (ring_matrix_scalar r (ring_0 r))
              (ring_matrix_mul r (ring_matrix_scalar r (ring_0 r)) c) =
            ring_matrix_scalar r (ring_0 r) /\
            ring_matrix_add r (ring_matrix_scalar r (ring_0 r))
              (ring_matrix_mul r (ring_matrix_scalar r (ring_1 r)) c) = c`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
  RING_MAT2_EQ_TAC);;

let RING_MATRIX_DET_SCALAR_0_2 = prove
 (`!r:A ring.
        ring_matrix_det r (ring_matrix_scalar r (ring_0 r):A^2^2) = ring_0 r`,
  GEN_TAC THEN RING_MAT2_NORM_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The centralizer of a regular semisimple 2 x 2 matrix over ANY commutative *)
(* ring: if the discriminant D = tr(c)^2 - 4 det(c) is a unit, a matrix x    *)
(* that commutes with c is a 1 + b c. No localisation: with                  *)
(*   E = 2 tr(x c) - tr(c) tr(x),   F = (tr(c)^2 - 2 det c) tr(x)            *)
(*                                      - tr(c) tr(x c)                      *)
(* the commutation equations give D x = F 1 + E c entry by entry, and one    *)
(* divides by D. This covers products of fields (fibre rings, adele rings),  *)
(* where no entry of c need be a unit.                                       *)
(* ------------------------------------------------------------------------- *)

let RING_EQ_MUL_LINVERSE = prove
 (`!(r:A ring) d u x y.
        d IN ring_carrier r /\ u IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r d u = ring_1 r /\ ring_mul r d x = y
        ==> x = ring_mul r u y`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let GL2_REGULAR_SEMISIMPLE_CENTRALIZER = prove
 (`!(r:A ring) (c:A^2^2) (x:A^2^2).
     ring_matrix r c /\
     ring_unit r
      (ring_sub r (ring_pow r (ring_matrix_trace r c) 2)
                  (ring_mul r (ring_of_num r 4) (ring_matrix_det r c))) /\
     ring_matrix r x /\ ring_matrix_mul r x c = ring_matrix_mul r c x
     ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
               x = ring_matrix_add r (ring_matrix_scalar r a)
                     (ring_matrix_mul r (ring_matrix_scalar r b) c)`,
  let dtm =
   `ring_sub r (ring_pow r (ring_add r c1 c4) 2)
      (ring_mul r (ring_of_num r 4)
         (ring_sub r (ring_mul r c1 c4) (ring_mul r c2 c3))):A`
  and etm =
   `ring_add r (ring_mul r (ring_sub r x1 x4) (ring_sub r c1 c4))
      (ring_mul r (ring_of_num r 2)
         (ring_add r (ring_mul r x2 c3) (ring_mul r x3 c2))):A`
  and ftm =
   `ring_sub r
      (ring_add r
         (ring_mul r (ring_sub r c1 c4)
            (ring_sub r (ring_mul r x4 c1) (ring_mul r x1 c4)))
         (ring_mul r (ring_of_num r 2)
            (ring_mul r (ring_mul r c2 c3) (ring_add r x1 x4))))
      (ring_mul r (ring_add r c1 c4)
         (ring_add r (ring_mul r x2 c3) (ring_mul r x3 c2))):A` in
  let inst = vsubst [dtm,`dv:A`; etm,`ev:A`; ftm,`fv:A`] in
  let st1 = inst
   `ring_mul r dv x1 = ring_add r fv (ring_mul r ev c1) /\
    ring_mul r dv x2 = ring_mul r ev c2 /\
    ring_mul r dv x3 = ring_mul r ev c3 /\
    ring_mul r dv x4 = ring_add r fv (ring_mul r ev c4):A`
  and rhs1 = inst `ring_add r fv (ring_mul r ev c1):A`
  and rhs2 = inst `ring_mul r ev c2:A`
  and rhs3 = inst `ring_mul r ev c3:A`
  and rhs4 = inst `ring_add r fv (ring_mul r ev c4):A`
  and atm = inst `ring_mul r u fv:A`
  and btm = inst `ring_mul r u ev:A` in
  let entry_tac (xtm,rhs) =
    MP_TAC(ISPECL [`r:A ring`; dtm; `u:A`; xtm; rhs] RING_EQ_MUL_LINVERSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th])] THEN
    RING_TAC in
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `x1:A`; `x2:A`; `x3:A`; `x4:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
  RING_MAT2_NORM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  (* the four commutation equations give D x = F 1 + E c, entry by entry *)
  DISCH_THEN(fun th ->
    SUBGOAL_THEN st1 (LABEL_TAC "st1") THENL
     [MP_TAC th THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN RING_TAC;
      ALL_TAC]) THEN
  (* u = 1 / D; then x = (u F) 1 + (u E) c *)
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [atm; btm] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  RING_MAT2_NORM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THENL
   [entry_tac (`x1:A`,rhs1); entry_tac (`x2:A`,rhs2);
    entry_tac (`x3:A`,rhs3); entry_tac (`x4:A`,rhs4)]);;

(* ------------------------------------------------------------------------- *)
(* The classical form: the centralizer of a matrix that is conjugate to a    *)
(* companion matrix [0 -d; 1 t] (a cyclic matrix; it need not be             *)
(* semisimple). First for the companion matrix itself, by entries; then      *)
(* transport by conjugation, m |-> (q m) p with p q = q p = 1, which         *)
(* respects products, sums and scalar matrices.                              *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_COMMUTING_COMPANION_2 = prove
 (`!(r:A ring) t d (y:A^2^2).
        t IN ring_carrier r /\ d IN ring_carrier r /\ ring_matrix r y /\
        ring_matrix_mul r y
          (ring_mat2 (ring_0 r) (ring_neg r d) (ring_1 r) t) =
        ring_matrix_mul r
          (ring_mat2 (ring_0 r) (ring_neg r d) (ring_1 r) t) y
        ==> y = ring_matrix_add r (ring_matrix_scalar r (y$1$1))
                  (ring_matrix_mul r (ring_matrix_scalar r (y$2$1))
                     (ring_mat2 (ring_0 r) (ring_neg r d) (ring_1 r) t))`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `t:A`; `d:A`] THEN
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`y1:A`; `y2:A`; `y3:A`; `y4:A`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; RING_MATRIX_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
  RING_MAT2_NORM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let RING_MATRIX_CONJUGATION_CLAUSES = prove
 (`!(r:A ring) (p:A^N^N) (q:A^N^N).
        ring_matrix r p /\ ring_matrix r q /\
        ring_matrix_mul r p q = ring_matrix_1 r /\
        ring_matrix_mul r q p = ring_matrix_1 r
        ==> (!m n. ring_matrix r m /\ ring_matrix r n
                   ==> ring_matrix_mul r
                         (ring_matrix_mul r (ring_matrix_mul r q m) p)
                         (ring_matrix_mul r (ring_matrix_mul r q n) p) =
                       ring_matrix_mul r
                         (ring_matrix_mul r q (ring_matrix_mul r m n)) p) /\
            (!m. ring_matrix r m
                 ==> ring_matrix_mul r
                       (ring_matrix_mul r p
                          (ring_matrix_mul r (ring_matrix_mul r q m) p)) q =
                     m) /\
            (!m n. ring_matrix r m /\ ring_matrix r n
                   ==> ring_matrix_mul r
                         (ring_matrix_mul r q (ring_matrix_add r m n)) p =
                       ring_matrix_add r
                         (ring_matrix_mul r (ring_matrix_mul r q m) p)
                         (ring_matrix_mul r (ring_matrix_mul r q n) p)) /\
            (!a m. a IN ring_carrier r /\ ring_matrix r m
                   ==> ring_matrix_mul r
                         (ring_matrix_mul r q
                            (ring_matrix_mul r (ring_matrix_scalar r a) m)) p =
                       ring_matrix_mul r (ring_matrix_scalar r a)
                         (ring_matrix_mul r (ring_matrix_mul r q m) p)) /\
            (!a. a IN ring_carrier r
                 ==> ring_matrix_mul r
                       (ring_matrix_mul r q (ring_matrix_scalar r a)) p =
                     ring_matrix_scalar r a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:A^N^N. ring_matrix r z
              ==> ring_matrix_mul r (p:A^N^N)
                    (ring_matrix_mul r (q:A^N^N) z) = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A^N^N. ring_matrix r z
              ==> ring_matrix_mul r (ring_matrix_mul r z (p:A^N^N))
                    (q:A^N^N) = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> ring_matrix_mul r (q:A^N^N) (ring_matrix_scalar r a:A^N^N) =
              ring_matrix_mul r (ring_matrix_scalar r a:A^N^N) q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ADD; RING_MATRIX_MUL];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul r (q:A^N^N)
        (ring_matrix_mul r (ring_matrix_scalar r (a:A):A^N^N) (m:A^N^N)) =
      ring_matrix_mul r (ring_matrix_scalar r a:A^N^N)
        (ring_matrix_mul r q m)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_matrix_mul r
          (ring_matrix_mul r (q:A^N^N) (ring_matrix_scalar r (a:A):A^N^N))
          (m:A^N^N)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
        ASM_SIMP_TAC[RING_MATRIX_SCALAR];
        ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
        ASM_SIMP_TAC[RING_MATRIX_SCALAR]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_mul r (ring_matrix_scalar r (a:A):A^N^N)
        (ring_matrix_mul r (q:A^N^N) (p:A^N^N))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR];
      ASM_SIMP_TAC[RING_MATRIX_MUL_RID; RING_MATRIX_SCALAR]]]);;

let RING_MATRIX_CENTRALIZER_COMPANION_2 = prove
 (`!(r:A ring) (c:A^2^2) (p:A^2^2) t d (x:A^2^2).
     ring_matrix r c /\ p IN group_carrier(general_linear_group r) /\
     t IN ring_carrier r /\ d IN ring_carrier r /\
     ring_matrix_mul r
      (ring_matrix_mul r (group_inv (general_linear_group r) p) c) p =
     ring_mat2 (ring_0 r) (ring_neg r d) (ring_1 r) t /\
     ring_matrix r x /\ ring_matrix_mul r x c = ring_matrix_mul r c x
     ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
               x = ring_matrix_add r (ring_matrix_scalar r a)
                     (ring_matrix_mul r (ring_matrix_scalar r b) c)`,
  let ctm = `ring_mat2 (ring_0 r) (ring_neg r d) (ring_1 r) (t:A)`
  and ytm =
   `ring_matrix_mul r (ring_matrix_mul r (q:A^2^2) (x:A^2^2)) (p:A^2^2)` in
  let inst = vsubst [ctm,`cv:A^2^2`; ytm,`yv:A^2^2`] in
  let atm = inst `(yv:A^2^2)$1$1` and btm = inst `(yv:A^2^2)$2$1` in
  let satm = vsubst [atm,`av:A`] `ring_matrix_scalar r (av:A):A^2^2`
  and sbc = vsubst [btm,`bv:A`; ctm,`cv:A^2^2`]
   `ring_matrix_mul r (ring_matrix_scalar r (bv:A):A^2^2) (cv:A^2^2)` in
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))))))) THEN
  SUBGOAL_THEN
   `ring_matrix r (ring_matrix_inv r (p:A^2^2)) /\
    ring_matrix_mul r p (ring_matrix_inv r p) = ring_matrix_1 r /\
    ring_matrix_mul r (ring_matrix_inv r p) p = ring_matrix_1 r`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL_RINV;
                 RING_MATRIX_MUL_LINV];
    ALL_TAC] THEN
  (* q = the inverse of p; hc: (q c) p is the companion matrix *)
  SPEC_TAC(`ring_matrix_inv r (p:A^2^2)`,`q:A^2^2`) THEN
  X_GEN_TAC `q:A^2^2` THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "hc") THEN
  SUBGOAL_THEN (inst `ring_matrix r (cv:A^2^2)`) ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1; RING_NEG]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A^2^2`; `p:A^2^2`]
    RING_MATRIX_CONJUGATION_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "padd")
     (CONJUNCTS_THEN2 (LABEL_TAC "psmul") (LABEL_TAC "pscal"))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A^2^2`; `q:A^2^2`]
    RING_MATRIX_CONJUGATION_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qmul")
   (CONJUNCTS_THEN2 (LABEL_TAC "qinv") (K ALL_TAC))) THEN
  (* y = (q x) p commutes with the companion matrix *)
  SUBGOAL_THEN
   (inst `ring_matrix_mul r (yv:A^2^2) (cv:A^2^2) =
          ring_matrix_mul r cv yv`)
  ASSUME_TAC THENL
   [USE_THEN "hc" (SUBST1_TAC o SYM) THEN
    USE_THEN "qmul" (MP_TAC o SPECL [`x:A^2^2`; `c:A^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "qmul" (MP_TAC o SPECL [`c:A^2^2`; `x:A^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "hx" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `(yv:A^2^2)$1$1 IN ring_carrier r /\
          (yv:A^2^2)$2$1 IN ring_carrier r`)
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `ring_matrix_mul r (q:A^2^2) (x:A^2^2)`; `p:A^2^2`]
      RING_MATRIX_MUL) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `d:A`; ytm]
    RING_MATRIX_COMMUTING_COMPANION_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_MUL]; ALL_TAC] THEN
  (* so y = a 1 + b (companion); conjugate back: x = (p y) q = a 1 + b c *)
  DISCH_THEN(fun yeq ->
    MAP_EVERY EXISTS_TAC [atm; btm] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "qinv" (MP_TAC o SPEC `x:A^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [yeq]) THEN
  USE_THEN "padd" (MP_TAC o SPECL [satm; sbc]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "pscal" (MP_TAC o SPEC atm) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "psmul" (MP_TAC o SPECL [btm; ctm]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "qinv" (MP_TAC o SPEC `c:A^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "hc" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Over a field of characteristic not 2 an elliptic matrix (characteristic   *)
(* polynomial without a root) is regular semisimple: if the discriminant     *)
(* vanished, tr(c) / 2 would be a double root.                               *)
(* ------------------------------------------------------------------------- *)

let GL2_ELLIPTIC_REGULAR_SEMISIMPLE = prove
 (`!(k:A ring) (c:A^2^2).
     field k /\ ~(ring_char k = 2) /\
     c IN group_carrier(general_linear_group k) /\
     ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
             ring_matrix_trace k c = ring_add k a b /\
             ring_matrix_det k c = ring_mul k a b)
     ==> ring_unit k
          (ring_sub k (ring_pow k (ring_matrix_trace k c) 2)
                      (ring_mul k (ring_of_num k 4) (ring_matrix_det k c)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] RING_MATRIX_DET) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] RING_MATRIX_TRACE_IN_CARRIER) THEN
  SPEC_TAC(`ring_matrix_det k (c:A^2^2)`,`d:A`) THEN
  SPEC_TAC(`ring_matrix_trace k (c:A^2^2)`,`t:A`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_pow k t 2) (ring_mul k (ring_of_num k 4) d):A
    IN ring_carrier k`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
  (* 2 is invertible; with w = 1 / 2 both roots would be t w *)
  SUBGOAL_THEN `ring_unit k (ring_of_num k 2:A)` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    DISCH_TAC THEN MP_TAC PRIME_2 THEN REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_char(k:A ring)` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RING_CHAR_EQ_1; TRIVIAL_RING_10] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  MAP_EVERY EXISTS_TAC [`ring_mul k t w:A`; `ring_mul k t w:A`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [MP_TAC(RING_RULE
     `ring_mul k (ring_of_num k 2) w = ring_1 k
      ==> t = ring_add k (ring_mul k t w) (ring_mul k t w):A`) THEN
    ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS
     `ring_mul k (ring_mul k (ring_of_num k 4) d) (ring_mul k w w):A` THEN
    CONJ_TAC THENL
     [MP_TAC(RING_RULE
       `ring_mul k (ring_of_num k 2) w = ring_1 k
        ==> d = ring_mul k (ring_mul k (ring_of_num k 4) d)
                           (ring_mul k w w):A`) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(RING_RULE
       `ring_sub k (ring_pow k t 2) (ring_mul k (ring_of_num k 4) d) =
        ring_0 k
        ==> ring_mul k (ring_mul k (ring_of_num k 4) d) (ring_mul k w w) =
            ring_mul k (ring_mul k t w) (ring_mul k t w):A`) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The ring mat2_algebra r c = r + r c inside the 2 x 2 matrices over r, for *)
(* EVERY 2 x 2 matrix c over a ring r: its components (MAT2_ALGEBRA; the     *)
(* thirteen ring axioms through ring_tybij, each an identity between 2 x 2   *)
(* matrices), membership, the scalar embedding, functoriality, the           *)
(* centralizer property and the units.                                       *)
(* ------------------------------------------------------------------------- *)

let MAT2_ALGEBRA_MAT2 = prove
 (`!(r:A ring) c1 c2 c3 c4.
        c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
        c3 IN ring_carrier r /\ c4 IN ring_carrier r
        ==> ring_carrier(mat2_algebra r (ring_mat2 c1 c2 c3 c4)) =
            {x | ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                       x = ring_matrix_add r (ring_matrix_scalar r a)
                             (ring_matrix_mul r (ring_matrix_scalar r b)
                                (ring_mat2 c1 c2 c3 c4))} /\
            ring_0(mat2_algebra r (ring_mat2 c1 c2 c3 c4)) =
            ring_matrix_scalar r (ring_0 r) /\
            ring_1(mat2_algebra r (ring_mat2 c1 c2 c3 c4)) =
            ring_matrix_1 r /\
            ring_neg(mat2_algebra r (ring_mat2 c1 c2 c3 c4)) =
            ring_matrix_map (ring_neg r) /\
            ring_add(mat2_algebra r (ring_mat2 c1 c2 c3 c4)) =
            ring_matrix_add r /\
            ring_mul(mat2_algebra r (ring_mat2 c1 c2 c3 c4)) =
            ring_matrix_mul r`,
  let intro (x,a,b) =
    X_GEN_TAC x THEN
    DISCH_THEN(X_CHOOSE_THEN a (X_CHOOSE_THEN b
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) in
  let i1 = intro (`x:A^2^2`,`a1:A`,`b1:A`)
  and i2 = intro (`y:A^2^2`,`a2:A`,`b2:A`)
  and i3 = intro (`z:A^2^2`,`a3:A`,`b3:A`)
  and curry = REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] in
  let th = INST [`ring_mat2 (c1:A) c2 c3 c4`,`c:A^2^2`]
                (SPEC_ALL mat2_algebra) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE(ISPEC (rand(rand(concl th)))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM th] THEN ANTS_TAC THENL
   [(* the thirteen ring axioms, in the order of ring_tybij: 0, 1, closure
       under negation, sums and products; then the eight identities *)
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `ring_0 r:A`] THEN
      REWRITE_TAC[RING_0] THEN RING_MAT2_EQ_TAC;
      MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `ring_0 r:A`] THEN
      REWRITE_TAC[RING_0; RING_1] THEN RING_MAT2_EQ_TAC;
      i1 THEN
      MAP_EVERY EXISTS_TAC [`ring_neg r a1:A`; `ring_neg r b1:A`] THEN
      ASM_SIMP_TAC[RING_NEG] THEN RING_MAT2_EQ_TAC;
      curry THEN i1 THEN i2 THEN
      MAP_EVERY EXISTS_TAC [`ring_add r a1 a2:A`; `ring_add r b1 b2:A`] THEN
      ASM_SIMP_TAC[RING_ADD] THEN RING_MAT2_EQ_TAC;
      curry THEN i1 THEN i2 THEN
      MAP_EVERY EXISTS_TAC
       [`ring_sub r (ring_mul r a1 a2)
           (ring_mul r (ring_mul r b1 b2)
              (ring_sub r (ring_mul r c1 c4) (ring_mul r c2 c3))):A`;
        `ring_add r (ring_add r (ring_mul r a1 b2) (ring_mul r a2 b1))
           (ring_mul r (ring_mul r b1 b2) (ring_add r c1 c4)):A`] THEN
      CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN RING_MAT2_EQ_TAC;
      curry THEN i1 THEN i2 THEN RING_MAT2_EQ_TAC;
      curry THEN i1 THEN i2 THEN i3 THEN RING_MAT2_EQ_TAC;
      i1 THEN RING_MAT2_EQ_TAC;
      i1 THEN RING_MAT2_EQ_TAC;
      curry THEN i1 THEN i2 THEN RING_MAT2_EQ_TAC;
      curry THEN i1 THEN i2 THEN i3 THEN RING_MAT2_EQ_TAC;
      i1 THEN RING_MAT2_EQ_TAC;
      curry THEN i1 THEN i2 THEN i3 THEN RING_MAT2_EQ_TAC];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add;
                    ring_mul]]);;

let MAT2_ALGEBRA = prove
 (`!(r:A ring) (c:A^2^2).
     ring_matrix r c
     ==> ring_carrier(mat2_algebra r c) =
         {x | ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x = ring_matrix_add r (ring_matrix_scalar r a)
                          (ring_matrix_mul r (ring_matrix_scalar r b) c)} /\
         ring_0(mat2_algebra r c) = ring_matrix_scalar r (ring_0 r) /\
         ring_1(mat2_algebra r c) = ring_matrix_1 r /\
         ring_neg(mat2_algebra r c) = ring_matrix_map (ring_neg r) /\
         ring_add(mat2_algebra r c) = ring_matrix_add r /\
         ring_mul(mat2_algebra r c) = ring_matrix_mul r /\
         c IN ring_carrier(mat2_algebra r c) /\
         (!x. x IN ring_carrier(mat2_algebra r c) ==> ring_matrix r x)`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MAT2_ALGEBRA_MAT2] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `ring_1 r:A`] THEN
    REWRITE_TAC[RING_0; RING_1] THEN RING_MAT2_EQ_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_ADD THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_SCALAR]]);;

let MAT2_ALGEBRA_IN_CARRIER = prove
 (`!(r:A ring) (c:A^2^2).
        ring_matrix r c
        ==> !x. x IN ring_carrier(mat2_algebra r c) <=>
                ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                      x = ring_matrix_add r (ring_matrix_scalar r a)
                            (ring_matrix_mul r (ring_matrix_scalar r b) c)`,
  SIMP_TAC[MAT2_ALGEBRA; IN_ELIM_THM]);;

let MAT2_ALGEBRA_SCALAR = prove
 (`!(r:A ring) (c:A^2^2).
     ring_matrix r c
     ==> ring_monomorphism (r,mat2_algebra r c) (ring_matrix_scalar r)`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP MAT2_ALGEBRA th; ring_monomorphism;
                ring_homomorphism]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RING_MATRIX_MAT2]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RING_MATRIX_SCALAR_1] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `ring_0 r:A`] THEN
    ASM_REWRITE_TAC[RING_0] THEN RING_MAT2_EQ_TAC;
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN RING_MAT2_EQ_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN RING_MAT2_EQ_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN RING_MAT2_EQ_TAC;
    REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MAT2_EQ] THEN MESON_TAC[]]);;

let MAT2_ALGEBRA_MAP = prove
 (`!(r:A ring) (r':B ring) (j:A->B) (c:A^2^2).
     ring_homomorphism(r,r') j /\ ring_matrix r c
     ==> ring_homomorphism
          (mat2_algebra r c,mat2_algebra r' (ring_matrix_map j c))
          (ring_matrix_map j) /\
         (!a. a IN ring_carrier r
              ==> ring_matrix_map j (ring_matrix_scalar r a:A^2^2) =
                  ring_matrix_scalar r' (j a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix r' (ring_matrix_map (j:A->B) (c:A^2^2))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r':B ring`; `ring_matrix_map (j:A->B) (c:A^2^2)`]
    MAT2_ALGEBRA) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ring_homomorphism] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[MAT2_ALGEBRA_IN_CARRIER] THEN X_GEN_TAC `x:A^2^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`(j:A->B) a`; `(j:A->B) b`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `r':B ring`; `j:A->B`;
      `ring_matrix_scalar r (a:A):A^2^2`;
      `ring_matrix_mul r (ring_matrix_scalar r (b:A):A^2^2) (c:A^2^2)`]
     RING_MATRIX_MAP_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `r':B ring`; `j:A->B`;
      `ring_matrix_scalar r (b:A):A^2^2`; `c:A^2^2`]
     RING_MATRIX_MAP_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]);
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th;
                  MATCH_MP RING_HOMOMORPHISM_0 th]);
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix r (x:A^2^2)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_matrix] THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_ADD THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN ASM_SIMP_TAC[]]);;

let MAT2_ALGEBRA_CENTRALIZER = prove
 (`!(r:A ring) (c:A^2^2).
     ring_matrix r c /\
     ring_unit r
      (ring_sub r (ring_pow r (ring_matrix_trace r c) 2)
                  (ring_mul r (ring_of_num r 4) (ring_matrix_det r c)))
     ==> ring_carrier(mat2_algebra r c) =
         {x | ring_matrix r x /\
              ring_matrix_mul r x c = ring_matrix_mul r c x}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A^2^2` THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`mat2_algebra (r:A ring) (c:A^2^2)`; `x:A^2^2`; `c:A^2^2`]
      RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_SIMP_TAC[MAT2_ALGEBRA_IN_CARRIER] THEN
    MATCH_MP_TAC GL2_REGULAR_SEMISIMPLE_CENTRALIZER THEN
    ASM_REWRITE_TAC[]]);;

let MAT2_ALGEBRA_UNIT = prove
 (`!(r:A ring) (c:A^2^2) (x:A^2^2).
     ring_matrix r c
     ==> (ring_unit (mat2_algebra r c) x <=>
          x IN ring_carrier(mat2_algebra r c) /\
          x IN group_carrier(general_linear_group r))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(x:A^2^2) IN ring_carrier(mat2_algebra r c)` THENL
   [ALL_TAC; ASM_REWRITE_TAC[ring_unit]] THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA_SCALAR) THEN
  ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_matrix r (x:A^2^2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
    EXISTS_TAC `ring_matrix_det r (y:A^2^2)` THEN
    REWRITE_TAC[RING_MATRIX_DET] THEN
    MP_TAC(ISPECL [`r:A ring`; `x:A^2^2`; `y:A^2^2`] RING_MATRIX_DET_MUL) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_1] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* conversely, with u = 1 / det(x), the inverse is u (tr(x) 1 - x) *)
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `z:A^2^2 =
    ring_matrix_add r (ring_matrix_scalar r (ring_matrix_trace r (x:A^2^2)))
                      (ring_matrix_map (ring_neg r) x)` THEN
  SUBGOAL_THEN `(z:A^2^2) IN ring_carrier(mat2_algebra r c)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`mat2_algebra (r:A ring) (c:A^2^2)`;
      `ring_matrix_scalar r (ring_matrix_trace r (x:A^2^2)):A^2^2`;
      `ring_neg (mat2_algebra (r:A ring) (c:A^2^2)) (x:A^2^2)`] RING_ADD) THEN
    ASM_SIMP_TAC[RING_NEG; RING_MATRIX_TRACE_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul r (x:A^2^2) z =
    ring_matrix_scalar r (ring_matrix_det r x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC RING_MATRIX_ADJUGATE_MUL_2 THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_mul r (ring_matrix_scalar r (u:A)) (z:A^2^2)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`mat2_algebra (r:A ring) (c:A^2^2)`;
      `ring_matrix_scalar r (u:A):A^2^2`; `z:A^2^2`] RING_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul r (ring_matrix_scalar r (u:A))
                      (ring_matrix_mul r (x:A^2^2) (z:A^2^2))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`mat2_algebra (r:A ring) (c:A^2^2)`; `x:A^2^2`;
      `ring_matrix_scalar r (u:A):A^2^2`; `z:A^2^2`]
     (RING_RULE
       `!(m:B ring) x s z.
            ring_mul m x (ring_mul m s z) =
            ring_mul m s (ring_mul m x z)`)) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_MATRIX_DET] THEN
    SUBGOAL_THEN
     `ring_mul r u (ring_matrix_det r (x:A^2^2)) = ring_1 r`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_MUL_SYM; RING_MATRIX_DET];
      REWRITE_TAC[RING_MATRIX_SCALAR_1]]]);;

(* ------------------------------------------------------------------------- *)
(* Over a field k, for an elliptic c (c invertible and its characteristic    *)
(* polynomial X^2 - tr(c) X + det(c) without a root in k: tr(c) = a + b and  *)
(* det(c) = a b have no solution a, b in k): the binary form                 *)
(* a^2 + a b tr(c) + b^2 det(c) = det(a 1 + b c) has no nontrivial zero, so  *)
(* mat2_algebra k c is a field, a quadratic extension of k with basis 1, c   *)
(* along the scalar embedding.                                               *)
(* ------------------------------------------------------------------------- *)

let FIELD_QUADRATIC_FORM_ANISOTROPIC = prove
 (`!(k:A ring) t d.
        field k /\ t IN ring_carrier k /\ d IN ring_carrier k /\
        ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                t = ring_add k a b /\ d = ring_mul k a b)
        ==> !a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                  ring_add k (ring_mul k a a)
                    (ring_add k (ring_mul k (ring_mul k a b) t)
                       (ring_mul k (ring_mul k b b) d)) = ring_0 k
                  ==> a = ring_0 k /\ b = ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `b:A = ring_0 k` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul k a a:A = ring_0 k` MP_TAC THENL
     [RING_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  (* b <> 0: with w = 1 / b the element - a w is a root *)
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier k /\ ring_mul k b w = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv k b:A` THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_neg k (ring_mul k a w):A`; `ring_add k t (ring_mul k a w):A`]) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC; RING_TAC]);;

let MAT2_ALGEBRA_DET_EQ_0 = prove
 (`!(k:A ring) (c:A^2^2) a b.
        field k /\ ring_matrix k c /\
        ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                ring_matrix_trace k c = ring_add k a b /\
                ring_matrix_det k c = ring_mul k a b) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ring_matrix_det k
          (ring_matrix_add k (ring_matrix_scalar k a)
             (ring_matrix_mul k (ring_matrix_scalar k b) c)) = ring_0 k
        ==> a = ring_0 k /\ b = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_matrix_trace k (c:A^2^2)`;
    `ring_matrix_det k (c:A^2^2)`] FIELD_QUADRATIC_FORM_ANISOTROPIC) THEN
  ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MAT2_ALGEBRA_DET THEN ASM_REWRITE_TAC[]);;

let MAT2_ALGEBRA_FIELD = prove
 (`!(k:A ring) (c:A^2^2).
     field k /\
     c IN group_carrier(general_linear_group k) /\
     ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
             ring_matrix_trace k c = ring_add k a b /\
             ring_matrix_det k c = ring_mul k a b)
     ==> field(mat2_algebra k c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[field] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MATRIX_SCALAR_EQ_MAT2;
                    RING_MAT2_EQ] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  (* x = a 1 + b c <> 0 has det(x) <> 0, so it is invertible *)
  X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (mat2_algebra k c) (x:A^2^2)` MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ring_unit] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
  ASM_SIMP_TAC[MAT2_ALGEBRA_UNIT] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_MATRIX_DET] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_eq(rand(concl th)))) THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_matrix_det k (x:A^2^2) = ring_0 k` THEN
  UNDISCH_TAC `(x:A^2^2) IN ring_carrier(mat2_algebra k c)` THEN
  ASM_SIMP_TAC[MAT2_ALGEBRA_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; `a:A`; `b:A`]
    MAT2_ALGEBRA_DET_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[MAT2_ALGEBRA_SPAN_CLAUSES]);;

let MAT2_ALGEBRA_FREE_BASIS = prove
 (`!(k:A ring) (c:A^2^2).
     field k /\
     c IN group_carrier(general_linear_group k) /\
     ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
             ring_matrix_trace k c = ring_add k a b /\
             ring_matrix_det k c = ring_mul k a b)
     ==> free_basis (k,mat2_algebra k c) (ring_matrix_scalar k) 2
           (\i. if i = 0 then ring_matrix_1 k else c) /\
         finite_extension (k,mat2_algebra k c) (ring_matrix_scalar k) /\
         extension_degree (k,mat2_algebra k c) (ring_matrix_scalar k) = 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix k (c:A^2^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FREE_BASIS_IMP_FINITE_EXTENSION THEN
      MAP_EVERY EXISTS_TAC
       [`2`; `\i:num. if i = 0 then ring_matrix_1 k else (c:A^2^2)`] THEN
      ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC MAT2_ALGEBRA_FIELD THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
      EXISTS_TAC `\i:num. if i = 0 then ring_matrix_1 k else (c:A^2^2)` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]]] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> ring_matrix_scalar k a:A^2^2 IN ring_carrier(mat2_algebra k c)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_matrix_1 k:A^2^2 IN ring_carrier(mat2_algebra k c)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `mat2_algebra (k:A ring) (c:A^2^2)` RING_1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A^2^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) o
      GEN_REWRITE_RULE I
       [MATCH_MP MAT2_ALGEBRA_IN_CARRIER
         (ASSUME `ring_matrix k (c:A^2^2)`)]) THEN
    EXISTS_TAC `\i:num. if i = 0 then (a:A) else b` THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_2 o rand o snd) THEN
    REWRITE_TAC[ARITH_EQ] THEN ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR];
    X_GEN_TAC `co:num->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN
     `(co:num->A) 0 IN ring_carrier k /\ co 1 IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_2 o
      lhand o lhand o snd) THEN
    REWRITE_TAC[ARITH_EQ] THEN ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_RID; RING_MATRIX_SCALAR] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:A^2^2`; `(co:num->A) 0`; `(co:num->A) 1`]
     MAT2_ALGEBRA_DET_EQ_0) THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET_SCALAR_0_2] THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (ARITH_RULE `i < 2 ==> i = 0 \/ i = 1`)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Extension of scalars. For a finite Galois extension (k,l) h of fields and *)
(* c elliptic over k whose image h(c) is still elliptic over l, write        *)
(* L = mat2_algebra k c and M = mat2_algebra l (h c). Then M over L (along   *)
(* the entrywise h) is finite Galois of the same degree, and the Galois      *)
(* group of l over k acts entrywise on M: f |-> (entrywise f on M, the       *)
(* identity off M) is an isomorphism onto the Galois group of M over L       *)
(* (MAT2_ALGEBRA_GALOIS_EXTENSION). Proof: the degree by the tower law       *)
(* through k (both L over k and M over l have degree 2); the entrywise maps  *)
(* are automorphisms of M over L, pairwise distinct (look at the scalar      *)
(* matrices), and a finite extension has at most [M:L] automorphisms, with   *)
(* equality exactly for Galois extensions.                                   *)
(* ------------------------------------------------------------------------- *)

let MAT2_ALGEBRA_GALOIS_GROUP_MAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (c:A^2^2) (f:B->B).
        ring_homomorphism(k,l) h /\ ring_matrix k c /\
        f IN group_carrier(galois_group(k,l) h)
        ==> ring_matrix_map f (ring_matrix_map h c) = ring_matrix_map h c /\
            ring_homomorphism
             (mat2_algebra l (ring_matrix_map h c),
              mat2_algebra l (ring_matrix_map h c)) (ring_matrix_map f) /\
            (!x. x IN ring_carrier(mat2_algebra k c)
                 ==> ring_matrix_map f (ring_matrix_map h x) =
                     ring_matrix_map h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (f:B->B) /\
    (!a. a IN ring_carrier k ==> f((h:A->B) a) = h a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_FIXES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2^2. ring_matrix k x
              ==> ring_matrix_map (f:B->B) (ring_matrix_map (h:A->B) x) =
                  ring_matrix_map h x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix l (ring_matrix_map (h:A->B) (c:A^2^2))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`l:B ring`; `l:B ring`; `f:B->B`;
      `ring_matrix_map (h:A->B) (c:A^2^2)`] MAT2_ALGEBRA_MAP) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
    ASM_SIMP_TAC[]]);;

let MAT2_ALGEBRA_IN_GALOIS_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (c:A^2^2) (f:B->B).
        ring_homomorphism(k,l) h /\ ring_matrix k c /\
        f IN group_carrier(galois_group(k,l) h)
        ==> (\x. if x IN ring_carrier(mat2_algebra l (ring_matrix_map h c))
                 then ring_matrix_map f x else x) IN
            group_carrier
             (galois_group
               (mat2_algebra k c,mat2_algebra l (ring_matrix_map h c))
               (ring_matrix_map h))`,
  let mtm = `mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))` in
  let inst = vsubst [mtm,`mv:(B^2^2)ring`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `inverse (f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_INVERSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:B. inverse (f:B->B) (f y) = y) /\ (!y:B. f(inverse f y) = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PERMUTES_INVERSES; GALOIS_GROUP_PERMUTES]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`; `inverse (f:B->B)`]
   MAT2_ALGEBRA_GALOIS_GROUP_MAP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`; `f:B->B`]
   MAT2_ALGEBRA_GALOIS_GROUP_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`]
    MAT2_ALGEBRA_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_matrix l (ring_matrix_map (h:A->B) (c:A^2^2))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `!x:B^2^2. x IN ring_carrier mv ==> ring_matrix (l:B ring) x`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `ring_matrix_map (h:A->B) (c:A^2^2)`]
      MAT2_ALGEBRA) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `!x:B^2^2. x IN ring_carrier mv
                    ==> ring_matrix_map (f:B->B) x IN ring_carrier mv /\
                        ring_matrix_map (inverse f) x IN ring_carrier mv`)
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `!x:B^2^2. x IN ring_carrier mv
                    ==> ring_matrix_map (inverse f)
                          (ring_matrix_map (f:B->B) x) = x /\
                        ring_matrix_map f (ring_matrix_map (inverse f) x) =
                        x`)
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `\y:B. y`; `inverse (f:B->B)`; `f:B->B`; `x:B^2^2`]
     RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `\y:B. y`; `f:B->B`; `inverse (f:B->B)`; `x:B^2^2`]
     RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GALOIS_GROUP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
    EXISTS_TAC
     (inst `\x:B^2^2. if x IN ring_carrier mv
                      then ring_matrix_map (inverse (f:B->B)) x else x`) THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `x:B^2^2` THEN
    ASM_CASES_TAC (inst `(x:B^2^2) IN ring_carrier mv`) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    EXISTS_TAC
     (inst `\x:B^2^2. if x IN ring_carrier mv
                      then ring_matrix_map (inverse (f:B->B)) x else x`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `ring_matrix_map (f:B->B):B^2^2->B^2^2` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `ring_matrix_map (inverse (f:B->B)):B^2^2->B^2^2` THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let MAT2_ALGEBRA_EXTENSION_DEGREE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (c:A^2^2).
        field_extension(k,l) h /\
        c IN group_carrier(general_linear_group k) /\
        ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                ring_matrix_trace k c = ring_add k a b /\
                ring_matrix_det k c = ring_mul k a b) /\
        ring_matrix_map h c IN group_carrier(general_linear_group l) /\
        ~(?a b. a IN ring_carrier l /\ b IN ring_carrier l /\
                ring_matrix_trace l (ring_matrix_map h c) = ring_add l a b /\
                ring_matrix_det l (ring_matrix_map h c) = ring_mul l a b)
        ==> field_extension
              (mat2_algebra k c,mat2_algebra l (ring_matrix_map h c))
              (ring_matrix_map h) /\
            extension_degree
              (mat2_algebra k c,mat2_algebra l (ring_matrix_map h c))
              (ring_matrix_map h) = extension_degree(k,l) h`,
  let ltm = `mat2_algebra (k:A ring) (c:A^2^2)`
  and mtm = `mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))` in
  let inst = vsubst [ltm,`lv:(A^2^2)ring`; mtm,`mv:(B^2^2)ring`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix k (c:A^2^2) /\ ring_matrix l (ring_matrix_map (h:A->B) c)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA_FREE_BASIS) THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_matrix_map (h:A->B) (c:A^2^2)`]
    MAT2_ALGEBRA_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`]
    MAT2_ALGEBRA_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN (inst `field (lv:(A^2^2)ring) /\ field (mv:(B^2^2)ring)`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MAT2_ALGEBRA_FIELD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `field_extension (lv:(A^2^2)ring,mv:(B^2^2)ring)
            (ring_matrix_map (h:A->B):A^2^2->B^2^2)`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (inst `field_extension (k,lv:(A^2^2)ring)
            (ring_matrix_scalar (k:A ring):A->A^2^2) /\
          field_extension (l,mv:(B^2^2)ring)
            (ring_matrix_scalar (l:B ring):B->B^2^2)`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the two towers k -> L -> M and k -> l -> M have the same image of k *)
  MP_TAC(ISPECL
   [`(ring_matrix_map (h:A->B):A^2^2->B^2^2) o
     (ring_matrix_scalar (k:A ring):A->A^2^2)`;
    `(ring_matrix_scalar (l:B ring):B->B^2^2) o (h:A->B)`;
    `k:A ring`; `k:A ring`; mtm] EXTENSION_DEGREE_EQ_IMAGE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `ring_matrix_scalar (l:B ring):B->B^2^2`;
    `k:A ring`; `l:B ring`; mtm] EXTENSION_DEGREE_TOWER_LAW) THEN
  MP_TAC(ISPECL
   [`ring_matrix_scalar (k:A ring):A->A^2^2`;
    `ring_matrix_map (h:A->B):A^2^2->B^2^2`;
    `k:A ring`; ltm; mtm] EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let MAT2_ALGEBRA_GALOIS_EXTENSION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (c:A^2^2).
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        c IN group_carrier(general_linear_group k) /\
        ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                ring_matrix_trace k c = ring_add k a b /\
                ring_matrix_det k c = ring_mul k a b) /\
        ring_matrix_map h c IN group_carrier(general_linear_group l) /\
        ~(?a b. a IN ring_carrier l /\ b IN ring_carrier l /\
                ring_matrix_trace l (ring_matrix_map h c) = ring_add l a b /\
                ring_matrix_det l (ring_matrix_map h c) = ring_mul l a b)
        ==> finite_extension
              (mat2_algebra k c,mat2_algebra l (ring_matrix_map h c))
              (ring_matrix_map h) /\
            galois_extension
              (mat2_algebra k c,mat2_algebra l (ring_matrix_map h c))
              (ring_matrix_map h) /\
            extension_degree
              (mat2_algebra k c,mat2_algebra l (ring_matrix_map h c))
              (ring_matrix_map h) = extension_degree(k,l) h /\
            group_isomorphism
              (galois_group (k,l) h,
               galois_group
                (mat2_algebra k c,mat2_algebra l (ring_matrix_map h c))
                (ring_matrix_map h))
              (\f x. if x IN ring_carrier
                              (mat2_algebra l (ring_matrix_map h c))
                     then ring_matrix_map f x else x)`,
  let ltm = `mat2_algebra (k:A ring) (c:A^2^2)`
  and mtm = `mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))` in
  let inst0 = vsubst [ltm,`lv:(A^2^2)ring`; mtm,`mv:(B^2^2)ring`] in
  let gktm = `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`
  and gmtm = inst0
   `group_carrier(galois_group(lv:(A^2^2)ring,mv:(B^2^2)ring)
                   (ring_matrix_map (h:A->B):A^2^2->B^2^2))`
  and ftm = inst0
   `\(f:B->B) (x:B^2^2).
        if x IN ring_carrier (mv:(B^2^2)ring)
        then ring_matrix_map f x else x` in
  let inst = vsubst
   [ltm,`lv:(A^2^2)ring`; mtm,`mv:(B^2^2)ring`;
    gktm,`gk:(B->B)->bool`; gmtm,`gm:(B^2^2->B^2^2)->bool`;
    ftm,`fv:(B->B)->B^2^2->B^2^2`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`]
    MAT2_ALGEBRA_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (inst `finite_extension (lv:(A^2^2)ring,mv:(B^2^2)ring)
            (ring_matrix_map (h:A->B):A^2^2->B^2^2)`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_matrix_map (h:A->B):A^2^2->B^2^2`; ltm; mtm]
      EXTENSION_DEGREE_EQ_0) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,l) (h:A->B) /\ ring_matrix k (c:A^2^2) /\
    ring_matrix l (ring_matrix_map h c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `!a:B. a IN ring_carrier l
                ==> ring_matrix_scalar l a:B^2^2 IN ring_carrier mv`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `ring_matrix_map (h:A->B) (c:A^2^2)`]
      MAT2_ALGEBRA_SCALAR) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `!x:B^2^2. x IN ring_carrier mv ==> ring_matrix (l:B ring) x`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `ring_matrix_map (h:A->B) (c:A^2^2)`]
      MAT2_ALGEBRA) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `!f:B->B. f IN gk
                   ==> (\x:B^2^2. if x IN ring_carrier mv
                                  then ring_matrix_map f x else x) IN gm`)
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MAT2_ALGEBRA_IN_GALOIS_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `!(f:B->B) (x:B^2^2).
            f IN gk /\ x IN ring_carrier mv
            ==> ring_matrix_map f x IN ring_carrier mv`)
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`; `f:B->B`]
     MAT2_ALGEBRA_GALOIS_GROUP_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* f |-> (entrywise f on M) is injective: look at the scalar matrices *)
  SUBGOAL_THEN
   (inst `!(f1:B->B) (f2:B->B).
            f1 IN gk /\ f2 IN gk /\
            (\x:B^2^2. if x IN ring_carrier mv
                       then ring_matrix_map f1 x else x) =
            (\x:B^2^2. if x IN ring_carrier mv
                       then ring_matrix_map f2 x else x)
            ==> f1 = f2`)
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:B` THEN
    ASM_CASES_TAC `(a:B) IN ring_carrier l` THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`h:A->B`; `f2:B->B`; `k:A ring`; `l:B ring`]
        GALOIS_GROUP_PERMUTES) THEN
      MP_TAC(ISPECL [`h:A->B`; `f1:B->B`; `k:A ring`; `l:B ring`]
        GALOIS_GROUP_PERMUTES) THEN
      ASM_REWRITE_TAC[permutes] THEN
      DISCH_THEN(MP_TAC o SPEC `a:B` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `a:B` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(l,l) (f1:B->B) /\ ring_homomorphism(l,l) (f2:B->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `ring_matrix_scalar l (a:B):B^2^2`) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR
                 (ASSUME `ring_homomorphism(l,l) (f1:B->B)`);
                MATCH_MP RING_MATRIX_MAP_SCALAR
                 (ASSUME `ring_homomorphism(l,l) (f2:B->B)`)] THEN
    REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MAT2_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (inst `FINITE (gk:(B->B)->bool) /\
                      CARD gk = extension_degree(k,l) (h:A->B)`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
        GALOIS_EXTENSION_EQ_CARD) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_matrix_map (h:A->B):A^2^2->B^2^2`; ltm; mtm]
    CARD_GALOIS_GROUP_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* so there are [l:k] = [M:L] automorphisms: all of them, and Galois *)
  SUBGOAL_THEN
   (inst `CARD (IMAGE (fv:(B->B)->B^2^2->B^2^2) gk) =
          extension_degree(k,l) (h:A->B)`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [ftm; gktm] CARD_IMAGE_INJ) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `IMAGE (fv:(B->B)->B^2^2->B^2^2) gk = gm`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (inst `CARD (gm:(B^2^2->B^2^2)->bool) = extension_degree(k,l) (h:A->B)`)
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_matrix_map (h:A->B):A^2^2->B^2^2`; ltm; mtm]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the map is a homomorphism: entrywise f1 o f2 on M *)
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; SUBSET_REFL;
                  CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  TRY(CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`f1:B->B`; `f2:B->B`] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `x:B^2^2` THEN
  ASM_CASES_TAC (inst `(x:B^2^2) IN ring_carrier mv`) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
  EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[o_THM]);;

the_interface := mat2_algebra_saved_interface;;
type_invention_error := mat2_algebra_saved_tie;;
