(* ========================================================================= *)
(* The fibre ring of a family of local O-algebras: the local ring, finite    *)
(* over O, in which the product of the Galois representations at the points  *)
(* of T_m lives. The file needs FLT/numcrit.ml and                           *)
(* FLT/artinlocal.ml, without Multivariate.                                  *)
(*                                                                           *)
(*   points_fibre_ring O R h n, points_fibre_structure h n and               *)
(*   points_fibre_residue O pl R h n: the subring of the product of the      *)
(*   local O-algebras R_i (i < n) of the elements congruent, in every R_i,   *)
(*   to the image of one constant of O, with its structure map from O and    *)
(*   its residue map onto k.                                                 *)
(*                                                                           *)
(*   POINTS_FIBRE_RING_STRUCTURE: for O with a residue map onto k,           *)
(*   Noetherian and adically complete at its kernel, and R_i finite over O   *)
(*   with local structure maps, the fibre ring has a residue map onto k      *)
(*   compatible with O, is finite over O, Noetherian and adically complete   *)
(*   at the kernel of its residue map (the A7 ring shape of                  *)
(*   FLT/numcrit.ml, and the ring B' of TRACE_ALGEBRA_DESCENDS_2).           *)
(*                                                                           *)
(*   POINTS_FIBRE_RING_EMBEDDING: local O-algebra maps chi_i from a local    *)
(*   ring with a residue map onto k give a ring map into the fibre ring,     *)
(*   compatible with O and the residue maps, whose kernel is the common      *)
(*   kernel of the chi_i.                                                    *)
(*                                                                           *)
(*   POINTS_FIBRE_RING_SUBRING, POINTS_FIBRE_RING_CLAUSES,                   *)
(*   POINTS_FIBRE_RESIDUE_WITNESS, POINTS_FIBRE_WITNESS_CLOSED and           *)
(*   LOCAL_RING_UNIT_ADD_NONUNIT_GEN (generic).                              *)
(* ========================================================================= *)

needs "FLT/numcrit.ml";;
needs "FLT/artinlocal.ml";;

(* ------------------------------------------------------------------------- *)
(* The fibre ring of a family of local O-algebras. For local rings R_i (i <  *)
(* n) with structure maps h_i : O -> R_i, points_fibre_ring O R h n is the   *)
(* subring of the product of the R_i of the x with a constant c of O such    *)
(* that x_i - h_i(c) is a non-unit of R_i for every i                        *)
(* (POINTS_FIBRE_RING_SUBRING: the non-units of a local ring form an ideal). *)
(* points_fibre_structure h n is the diagonal map c -> (h_i(c))_i, and       *)
(* points_fibre_residue O pl R h n sends x to pl(c) for such a c, well       *)
(* defined when n is nonzero and the h_i are local                           *)
(* (POINTS_FIBRE_RESIDUE_WITNESS); witnesses are closed under the ring       *)
(* operations (POINTS_FIBRE_WITNESS_CLOSED).                                 *)
(* ------------------------------------------------------------------------- *)

let points_fibre_ring = new_definition
 `points_fibre_ring (O:B ring) (R:num->X ring) (h:num->B->X) n =
    subring_generated (product_ring {i | i < n} R)
      {x | x IN ring_carrier(product_ring {i | i < n} R) /\
           ?c. c IN ring_carrier O /\
               !i. i < n
                   ==> ~ring_unit (R i) (ring_sub (R i) (x i) (h i c))}`;;

let points_fibre_structure = new_definition
 `points_fibre_structure (h:num->B->X) n =
    \c. RESTRICTION {i | i < n} (\i. h i c)`;;

let points_fibre_residue = new_definition
 `points_fibre_residue (O:B ring) (pl:B->K) (R:num->X ring) (h:num->B->X) n =
    \x. pl(@c. c IN ring_carrier O /\
               !i. i < n
                   ==> ~ring_unit (R i) (ring_sub (R i) (x i) (h i c)))`;;

let POINTS_FIBRE_RING_SUBRING = prove
 (`!(O:B ring) (R:num->X ring) (h:num->B->X) n.
        (!i. i < n ==> local_ring (R i) /\ ring_homomorphism(O,R i) (h i))
        ==> {x | x IN ring_carrier(product_ring {i | i < n} R) /\
                 ?c. c IN ring_carrier O /\
                     !i. i < n
                         ==> ~ring_unit (R i) (ring_sub (R i) (x i) (h i c))}
            subring_of product_ring {i | i < n} R`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_ideal (R i)
              {x | x IN ring_carrier ((R:num->X ring) i) /\
                   ~ring_unit (R i) x}`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i c. i < n /\ c IN ring_carrier O
          ==> (h:num->B->X) i c IN ring_carrier (R i)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x i. x IN ring_carrier(product_ring {i | i < n} (R:num->X ring)) /\
          i < n
          ==> x i IN ring_carrier (R i)`
  ASSUME_TAC THENL
   [REWRITE_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM; RING_0; RING_1] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ring_0 O:B` THEN
    REWRITE_TAC[RING_0] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
      (CONJUNCT2(MATCH_MP th (ASSUME `i < (n:num)`)))]) THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_0; RING_UNIT_0;
                 LOCAL_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ring_1 O:B` THEN
    REWRITE_TAC[RING_1] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
      (CONJUNCT2(MATCH_MP th (ASSUME `i < (n:num)`)))]) THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1; RING_UNIT_0;
                 LOCAL_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:num->X` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:B`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `ring_neg O c:B` THEN
    ASM_SIMP_TAC[RING_NEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      (MATCH_MP RING_HOMOMORPHISM_NEG
        (CONJUNCT2(MATCH_MP th (ASSUME `i < (n:num)`))))
      (ASSUME `(c:B) IN ring_carrier O`)]) THEN
    SUBGOAL_THEN
     `(x:num->X) i IN ring_carrier (R i) /\
      (h:num->B->X) i c IN ring_carrier (R i)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub (R i) (ring_neg (R i) ((x:num->X) i))
        (ring_neg (R i) ((h:num->B->X) i c)) =
      ring_neg (R i) (ring_sub (R i) (x i) (h i c))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:X ring) (ring_neg r a) (ring_neg r b) =
        ring_neg r (ring_sub r a b)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(R:num->X ring) i`;
                   `{x | x IN ring_carrier ((R:num->X ring) i) /\
                         ~ring_unit (R i) x}`;
                   `ring_sub (R i) ((x:num->X) i) ((h:num->B->X) i c)`]
      IN_RING_IDEAL_NEG) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB; RING_NEG];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:num->X`; `y:num->X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `ring_add O c d:B` THEN
    ASM_SIMP_TAC[RING_ADD] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      (MATCH_MP RING_HOMOMORPHISM_ADD
        (CONJUNCT2(MATCH_MP th (ASSUME `i < (n:num)`))))
      (CONJ (ASSUME `(c:B) IN ring_carrier O`)
            (ASSUME `(d:B) IN ring_carrier O`))]) THEN
    SUBGOAL_THEN
     `(x:num->X) i IN ring_carrier (R i) /\
      (y:num->X) i IN ring_carrier (R i) /\
      (h:num->B->X) i c IN ring_carrier (R i) /\ h i d IN ring_carrier (R i)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub (R i) (ring_add (R i) ((x:num->X) i) ((y:num->X) i))
        (ring_add (R i) ((h:num->B->X) i c) (h i d)) =
      ring_add (R i) (ring_sub (R i) (x i) (h i c))
                     (ring_sub (R i) (y i) (h i d))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:X ring) (ring_add r a b) (ring_add r u v) =
        ring_add r (ring_sub r a u) (ring_sub r b v)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(R:num->X ring) i`;
                   `{x | x IN ring_carrier ((R:num->X ring) i) /\
                         ~ring_unit (R i) x}`;
                   `ring_sub (R i) ((x:num->X) i) ((h:num->B->X) i c)`;
                   `ring_sub (R i) ((y:num->X) i) ((h:num->B->X) i d)`]
      IN_RING_IDEAL_ADD) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB; RING_ADD];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->X`; `y:num->X`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `ring_mul O c d:B` THEN
  ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[PRODUCT_RING; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
    (MATCH_MP RING_HOMOMORPHISM_MUL
      (CONJUNCT2(MATCH_MP th (ASSUME `i < (n:num)`))))
    (CONJ (ASSUME `(c:B) IN ring_carrier O`)
          (ASSUME `(d:B) IN ring_carrier O`))]) THEN
  SUBGOAL_THEN
   `(x:num->X) i IN ring_carrier (R i) /\ (y:num->X) i IN ring_carrier (R i) /\
    (h:num->B->X) i c IN ring_carrier (R i) /\ h i d IN ring_carrier (R i)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (R i) (ring_mul (R i) ((x:num->X) i) ((y:num->X) i))
      (ring_mul (R i) ((h:num->B->X) i c) (h i d)) =
    ring_add (R i) (ring_mul (R i) (x i) (ring_sub (R i) (y i) (h i d)))
                   (ring_mul (R i) (ring_sub (R i) (x i) (h i c)) (h i d))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub (r:X ring) (ring_mul r a b) (ring_mul r u v) =
      ring_add r (ring_mul r a (ring_sub r b v))
                 (ring_mul r (ring_sub r a u) v)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `N = {x | x IN ring_carrier ((R:num->X ring) i) /\
                       ~ring_unit (R i) x}` THEN
  SUBGOAL_THEN `ring_ideal ((R:num->X ring) i) N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (R i) ((x:num->X) i) ((h:num->B->X) i c) IN N /\
    ring_sub (R i) ((y:num->X) i) ((h:num->B->X) i d) IN N`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (R i)
      (ring_mul (R i) ((x:num->X) i) (ring_sub (R i) ((y:num->X) i)
         ((h:num->B->X) i d)))
      (ring_mul (R i) (ring_sub (R i) (x i) (h i c)) (h i d)) IN N`
  MP_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_LMUL; MATCH_MP_TAC IN_RING_IDEAL_RMUL] THEN
    ASM_REWRITE_TAC[];
    EXPAND_TAC "N" THEN SIMP_TAC[IN_ELIM_THM]]);;

let POINTS_FIBRE_RING_CLAUSES = prove
 (`!(O:B ring) (R:num->X ring) (h:num->B->X) n.
        (!i. i < n ==> local_ring (R i) /\ ring_homomorphism(O,R i) (h i))
        ==> ring_carrier(points_fibre_ring O R h n) =
            {x | x IN ring_carrier(product_ring {i | i < n} R) /\
                 ?c. c IN ring_carrier O /\
                     !i. i < n
                         ==> ~ring_unit (R i)
                                (ring_sub (R i) (x i) (h i c))} /\
            ring_0(points_fibre_ring O R h n) =
            ring_0(product_ring {i | i < n} R) /\
            ring_1(points_fibre_ring O R h n) =
            ring_1(product_ring {i | i < n} R) /\
            ring_neg(points_fibre_ring O R h n) =
            ring_neg(product_ring {i | i < n} R) /\
            ring_add(points_fibre_ring O R h n) =
            ring_add(product_ring {i | i < n} R) /\
            ring_mul(points_fibre_ring O R h n) =
            ring_mul(product_ring {i | i < n} R)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[points_fibre_ring; CONJUNCT2 SUBRING_GENERATED] THEN
  MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
  MATCH_MP_TAC POINTS_FIBRE_RING_SUBRING THEN ASM_REWRITE_TAC[]);;

let POINTS_FIBRE_RESIDUE_WITNESS = prove
 (`!(O:B ring) (k:K ring) (pl:B->K) (R:num->X ring) (h:num->B->X) n x c.
        residue_map (O,k) pl /\ ~(n = 0) /\
        (!i. i < n
             ==> local_ring (R i) /\ ring_homomorphism(O,R i) (h i) /\
                 (!c. c IN ring_carrier O /\ ring_unit (R i) (h i c)
                      ==> ring_unit O c)) /\
        (!i. i < n ==> x i IN ring_carrier (R i)) /\
        c IN ring_carrier O /\
        (!i. i < n ==> ~ring_unit (R i) (ring_sub (R i) (x i) (h i c)))
        ==> points_fibre_residue O pl R h n x = pl c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[points_fibre_residue] THEN
  SUBGOAL_THEN
   `?d:B. d IN ring_carrier O /\
          !i. i < n
              ==> ~ring_unit ((R:num->X ring) i)
                    (ring_sub (R i) ((x:num->X) i) ((h:num->B->X) i d))`
  (MP_TAC o SELECT_RULE) THENL
   [EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`@d:B. d IN ring_carrier O /\
                  !i. i < n
                      ==> ~ring_unit ((R:num->X ring) i)
                            (ring_sub (R i) ((x:num->X) i)
                                      ((h:num->B->X) i d))`,
           `d:B`) THEN
  X_GEN_TAC `d:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `0 < n`) o check (fun th ->
    is_forall(concl th) &&
    is_conj(rand(snd(dest_forall(concl th)))))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(O,k) (pl:B->K)` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:num->X) 0 IN ring_carrier (R 0) /\
    (h:num->B->X) 0 c IN ring_carrier (R 0) /\
    (h:num->B->X) 0 d IN ring_carrier (R 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~ring_unit (O:B ring) (ring_sub O d c)` MP_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit ((R:num->X ring) 0) ((h:num->B->X) 0 (ring_sub O d c))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP
      (MATCH_MP RING_HOMOMORPHISM_SUB th)
      (CONJ (ASSUME `(d:B) IN ring_carrier O`)
            (ASSUME `(c:B) IN ring_carrier O`))]) o check (fun th ->
        concl th = `ring_homomorphism(O:B ring,(R:num->X ring) 0)
                                      ((h:num->B->X) 0)`)) THEN
    SUBGOAL_THEN
     `ring_sub ((R:num->X ring) 0) ((h:num->B->X) 0 d) (h 0 c) =
      ring_sub (R 0) (ring_sub (R 0) ((x:num->X) 0) (h 0 c))
                     (ring_sub (R 0) (x 0) (h 0 d))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:X ring) b a =
        ring_sub r (ring_sub r x a) (ring_sub r x b)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_ideal ((R:num->X ring) 0)
        {z | z IN ring_carrier (R 0) /\ ~ring_unit (R 0) z}`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(R:num->X ring) 0`;
                   `{z | z IN ring_carrier ((R:num->X ring) 0) /\
                         ~ring_unit (R 0) z}`;
                   `ring_sub (R 0) ((x:num->X) 0) ((h:num->B->X) 0 c)`;
                   `ring_sub (R 0) ((x:num->X) 0) ((h:num->B->X) 0 d)`]
      IN_RING_IDEAL_SUB) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `k:K ring`; `pl:B->K`; `ring_sub O d c:B`]
    RESIDUE_MAP_UNIT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP
    (MATCH_MP RING_HOMOMORPHISM_SUB th)
    (CONJ (ASSUME `(d:B) IN ring_carrier O`)
          (ASSUME `(c:B) IN ring_carrier O`))]) o check (fun th ->
      concl th = `ring_homomorphism(O,k) (pl:B->K)`)) THEN
  SUBGOAL_THEN `(pl:B->K) d IN ring_carrier k /\ pl c IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_SUB_EQ_0]]);;

let POINTS_FIBRE_WITNESS_CLOSED = prove
 (`!(O:B ring) (R:num->X ring) (h:num->B->X) n x y c d.
        (!i. i < n ==> local_ring (R i) /\ ring_homomorphism(O,R i) (h i)) /\
        (!i. i < n
             ==> x i IN ring_carrier (R i) /\ y i IN ring_carrier (R i)) /\
        c IN ring_carrier O /\ d IN ring_carrier O /\
        (!i. i < n ==> ~ring_unit (R i) (ring_sub (R i) (x i) (h i c))) /\
        (!i. i < n ==> ~ring_unit (R i) (ring_sub (R i) (y i) (h i d)))
        ==> !i. i < n
                ==> ~ring_unit (R i)
                      (ring_sub (R i) (ring_neg (R i) (x i))
                                (h i (ring_neg O c))) /\
                    ~ring_unit (R i)
                      (ring_sub (R i) (ring_add (R i) (x i) (y i))
                                (h i (ring_add O c d))) /\
                    ~ring_unit (R i)
                      (ring_sub (R i) (ring_mul (R i) (x i) (y i))
                                (h i (ring_mul O c d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `local_ring ((R:num->X ring) i) /\
    ring_homomorphism(O,(R:num->X ring) i) ((h:num->B->X) i) /\
    (x:num->X) i IN ring_carrier (R i) /\
    (y:num->X) i IN ring_carrier (R i) /\
    ~ring_unit (R i) (ring_sub (R i) (x i) (h i c)) /\
    ~ring_unit (R i) (ring_sub (R i) (y i) (h i d))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:num->B->X) i c IN ring_carrier ((R:num->X ring) i) /\
    h i d IN ring_carrier (R i)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[
    MATCH_MP (MATCH_MP RING_HOMOMORPHISM_NEG th)
      (ASSUME `(c:B) IN ring_carrier O`);
    MATCH_MP (MATCH_MP RING_HOMOMORPHISM_ADD th)
      (CONJ (ASSUME `(c:B) IN ring_carrier O`)
            (ASSUME `(d:B) IN ring_carrier O`));
    MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL th)
      (CONJ (ASSUME `(c:B) IN ring_carrier O`)
            (ASSUME `(d:B) IN ring_carrier O`))]) o check (fun th ->
    concl th = `ring_homomorphism(O:B ring,(R:num->X ring) i)
                                 ((h:num->B->X) i)`)) THEN
  ABBREV_TAC `N = {z | z IN ring_carrier ((R:num->X ring) i) /\
                       ~ring_unit (R i) z}` THEN
  SUBGOAL_THEN `ring_ideal ((R:num->X ring) i) N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier ((R:num->X ring) i)
        ==> (~ring_unit (R i) z <=> z IN N)`
  ASSUME_TAC THENL [EXPAND_TAC "N" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (R i) ((x:num->X) i) ((h:num->B->X) i c) IN N /\
    ring_sub (R i) ((y:num->X) i) ((h:num->B->X) i d) IN N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (rand o rand) th o snd)) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  ASM_SIMP_TAC[RING_SUB; RING_NEG; RING_ADD; RING_MUL] THENL
   [SUBGOAL_THEN
     `ring_sub (R i) (ring_neg (R i) ((x:num->X) i))
        (ring_neg (R i) ((h:num->B->X) i c)) =
      ring_neg (R i) (ring_sub (R i) (x i) (h i c))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:X ring) (ring_neg r a) (ring_neg r b) =
        ring_neg r (ring_sub r a b)`) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `ring_sub (R i) (ring_add (R i) ((x:num->X) i) ((y:num->X) i))
        (ring_add (R i) ((h:num->B->X) i c) (h i d)) =
      ring_add (R i) (ring_sub (R i) (x i) (h i c))
                     (ring_sub (R i) (y i) (h i d))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:X ring) (ring_add r a b) (ring_add r u v) =
        ring_add r (ring_sub r a u) (ring_sub r b v)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `ring_sub (R i) (ring_mul (R i) ((x:num->X) i) ((y:num->X) i))
        (ring_mul (R i) ((h:num->B->X) i c) (h i d)) =
      ring_add (R i) (ring_mul (R i) (x i) (ring_sub (R i) (y i) (h i d)))
                     (ring_mul (R i) (ring_sub (R i) (x i) (h i c)) (h i d))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:X ring) (ring_mul r a b) (ring_mul r u v) =
        ring_add r (ring_mul r a (ring_sub r b v))
                   (ring_mul r (ring_sub r a u) v)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_LMUL; MATCH_MP_TAC IN_RING_IDEAL_RMUL] THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The fibre ring has the A7 ring shape of FLT/numcrit.ml. For O with a      *)
(* residue map pl onto k, Noetherian and adically complete at the kernel of  *)
(* pl, and n nonzero local O-algebras R_i finite over O with local structure *)
(* maps, the fibre ring has a residue map onto k compatible with O, and is   *)
(* finite over O (a submodule of the finite product,                         *)
(* FINITE_ALGEBRA_PRODUCT_RING, FINITELY_GENERATED_MODULE_SUBMODULE),        *)
(* Noetherian and adically complete at the kernel of its residue map         *)
(* (ADICALLY_COMPLETE_FINITE_LOCAL_ALGEBRA of FLT/numcrit.ml):               *)
(* POINTS_FIBRE_RING_STRUCTURE. Its units are the x whose constant c is a    *)
(* unit of O: the x_i are then units, and their inverses have the constant   *)
(* c^-1. This is the ring B' of TRACE_ALGEBRA_DESCENDS_2 (local and finite   *)
(* over O).                                                                  *)
(* LOCAL_RING_UNIT_ADD_NONUNIT_GEN: in a local ring a unit plus a non-unit   *)
(* is a unit.                                                                *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RING_UNIT_ADD_NONUNIT_GEN = prove
 (`!r u z:A.
        local_ring r /\ ring_unit r u /\ z IN ring_carrier r /\
        ~ring_unit r z
        ==> ring_unit r (ring_add r u z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LOCAL_RING_UNIT_ADD_MAXIMAL THEN
  EXISTS_TAC `{x:A | x IN ring_carrier r /\ ~ring_unit r x}` THEN
  ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS; IN_ELIM_THM]);;

let POINTS_FIBRE_RING_STRUCTURE = prove
 (`!(O:B ring) (k:K ring) (pl:B->K) (R:num->X ring) (h:num->B->X) n.
        residue_map (O,k) pl /\ noetherian_ring O /\
        adically_complete O (ring_kernel (O,k) pl) /\ ~(n = 0) /\
        (!i. i < n
             ==> local_ring (R i) /\ finite_algebra (O,R i) (h i) /\
                 (!c. c IN ring_carrier O /\ ring_unit (R i) (h i c)
                      ==> ring_unit O c))
        ==> residue_map (points_fibre_ring O R h n,k)
                        (points_fibre_residue O pl R h n) /\
            ring_homomorphism(O,points_fibre_ring O R h n)
                             (points_fibre_structure h n) /\
            (!c. c IN ring_carrier O
                 ==> points_fibre_residue O pl R h n
                       (points_fibre_structure h n c) = pl c) /\
            noetherian_ring (points_fibre_ring O R h n) /\
            adically_complete (points_fibre_ring O R h n)
              (ring_kernel (points_fibre_ring O R h n,k)
                           (points_fibre_residue O pl R h n)) /\
            finite_algebra (O,points_fibre_ring O R h n)
                           (points_fibre_structure h n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < n ==> ring_homomorphism(O:B ring,(R:num->X ring) i)
                                    ((h:num->B->X) i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[finite_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i c. i < n /\ c IN ring_carrier O
          ==> (h:num->B->X) i c IN ring_carrier (R i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> ~ring_unit ((R:num->X ring) i) (ring_0 (R i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_0; LOCAL_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `R:num->X ring`; `h:num->B->X`; `n:num`]
    POINTS_FIBRE_RING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. points_fibre_structure (h:num->B->X) n c =
        RESTRICTION {i | i < n} (\i. h i c)`
  ASSUME_TAC THENL [REWRITE_TAC[points_fibre_structure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(O,points_fibre_ring O R h n)
                     (points_fibre_structure h n) <=>
    ring_homomorphism(O,product_ring {i | i < n} (R:num->X ring))
                     (points_fibre_structure (h:num->B->X) n) /\
    IMAGE (points_fibre_structure h n) (ring_carrier (O:B ring)) SUBSET
    ring_carrier (points_fibre_ring O R h n)`
  (LABEL_TAC "homiff") THENL
   [REWRITE_TAC[points_fibre_ring; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. IMAGE (points_fibre_structure h n) (ring_carrier (O:B ring)) SUBSET
        ring_carrier (points_fibre_ring O R h n) /\
        b SUBSET ring_carrier (points_fibre_ring O R h n)
        ==> ring_span (O,points_fibre_ring O R h n)
                      (points_fibre_structure h n) b =
            ring_span (O,product_ring {i | i < n} (R:num->X ring))
                      (points_fibre_structure (h:num->B->X) n) b`
  ASSUME_TAC THENL
   [REWRITE_TAC[points_fibre_ring] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_SPAN_SUBRING_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `FB = points_fibre_ring (O:B ring) (R:num->X ring) (h:num->B->X) n` THEN
  ABBREV_TAC `hF = points_fibre_structure (h:num->B->X) n` THEN
  ABBREV_TAC
   `pF = points_fibre_residue (O:B ring) (pl:B->K) (R:num->X ring)
                              (h:num->B->X) n` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier FB
         ==> x IN ring_carrier(product_ring {i | i < n} (R:num->X ring)) /\
             ?c. c IN ring_carrier O /\
                 !i. i < n
                     ==> ~ring_unit (R i)
                           (ring_sub (R i) (x i) ((h:num->B->X) i c))) /\
    (!x c. x IN ring_carrier(product_ring {i | i < n} R) /\
           c IN ring_carrier O /\
           (!i. i < n ==> ~ring_unit (R i) (ring_sub (R i) (x i) (h i c)))
           ==> x IN ring_carrier FB)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `ring_carrier (FB:(num->X) ring)`)) THEN
  SUBGOAL_THEN
   `!x i. x IN ring_carrier FB /\ i < n
          ==> (x:num->X) i IN ring_carrier ((R:num->X ring) i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:num->X) IN ring_carrier(product_ring {i | i < n} (R:num->X ring))`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(O,product_ring {i | i < n} (R:num->X ring))
                     (hF:B->num->X)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                    RESTRICTION_IN_EXTENSIONAL; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ETA_AX] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier O ==> (hF:B->num->X) c IN ring_carrier FB`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      is_forall(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> t = `ring_carrier (FB:(num->X) ring)`))
          (concl th))) THEN
    EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                  IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_SUB_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x c. x IN ring_carrier FB /\ c IN ring_carrier O /\
          (!i. i < n ==> ~ring_unit ((R:num->X ring) i)
                           (ring_sub (R i) (x i) ((h:num->B->X) i c)))
          ==> (pF:(num->X)->K) x = pl c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "pF" THEN
    MATCH_MP_TAC(ISPECL [`O:B ring`; `k:K ring`; `pl:B->K`; `R:num->X ring`;
                         `h:num->B->X`; `n:num`; `x:num->X`; `c:B`]
      POINTS_FIBRE_RESIDUE_WITNESS) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier O ==> (pF:(num->X)->K) ((hF:B->num->X) c) = pl c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(O,FB) (hF:B->num->X)` ASSUME_TAC THENL
   [REMOVE_THEN "homiff" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    REMOVE_THEN "homiff" (K ALL_TAC)] THEN
  SUBGOAL_THEN `finite_algebra (O,FB) (hF:B->num->X)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `{i:num | i < n}`; `R:num->X ring`;
                   `h:num->B->X`] FINITE_ALGEBRA_PRODUCT_RING) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(\c:B. RESTRICTION {i | i < n} (\i. (h:num->B->X) i c)) = hF`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[finite_algebra] THEN STRIP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule O
        (algebra_module (O,product_ring {i | i < n} (R:num->X ring))
                        (hF:B->num->X))
        (ring_carrier FB)`
    ASSUME_TAC THENL
     [REWRITE_TAC[algebra_module; submodule; subgroup_of;
                  RING_ADDITIVE_GROUP] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        aconv (concl th) `ring_mul (FB:(num->X) ring) =
                          ring_mul (product_ring {i | i < n} R)`)) THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        aconv (concl th) `ring_add (FB:(num->X) ring) =
                          ring_add (product_ring {i | i < n} R)`)) THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        aconv (concl th) `ring_neg (FB:(num->X) ring) =
                          ring_neg (product_ring {i | i < n} R)`)) THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        aconv (concl th) `ring_0 (FB:(num->X) ring) =
                          ring_0 (product_ring {i | i < n} R)`)) THEN
      SIMP_TAC[RING_0; RING_NEG; RING_ADD] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`;
                   `algebra_module (O,product_ring {i | i < n}
                                         (R:num->X ring)) (hF:B->num->X)`;
                   `ring_carrier (FB:(num->X) ring)`]
      FINITELY_GENERATED_MODULE_SUBMODULE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:(num->X)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`O:B ring`; `FB:(num->X) ring`; `hF:B->num->X`]
      FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    EXISTS_TAC `b:(num->X)->bool` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_span (O,product_ring {i | i < n} (R:num->X ring))
                (hF:B->num->X) b` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      UNDISCH_TAC
       `module_span O
          (algebra_module (O,product_ring {i | i < n} (R:num->X ring))
                          (hF:B->num->X)) b = ring_carrier FB` THEN
      ASM_SIMP_TAC[MODULE_SPAN_ALGEBRA_MODULE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x c. x IN ring_carrier FB /\ c IN ring_carrier O /\
          (!i. i < n ==> ~ring_unit ((R:num->X ring) i)
                           (ring_sub (R i) (x i) ((h:num->B->X) i c)))
          ==> (ring_unit FB x <=> ring_unit O c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i < n ==> (x:num->X) i IN ring_carrier ((R:num->X ring) i)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:num->X` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `0 < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `0 < n`) o check (fun th ->
        is_forall(concl th) && is_conj(rand(snd(dest_forall(concl th)))) &&
        can (find_term
               (fun t -> is_const t && fst(dest_const t) = "local_ring"))
            (concl th))) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(y:num->X) 0 IN ring_carrier ((R:num->X ring) 0) /\
                    (h:num->B->X) 0 c IN ring_carrier (R 0)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_unit ((R:num->X ring) 0) ((x:num->X) 0)`
      ASSUME_TAC THENL
       [REWRITE_TAC[ring_unit] THEN ASM_SIMP_TAC[] THEN
        EXISTS_TAC `(y:num->X) 0` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `ring_mul FB (x:num->X) y = ring_1 FB` THEN
        ASM_REWRITE_TAC[PRODUCT_RING] THEN
        DISCH_THEN(MP_TAC o C AP_THM `0`) THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
        ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(h:num->B->X) 0 c =
        ring_add (R 0) ((x:num->X) 0)
          (ring_neg (R 0) (ring_sub ((R:num->X ring) 0) (x 0) (h 0 c)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `b = ring_add (r:X ring) a (ring_neg r (ring_sub r a b))`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT_GEN THEN
      ASM_SIMP_TAC[RING_NEG; RING_SUB] THEN
      SUBGOAL_THEN
       `ring_ideal ((R:num->X ring) 0)
          {z | z IN ring_carrier (R 0) /\ ~ring_unit (R 0) z}`
      ASSUME_TAC THENL
       [REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(R:num->X ring) 0`;
                     `{z | z IN ring_carrier ((R:num->X ring) 0) /\
                           ~ring_unit (R 0) z}`;
                     `ring_sub (R 0) ((x:num->X) 0) ((h:num->B->X) 0 c)`]
        IN_RING_IDEAL_NEG) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB; RING_NEG];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. i < n ==> (h:num->B->X) i c IN ring_carrier ((R:num->X ring) i) /\
                    ring_unit (R i) (h i c) /\ ring_unit (R i) ((x:num->X) i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `O:B ring` THEN ASM_SIMP_TAC[];
        STRIP_TAC] THEN
      SUBGOAL_THEN
       `(x:num->X) i =
        ring_add (R i) ((h:num->B->X) i c)
          (ring_sub ((R:num->X ring) i) (x i) (h i c))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `a = ring_add (r:X ring) b (ring_sub r a b)`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT_GEN THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `RESTRICTION {i | i < n}
        (\i. ring_inv ((R:num->X ring) i) ((x:num->X) i))`
    THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        is_forall(snd(dest_forall(concl th))) &&
        can (find_term (fun t -> t = `ring_carrier (FB:(num->X) ring)`))
            (concl th))) THEN
      EXISTS_TAC `ring_inv O c:B` THEN ASM_SIMP_TAC[RING_INV] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                    IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RING_INV];
        ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < (n:num)`) o check (fun th ->
        is_forall(concl th) && is_conj(rand(snd(dest_forall(concl th)))) &&
        can (find_term
               (fun t -> is_const t && fst(dest_const t) = "ring_unit"))
            (concl th) &&
        not (can (find_term
                    (fun t -> is_const t && fst(dest_const t) = "local_ring"))
            (concl th)))) THEN
      STRIP_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
        (MATCH_MP RING_HOMOMORPHISM_INV
           (MATCH_MP (ASSUME `!i. i < n ==> ring_homomorphism(O:B ring,
              (R:num->X ring) i) ((h:num->B->X) i)`) (ASSUME `i < (n:num)`)))
        (ASSUME `ring_unit (O:B ring) c`)]) THEN
      SUBGOAL_THEN
       `ring_sub (R i) (ring_inv (R i) ((x:num->X) i))
          (ring_inv ((R:num->X ring) i) ((h:num->B->X) i c)) =
        ring_mul (R i) (ring_inv (R i) (x i))
          (ring_mul (R i) (ring_inv (R i) (h i c))
             (ring_neg (R i) (ring_sub (R i) (x i) (h i c))))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`(R:num->X ring) i`; `(x:num->X) i`;
                       `ring_inv ((R:num->X ring) i) ((x:num->X) i)`;
                       `ring_inv ((R:num->X ring) i) ((h:num->B->X) i c)`;
                       `(h:num->B->X) i c`]
          (RING_RULE
            `!r a ia iu u:X.
               a IN ring_carrier r /\ ia IN ring_carrier r /\
               iu IN ring_carrier r /\ u IN ring_carrier r
               ==> ring_mul r a ia = ring_1 r /\ ring_mul r u iu = ring_1 r
                   ==> ring_sub r ia iu =
                       ring_mul r ia (ring_mul r iu
                         (ring_neg r (ring_sub r a u)))`)) THEN
        ASM_SIMP_TAC[RING_INV; RING_MUL_RINV];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_ideal ((R:num->X ring) i)
          {z | z IN ring_carrier (R i) /\ ~ring_unit (R i) z}`
      ASSUME_TAC THENL
       [REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(R:num->X ring) i`;
                     `{z | z IN ring_carrier ((R:num->X ring) i) /\
                           ~ring_unit (R i) z}`;
                     `ring_inv (R i) ((x:num->X) i)`;
                     `ring_mul (R i) (ring_inv (R i) ((h:num->B->X) i c))
                        (ring_neg (R i) (ring_sub ((R:num->X ring) i)
                           ((x:num->X) i) (h i c)))`]
        IN_RING_IDEAL_LMUL) THEN
      MP_TAC(ISPECL [`(R:num->X ring) i`;
                     `{z | z IN ring_carrier ((R:num->X ring) i) /\
                           ~ring_unit (R i) z}`;
                     `ring_inv (R i) ((h:num->B->X) i c)`;
                     `ring_neg (R i) (ring_sub ((R:num->X ring) i)
                        ((x:num->X) i) ((h:num->B->X) i c))`]
        IN_RING_IDEAL_LMUL) THEN
      MP_TAC(ISPECL [`(R:num->X ring) i`;
                     `{z | z IN ring_carrier ((R:num->X ring) i) /\
                           ~ring_unit (R i) z}`;
                     `ring_sub (R i) ((x:num->X) i) ((h:num->B->X) i c)`]
        IN_RING_IDEAL_NEG) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB; RING_NEG; RING_INV; RING_MUL];
      ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      aconv (concl th) `ring_mul (FB:(num->X) ring) =
                        ring_mul (product_ring {i | i < n} R)`)) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      aconv (concl th) `ring_1 (FB:(num->X) ring) =
                        ring_1 (product_ring {i | i < n} R)`)) THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC RING_MUL_RINV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(O,k) (pl:B->K)` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier FB
        ==> ?c. c IN ring_carrier O /\ (pF:(num->X)->K) x = pl c /\
                !i. i < n ==> ~ring_unit ((R:num->X ring) i)
                                (ring_sub (R i) (x i) ((h:num->B->X) i c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->X` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:num->X` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:num->X` &&
      is_imp(snd(dest_forall(concl th))) &&
      is_conj(rand(snd(dest_forall(concl th)))))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x i. i < n ==> ring_neg FB x i = ring_neg ((R:num->X ring) i) (x i)) /\
    (!x y i. i < n ==> ring_add FB x y i = ring_add (R i) (x i) (y i)) /\
    (!x y i. i < n ==> ring_mul FB x y i = ring_mul (R i) (x i) (y i))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PRODUCT_RING; RESTRICTION; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> t = `FB:(num->X) ring`)) (lhs(concl th)) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "product_ring"))
        (rhs(concl th))))) THEN
  SUBGOAL_THEN `residue_map (FB,k) (pF:(num->X)->K)` ASSUME_TAC THENL
   [REWRITE_TAC[residue_map; ring_epimorphism; ring_homomorphism] THEN
    SUBGOAL_THEN
     `IMAGE (pF:(num->X)->K) (ring_carrier FB) = ring_carrier k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:num->X` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
          `(x:num->X) IN ring_carrier FB`) o check (fun th ->
            is_forall(concl th) &&
            type_of(fst(dest_forall(concl th))) = `:num->X` &&
            can (find_term (fun t -> t = `pF:(num->X)->K`)) (concl th) &&
            is_exists(rand(snd(dest_forall(concl th)))))) THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `y:K` THEN DISCH_TAC THEN
        UNDISCH_TAC `residue_map (O,k) (pl:B->K)` THEN
        REWRITE_TAC[residue_map; ring_epimorphism; EXTENSION; IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `y:K` o CONJUNCT2 o CONJUNCT1) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `(hF:B->num->X) c` THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    SUBGOAL_THEN
     `!x x' c c'.
        x IN ring_carrier FB /\ c IN ring_carrier O /\
        (!i. i < n ==> ~ring_unit ((R:num->X ring) i)
                         (ring_sub (R i) (x i) ((h:num->B->X) i c))) /\
        x' IN ring_carrier FB /\ c' IN ring_carrier O /\
        (!i. i < n ==> ~ring_unit (R i) (ring_sub (R i) (x' i) (h i c')))
        ==> (pF:(num->X)->K) (ring_neg FB x) = pl (ring_neg O c) /\
            pF (ring_add FB x x') = pl (ring_add O c c') /\
            pF (ring_mul FB x x') = pl (ring_mul O c c')`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`O:B ring`; `R:num->X ring`; `h:num->B->X`; `n:num`;
                     `x:num->X`; `x':num->X`; `c:B`; `c':B`]
        POINTS_FIBRE_WITNESS_CLOSED) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; DISCH_TAC] THEN
      REPEAT CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        type_of(fst(dest_forall(concl th))) = `:num->X` &&
        can (find_term (fun t -> t = `pF:(num->X)->K`)) (concl th) &&
        is_eq(rand(snd(dest_forall(snd(dest_forall(concl th)))))))) THEN
      ASM_SIMP_TAC[RING_NEG; RING_ADD; RING_MUL];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism(O,FB) (hF:B->num->X)`)) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_0] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
       (ASSUME `ring_homomorphism(O,FB) (hF:B->num->X)`)) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_1] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:num->X` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
        `(x:num->X) IN ring_carrier FB`) o check (fun th ->
          is_forall(concl th) &&
          type_of(fst(dest_forall(concl th))) = `:num->X` &&
          can (find_term (fun t -> t = `pF:(num->X)->K`)) (concl th) &&
          is_exists(rand(snd(dest_forall(concl th)))))) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:num->X`; `x:num->X`; `c:B`; `c:B`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "ring_neg"))
              (concl th) &&
          length(fst(strip_forall(concl th))) = 4)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(MP (ISPECL [`O:B ring`; `k:K ring`; `pl:B->K`]
                              RING_HOMOMORPHISM_NEG)
                      (ASSUME `ring_homomorphism(O,k) (pl:B->K)`)) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:num->X`; `y:num->X`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
        `(x:num->X) IN ring_carrier FB`) o check (fun th ->
          is_forall(concl th) &&
          type_of(fst(dest_forall(concl th))) = `:num->X` &&
          can (find_term (fun t -> t = `pF:(num->X)->K`)) (concl th) &&
          is_exists(rand(snd(dest_forall(concl th)))))) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
        `(y:num->X) IN ring_carrier FB`) o check (fun th ->
          is_forall(concl th) &&
          type_of(fst(dest_forall(concl th))) = `:num->X` &&
          can (find_term (fun t -> t = `pF:(num->X)->K`)) (concl th) &&
          is_exists(rand(snd(dest_forall(concl th)))))) THEN
      DISCH_THEN(X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:num->X`; `y:num->X`; `c:B`; `d:B`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "ring_neg"))
              (concl th) &&
          length(fst(strip_forall(concl th))) = 4)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      MATCH_MP_TAC(MP (ISPECL [`O:B ring`; `k:K ring`; `pl:B->K`]
                              RING_HOMOMORPHISM_ADD)
                      (ASSUME `ring_homomorphism(O,k) (pl:B->K)`)) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:num->X`; `y:num->X`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
        `(x:num->X) IN ring_carrier FB`) o check (fun th ->
          is_forall(concl th) &&
          type_of(fst(dest_forall(concl th))) = `:num->X` &&
          can (find_term (fun t -> t = `pF:(num->X)->K`)) (concl th) &&
          is_exists(rand(snd(dest_forall(concl th)))))) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
        `(y:num->X) IN ring_carrier FB`) o check (fun th ->
          is_forall(concl th) &&
          type_of(fst(dest_forall(concl th))) = `:num->X` &&
          can (find_term (fun t -> t = `pF:(num->X)->K`)) (concl th) &&
          is_exists(rand(snd(dest_forall(concl th)))))) THEN
      DISCH_THEN(X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:num->X`; `y:num->X`; `c:B`; `d:B`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "ring_neg"))
              (concl th) &&
          length(fst(strip_forall(concl th))) = 4)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
      MATCH_MP_TAC(MP (ISPECL [`O:B ring`; `k:K ring`; `pl:B->K`]
                              RING_HOMOMORPHISM_MUL)
                      (ASSUME `ring_homomorphism(O,k) (pl:B->K)`)) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `x:num->X` THEN
      ASM_CASES_TAC `(x:num->X) IN ring_carrier FB` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
        `(x:num->X) IN ring_carrier FB`) o check (fun th ->
          is_forall(concl th) &&
          type_of(fst(dest_forall(concl th))) = `:num->X` &&
          can (find_term (fun t -> t = `pF:(num->X)->K`)) (concl th) &&
          is_exists(rand(snd(dest_forall(concl th)))))) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:num->X`; `c:B`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "ring_unit"))
            (concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        type_of(fst(dest_forall(concl th))) = `:num->X`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`O:B ring`; `k:K ring`; `pl:B->K`; `c:B`]
        RESIDUE_MAP_UNIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`O:B ring`; `FB:(num->X) ring`; `hF:B->num->X`]
      NOETHERIAN_FINITE_TYPE_ALGEBRA) THEN
    ASM_SIMP_TAC[FINITE_IMP_FINITE_TYPE_ALGEBRA];
    SUBGOAL_THEN `local_ring (FB:(num->X) ring)` ASSUME_TAC THENL
     [MATCH_MP_TAC RESIDUE_MAP_IMP_LOCAL_RING THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `pF:(num->X)->K`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `residue_map (FB,k) (pF:(num->X)->K)` THEN
    REWRITE_TAC[residue_map] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(ISPECL [`O:B ring`; `FB:(num->X) ring`; `hF:B->num->X`;
                         `ring_kernel (O,k) (pl:B->K)`]
      ADICALLY_COMPLETE_FINITE_LOCAL_ALGEBRA) THEN
    ASM_SIMP_TAC[RESIDUE_MAP_MAXIMAL_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* Local O-algebra maps into the fibre ring.                                 *)
(* For a local ring Tr with a residue map pT onto k compatible with O and    *)
(* local O-algebra maps chi_i : Tr -> R_i, the map x -> (chi_i(x))_i is a    *)
(* ring homomorphism into the fibre ring compatible with the structure maps  *)
(* and the residue maps, with kernel the common kernel of the chi_i:         *)
(* POINTS_FIBRE_RING_EMBEDDING. For the jointly injective points of T_m      *)
(* (HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE) it embeds T_m in the fibre *)
(* ring.                                                                     *)
(* ------------------------------------------------------------------------- *)

let POINTS_FIBRE_RING_EMBEDDING = prove
 (`!(O:B ring) (k:K ring) (pl:B->K) (Tr:E ring) (hT:B->E) (pT:E->K)
    (R:num->X ring) (h:num->B->X) (chi:num->E->X) n.
        residue_map (O,k) pl /\ residue_map (Tr,k) pT /\
        ring_homomorphism(O,Tr) hT /\
        (!c. c IN ring_carrier O ==> pT(hT c) = pl c) /\ ~(n = 0) /\
        (!i. i < n
             ==> local_ring (R i) /\ ring_homomorphism(O,R i) (h i) /\
                 (!c. c IN ring_carrier O /\ ring_unit (R i) (h i c)
                      ==> ring_unit O c) /\
                 ring_homomorphism(Tr,R i) (chi i) /\
                 (!c. c IN ring_carrier O ==> chi i (hT c) = h i c) /\
                 (!x. x IN ring_carrier Tr /\ ring_unit (R i) (chi i x)
                      ==> ring_unit Tr x))
        ==> ring_homomorphism(Tr,points_fibre_ring O R h n)
                             (\x. RESTRICTION {i | i < n} (\i. chi i x)) /\
            (!c. c IN ring_carrier O
                 ==> RESTRICTION {i | i < n} (\i. chi i (hT c)) =
                     points_fibre_structure h n c) /\
            (!x. x IN ring_carrier Tr
                 ==> points_fibre_residue O pl R h n
                       (RESTRICTION {i | i < n} (\i. chi i x)) = pT x) /\
            (!x. x IN ring_carrier Tr
                 ==> (RESTRICTION {i | i < n} (\i. chi i x) =
                      ring_0 (points_fibre_ring O R h n) <=>
                      !i. i < n ==> chi i x = ring_0 (R i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `R:num->X ring`; `h:num->B->X`; `n:num`]
    POINTS_FIBRE_RING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(Tr,k) (pT:E->K) /\
                ring_homomorphism(O,k) (pl:B->K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier Tr
        ==> ?c. c IN ring_carrier O /\ (pl:B->K) c = (pT:E->K) x /\
                !i. i < n
                    ==> ~ring_unit ((R:num->X ring) i)
                          (ring_sub (R i) ((chi:num->E->X) i x)
                                          ((h:num->B->X) i c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?c:B. c IN ring_carrier O /\ pl c = (pT:E->K) x`
    MP_TAC THENL
     [UNDISCH_TAC `residue_map (O,k) (pl:B->K)` THEN
      REWRITE_TAC[residue_map; ring_epimorphism; EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `(pT:E->K) x` o CONJUNCT2 o CONJUNCT1) THEN
      MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (b <=> a) ==> c`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[];
        MESON_TAC[]];
      MATCH_MP_TAC MONO_EXISTS] THEN
    X_GEN_TAC `c:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < (n:num)`) o check (fun th ->
      is_forall(concl th) && is_conj(rand(snd(dest_forall(concl th)))))) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(hT:B->E) c IN ring_carrier Tr` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub ((R:num->X ring) i) ((chi:num->E->X) i x) ((h:num->B->X) i c) =
      chi i (ring_sub Tr x ((hT:B->E) c))`
    SUBST1_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP
        (MATCH_MP RING_HOMOMORPHISM_SUB th)
        (CONJ (ASSUME `(x:E) IN ring_carrier Tr`)
              (ASSUME `(hT:B->E) c IN ring_carrier Tr`))]) o check (fun th ->
          concl th = `ring_homomorphism(Tr:E ring,(R:num->X ring) i)
                                       ((chi:num->E->X) i)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (Tr:E ring) (ring_sub Tr x ((hT:B->E) c))`
    MP_TAC THENL [ASM_SMT_TAC[RING_SUB]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Tr:E ring`; `k:K ring`; `pT:E->K`;
                   `ring_sub Tr x ((hT:B->E) c)`] RESIDUE_MAP_UNIT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP
      (MATCH_MP RING_HOMOMORPHISM_SUB th)
      (CONJ (ASSUME `(x:E) IN ring_carrier Tr`)
            (ASSUME `(hT:B->E) c IN ring_carrier Tr`))]) o check (fun th ->
        concl th = `ring_homomorphism(Tr:E ring,k:K ring) (pT:E->K)`)) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUB_REFL THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `Tr:E ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier Tr
        ==> RESTRICTION {i | i < n} (\i. (chi:num->E->X) i x) IN
            ring_carrier(product_ring {i | i < n} (R:num->X ring))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `Tr:E ring` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[points_fibre_ring; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    REWRITE_TAC[GSYM points_fibre_ring] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ETA_AX] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:E` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:E) IN ring_carrier Tr`) o
        check (fun th -> is_forall(concl th) &&
          is_exists(rand(snd(dest_forall(concl th)))))) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    REWRITE_TAC[points_fibre_structure; RESTRICTION_EXTENSION;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:E` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:E) IN ring_carrier Tr`) o
      check (fun th -> is_forall(concl th) &&
        is_exists(rand(snd(dest_forall(concl th)))))) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC POINTS_FIBRE_RESIDUE_WITNESS THEN EXISTS_TAC `k:K ring` THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `Tr:E ring` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:E` THEN DISCH_TAC THEN ASM_REWRITE_TAC[PRODUCT_RING] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM]]);;
