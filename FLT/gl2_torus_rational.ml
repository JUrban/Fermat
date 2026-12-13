(* ========================================================================= *)
(* The cuspidal modules of GL2 of a finite field with a rational character:  *)
(* orders 3, 4, 6, the congruences of the trace, and lattices.               *)
(*                                                                           *)
(* Continuation of FLT/gl2_torus_modules.ml (same notation: f a finite       *)
(* field of odd order q, dl a non-square of f, k algebraically closed of     *)
(* characteristic 0, W a simple module of GL2(f) over k of dimension q - 1   *)
(* with trivial action of the scalar matrices and without nonzero vector     *)
(* fixed by all (1 t; 0 1), theta its character of the non-split torus).     *)
(*                                                                           *)
(*   - GL2_CUSPIDAL_RATIONAL_ORDER: if the trace of W is rational at the     *)
(*     matrices (a, dl b; b, a), b <> 0 (ib * trace = ia with integers ia,   *)
(*     ib <> 0), then theta^4 = 1 on the torus or theta^6 = 1 on the torus   *)
(*     (with theta^2 <> 1: order 4, or 3 or 6).                              *)
(*   - GL2_CUSPIDAL_RATIONAL_CONGRUENCES: then one of three statements holds *)
(*     for ALL matrices gm without eigenvalue in f (gl2_elliptic f gm), with *)
(*     x the trace of gm on W: x + 2 is 0, 2 or 4; x + 2 is 0 or 3; eps x +  *)
(*     2 is 0 or 3, where eps = 1 or -1 as det gm is a square of f or not    *)
(*     (the trace of W twisted by the quadratic character of the             *)
(*     determinant). These are the forms of hypothesis (iv) of               *)
(*     GL2_CUSPIDAL_LATTICE_REDUCTION_MAP (FLT/gl2_projective_line.ml)       *)
(*     modulo a maximal ideal that contains 2 (first case) or 3 (the other   *)
(*     two; the third for the twisted module).                               *)
(*   - GL2_CUSPIDAL_LATTICE: for an injective ring homomorphism iota : b ->  *)
(*     k and a b-module L with a finite basis and an action rhol of GL2(f),  *)
(*     embedded in W by an injective equivariant b-linear map (W with the    *)
(*     scalars restricted along iota) that carries the basis to a basis of   *)
(*     W: the scalar matrices act trivially on L, L has no nonzero vector    *)
(*     fixed by all (1 t; 0 1), and the three congruences hold in b for the  *)
(*     trace of rhol on L.                                                   *)
(*   - General lemmas: the values of a character of a finite group are       *)
(*     roots of unity (GROUP_CHARACTER_ROOT_OF_UNITY); the trace of an       *)
(*     endomorphism of W that preserves a lattice is the image of the trace  *)
(*     on the lattice (MODULE_TRACE_LATTICE); transport of a group action    *)
(*     along a module isomorphism and onto free_module r {i | i < n} for a   *)
(*     module with a basis of n elements (GROUP_MODULE_TRANSPORT,            *)
(*     GROUP_MODULE_FREE_MODULE_TRANSPORT).                                  *)
(*                                                                           *)
(* The needs line: FLT/gl2_torus_modules.ml (the torus lemma                 *)
(* GL2_NONSPLIT_TORUS_CHARACTER, the characters of square 1 of the torus,    *)
(* GL2_ELLIPTIC_EQ_CONJUGATE, ROOT_OF_UNITY_RATIONAL_TRACE, the action       *)
(* labels gl2tm_action_tac). The file sets the numeral priority to num and   *)
(* type_invention_error on for its text, and restores both at the end.       *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

needs "FLT/gl2_torus_modules.ml";;

let gl2_torus_rational_saved_interface = !the_interface;;
let gl2_torus_rational_saved_invention = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The values of a character of a finite group are roots of unity.           *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_ROOT_OF_UNITY = prove
 (`!(k:A ring) (H:K group) (e:K->A).
        FINITE(group_carrier H) /\
        (!h. h IN group_carrier H ==> e h IN ring_carrier k) /\
        (!gg h. gg IN group_carrier H /\ h IN group_carrier H
               ==> e(group_mul H gg h) = ring_mul k (e gg) (e h)) /\
        e(group_id H) = ring_1 k
        ==> !h. h IN group_carrier H
                ==> ring_pow k (e h) (CARD(group_carrier H)) = ring_1 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "car")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") ASSUME_TAC))) THEN
  X_GEN_TAC `h:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. (e:K->A)(group_pow H h n) = ring_pow k (e h) n`
  (fun th -> REWRITE_TAC[GSYM th]) THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ring_pow] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN USE_THEN "mul" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW];
    ASM_SIMP_TAC[GROUP_POW_GROUP_ORDER]]);;

(* ------------------------------------------------------------------------- *)
(* A cuspidal module whose trace is rational on the non-scalar elements of   *)
(* the torus: the character theta of the torus lemma has theta^4 = 1 or      *)
(* theta^6 = 1 (so, with theta^2 <> 1, it has order 3, 4 or 6).              *)
(* ------------------------------------------------------------------------- *)

let GL2_CUSPIDAL_RATIONAL_ORDER = prove
 (`!(k:A ring) (f:B ring) dl (M:C group#(A->C->C)) act (bs:C->bool).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        irreducible_group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        CARD bs + 1 = CARD(ring_carrier f) /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M)) /\
        (!a b. a IN ring_carrier f /\ b IN ring_carrier f /\
               ~(b = ring_0 f)
               ==> ?ia ib. ~(ib = &0) /\
                           ring_mul k (ring_of_int k ib)
                            (module_trace k M
                              (act (ring_mat2 a (ring_mul f dl b) b a))) =
                           ring_of_int k ia)
        ==> ?theta.
              (!c. c IN gl2_nonsplit_torus f dl
                   ==> theta c IN ring_carrier k) /\
              (!c c'. c IN gl2_nonsplit_torus f dl /\
                      c' IN gl2_nonsplit_torus f dl
                      ==> theta(ring_matrix_mul f c c') =
                          ring_mul k (theta c) (theta c')) /\
              (!z. z IN ring_carrier f /\ ~(z = ring_0 f)
                   ==> theta(ring_mat2 z (ring_0 f) (ring_0 f) z) =
                       ring_1 k) /\
              (?c. c IN gl2_nonsplit_torus f dl /\
                   ~(ring_mul k (theta c) (theta c) = ring_1 k)) /\
              (!a b. a IN ring_carrier f /\ b IN ring_carrier f /\
                     ~(b = ring_0 f)
                     ==> module_trace k M
                           (act (ring_mat2 a (ring_mul f dl b) b a)) =
                         ring_neg k
                          (ring_add k
                            (theta (ring_mat2 a (ring_mul f dl b) b a))
                            (ring_inv k
                              (theta (ring_mat2 a (ring_mul f dl b) b a))))) /\
              ((!c. c IN gl2_nonsplit_torus f dl
                    ==> ring_pow k (theta c) 4 = ring_1 k) \/
               (!c. c IN gl2_nonsplit_torus f dl
                    ==> ring_pow k (theta c) 6 = ring_1 k))`,
  let lrat = prove
   (`!(r:A ring) x s y.
        x IN ring_carrier r /\ s IN ring_carrier r /\
        ring_mul r x (ring_neg r s) = y
        ==> ring_mul r x s = ring_neg r y`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    RING_TAC) in
  let htm = `subgroup_generated (general_linear_group (f:B ring))
               (gl2_nonsplit_torus f dl):(B^2^2)group`
  and nrm = [CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2 GENERAL_LINEAR_GROUP]
  and ctm = `ring_mat2 a (ring_mul (f:B ring) dl b) b a`
  and tht = `theta:B^2^2->A` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let th13 = end_itlist CONJ (fst(chop_list 13 cs)) in
    MP_TAC(el 13 cs) THEN MP_TAC th13 THEN
    MP_TAC(MATCH_MP GL2_NONSPLIT_TORUS_CHARACTER th13)) THEN
  DISCH_THEN(X_CHOOSE_THEN `theta:B^2^2->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "sc") (CONJUNCTS_THEN2 (LABEL_TAC "sq")
     (LABEL_TAC "tr")))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (K ALL_TAC)))))))) THEN
  DISCH_THEN(LABEL_TAC "rat") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    check (fun th -> concl th = `field(f:B ring)`)) THEN
  EXISTS_TAC tht THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `dl:B`] GL2_NONSPLIT_TORUS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hcar")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `(theta:B^2^2->A) (ring_matrix_1 (f:B ring)) = ring_1 k`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_1_MAT2] THEN USE_THEN "sc" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; htm; tht] GROUP_CHARACTER_ROOT_OF_UNITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC nrm; ASM_REWRITE_TAC nrm] THEN
  DISCH_THEN(LABEL_TAC "rou") THEN
  MP_TAC(ISPECL [`k:A ring`; htm; tht] GROUP_CHARACTER_ROOTS_4_OR_6) THEN
  ASM_REWRITE_TAC nrm THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN X_GEN_TAC `c:B^2^2` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
  ASM_CASES_TAC `b:B = ring_0 f` THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    USE_THEN "sc" (MP_TAC o SPEC `a:B`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      UNDISCH_TAC `~(a:B = ring_0 f /\ b = ring_0 f)` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):B^2^2->(B^2^2->bool)->bool`,ctm),
            `gl2_nonsplit_torus (f:B ring) dl`))
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
    MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "rat" (MP_TAC o SPECL [`a:B`; `b:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ia:int` (X_CHOOSE_THEN `ib:int`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC ROOT_OF_UNITY_RATIONAL_TRACE THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(gl2_nonsplit_torus (f:B ring) dl)`; `--ia:int`; `ib:int`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC ctm THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "rou" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[RING_OF_INT_NEG] THEN MATCH_MP_TAC lrat THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_OF_INT];
      MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC RING_INV] THEN
      USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "tr" (MP_TAC o SPECL [`a:B`; `b:B`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The congruences. For a cuspidal module with rational trace on the torus   *)
(* one of three statements holds for all matrices gm without eigenvalue,     *)
(* with x the trace of gm: x + 2 is 0, 2 or 4 (theta of order 4); x + 2 is   *)
(* 0 or 3 (theta of order 3); eps x + 2 is 0 or 3, where eps is 1 or -1 as   *)
(* the determinant of gm is a square or not (theta of order 6: the twist of  *)
(* the module by the quadratic character of the determinant has order 3).    *)
(* ------------------------------------------------------------------------- *)

let GL2_CUSPIDAL_RATIONAL_CONGRUENCES = prove
 (`!(k:A ring) (f:B ring) dl (M:C group#(A->C->C)) act (bs:C->bool).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        dl IN ring_carrier f /\
        ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl) /\
        irreducible_group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        CARD bs + 1 = CARD(ring_carrier f) /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!x. x IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x)
             ==> x = group_id(FST M)) /\
        (!a b. a IN ring_carrier f /\ b IN ring_carrier f /\
               ~(b = ring_0 f)
               ==> ?ia ib. ~(ib = &0) /\
                           ring_mul k (ring_of_int k ib)
                            (module_trace k M
                              (act (ring_mat2 a (ring_mul f dl b) b a))) =
                           ring_of_int k ia)
        ==> (!gm. gl2_elliptic f gm
                  ==> ring_add k (module_trace k M (act gm))
                                 (ring_of_num k 2) = ring_of_num k 0 \/
                      ring_add k (module_trace k M (act gm))
                                 (ring_of_num k 2) = ring_of_num k 2 \/
                      ring_add k (module_trace k M (act gm))
                                 (ring_of_num k 2) = ring_of_num k 4) \/
            (!gm. gl2_elliptic f gm
                  ==> ring_add k (module_trace k M (act gm))
                                 (ring_of_num k 2) = ring_of_num k 0 \/
                      ring_add k (module_trace k M (act gm))
                                 (ring_of_num k 2) = ring_of_num k 3) \/
            (!gm. gl2_elliptic f gm
                  ==> ring_add k
                       (ring_mul k
                         (if ?y. y IN ring_carrier f /\
                                 ring_mul f y y = ring_matrix_det f gm
                          then ring_1 k else ring_neg k (ring_1 k))
                         (module_trace k M (act gm)))
                       (ring_of_num k 2) = ring_of_num k 0 \/
                      ring_add k
                       (ring_mul k
                         (if ?y. y IN ring_carrier f /\
                                 ring_mul f y y = ring_matrix_det f gm
                          then ring_1 k else ring_neg k (ring_1 k))
                         (module_trace k M (act gm)))
                       (ring_of_num k 2) = ring_of_num k 3)`,
  let l4 = prove
   (`!(f:A ring) z.
        field f /\ z IN ring_carrier f /\ ring_pow f z 4 = ring_1 f
        ==> ring_add f (ring_neg f (ring_add f z (ring_inv f z)))
                       (ring_of_num f 2) = ring_of_num f 0 \/
            ring_add f (ring_neg f (ring_add f z (ring_inv f z)))
                       (ring_of_num f 2) = ring_of_num f 2 \/
            ring_add f (ring_neg f (ring_add f z (ring_inv f z)))
                       (ring_of_num f 2) = ring_of_num f 4`,
    FIELD_TAC)
  and l3 = prove
   (`!(f:A ring) z.
        field f /\ z IN ring_carrier f /\ ring_pow f z 3 = ring_1 f
        ==> ring_add f (ring_neg f (ring_add f z (ring_inv f z)))
                       (ring_of_num f 2) = ring_of_num f 0 \/
            ring_add f (ring_neg f (ring_add f z (ring_inv f z)))
                       (ring_of_num f 2) = ring_of_num f 3`,
    FIELD_TAC)
  and l3e = prove
   (`!(f:A ring) z.
        field f /\ z IN ring_carrier f /\ ring_pow f z 3 = ring_1 f
        ==> ring_add f
             (ring_mul f (ring_1 f)
               (ring_neg f (ring_add f z (ring_inv f z))))
             (ring_of_num f 2) = ring_of_num f 0 \/
            ring_add f
             (ring_mul f (ring_1 f)
               (ring_neg f (ring_add f z (ring_inv f z))))
             (ring_of_num f 2) = ring_of_num f 3`,
    FIELD_TAC)
  and l3n = prove
   (`!(f:A ring) z.
        field f /\ z IN ring_carrier f /\
        ring_pow f z 3 = ring_neg f (ring_1 f)
        ==> ring_add f
             (ring_mul f (ring_neg f (ring_1 f))
               (ring_neg f (ring_add f z (ring_inv f z))))
             (ring_of_num f 2) = ring_of_num f 0 \/
            ring_add f
             (ring_mul f (ring_neg f (ring_1 f))
               (ring_neg f (ring_add f z (ring_inv f z))))
             (ring_of_num f 2) = ring_of_num f 3`,
    FIELD_TAC)
  and l6 = prove
   (`!(r:A ring) z.
        z IN ring_carrier r /\ ring_pow r z 6 = ring_1 r
        ==> ring_mul r (ring_pow r z 3) (ring_pow r z 3) = ring_1 r`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let ctm = `ring_mat2 a (ring_mul (f:B ring) dl b) b a`
  and ptm = `ring_mat2 (ring_1 f) t (ring_0 f) (d:B):B^2^2`
  and gt = `general_linear_group (f:B ring):(B^2^2)group`
  and tht = `theta:B^2^2->A` in
  let gin t = mk_comb(mk_comb(`(IN):B^2^2->(B^2^2->bool)->bool`,t),
                      mk_comb(`group_carrier:(B^2^2)group->B^2^2->bool`,gt))
  and tin t = mk_comb(mk_comb(`(IN):B^2^2->(B^2^2->bool)->bool`,t),
                      `gl2_nonsplit_torus (f:B ring) dl`) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MP_TAC(end_itlist CONJ (fst(chop_list 13 cs))) THEN
    MP_TAC(MATCH_MP GL2_CUSPIDAL_RATIONAL_ORDER th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `theta:B^2^2->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "sc") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "tr") (LABEL_TAC "ord"))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (K ALL_TAC))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:B^2^2->C->C)`
  ASSUME_TAC THENL [ASM_SMT_TAC[irreducible_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gl2_elliptic (f:B ring) gm
         ==> ?a b. a IN ring_carrier f /\ b IN ring_carrier f /\
                   ~(b = ring_0 f) /\
                   module_trace k (M:C group#(A->C->C))
                     ((act:B^2^2->C->C) gm) =
                   module_trace k M
                     (act (ring_mat2 a (ring_mul f dl b) b a)) /\
                   ring_matrix_det f gm =
                   ring_sub f (ring_mul f a a)
                              (ring_mul f (ring_mul f dl b) b)`
  (LABEL_TAC "conj") THENL
   [X_GEN_TAC `gm:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:B ring`; `dl:B`; `gm:B^2^2`]
      GL2_ELLIPTIC_EQ_CONJUGATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `d:B`
     (X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN
    SUBGOAL_THEN (mk_conj(gin ptm,gin ctm)) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GL2_AFFINE_IN_GL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; gt; `M:C group#(A->C->C)`; `act:B^2^2->C->C`;
        `bs:C->bool`; ctm; ptm] GROUP_CHARACTER_CONJ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[group_character] THEN DISCH_THEN ACCEPT_TAC];
      REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
      MP_TAC(ISPECL [`f:B ring`; ptm; ctm] RING_MATRIX_DET_CONJUGATE) THEN
      ANTS_TAC THENL
       [MAP_EVERY UNDISCH_TAC [gin ptm; gin ctm] THEN
        REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_MATRIX_DET_MAT2 THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  let torus_tac =
    X_GEN_TAC `gm:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "conj" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `gl2_elliptic (f:B ring) gm`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)))))) THEN
    SUBGOAL_THEN (tin ctm) ASSUME_TAC THENL
     [REWRITE_TAC[IN_GL2_NONSPLIT_TORUS] THEN
      MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "tr" (MP_TAC o SPECL [`a:B`; `b:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] in
  REMOVE_THEN "ord" (DISJ_CASES_THEN (LABEL_TAC "ord")) THENL
   [DISJ1_TAC THEN torus_tac THEN MATCH_MP_TAC l4 THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "car" MATCH_MP_TAC; USE_THEN "ord" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!c. c IN gl2_nonsplit_torus (f:B ring) dl
        ==> ring_pow k ((theta:B^2^2->A) c) 3 = ring_1 k`
  THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN torus_tac THEN MATCH_MP_TAC l3 THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "car" MATCH_MP_TAC; FIRST_X_ASSUM MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:B ring`; `dl:B`;
    `\c:B^2^2. ring_pow k ((theta:B^2^2->A) c) 3`]
   GL2_NONSPLIT_TORUS_QUADRATIC) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:B^2^2` THEN DISCH_TAC THEN MATCH_MP_TAC RING_POW THEN
      USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`c:B^2^2`; `c':B^2^2`] THEN STRIP_TAC THEN
      USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC RING_MUL_POW THEN CONJ_TAC THEN
      USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      USE_THEN "sc" (fun th -> ASM_SIMP_TAC[th; RING_POW_ONE]);
      X_GEN_TAC `c:B^2^2` THEN DISCH_TAC THEN MATCH_MP_TAC l6 THEN
      CONJ_TAC THENL
       [USE_THEN "car" MATCH_MP_TAC; USE_THEN "ord" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC
       `~(!c. c IN gl2_nonsplit_torus (f:B ring) dl
              ==> ring_pow k ((theta:B^2^2->A) c) 3 = ring_1 k)` THEN
      MESON_TAC[]];
    DISCH_THEN(LABEL_TAC "val")] THEN
  torus_tac THEN
  REMOVE_THEN "val" (MP_TAC o SPECL [`a:B`; `b:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [MATCH_MP_TAC l3e; MATCH_MP_TAC l3n] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "car" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The trace on a lattice. Let iota : b -> k be a ring homomorphism, L a     *)
(* b-module with a finite basis bl, W a k-module and j : L -> W a b-linear   *)
(* map (W with the scalars restricted along iota) that carries bl            *)
(* injectively onto a basis of W. An endomorphism fw of W that restricts to  *)
(* fl on L has the trace iota (trace of fl).                                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_LATTICE = prove
 (`!(b:P ring) (k:A ring) (iota:P->A) (L:Q group#(P->Q->Q))
    (W:C group#(A->C->C)) (j:Q->C) bl fl fw.
        ring_homomorphism (b,k) iota /\ module b L /\ module k W /\
        FINITE bl /\ module_basis b L bl /\
        module_homomorphism b (L,restrict_scalars iota W) j /\
        (!x y. x IN bl /\ y IN bl /\ j x = j y ==> x = y) /\
        module_basis k W (IMAGE j bl) /\
        module_homomorphism b (L,L) fl /\ module_homomorphism k (W,W) fw /\
        (!x. x IN group_carrier(FST L) ==> fw (j x) = j (fl x))
        ==> module_trace k W fw = iota (module_trace b L fl)`,
  REWRITE_TAC[FORALL_PAIR_THM; restrict_scalars; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`b:P ring`; `k:A ring`; `iota:P->A`; `lg:Q group`; `ls:P->Q->Q`;
    `wg:C group`; `ws:A->C->C`; `j:Q->C`; `bl:Q->bool`; `fl:Q->Q`;
    `fw:C->C`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(bl:Q->bool) SUBSET group_carrier lg` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_BASIS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:Q->Q->P.
        !y. y IN bl
            ==> (!z. z IN bl ==> a y z IN ring_carrier b) /\
                (fl:Q->Q) y = group_sum lg bl (\z. (ls:P->Q->Q) (a y z) z)`
  (X_CHOOSE_THEN `a:Q->Q->P` (LABEL_TAC "co")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:Q` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`b:P ring`; `(lg:Q group,ls:P->Q->Q)`; `bl:Q->bool`; `(fl:Q->Q) y`]
     MODULE_BASIS_COORDINATES) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `module_homomorphism b ((lg:Q group,ls:P->Q->Q),(lg,ls)) (fl:Q->Q)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:P ring`; `(lg:Q group,ls:P->Q->Q)`; `fl:Q->Q`; `bl:Q->bool`;
    `a:Q->Q->P`] MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL
   [USE_THEN "co" (fun th -> MESON_TAC[th]); DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(wg:C group,ws:A->C->C)`; `fw:C->C`; `j:Q->C`;
    `bl:Q->bool`; `\(y:Q) (z:Q). (iota:P->A) (a y z)`]
   MODULE_TRACE_BASIS_IMAGE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`y:Q`; `z:Q`] THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `b:P ring` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "co" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(y:Q) IN bl`))) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:Q` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(fw:C->C) (j (y:Q)) = j ((fl:Q->Q) y)` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
      USE_THEN "co" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(y:Q) IN bl`))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      MP_TAC(ISPECL
       [`b:P ring`; `lg:Q group`; `ls:P->Q->Q`; `wg:C group`;
        `\(c:P). (ws:A->C->C) ((iota:P->A) c)`; `j:Q->C`; `bl:Q->bool`;
        `(a:Q->Q->P) y`] MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`\y:Q. (a:Q->Q->P) y y`; `bl:Q->bool`] o
    MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "co" (fun th -> MESON_TAC[th]);
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Transport of a group action along a module isomorphism, and onto the free *)
(* module on {i | i < n} for a module with a basis of n elements.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_TRANSPORT = prove
 (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->C->C) (fi:B->C).
        module r M /\ group_module r G N act /\
        module_isomorphism r (M,N) fi
        ==> ?act'. group_module r G M act' /\
                   group_module_homomorphism r G (M,N) (act',act) fi`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `mg:B group`; `ms:A->B->B`; `ng:C group`;
    `ns:A->C->C`; `act:K->C->C`; `fi:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[FST; SND] THEN gl2tm_action_tac THEN
  MP_TAC(ISPECL
   [`r:A ring`; `mg:B group`; `ms:A->B->B`; `ng:C group`; `ns:A->C->C`;
    `fi:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gi:C->B` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ia") (LABEL_TAC "ib")))) THEN
  SUBGOAL_THEN
   `module_homomorphism r
      ((mg:B group,ms:A->B->B),(ng:C group,ns:A->C->C)) (fi:B->C) /\
    module_homomorphism r ((ng,ns),(mg,ms)) (gi:C->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier mg ==> (fi:B->C) x IN group_carrier ng) /\
    (!y. y IN group_carrier ng ==> (gi:C->B) y IN group_carrier mg)`
  (CONJUNCTS_THEN2 (LABEL_TAC "phc") (LABEL_TAC "psc")) THENL
   [UNDISCH_TAC
     `module_homomorphism r
        ((mg:B group,ms:A->B->B),(ng:C group,ns:A->C->C)) (fi:B->C)` THEN
    UNDISCH_TAC
     `module_homomorphism r
        ((ng:C group,ns:A->C->C),(mg:B group,ms:A->B->B)) (gi:C->B)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg. gg IN group_carrier G
         ==> module_homomorphism r ((ng:C group,ns:A->C->C),(ng,ns))
               ((act:K->C->C) gg)`
  (LABEL_TAC "ah") THENL
   [UNDISCH_TAC `group_module r G (ng:C group,ns:A->C->C) (act:K->C->C)` THEN
    REWRITE_TAC[group_module] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\(gg:K) (x:B). (gi:C->B) (act gg ((fi:B->C) x))` THEN
  REWRITE_TAC[group_module; group_module_homomorphism; group_action; FST] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`gg:K`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "psc" MATCH_MP_TAC THEN USE_THEN "clo" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "phc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "phc" (fun p -> ASSUME_TAC
      (MATCH_MP p (ASSUME `(x:B) IN group_carrier mg`))) THEN
    USE_THEN "aid" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "ia" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`gg:K`; `h:K`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "phc" (fun p -> ASSUME_TAC
      (MATCH_MP p (ASSUME `(x:B) IN group_carrier mg`))) THEN
    SUBGOAL_THEN `(act:K->C->C) h ((fi:B->C) x) IN group_carrier ng`
    ASSUME_TAC THENL
     [USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ib" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_TERM_TAC THEN USE_THEN "amul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `gg:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x:B. (gi:C->B) (act (gg:K) ((fi:B->C) x))) = gi o act gg o fi`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(ng:C group,ns:A->C->C)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(ng:C group,ns:A->C->C)` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ah" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`gg:K`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "ib" MATCH_MP_TAC THEN USE_THEN "clo" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "phc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let GROUP_MODULE_FREE_MODULE_TRANSPORT = prove
 (`!(r:A ring) (G:K group) (N:C group#(A->C->C)) (act:K->C->C) bl n.
        group_module r G N act /\ bl HAS_SIZE n /\ module_basis r N bl
        ==> ?act' fi.
              group_module r G (free_module r {i:num | i < n}) act' /\
              group_module_homomorphism r G
                (free_module r {i:num | i < n},N) (act',act) fi /\
              module_isomorphism r (free_module r {i:num | i < n},N) fi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `module r (N:C group#(A->C->C))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (e:num->C) {i | i < n} = bl` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:C group#(A->C->C)`; `{i:num | i < n}`; `e:num->C`]
   MODULE_ISOMORPHISM_FREE_MODULE_INDEXED_BASIS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `free_module (r:A ring) {i:num | i < n}`;
    `N:C group#(A->C->C)`; `act:K->C->C`;
    `\c:num->A. group_sum (FST (N:C group#(A->C->C))) {i:num | i < n}
                  (\i. SND N (c i) ((e:num->C) i))`]
   GROUP_MODULE_TRANSPORT) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `act':K->(num->A)->(num->A)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `act':K->(num->A)->(num->A)` THEN
  EXISTS_TAC
   `\c:num->A. group_sum (FST (N:C group#(A->C->C))) {i:num | i < n}
                 (\i. SND N (c i) ((e:num->C) i))` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := gl2_torus_rational_saved_interface;;
type_invention_error := gl2_torus_rational_saved_invention;;
