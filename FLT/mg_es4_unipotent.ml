(* ========================================================================= *)
(* ES4: the Galois representation of a point of the Hecke algebra of         *)
(* Gamma_0(N) is unipotent on the inertia groups at a prime q that divides   *)
(* N exactly once (q different from the residue characteristic).             *)
(*                                                                           *)
(* The theorems:                                                             *)
(*   GALOIS_REP_CHARPOLY_BASE_CHANGE_ALONG:                                  *)
(*     the characteristic                                                    *)
(*     polynomial of a base change is the image of the characteristic        *)
(*     polynomial;                                                           *)
(*   GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_OF_TATE_MODULE_QUOTIENT:             *)
(*     for                                                                   *)
(*     ANY abelian group jg with an action of the Galois group by            *)
(*     homomorphisms, a representation rc in GL_2 of an integral domain b    *)
(*     and an equivariant homomorphism qm of the Tate module of jg into b^2  *)
(*     whose image has two vectors of nonzero determinant: if sg (sg x - x)  *)
(*     = sg x - x on the Tate module for the sg of the inertia groups at q,  *)
(*     then rc is unipotent on inertia at q;                                 *)
(*   MG_ES4_UNIPOTENT_ON_INERTIA_AT:                                         *)
(*     the text ES4 on the points (the last antecedent of                    *)
(*     POINTS_ES4_UNIPOTENT_ON_INERTIA_AT, FLT/datumlocal.ml, at the         *)
(*     Hecke algebra gamma0_hecke_algebra N sp), for every prime p, as a     *)
(*     schema in the types of the field k and of the ring a;                 *)
(*   MG_ES4_UNIPOTENT_ON_INERTIA_AT_ALL_PRIMES: the same in the form of the  *)
(*     tops (closed over k and p, then over N and sp), for every prime p     *)
(*     with p = 2 included and the ring on a type variable; its instances    *)
(*     MG_ES4_UNIPOTENT_ON_INERTIA_AT_TOP (the antecedents (24), (25) of     *)
(*     ML_H_ML, with ~(p = 2)) and MG_ES4_UNIPOTENT_ON_INERTIA_AT_TOP3       *)
(*     ((25), (26) of ML_H_ML3, p = 3).                                      *)
(*                                                                           *)
(* The theorems MG_ES4_.. on J_0 use two theorems of other files:            *)
(*   (E) EXISTS_GALOIS_REP_OF_POINT_TATE_MODULE_JZERO_QUOTIENT               *)
(*       (FLT/mg_e_jzero4.ml): the representation of a point exists          *)
(*       over a finite extension b, with an equivariant map qm of the Tate   *)
(*       module of J_0(N) into b^2 of rank two;                              *)
(*   (S) JZERO_INERTIA_MONODROMY_INVARIANT (FLT/mg_x0inst_tf.ml): for q      *)
(*       not dividing n, x in J_0(n q) of order prime to q and sg in an      *)
(*       inertia group at q, the point sg x - x is fixed by that inertia     *)
(*       group (the geometry of X_0(n q) at q).                              *)
(*                                                                           *)
(* How the proofs go. The quotient theorem: for z in the Tate module and sg  *)
(* in inertia put w = sg z - z; then sg w = w, and qm carries this to        *)
(* rc sg (rc sg v - v) = rc sg v - v for v = qm z. Two such v have nonzero   *)
(* determinant, so over the integral domain b the matrix rc sg has trace 2   *)
(* and determinant 1 (RING_MATRIX_CHARPOLY_UNIPOTENT_2, by Cramer's rule and *)
(* a nilpotent 2 x 2 matrix having trace 0), which for 2 x 2 matrices is     *)
(* the characteristic polynomial of 1 (RING_MATRIX_CHARPOLY_EQ_2). The main  *)
(* statement: N = n0 q with q not dividing n0; an embedding h of the         *)
(* rational field                                                            *)
(* with the Galois group of the prime subfield (MLRPC_RATIONAL_BASE); (E)    *)
(* gives b, hh, rc, qm; the components of an element of the p-adic Tate      *)
(* module have p-power order, prime to q, so (S) gives the fixed-point       *)
(* identity on the Tate module (MG_ES4_TATE_INERTIA) and the quotient        *)
(* theorem makes rc unipotent on inertia at q (MG_ES4_QUOTIENT_UNIPOTENT).   *)
(* The base change of rho along hh has the Frobenius traces and determinants *)
(* of rc outside sp, so it is unipotent on inertia at q with rc              *)
(* (GALOIS_REP_ADIC_UNIPOTENT_ON_INERTIA_AT_OF_FROBENIUS, which needs no     *)
(* density antecedent), and hh is injective, so rho is                       *)
(* (GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINT): together                      *)
(* GALOIS_REP_ADIC_UNIPOTENT_ON_INERTIA_AT_DESCENT.                          *)
(*                                                                           *)
(* The first section holds general lemmas: RING_VECTOR_GROUP_DIV,            *)
(* TATE_MODULE_MAP_COMPONENTWISE, INTEGRAL_DOMAIN_CRAMER_2,                  *)
(* INTEGRAL_DOMAIN_UNIPOTENT_TRACE_DET_2,                                    *)
(* RING_MATRIX_CHARPOLY_UNIPOTENT_2; further on                              *)
(* GALOIS_REP_ADIC_UNIPOTENT_ON_INERTIA_AT_DESCENT and                       *)
(* LOCAL_RING_HOMOMORPHISM_IMAGE_MAXIMAL_IDEAL.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 18 theorems of this file are kept.  *)

(* Loading. The needs lines, with what the text cites from the files that
   they bring first. The calls of prioritize before a needs line leave the
   numeral priorities under which the files that the line newly reads
   start. *)

let mg_es4_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The theorems (S) and (E) of the header; and jzero, tate_module,
   prime_to_torsion, qbar_setting, gamma0_hecke_algebra, heckerest,
   galois_rep_unipotent_on_inertia_at,
   GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINT (galrepcond.ml),
   GALOIS_REP_ADIC_BASE_CHANGE (galrep.ml), IN_TATE_MODULE,
   TATE_MODULE_MAP_EXISTS (curvetatepair.ml), the 2 x 2 matrices of
   Library/matrix_groups.ml *)
type_invention_error := false;;
needs "FLT/mg_x0inst_tf.ml";;
type_invention_error := false;;
needs "FLT/mg_e_jzero4.ml";;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/toricdichotomy.ml";;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_transport.ml";;
type_invention_error := false;;
needs "FLT/mf_newformnotions.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* GALOIS_REP_ADIC_UNIPOTENT_ON_INERTIA_AT_OF_FROBENIUS *)
needs "FLT/galrepfrob.ml";;
type_invention_error := false;;
(* MLRPC_RATIONAL_BASE, MLRPC_GALOIS_BASE_EQ *)
needs "FLT/ml_aut_repchi_rel.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* GALOIS_GROUP_JZERO_HOMOMORPHISM *)
needs "FLT/eisquotient.ml";;

let mg_es4_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two helpers for the tactics: a test for a constant in an assumption, and  *)
(* the variable of a given name in the goal (the elements of J_0 have a long *)
(* type).                                                                    *)
(* ------------------------------------------------------------------------- *)

let mg_es4_has (s:string) (th:thm) : bool =
  can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl th);;

let mg_es4_var (s:string) (ttac:term->tactic) : tactic =
  fun (asl,w) ->
    let vs = itlist (union o frees o concl o snd) asl (frees w) in
    ttac (find (fun v -> fst(dest_var v) = s) vs) (asl,w);;

(* ========================================================================= *)
(* Vectors, Tate modules, 2 x 2 matrices over an integral domain.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The difference in the group of column vectors is componentwise.           *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_GROUP_DIV = prove
 (`!(r:A ring) (u:A^N) (w:A^N).
        group_div (ring_vector_group r) u w =
        lambda i. ring_sub r (u$i) (w$i)`,
  REWRITE_TAC[group_div; RING_VECTOR_GROUP] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_sub]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism of abelian groups acts on the Tate modules componentwise   *)
(* (the map t of TATE_MODULE_MAP_EXISTS, here by its values).                *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_MAP_COMPONENTWISE = prove
 (`!(jg:A group) (jg':B group) p (f:A->B) x.
        abelian_group jg /\ abelian_group jg' /\
        group_homomorphism (jg,jg') f /\
        x IN group_carrier(tate_module jg p)
        ==> (\n. f (x n)) IN group_carrier(tate_module jg' p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`jg:A group`; `jg':B group`; `p:num`; `f:A->B`]
    TATE_MODULE_MAP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(num->A)->num->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(\n. (f:A->B) ((x:num->A) n)) = (t:(num->A)->num->B) x`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Cramer's rule for two homogeneous equations over an integral domain: if   *)
(* x v1 + y v2 = 0 and x w1 + y w2 = 0 with v1 w2 - v2 w1 not 0, then x = 0  *)
(* and y = 0. And the entries a, b, c, d of a 2 x 2 matrix m with            *)
(* (m - 1) (m - 1) = 0 over an integral domain have a + d = 2 and            *)
(* a d - b c = 1.                                                            *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_DOMAIN_CRAMER_2 = prove
 (`!(r:A ring) x y v1 v2 w1 w2.
        integral_domain r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        v1 IN ring_carrier r /\ v2 IN ring_carrier r /\
        w1 IN ring_carrier r /\ w2 IN ring_carrier r /\
        ~(ring_sub r (ring_mul r v1 w2) (ring_mul r v2 w1) = ring_0 r) /\
        ring_add r (ring_mul r x v1) (ring_mul r y v2) = ring_0 r /\
        ring_add r (ring_mul r x w1) (ring_mul r y w2) = ring_0 r
        ==> x = ring_0 r /\ y = ring_0 r`,
  CONV_TAC(EQT_INTRO o INTEGRAL_DOMAIN_RULE));;

let INTEGRAL_DOMAIN_UNIPOTENT_TRACE_DET_2 = prove
 (`!(r:A ring) a b c d.
        integral_domain r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_add r (ring_mul r (ring_sub r a (ring_1 r))
                               (ring_sub r a (ring_1 r)))
                   (ring_mul r b c) = ring_0 r /\
        ring_mul r b (ring_add r (ring_sub r a (ring_1 r))
                                 (ring_sub r d (ring_1 r))) = ring_0 r /\
        ring_mul r c (ring_add r (ring_sub r a (ring_1 r))
                                 (ring_sub r d (ring_1 r))) = ring_0 r /\
        ring_add r (ring_mul r (ring_sub r d (ring_1 r))
                               (ring_sub r d (ring_1 r)))
                   (ring_mul r b c) = ring_0 r
        ==> ring_add r a d = ring_add r (ring_1 r) (ring_1 r) /\
            ring_sub r (ring_mul r a d) (ring_mul r b c) = ring_1 r`,
  CONV_TAC(EQT_INTRO o INTEGRAL_DOMAIN_RULE));;

(* ------------------------------------------------------------------------- *)
(* A 2 x 2 matrix mt over an integral domain with mt (mt v - v) = mt v - v   *)
(* for two vectors v, w of nonzero determinant has the characteristic        *)
(* polynomial of the identity (the lemma on a linear map f with              *)
(* (f - 1)(f - 1) = 0, for matrices, with the two vectors in the place of    *)
(* all; the module form is MODULE_CHARPOLY_UNIPOTENT_DIM_2 of                *)
(* FLT/moduletracedet.ml). The local lemma is the statement in the           *)
(* entries.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_CHARPOLY_UNIPOTENT_2 =
  let lemma = prove
   (`!(r:A ring) a b c d v1 v2 w1 w2.
        integral_domain r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        v1 IN ring_carrier r /\ v2 IN ring_carrier r /\
        w1 IN ring_carrier r /\ w2 IN ring_carrier r /\
        ~(ring_sub r (ring_mul r v1 w2) (ring_mul r v2 w1) = ring_0 r) /\
        ring_add r
         (ring_mul r a
           (ring_sub r (ring_add r (ring_mul r a v1) (ring_mul r b v2)) v1))
         (ring_mul r b
           (ring_sub r (ring_add r (ring_mul r c v1) (ring_mul r d v2)) v2)) =
        ring_sub r (ring_add r (ring_mul r a v1) (ring_mul r b v2)) v1 /\
        ring_add r
         (ring_mul r c
           (ring_sub r (ring_add r (ring_mul r a v1) (ring_mul r b v2)) v1))
         (ring_mul r d
           (ring_sub r (ring_add r (ring_mul r c v1) (ring_mul r d v2)) v2)) =
        ring_sub r (ring_add r (ring_mul r c v1) (ring_mul r d v2)) v2 /\
        ring_add r
         (ring_mul r a
           (ring_sub r (ring_add r (ring_mul r a w1) (ring_mul r b w2)) w1))
         (ring_mul r b
           (ring_sub r (ring_add r (ring_mul r c w1) (ring_mul r d w2)) w2)) =
        ring_sub r (ring_add r (ring_mul r a w1) (ring_mul r b w2)) w1 /\
        ring_add r
         (ring_mul r c
           (ring_sub r (ring_add r (ring_mul r a w1) (ring_mul r b w2)) w1))
         (ring_mul r d
           (ring_sub r (ring_add r (ring_mul r c w1) (ring_mul r d w2)) w2)) =
        ring_sub r (ring_add r (ring_mul r c w1) (ring_mul r d w2)) w2
        ==> ring_add r a d = ring_add r (ring_1 r) (ring_1 r) /\
            ring_sub r (ring_mul r a d) (ring_mul r b c) = ring_1 r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`; `c:A`; `d:A`]
      INTEGRAL_DOMAIN_UNIPOTENT_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ONCE_REWRITE_TAC[TAUT
     `p1 /\ p2 /\ p3 /\ p4 <=> (p1 /\ p2) /\ (p3 /\ p4)`] THEN
    CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_CRAMER_2 THEN
    MAP_EVERY EXISTS_TAC [`v1:A`; `v2:A`; `w1:A`; `w2:A`] THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_1] THEN
    CONJ_TAC THEN RING_TAC) in
  prove
   (`!(r:A ring) (mt:A^2^2) (v:A^2) (w:A^2).
        integral_domain r /\ ring_matrix r mt /\
        ring_vector r v /\ ring_vector r w /\
        ~(ring_sub r (ring_mul r (v$1) (w$2)) (ring_mul r (v$2) (w$1)) =
          ring_0 r) /\
        ring_matrix_vector_mul r mt
         (lambda i. ring_sub r (ring_matrix_vector_mul r mt v$i) (v$i)) =
        (lambda i. ring_sub r (ring_matrix_vector_mul r mt v$i) (v$i)) /\
        ring_matrix_vector_mul r mt
         (lambda i. ring_sub r (ring_matrix_vector_mul r mt w$i) (w$i)) =
        (lambda i. ring_sub r (ring_matrix_vector_mul r mt w$i) (w$i))
        ==> ring_matrix_charpoly r mt =
            ring_matrix_charpoly r (ring_matrix_1 r:A^2^2)`,
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `mt:A^2^2`; `ring_matrix_1 r:A^2^2`]
      RING_MATRIX_CHARPOLY_EQ_2) THEN
    ASM_REWRITE_TAC[RING_MATRIX_1] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_MATRIX_DET_1] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_1] THEN
    SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH] THEN
    SUBGOAL_THEN
     `ring_vector r
       ((lambda i. ring_sub r (ring_matrix_vector_mul r (mt:A^2^2) v$i)
                             (v$i)):A^2) /\
      ring_vector r
       ((lambda i. ring_sub r (ring_matrix_vector_mul r (mt:A^2^2) w$i)
                             (w$i)):A^2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_VECTOR_LAMBDA_SUB THEN
      ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(mt:A^2^2)$1$1 IN ring_carrier r /\ mt$1$2 IN ring_carrier r /\
      mt$2$1 IN ring_carrier r /\ mt$2$2 IN ring_carrier r /\
      (v:A^2)$1 IN ring_carrier r /\ v$2 IN ring_carrier r /\
      (w:A^2)$1 IN ring_carrier r /\ w$2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY (MP_TAC o ASSUME)
       [`ring_matrix r (mt:A^2^2)`; `ring_vector r (v:A^2)`;
        `ring_vector r (w:A^2)`] THEN
      REWRITE_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2;
                  FORALL_1_2_2] THEN
      CONV_TAC TAUT;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [CART_EQ] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_1_2] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2; LAMBDA_BETA;
                 DIMINDEX_2; ARITH] THEN
    STRIP_TAC THEN MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC
     [`(v:A^2)$1`; `(v:A^2)$2`; `(w:A^2)$1`; `(w:A^2)$2`] THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unipotence on inertia of a quotient of a Tate module. jg is any abelian   *)
(* group on which the Galois group acts by homomorphisms act sg, and the     *)
(* Tate module of jg has the componentwise action.                           *)
(* Here qm is a homomorphism of the Tate module into b^2 that carries the    *)
(* action to rc and has two images of nonzero determinant, b an integral     *)
(* domain (the form in which                                                 *)
(* EXISTS_GALOIS_REP_OF_POINT_TATE_MODULE_JZERO_QUOTIENT gives the map).     *)
(* ------------------------------------------------------------------------- *)

(* The statement in the form described above: a homomorphism of the Tate     *)
(* module into b^2 with two images of nonzero determinant.                   *)
let GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_OF_TATE_MODULE_QUOTIENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (jg:C group) (act:(B->B)->C->C) p
    (b:R ring) (rc:(B->B)->R^2^2) (qm:(num->C)->R^2) q.
        integral_domain b /\ abelian_group jg /\
        (!sg. sg IN group_carrier(galois_group (k,l) h)
              ==> group_homomorphism (jg,jg) (act sg)) /\
        group_homomorphism
          (galois_group (k,l) h,general_linear_group b) rc /\
        group_homomorphism (tate_module jg p,ring_vector_group b) qm /\
        (!sg x. sg IN group_carrier(galois_group (k,l) h) /\
                x IN group_carrier(tate_module jg p)
                ==> qm (\n. act sg (x n)) =
                    ring_matrix_vector_mul b (rc sg) (qm x)) /\
        (!v m sg x.
            valuation_lies_over l (v,m) q /\
            sg IN group_carrier
                   (inertia_group (k,l) h (subring_generated l v) m) /\
            x IN group_carrier(tate_module jg p)
            ==> (\n. act sg (group_div jg (act sg (x n)) (x n))) =
                (\n. group_div jg (act sg (x n)) (x n))) /\
        (?x y. x IN group_carrier(tate_module jg p) /\
               y IN group_carrier(tate_module jg p) /\
               ~(ring_sub b (ring_mul b (qm x$1) (qm y$2))
                            (ring_mul b (qm x$2) (qm y$1)) = ring_0 b))
        ==> galois_rep_unipotent_on_inertia_at (k,l) h b rc q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `sg:B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      mg_es4_has "inertia_group" th && not(is_forall(concl th)))) THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix b ((rc:(B->B)->R^2^2) sg)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (k:A ring,l:B ring) h` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (jg:C group,jg) ((act:(B->B)->C->C) sg)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(tate_module (jg:C group) p)
        ==> ring_vector b ((qm:(num->C)->R^2) u)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `group_homomorphism (tate_module (jg:C group) p,ring_vector_group b)
                         (qm:(num->C)->R^2)`) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(tate_module (jg:C group) p)
        ==> ring_matrix_vector_mul b ((rc:(B->B)->R^2^2) sg)
             (lambda i. ring_sub b
                         (ring_matrix_vector_mul b (rc sg) (qm z)$i)
                         ((qm:(num->C)->R^2) z$i)) =
            (lambda i. ring_sub b
                        (ring_matrix_vector_mul b (rc sg) (qm z)$i)
                        (qm z$i))`
  ASSUME_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_MATRIX_CHARPOLY_UNIPOTENT_2 THEN
    MAP_EVERY EXISTS_TAC
     [`(qm:(num->C)->R^2) x`; `(qm:(num->C)->R^2) y`] THEN
    ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `z:num->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\n. (act:(B->B)->C->C) sg ((z:num->C) n)) IN
    group_carrier(tate_module jg p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`jg:C group`; `jg:C group`; `p:num`;
                   `(act:(B->B)->C->C) sg`; `z:num->C`]
      TATE_MODULE_MAP_COMPONENTWISE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `w:num->C =
    \n. group_div jg ((act:(B->B)->C->C) sg ((z:num->C) n)) (z n)` THEN
  SUBGOAL_THEN
   `(w:num->C) IN group_carrier(tate_module jg p) /\
    (qm:(num->C)->R^2) w =
    (lambda i. ring_sub b
                (ring_matrix_vector_mul b ((rc:(B->B)->R^2^2) sg)
                                          (qm (z:num->C))$i)
                (qm z$i))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `w = group_div (tate_module jg p)
                    (\n. (act:(B->B)->C->C) sg ((z:num->C) n)) z`
    SUBST1_TAC THENL
     [EXPAND_TAC "w" THEN
      REWRITE_TAC[group_div; TATE_MODULE_MUL_ID; TATE_MODULE_INV];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`tate_module (jg:C group) p`; `ring_vector_group b:(R^2)group`;
      `qm:(num->C)->R^2`] GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\n. (act:(B->B)->C->C) sg ((z:num->C) n)`; `z:num->C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_VECTOR_GROUP_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\n. (act:(B->B)->C->C) sg ((w:num->C) n)) = w`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    FIRST_X_ASSUM(MP_TAC o
      SPECL [`v:B->bool`; `m:B->bool`; `sg:B->B`; `z:num->C`] o
      check (fun th ->
        is_forall(concl th) && mg_es4_has "inertia_group" th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sg:B->B`; `w:num->C`] o
    check (fun th ->
      is_forall(concl th) && mg_es4_has "ring_matrix_vector_mul" th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ========================================================================= *)
(* Descent of unipotence on inertia along an injective ring homomorphism.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let hh : a -> b be an injective ring homomorphism that maps the ideal j   *)
(* into jb (b local and noetherian, jb proper), r1 adic over (a,j) and r2    *)
(* adic over (b,jb), such that outside a finite set ps of primes the traces  *)
(* and determinants of r2 at the Frobenius elements are the images of those  *)
(* of r1. If r2 is unipotent on inertia at q, so is r1: the base change of   *)
(* r1 along hh is adic (GALOIS_REP_ADIC_BASE_CHANGE) and has the Frobenius   *)
(* polynomials of r2, hence the unipotence of r2                             *)
(* (GALOIS_REP_ADIC_UNIPOTENT_ON_INERTIA_AT_OF_FROBENIUS), and unipotence    *)
(* comes back along the injective hh                                         *)
(* (GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINT, with the same map twice).      *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ADIC_UNIPOTENT_ON_INERTIA_AT_DESCENT = prove
 (`!(k:A ring) (a:R ring) j (b:S ring) jb (hh:R->S)
    (r1:(A->A)->R^2^2) (r2:(A->A)->S^2^2) ps q.
        ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        local_ring b /\ noetherian_ring b /\ proper_ideal b jb /\
        ring_ideal a j /\ ring_homomorphism (a,b) hh /\
        IMAGE hh j SUBSET jb /\
        (!x. x IN ring_carrier a /\ hh x = ring_0 b ==> x = ring_0 a) /\
        galois_rep_adic (subfield_generated k {},k) I a j r1 /\
        galois_rep_adic (subfield_generated k {},k) I b jb r2 /\
        FINITE ps /\
        (!l v m fb.
            prime l /\ ~(l IN ps) /\ valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l fb
            ==> ring_matrix_trace b (r2 fb) =
                hh (ring_matrix_trace a (r1 fb)) /\
                ring_matrix_det b (r2 fb) =
                hh (ring_matrix_det a (r1 fb))) /\
        galois_rep_unipotent_on_inertia_at
          (subfield_generated k {},k) I b r2 q
        ==> galois_rep_unipotent_on_inertia_at
              (subfield_generated k {},k) I a r1 q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group (subfield_generated (k:A ring) {},k) I,
      general_linear_group a) (r1:(A->A)->R^2^2) /\
    group_homomorphism
     (galois_group (subfield_generated (k:A ring) {},k) I,
      general_linear_group b) (r2:(A->A)->S^2^2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (MP_TAC o ASSUME)
     [`galois_rep_adic (subfield_generated (k:A ring) {},k) I
         (a:R ring) j (r1:(A->A)->R^2^2)`;
      `galois_rep_adic (subfield_generated (k:A ring) {},k) I
         (b:S ring) jb (r2:(A->A)->S^2^2)`] THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l v m fb.
        is_frobenius_at (subfield_generated (k:A ring) {},k) I (v,m) l fb
        ==> ring_matrix a ((r1:(A->A)->R^2^2) fb) /\
            ring_matrix b ((r2:(A->A)->S^2^2) fb)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (mg_es4_has "is_frobenius_at")) THEN
    REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_unipotent_on_inertia_at
      (subfield_generated (k:A ring) {},k) I (b:S ring)
      (\sg. ring_matrix_map (hh:R->S) ((r1:(A->A)->R^2^2) sg)) q`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `b:S ring`; `jb:S->bool`;
      `\sg. ring_matrix_map (hh:R->S) ((r1:(A->A)->R^2^2) sg)`;
      `r2:(A->A)->S^2^2`; `ps:num->bool`]
     GALOIS_REP_ADIC_UNIPOTENT_ON_INERTIA_AT_OF_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
        MAP_EVERY EXISTS_TAC [`a:R ring`; `j:R->bool`] THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ASSUME `proper_ideal (b:S ring) jb`) THEN
        SIMP_TAC[proper_ideal];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC
       [`l:num`; `v:A->bool`; `m:A->bool`; `fb:A->A`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o
        SPECL [`l:num`; `v:A->bool`; `m:A->bool`; `fb:A->A`] o
        check (fun th ->
          is_forall(concl th) && mg_es4_has "ring_matrix" th)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o
        SPECL [`l:num`; `v:A->bool`; `m:A->bool`; `fb:A->A`] o
        check (fun th ->
          is_forall(concl th) && mg_es4_has "ring_matrix_trace" th)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`b:S ring`;
        `ring_matrix_map (hh:R->S) ((r1:(A->A)->R^2^2) fb)`;
        `(r2:(A->A)->S^2^2) fb`] RING_MATRIX_CHARPOLY_EQ_2) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
        EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_MAP; RING_MATRIX_DET_MAP];
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[CONJUNCT1 th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `a:R ring`;
    `b:S ring`; `hh:R->S`; `b:S ring`; `hh:R->S`; `r1:(A->A)->R^2^2`;
    `q:num`] GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The root: ES4 on the points of the Hecke algebra of Gamma_0(N).           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A homomorphism of local rings that reflects units maps the maximal ideal  *)
(* into the maximal ideal.                                                   *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RING_HOMOMORPHISM_IMAGE_MAXIMAL_IDEAL = prove
 (`!(a:A ring) j (b:B ring) jb (hh:A->B).
        local_ring a /\ maximal_ideal a j /\
        local_ring b /\ maximal_ideal b jb /\
        ring_homomorphism (a,b) hh /\
        (!x. x IN ring_carrier a /\ ring_unit b (hh x) ==> ring_unit a x)
        ==> IMAGE hh j SUBSET jb`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `j = {x:A | x IN ring_carrier a /\ ~(ring_unit a x)} /\
    jb = {y:B | y IN ring_carrier b /\ ~(ring_unit b y)}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The setting: if q divides N and q^2 does not, then N = n0 q with n0 not   *)
(* 0 and not divisible by q; the facts on a discrete valuation ring with its *)
(* maximal ideal that the cited theorems ask for; J_0 is an abelian group    *)
(* (the argument inside MODULE_HECKE_MODULE_BAR, FLT/jzerohecke.ml).         *)
(* ------------------------------------------------------------------------- *)

let MG_ES4_LEVEL = prove
 (`!N q. q divides N /\ ~(q EXP 2 divides N)
         ==> ?n0. N = n0 * q /\ ~(n0 = 0) /\ ~(q divides n0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DIVIDES_DIV_MULT]) THEN
  ABBREV_TAC `n0 = N DIV q` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  EXISTS_TAC `n0:num` THEN REWRITE_TAC[] THEN
  CONJ_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[EXP_2] THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_0];
    MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[DIVIDES_REFL]]);;

let MG_ES4_RING_FACTS = prove
 (`!(a:A ring) j.
        DVR a /\ maximal_ideal a j
        ==> integral_domain a /\ local_ring a /\ noetherian_ring a /\
            proper_ideal a j /\ ring_ideal a j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DVR] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN; PID_IMP_NOETHERIAN_RING;
               MAXIMAL_IMP_PROPER_IDEAL; MAXIMAL_IMP_RING_IDEAL]);;

let MG_ES4_ABELIAN_JZERO = prove
 (`!(k:B ring) (h:real->B) n. field k ==> abelian_group(jzero k h n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jzero] THEN
  MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
  REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
  MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* (S) on the Tate module. For q not dividing n0 and p a prime               *)
(* other than q, an element x of the p-adic Tate module of J_0(n0 q) and sg  *)
(* in an inertia group at q: sg (sg x - x) = sg x - x. The components of x   *)
(* have order dividing a power of p, which is prime to q, and                *)
(* JZERO_INERTIA_MONODROMY_INVARIANT applies to each of them.                *)
(* ------------------------------------------------------------------------- *)

let MG_ES4_TATE_INERTIA = prove
 (`!(k:B ring) (h:real->B) p n0 q v m sg x.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        prime p /\ prime q /\ ~(q = p) /\ ~(n0 = 0) /\ ~(q divides n0) /\
        valuation_lies_over k (v,m) q /\
        sg IN group_carrier
               (inertia_group (rational_field,k) h
                  (subring_generated k v) m) /\
        x IN group_carrier(tate_module (jzero k h (n0 * q)) p)
        ==> (\n. IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) sg)))
                 (group_div (jzero k h (n0 * q))
                    (IMAGE (frag_extend (frag_of o
                       IMAGE (laurent_coeffmap (k,k) sg))) (x n))
                    (x n))) =
            (\n. group_div (jzero k h (n0 * q))
                    (IMAGE (frag_extend (frag_of o
                       IMAGE (laurent_coeffmap (k,k) sg))) (x n))
                    (x n))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `n:num` THEN BETA_TAC THEN
  SUBGOAL_THEN `abelian_group(jzero (k:B ring) (h:real->B) (n0 * q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MG_ES4_ABELIAN_JZERO THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`jzero (k:B ring) (h:real->B) (n0 * q)`; `p:num`]
    IN_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> mg_es4_var "x" (fun x -> MP_TAC(SPEC x th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  STRIP_TAC THEN
  mg_es4_var "x" (fun x ->
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `n0:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `sg:B->B`; mk_comb(x,`n:num`)]
        JZERO_INERTIA_MONODROMY_INVARIANT)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[prime_to_torsion] THEN EXISTS_TAC `p EXP n` THEN
    ASM_SIMP_TAC[EXP_LT_0; PRIME_IMP_NZ] THEN
    ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(MP_TAC o SPEC `sg:B->B`) THEN
  ASM_REWRITE_TAC[group_div]);;

(* ------------------------------------------------------------------------- *)
(* The representation of (E) is unipotent on inertia at q: the quotient      *)
(* theorem at the abelian group J_0(n0 q) with the action of the Galois      *)
(* group on divisor classes (a homomorphism:                                 *)
(* GALOIS_GROUP_JZERO_HOMOMORPHISM) and the inertia identity                 *)
(* MG_ES4_TATE_INERTIA. The Galois group and the inertia groups over the     *)
(* rational field with the embedding h are those over the prime subfield     *)
(* (MLRPC_GALOIS_BASE_EQ).                                                   *)
(* ------------------------------------------------------------------------- *)

let MG_ES4_QUOTIENT_UNIPOTENT = prove
 (`!(k:B ring) (h:real->B) p n0 q (b:R ring) (rc:(B->B)->R^2^2) qm.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        galois_group (rational_field,k) h =
        galois_group (subfield_generated k {},k) I /\
        prime p /\ prime q /\ ~(q = p) /\ ~(n0 = 0) /\ ~(q divides n0) /\
        integral_domain b /\
        group_homomorphism
          (galois_group (subfield_generated k {},k) I,
           general_linear_group b) rc /\
        group_homomorphism
          (tate_module (jzero k h (n0 * q)) p,ring_vector_group b) qm /\
        (!sg x. sg IN group_carrier
                       (galois_group (subfield_generated k {},k) I) /\
                x IN group_carrier(tate_module (jzero k h (n0 * q)) p)
                ==> qm (\n. IMAGE (frag_extend (frag_of o
                              IMAGE (laurent_coeffmap (k,k) sg))) (x n)) =
                    ring_matrix_vector_mul b (rc sg) (qm x)) /\
        (?x y. x IN group_carrier(tate_module (jzero k h (n0 * q)) p) /\
               y IN group_carrier(tate_module (jzero k h (n0 * q)) p) /\
               ~(ring_sub b (ring_mul b (qm x$1) (qm y$2))
                            (ring_mul b (qm x$2) (qm y$1)) = ring_0 b))
        ==> galois_rep_unipotent_on_inertia_at
              (subfield_generated k {},k) I b rc q`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(jzero (k:B ring) (h:real->B) (n0 * q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MG_ES4_ABELIAN_JZERO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  mg_es4_var "qm" (fun qm ->
    MP_TAC(ISPECL
     [`subfield_generated (k:B ring) {}`; `k:B ring`; `I:B->B`;
      `jzero (k:B ring) (h:real->B) (n0 * q)`;
      `\sg. IMAGE (frag_extend (frag_of o
              IMAGE (laurent_coeffmap (k:B ring,k) sg)))`;
      `p:num`; `b:R ring`; `rc:(B->B)->R^2^2`; qm; `q:num`]
     GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_OF_TATE_MODULE_QUOTIENT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `sg:B->B`] THEN
    GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MG_ES4_TATE_INERTIA THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v:B->bool`; `m:B->bool`] THEN
    FIRST_ASSUM(fun th ->
      ASM_REWRITE_TAC[MATCH_MP MLRPC_GALOIS_BASE_EQ th])]);;

(* ------------------------------------------------------------------------- *)
(* ES4: the statement on the points of the Hecke algebra: the last           *)
(* antecedent of POINTS_ES4_UNIPOTENT_ON_INERTIA_AT at the Hecke algebra     *)
(* gamma0_hecke_algebra N sp with ev l = chi (heckerest N (hecke l 2)), for  *)
(* every prime p (also p = 2), with the type variables B (the field) and P   *)
(* (the ring of the point).                                                  *)
(* ------------------------------------------------------------------------- *)

(* The main statement, for any ring homomorphism chi of the Hecke algebra    *)
(* into the ring; sp holds p and the primes that divide N.                   *)
let MG_ES4_UNIPOTENT_ON_INERTIA_AT = prove
 (`!(k:B ring) (p:num) (N:num) (sp:num->bool).
    qbar_setting k /\ prime p /\ FINITE sp /\ p IN sp /\
    (!q. prime q /\ q divides N ==> q IN sp)
    ==> !(a:P ring) j ev chi.
          DVR a /\ maximal_ideal a j /\ adically_complete a j /\
          FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
          ring_of_num a p IN j /\
          ring_homomorphism (gamma0_hecke_algebra N sp,a) chi /\
          (!l. ev l = chi (heckerest N (hecke l 2)))
          ==> !rho:(B->B)->P^2^2.
                galois_rep_adic (subfield_generated k {},k) I a j rho /\
                (!l v m f.
                    prime l /\ ~(l divides N) /\ ~(l IN sp) /\
                    valuation_lies_over k (v,m) l /\
                    is_frobenius_at (subfield_generated k {},k) I (v,m) l f
                    ==> ring_matrix_trace a (rho f) = ev l /\
                        ring_matrix_det a (rho f) = ring_of_num a l)
                ==> !q. prime q /\ q divides N /\ ~(q EXP 2 divides N) /\
                        ~(q = p)
                        ==> galois_rep_unipotent_on_inertia_at
                              (subfield_generated k {},k) I a rho q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "lev" o check (is_forall o concl)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "ev" o GSYM o check (mg_es4_has "heckerest")) THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frho")) THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  (* the level is n0 q *)
  MP_TAC(SPECL [`N:num`; `q:num`] MG_ES4_LEVEL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  (* the rational field in k *)
  MP_TAC(ISPEC `k:B ring` MLRPC_RATIONAL_BASE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->B` STRIP_ASSUME_TAC) THEN
  (* (E) *)
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `p:num`; `(n0:num) * q`; `sp:num->bool`]
   EXISTS_GALOIS_REP_OF_POINT_TATE_MODULE_JZERO_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  mg_es4_var "chi" (fun chi ->
    DISCH_THEN(MP_TAC o ISPECL [`a:P ring`; `j:P->bool`; `ev:num->P`; chi]))
  THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_X_ASSUM(LABEL_TAC "frc" o check (fun th ->
    is_forall(concl th) && mg_es4_has "ring_matrix_trace" th)) THEN
  (* the rings *)
  MP_TAC(ISPECL [`a:P ring`; `j:P->bool`] MG_ES4_RING_FACTS) THEN
  MP_TAC(ISPECL [`b:(num->P)ring`; `jb:(num->P)->bool`]
    MG_ES4_RING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:P ring`; `j:P->bool`; `b:(num->P)ring`; `jb:(num->P)->bool`;
    `hh:P->num->P`] LOCAL_RING_HOMOMORPHISM_IMAGE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the representation of (E) is unipotent on inertia at q *)
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group (subfield_generated (k:B ring) {},k) I,
      general_linear_group b) (rc:(B->B)->(num->P)^2^2)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `galois_rep_adic (subfield_generated (k:B ring) {},k) I
        (b:(num->P)ring) jb (rc:(B->B)->(num->P)^2^2)`) THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_unipotent_on_inertia_at
      (subfield_generated (k:B ring) {},k) I
      (b:(num->P)ring) (rc:(B->B)->(num->P)^2^2) q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MG_ES4_QUOTIENT_UNIPOTENT THEN
    MAP_EVERY (fun s -> mg_es4_var s EXISTS_TAC) ["h"; "p"; "n0"; "qm"] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the descent to rho *)
  MP_TAC(ISPECL
   [`k:B ring`; `a:P ring`; `j:P->bool`; `b:(num->P)ring`;
    `jb:(num->P)->bool`; `hh:P->num->P`; `rho:(B->B)->P^2^2`;
    `rc:(B->B)->(num->P)^2^2`; `sp:num->bool`; `q:num`]
   GALOIS_REP_ADIC_UNIPOTENT_ON_INERTIA_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:B->bool`; `m:B->bool`; `fb:B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(l divides (n0:num) * q)` ASSUME_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "lev" (MP_TAC o SPEC `l:num`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "frho" (MP_TAC o
    SPECL [`l:num`; `v:B->bool`; `m:B->bool`; `fb:B->B`]) THEN
  REMOVE_THEN "frc" (MP_TAC o
    SPECL [`l:num`; `v:B->bool`; `m:B->bool`; `fb:B->B`]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`a:P ring`; `b:(num->P)ring`; `hh:P->num->P`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The same in the form of the tops, for EVERY prime p (p = 2 included) and  *)
(* with the ring of the point on the type variable P: closed over k and p    *)
(* under qbar_setting k and prime p, then over N and sp. The proof above     *)
(* uses of p only that it is a prime other than q. The statements at the     *)
(* rings on num->num->complex->bool and those of the tops are its type       *)
(* instances.                                                                *)
(* ------------------------------------------------------------------------- *)

let MG_ES4_UNIPOTENT_ON_INERTIA_AT_ALL_PRIMES = prove
 (`!(k:B ring) (p:num).
    qbar_setting k /\ prime p
    ==> !N sp.
          FINITE sp /\ p IN sp /\ (!q. prime q /\ q divides N ==> q IN sp)
          ==> !(a:P ring) j ev chi.
                DVR a /\ maximal_ideal a j /\ adically_complete a j /\
                FINITE(ring_carrier(quotient_ring a j)) /\
                ring_char a = 0 /\ ring_of_num a p IN j /\
                ring_homomorphism (gamma0_hecke_algebra N sp,a) chi /\
                (!l. ev l = chi (heckerest N (hecke l 2)))
                ==> !rho:(B->B)->P^2^2.
                      galois_rep_adic (subfield_generated k {},k) I a j rho /\
                      (!l v m f.
                          prime l /\ ~(l divides N) /\ ~(l IN sp) /\
                          valuation_lies_over k (v,m) l /\
                          is_frobenius_at (subfield_generated k {},k) I
                            (v,m) l f
                          ==> ring_matrix_trace a (rho f) = ev l /\
                              ring_matrix_det a (rho f) = ring_of_num a l)
                      ==> !q. prime q /\ q divides N /\
                              ~(q EXP 2 divides N) /\ ~(q = p)
                              ==> galois_rep_unipotent_on_inertia_at
                                    (subfield_generated k {},k) I a rho q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:B ring`; `p:num`; `N:num`; `sp:num->bool`]
    MG_ES4_UNIPOTENT_ON_INERTIA_AT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two instances that the tops take: the antecedents (24), (25) of       *)
(* ML_H_ML (closed over k and p under qbar_setting k, prime p, ~(p = 2)) and *)
(* (25), (26) of ML_H_ML3 (p = 3).                                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_es4_saved_interface;;
type_invention_error := mg_es4_saved_tie;;
