(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE LEVEL OF A POINT WHOSE      *)
(* REPRESENTATION IS UNIPOTENT AT THE INSERTED PRIMES (the lemma behind the  *)
(* strong tie; the tie itself is ML_XI_TIE_LEVEL of                          *)
(* FLT/ml_aut_xi_tie.ml).                                                    *)
(*                                                                           *)
(* The setting of the tie is the corner of the localized cohomology of       *)
(* Gamma_0(N) at a level with primes of line type and its image ring (Ti,    *)
(* sT, eI), as in FLT/ml_aut_cornermult_ln.ml; INs is a finite set of        *)
(* primes q = 1 mod p with q^2 | N, m their product. The positive lemma for  *)
(* the central element (ML_XI_POSITIVE_NZ_A of                               *)
(* FLT/ml_aut_xi_positive2.ml) gives, at a point of the image ring, a        *)
(* class z <> 0 of Hom(Gamma_H(N DIV m), Ap), H the units modulo N DIV m of  *)
(* order prime to p modulo every prime of INs, with <d> T_l z = (value of    *)
(* the point at T_l) z for the primes l outside sp and the unit classes d    *)
(* with d d l in H. This file has what the tie takes from such a class:      *)
(*                                                                           *)
(*   MLXT_TWISTED_CLASS_POINT  Let O be a complete discrete valuation ring   *)
(*       with finite residue field k of characteristic p, L a level, vq a    *)
(*       finite set of primes dividing L exactly once, H = cohcarrier_tw_    *)
(*       units p L vq, Ap a complete discrete valuation ring finite over O,  *)
(*       z <> 0 a class of Hom(Gamma_H(L), Ap) with <d> T_l z = lam l z as   *)
(*       above, and rw an adic representation over O with trace lam l and    *)
(*       determinant l at the Frobenius elements outside sp, residually      *)
(*       absolutely irreducible, WITH TRACE 2 AND DETERMINANT 1 ON THE       *)
(*       INERTIA GROUPS AT THE PRIMES OF vq. Then lam is the system of a     *)
(*       point of the Hecke algebra of Gamma_0(L): a ring homomorphism y of  *)
(*       gamma0_hecke_algebra L sp into O with y (T_l) = lam l.              *)
(*   MLXT_POINT_IN_FAMILY  A point over O of a ring that is integral over O  *)
(*       and has a jointly injective family of homomorphisms into domains    *)
(*       is, up to the structure maps, a member of the family.               *)
(*   MLXT_NPRODUCT_LEVEL  The product m of a finite set of primes whose      *)
(*       squares, and not their cubes, divide N divides N, and every prime   *)
(*       of the set divides N DIV m exactly once.                            *)
(*                                                                           *)
(* Three of the statements ask for a type into which num -> R injects, R the *)
(* type of O (the type of the points of the trace rings of the Taylor-Wiles  *)
(* levels is one: MLXT_NUM_FUN_INJECTION): the ring of a point is copied     *)
(* onto it.                                                                  *)
(*                                                                           *)
(* How the proofs go. MLXT_TWISTED_CLASS_POINT: over an algebraically closed *)
(* field kb above Ap the classes with the twisted system form a nonzero      *)
(* space that the diamonds and the U_q, q in vq, map into itself; a common   *)
(* eigenvector ze (MLXT_SPLIT) is an eigenclass of the T_l too, and its      *)
(* eigenvalues are integral over Ap (MLXT_EIGEN_DATA). The ring R1 that they *)
(* generate over Ap inside kb is a finite local domain, and has jointly      *)
(* injective points into complete discrete valuation rings                   *)
(* (MLXT_FINITE_DOMAIN_POINTS). ze carries an eigenform f with a character   *)
(* chi (MLRPB_EIGENFORM_CORE). At a point of R1, copied onto that type       *)
(* (MLXT_FINITE_ALGEBRA_COPY), the relation of inertia at a prime v of       *)
(* vq where chi is ramified (MLRPC_VALUES_RAMIFIED) and (rw s - 1)^2 = 0     *)
(* give that the diamond of every class that is 1 away from v acts           *)
(* trivially on ze (MLXT_INERTIA_CHARACTER_TRIVIAL; every such class is the  *)
(* exponent of an inertia element at v on the v-th roots of unity). So the   *)
(* set vp of MLRPB_TWIST_CORE is empty and the twisted system, which is lam, *)
(* is a point of the Hecke algebra of Gamma_0(L) over R1; it has its values  *)
(* in the image of O.                                                        *)
(*                                                                           *)
(* Section 1 holds general lemmas. No new constant.                          *)
(* ========================================================================= *)

let ml_aut_xi_tw_saved_tie = !type_invention_error;;

(* The files that this file needs, in the order of a fresh load.             *)
type_invention_error := false;;
needs "FLT/ml_aut_repchi_form.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_repchi_rel.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_repchi_pw.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_t1b.ml";;
prioritize_complex();; prioritize_int();; prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_inputs_transport.ml";;
type_invention_error := false;;
needs "FLT/cycloinertia.ml";;
type_invention_error := false;;
needs "FLT/dvrpointsconductor.ml";;
prioritize_complex();; prioritize_int();; prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/completedomain.ml";;
type_invention_error := false;;
needs "FLT/ml_p_points.ml";;

let ml_aut_xi_tw_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* The instance of a labelled assumption at given terms: its antecedent is   *)
(* proved from the assumptions by rewriting, its conclusion is handed on.    *)
(* (With the assumption in place, rewriting the instance itself with the     *)
(* assumptions would turn it into T.)                                        *)

let MLXT_AT (lab:string) (tms:term list) (ttac:thm_tactic) : tactic =
  USE_THEN lab (fun th ->
    MP_TAC(SPECL tms th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ttac]);;

(* The same with the antecedent proved by conditional rewriting.             *)

let MLXT_ATS (lab:string) (tms:term list) (ttac:thm_tactic) : tactic =
  USE_THEN lab (fun th ->
    MP_TAC(SPECL tms th) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN ttac]);;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A point over O in a jointly injective family. Let tr be integral over the *)
(* domain O through hT, xt an O-point of tr (xt o hT = identity) and chi i   *)
(* (i < n) homomorphisms of tr into domains, jointly injective, with         *)
(* chi i o hT = ha i. Then xt is a member of the family up to the structure  *)
(* map: chi i = ha i o xt for some i. (Some a outside the kernel of xt kills *)
(* that kernel: MLT1B_CONGRUENCE_OF_POINTS; a is not killed by some chi i,   *)
(* which then kills the kernel of xt.)                                       *)
(* ------------------------------------------------------------------------- *)

let MLXT_POINT_IN_FAMILY = prove
 (`!(O:B ring) (tr:T ring) (hT:B->T) (xt:T->B) n (ad:num->D ring)
    (ha:num->B->D) (chi:num->T->D).
     integral_extension (O,tr) hT /\ integral_domain O /\
     ring_homomorphism (tr,O) xt /\
     (!c. c IN ring_carrier O ==> xt (hT c) = c) /\
     (!i. i < n ==> integral_domain (ad i) /\
                    ring_homomorphism (tr,ad i) (chi i) /\
                    (!c. c IN ring_carrier O ==> chi i (hT c) = ha i c)) /\
     (!x. x IN ring_carrier tr /\ (!i. i < n ==> chi i x = ring_0 (ad i))
          ==> x = ring_0 tr)
     ==> ?i. i < n /\ !y. y IN ring_carrier tr ==> chi i y = ha i (xt y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "int") (CONJUNCTS_THEN2
   (LABEL_TAC "dom") (CONJUNCTS_THEN2 (LABEL_TAC "xh") (CONJUNCTS_THEN2
     (LABEL_TAC "xs") (CONJUNCTS_THEN2 (LABEL_TAC "pts")
       (LABEL_TAC "inj")))))) THEN
  USE_THEN "int" (LABEL_TAC "hth" o
    MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`O:B ring`; `tr:T ring`; `hT:B->T`; `xt:T->B`; `n:num`;
    `ad:num->D ring`; `chi:num->T->D`] MLT1B_CONGRUENCE_OF_POINTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MLXT_AT "pts" [`i:num`] (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
   `~(IMAGE (f:T->B) s = {z})
    ==> (?w. w IN s /\ f w = z) ==> ?a. a IN s /\ ~(f a = z)`)) THEN
  REWRITE_TAC[IN_ELIM_THM; ring_kernel] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `ring_0 tr:T` THEN REWRITE_TAC[RING_0] THEN CONJ_TAC THENL
     [SIMP_TAC[RING_MUL_LZERO];
      USE_THEN "xh" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0)];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:T` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ann")) ASSUME_TAC)) THEN
  SUBGOAL_THEN `?i. i < n /\ ~((chi:num->T->D) i a = ring_0 (ad i))`
  (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    MLXT_AT "inj" [`a:T`] SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((xt:T->B) (ring_0 tr) = ring_0 O)` THEN REWRITE_TAC[] THEN
    USE_THEN "xh" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
    ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:T` THEN DISCH_TAC THEN
  MLXT_AT "pts" [`i:num`] (CONJUNCTS_THEN2 (LABEL_TAC "di")
   (CONJUNCTS_THEN2 (LABEL_TAC "ch") (LABEL_TAC "cs"))) THEN
  SUBGOAL_THEN `(xt:T->B) y IN ring_carrier O` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(hT:B->T) (xt (y:T)) IN ring_carrier tr` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(chi:num->T->D) i y IN ring_carrier (ad i) /\
    (ha:num->B->D) i (xt (y:T)) IN ring_carrier (ad i)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MLXT_AT "cs" [`(xt:T->B) y`] (SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub tr y ((hT:B->T) (xt y)) IN ring_carrier tr /\
    (xt:T->B) (ring_sub tr y (hT (xt y))) = ring_0 O`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN
    USE_THEN "xh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    USE_THEN "xs" (fun th -> ASM_SIMP_TAC[th; RING_SUB_REFL]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(chi:num->T->D) i (ring_sub tr y ((hT:B->T) (xt y))) = ring_0 (ad i)`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`(ad:num->D ring) i`; `(chi:num->T->D) i a`;
      `(chi:num->T->D) i (ring_sub tr y ((hT:B->T) (xt y)))`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "ch" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    USE_THEN "ann" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "ch" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
    ALL_TAC] THEN
  USE_THEN "ch" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  MLXT_AT "cs" [`(xt:T->B) y`] SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Over a field a nonzero element of a module has at most one eigenvalue     *)
(* for a given image: a x = b x gives a = b.                                 *)
(* ------------------------------------------------------------------------- *)

let MLXT_FIELD_SMUL_CANCEL = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) a b x.
        field r /\ module r (G,e) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN group_carrier G /\ ~(x = group_id G) /\ e a x = e b x
        ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `ring_sub r a b:A`;
                 `x:B`] FIELD_MODULE_SMUL_EQ_ID) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th]) THEN
  MATCH_MP_TAC GROUP_DIV_REFL THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A 2 x 2 matrix s over an integral domain in which 2 is not 0, with trace  *)
(* 2 and determinant 1 (so (s - 1)^2 = 0), and scalars al, be with           *)
(* al be = 1 and (s - al) (s - be) = 0: then al = 1. (The sum of the two     *)
(* diagonal entries of the relation is 2 (2 - al - be), so al + be = 2 and   *)
(* (al - 1)^2 = 0.)                                                          *)
(* ------------------------------------------------------------------------- *)

let MLXT_MAT2_UNIPOTENT_SCALARS = prove
 (`!(a:A ring) (s:A^2^2) al be.
        integral_domain a /\ ~(ring_of_num a 2 = ring_0 a) /\
        ring_matrix a s /\ al IN ring_carrier a /\ be IN ring_carrier a /\
        ring_matrix_trace a s = ring_of_num a 2 /\
        ring_matrix_det a s = ring_1 a /\
        ring_mul a al be = ring_1 a /\
        ring_matrix_mul a
         (ring_matrix_add a s (ring_matrix_scalar a (ring_neg a al)))
         (ring_matrix_add a s (ring_matrix_scalar a (ring_neg a be))) =
        ring_matrix_scalar a (ring_0 a)
        ==> al = ring_1 a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dom") (CONJUNCTS_THEN2
   (LABEL_TAC "two") (CONJUNCTS_THEN2 (LABEL_TAC "rm") (CONJUNCTS_THEN2
     ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  USE_THEN "rm" (MP_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  SUBST1_TAC(ISPEC `s:A^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; MLRPC_MATRIX_ADD_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_TRACE_MAT2;
               RING_MATRIX_DET_MAT2; RING_ADD; RING_NEG; RING_0] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul a (ring_of_num a 2)
      (ring_sub a (ring_of_num a 2) (ring_add a al be)) = ring_0 (a:A ring)`
  MP_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_SUB; RING_ADD] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; RING_OF_NUM; RING_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul a (ring_sub a al (ring_1 a)) (ring_sub a al (ring_1 a)) =
    ring_0 (a:A ring)`
  MP_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_1] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The cardinality of a finite algebra s over r: its carrier injects into    *)
(* num -> A, A the type of r (s is the image of a free module on a finite    *)
(* set, whose elements are functions on that set). So s has an isomorphic    *)
(* copy on every type into which num -> A injects.                           *)
(* ------------------------------------------------------------------------- *)

let MLXT_EXTENSIONAL = prove
 (`!s (f:A->B). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN
  REWRITE_TAC[IN_EXTENSIONAL]);;

let MLXT_FINITE_ALGEBRA_CARD_LE = prove
 (`!(r:A ring) (s:B ring) (h:A->B).
        finite_algebra (r,s) h ==> ring_carrier s <=_c (:num->A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_algebra] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
    FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:B->bool`; `f:(B->A)->B`] THEN
  REWRITE_TAC[algebra_module; FST; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (SUBST1_TAC o SYM))) THEN
  TRANS_TAC CARD_LE_TRANS
   `group_carrier(FST(free_module (r:A ring) (t:B->bool)))` THEN
  REWRITE_TAC[CARD_LE_IMAGE] THEN
  SUBGOAL_THEN `?(gi:num->B) gg. !x. x IN t ==> gi ((gg:B->num) x) = x`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t:B->bool`; `(:num)`] CARD_LE_FINITE_INFINITE) THEN
    ASM_REWRITE_TAC[num_INFINITE; le_c; IN_UNIV;
                    INJECTIVE_ON_LEFT_INVERSE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[le_c; IN_UNIV] THEN
  EXISTS_TAC `\(c:B->A) (n:num). c ((gi:num->B) n)` THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; MLXT_EXTENSIONAL] THEN
  MAP_EVERY X_GEN_TAC [`c:B->A`; `c':B->A`] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN STRIP_TAC THEN
  X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN t` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(gg:B->num) x`) THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let MLXT_FINITE_ALGEBRA_COPY = prove
 (`!(r:A ring) (s:B ring) (h:A->B).
        finite_algebra (r,s) h /\
        (?e:(num->A)->C. !x y. e x = e y ==> x = y)
        ==> ?(s':C ring) f. ring_isomorphism (s,s') f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP MLXT_FINITE_ALGEBRA_CARD_LE)
   (X_CHOOSE_TAC `e:(num->A)->C`)) THEN
  REWRITE_TAC[le_c; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `gg:B->num->A`) THEN
  MP_TAC(ISPECL [`(e:(num->A)->C) o (gg:B->num->A)`; `s:B ring`]
    ISOMORPHIC_TRANSPORT_OF_RING) THEN
  REWRITE_TAC[o_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The functions num -> R inject into the type of the rings of the points of *)
(* the trace rings of the Taylor-Wiles levels over a ring on R (the type     *)
(* below at U = int^2^2 -> R, V = num + int).                                *)
(* ------------------------------------------------------------------------- *)

let MLXT_NUM_FUN_INJECTION = prove
 (`?e:(num->R)->
      (((U#((V->num)->R)->bool)->(U#((V->num)->R)->bool))->bool)#
      (((U#((V->num)->R)->bool)->(U#((V->num)->R)->bool))->bool)->bool.
        !x y. e x = e y ==> x = y`,
  let s1 = prove
   (`!(c1:C) c2. (\(pr:(C->bool)#(C->bool)). FST pr c1) = (\pr. FST pr c2)
                 ==> c1 = c2`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o C AP_THM `((\c:C. c = c1),(\c:C. T))`) THEN
    REWRITE_TAC[FST] THEN MESON_TAC[])
  and s2 = prove
   (`!(w1:W) w2. (\x:Y. w1) = (\x. w2) ==> w1 = w2`,
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o C AP_THM `ARB:Y`) THEN
    REWRITE_TAC[])
  and s3 = prove
   (`!(b1:B) b2. (\(ab:U#B). SND ab = b1) = (\ab. SND ab = b2) ==> b1 = b2`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o C AP_THM `((ARB:U),(b1:B))`) THEN
    REWRITE_TAC[SND] THEN MESON_TAC[])
  and s4 = prove
   (`!(g1:num->R) g2.
        (\(h:V->num). g1 (h ARB)) = (\h. g2 (h ARB)) ==> g1 = g2`,
    REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\b:V. n:num`) THEN REWRITE_TAC[]) in
  EXISTS_TAC
   `\(gg:num->R)
     (pr:(((U#((V->num)->R)->bool)->(U#((V->num)->R)->bool))->bool)#
         (((U#((V->num)->R)->bool)->(U#((V->num)->R)->bool))->bool)).
       FST pr (\(x:U#((V->num)->R)->bool) (ab:U#((V->num)->R)).
                  SND ab = (\(h:V->num). gg (h ARB)))` THEN
  REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP s1) THEN
  DISCH_THEN(MP_TAC o MATCH_MP s2) THEN
  DISCH_THEN(MP_TAC o MATCH_MP s3) THEN
  MATCH_ACCEPT_TAC s4);;

(* ------------------------------------------------------------------------- *)
(* A common eigenvector inside a joint eigenspace. Over an algebraically     *)
(* closed field k let M be a finitely generated module, f i (i in ix)        *)
(* endomorphisms with scalars c i, and s a set of pairwise commuting         *)
(* endomorphisms that commute with every f i. If some x0 <> 0 has            *)
(* f i x0 = c i x0 for all i, then some v <> 0 has f i v = c i v for all i   *)
(* and is an eigenvector of every member of s.                               *)
(* ------------------------------------------------------------------------- *)

let MLXT_COMMON_EIGENVECTOR_IN_EIGENSPACE = prove
 (`!(k:A ring) (M:B group#(A->B->B)) (ix:J->bool) (f:J->B->B) (c:J->A)
    (s:(B->B)->bool) x0.
        algebraically_closed_field k /\ module k M /\
        finitely_generated_module k M /\
        (!i. i IN ix ==> module_homomorphism k (M,M) (f i) /\
                         c i IN ring_carrier k) /\
        (!h. h IN s ==> module_homomorphism k (M,M) h) /\
        (!h i x. h IN s /\ i IN ix /\ x IN group_carrier(FST M)
                 ==> h (f i x) = f i (h x)) /\
        (!h h' x. h IN s /\ h' IN s /\ x IN group_carrier(FST M)
                  ==> h (h' x) = h' (h x)) /\
        x0 IN group_carrier(FST M) /\ ~(x0 = group_id(FST M)) /\
        (!i. i IN ix ==> f i x0 = SND M (c i) x0)
        ==> ?v. v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
                (!i. i IN ix ==> f i v = SND M (c i) v) /\
                (!h. h IN s ==> ?a. a IN ring_carrier k /\ h v = SND M a v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["acf";"md";"fg";"fi";"sh";"cf";"cs";"x0";"nz";"e0"]
        (CONJUNCTS th))) THEN
  ABBREV_TAC
   `uu = {x:B | x IN group_carrier(FST (M:B group#(A->B->B))) /\
                !i:J. i IN ix ==> f i x = SND M ((c:J->A) i) x}` THEN
  SUBGOAL_THEN
   `!x:B. x IN uu <=>
          x IN group_carrier(FST (M:B group#(A->B->B))) /\
          !i:J. i IN ix ==> f i x = SND M ((c:J->A) i) x`
  (LABEL_TAC "uin") THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    fst(dest_var(rand(concl th))) = "uu")) THEN
  SUBGOAL_THEN `submodule k (M:B group#(A->B->B)) uu` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `uu = INTERS
       (group_carrier(FST (M:B group#(A->B->B))) INSERT
        {{x:B | x IN group_carrier(FST M) /\
                (f:J->B->B) i x = SND M ((c:J->A) i) x} | i | i IN ix})`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTERS; FORALL_IN_INSERT; FORALL_IN_GSPEC;
                  IN_ELIM_THM] THEN
      USE_THEN "uin" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBMODULE_INTERS THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_GSPEC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `FST (M:B group#(A->B->B))`;
                     `SND (M:B group#(A->B->B))`] SUBMODULE_CARRIER) THEN
      ASM_REWRITE_TAC[PAIR];
      X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBMODULE_EQUALIZER THEN
      EXISTS_TAC `M:B group#(A->B->B)` THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SMT_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(uu = {group_id(FST (M:B group#(A->B->B)))})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!x:B. x IN s /\ ~(x = a) ==> ~(s = {a})`) THEN
    EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:B->B. h IN s
             ==> module_homomorphism k (M:B group#(A->B->B),M) h /\
                 (!x. x IN uu ==> h x IN uu)`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:B->B` THEN DISCH_TAC THEN
    MLXT_AT "sh" [`h:B->B`] ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "hc") (K ALL_TAC)) (LABEL_TAC "hl")) THEN
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe")) THEN
    CONJ_TAC THENL
     [USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MLXT_AT "cf" [`h:B->B`; `i:J`; `x:B`] (SUBST1_TAC o SYM) THEN
    MLXT_AT "xe" [`i:J`] SUBST1_TAC THEN USE_THEN "hl" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(h:B->B) h' x. h IN s /\ h' IN s /\ x IN uu ==> h (h' x) = h' (h x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN USE_THEN "uin" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN USE_THEN "cs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:B group#(A->B->B)`; `s:(B->B)->bool`; `uu:B->bool`]
   MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_SUBMODULE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "uin" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The same for a family gg t (t in tt) of commuting endomorphisms.          *)

let MLXT_COMMON_EIGENVECTOR_FAMILY = prove
 (`!(k:A ring) (M:B group#(A->B->B)) (ix:J->bool) (f:J->B->B) (c:J->A)
    (tt:T->bool) (gg:T->B->B) x0.
        algebraically_closed_field k /\ module k M /\
        finitely_generated_module k M /\
        (!i. i IN ix ==> module_homomorphism k (M,M) (f i) /\
                         c i IN ring_carrier k) /\
        (!t. t IN tt ==> module_homomorphism k (M,M) (gg t)) /\
        (!t i x. t IN tt /\ i IN ix /\ x IN group_carrier(FST M)
                 ==> gg t (f i x) = f i (gg t x)) /\
        (!t t' x. t IN tt /\ t' IN tt /\ x IN group_carrier(FST M)
                  ==> gg t (gg t' x) = gg t' (gg t x)) /\
        x0 IN group_carrier(FST M) /\ ~(x0 = group_id(FST M)) /\
        (!i. i IN ix ==> f i x0 = SND M (c i) x0)
        ==> ?v. v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
                (!i. i IN ix ==> f i v = SND M (c i) v) /\
                (!t. t IN tt
                     ==> ?a. a IN ring_carrier k /\ gg t v = SND M a v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["acf";"md";"fg";"fi";"gh";"cf";"cs";"x0";"nz";"e0"]
        (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:B group#(A->B->B)`; `ix:J->bool`; `f:J->B->B`;
    `c:J->A`; `IMAGE (gg:T->B->B) tt`; `x0:B`]
   MLXT_COMMON_EIGENVECTOR_IN_EIGENSPACE) THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[IN_IMAGE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [USE_THEN "cf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "cs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 2. THE SPLITTING OF A CLASS WITH A TWISTED SYSTEM.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The operators of the generators on H^1(Gamma_H(L), r)                     *)
(* (cohcarrier_op_family: T_l or U_l at INL l, the diamond at INR d): they   *)
(* are module endomorphisms, so they map classes to classes and commute with *)
(* the scalars, and they commute with one another (MLLIFT_HECKEDATA_HYPS in  *)
(* the form used below).                                                     *)
(* ------------------------------------------------------------------------- *)

let MLXT_H1_OPS = prove
 (`!(r:W ring) L (H:int->bool) (sp:num->bool).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L)
        ==> module r (cohcarrier_h1 L H (ring_module r)) /\
            (!t. t IN cohcarrier_gens L sp
                 ==> module_homomorphism r
                      (cohcarrier_h1 L H (ring_module r),
                       cohcarrier_h1 L H (ring_module r))
                      (cohcarrier_op_family L H (ring_module r) t)) /\
            (!t x. t IN cohcarrier_gens L sp /\
                   x IN group_carrier(FST(cohcarrier_h1 L H (ring_module r)))
                   ==> cohcarrier_op_family L H (ring_module r) t x IN
                       group_carrier
                        (FST(cohcarrier_h1 L H (ring_module r)))) /\
            (!t a x. t IN cohcarrier_gens L sp /\ a IN ring_carrier r /\
                     x IN group_carrier
                           (FST(cohcarrier_h1 L H (ring_module r)))
                     ==> cohcarrier_op_family L H (ring_module r) t
                           (SND(cohcarrier_h1 L H (ring_module r)) a x) =
                         SND(cohcarrier_h1 L H (ring_module r)) a
                           (cohcarrier_op_family L H (ring_module r) t x)) /\
            (!t t' x. t IN cohcarrier_gens L sp /\
                      t' IN cohcarrier_gens L sp /\
                      x IN group_carrier
                            (FST(cohcarrier_h1 L H (ring_module r)))
                      ==> cohcarrier_op_family L H (ring_module r) t
                            (cohcarrier_op_family L H (ring_module r) t' x) =
                          cohcarrier_op_family L H (ring_module r) t'
                            (cohcarrier_op_family L H (ring_module r) t x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:W ring`; `L:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MLXT_AT "hom" [`t:num+int`] MP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* The generators that occur: T_l at a prime l outside sp (the primes of L   *)
(* lie in sp), U_q at a prime q of L, the diamonds.                          *)

let MLXT_GENS = prove
 (`!L (sp:num->bool).
        (!q. prime q /\ q divides L ==> q IN sp)
        ==> (!l. prime l /\ ~(l IN sp) ==> INL l IN cohcarrier_gens L sp) /\
            (!q. prime q /\ q divides L ==> INL q IN cohcarrier_gens L sp) /\
            (!d. d IN group_carrier(unit_group(integer_mod_ring L))
                 ==> INR d IN cohcarrier_gens L sp)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MLLIFT_GENS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(CONJUNCT1(SPECL [`L:num`; `sp:num->bool`] MLLIFT_GENS)) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A class with a twisted system over Ap, read over a ring kb into which Ap  *)
(* embeds by u: the change of coefficients is injective and commutes with    *)
(* the operators, so the class over kb is not zero and has the system        *)
(* u o lm.                                                                   *)
(* ------------------------------------------------------------------------- *)

let MLXT_COEFF_TWISTED = prove
 (`!(Ap:P ring) (kb:W ring) (u:P->W) L (H:int->bool) (sp:num->bool)
    (lm:num->P) (z:int^2^2->P).
        ring_monomorphism (Ap,kb) u /\ ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        (!q. prime q /\ q divides L ==> q IN sp) /\
        (!l. prime l /\ ~(l IN sp) ==> lm l IN ring_carrier Ap) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module Ap))) /\
        ~(z = group_id(FST(cohcarrier_h1 L H (ring_module Ap)))) /\
        (!l d. prime l /\ ~(l IN sp) /\
               d IN group_carrier(unit_group(integer_mod_ring L)) /\
               ring_mul (integer_mod_ring L)
                 (ring_mul (integer_mod_ring L) d d) ((&l:int) rem &L) IN H
               ==> cohcarrier_diamond L H d
                     (cohcarrier_hecke_t L H l (ring_module Ap) z) =
                   SND(cohcarrier_h1 L H (ring_module Ap)) (lm l) z)
        ==> ?zk. zk IN
                 group_carrier(FST(cohcarrier_h1 L H (ring_module kb))) /\
                 ~(zk = group_id(FST(cohcarrier_h1 L H (ring_module kb)))) /\
                 (!l d. prime l /\ ~(l IN sp) /\
                        d IN group_carrier(unit_group(integer_mod_ring L)) /\
                        ring_mul (integer_mod_ring L)
                          (ring_mul (integer_mod_ring L) d d)
                          ((&l:int) rem &L) IN H
                        ==> cohcarrier_diamond L H d
                              (cohcarrier_hecke_t L H l (ring_module kb) zk) =
                            SND(cohcarrier_h1 L H (ring_module kb))
                              (u (lm l)) zk)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["um";"L0";"hs";"sq";"lmc";"zin";"znz";"zeq"] (CONJUNCTS th))) THEN
  USE_THEN "um" (LABEL_TAC "uh" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(ring_module (Ap:P ring)),FST(ring_module (kb:W ring))) (u:P->W)`
  (LABEL_TAC "ug") THENL
   [REWRITE_TAC[RING_MODULE_FST_SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    USE_THEN "uh" ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `cohcarrier_coeff_map L H (u:P->W) (z:int^2^2->P)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`Ap:P ring`; `kb:W ring`; `L:num`; `H:int->bool`;
      `ring_module (Ap:P ring)`; `ring_module (kb:W ring)`; `u:P->W`;
      `z:int^2^2->P`] MLLIFT_COEFF_MAP_IN_H1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    MATCH_MP_TAC(ISPECL
     [`Ap:P ring`; `L:num`; `H:int->bool`; `ring_module (Ap:P ring)`;
      `ring_module (kb:W ring)`; `u:P->W`; `z:int^2^2->P`]
     MLLIFT_COEFF_MAP_NONZERO) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    USE_THEN "um" (ACCEPT_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t L H l (ring_module (Ap:P ring)) z IN
    group_carrier(FST(cohcarrier_h1 L H (ring_module Ap)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Ap:P ring`; `L:num`; `H:int->bool`; `l:num`]
      MLLIFT_HECKE_T_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Ap:P ring`; `kb:W ring`; `L:num`; `H:int->bool`; `l:num`;
    `ring_module (Ap:P ring)`; `ring_module (kb:W ring)`; `u:P->W`;
    `z:int^2^2->P`] MLLIFT_COEFF_MAP_HECKE_T) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; MODULE_RING_MODULE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`Ap:P ring`; `kb:W ring`; `L:num`; `H:int->bool`; `sp:num->bool`;
    `ring_module (Ap:P ring)`; `ring_module (kb:W ring)`; `u:P->W`;
    `cohcarrier_hecke_t L H l (ring_module (Ap:P ring)) z`;
    `(INR d):num+int`] MLLIFT_COEFF_MAP_OP_FAMILY) THEN
  REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(SPECL [`L:num`; `sp:num->bool`]
      MLLIFT_GENS))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MLXT_AT "zeq" [`l:num`; `d:int`] SUBST1_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`Ap:P ring`; `L:num`; `H:int->bool`; `ring_module (Ap:P ring)`;
    `ring_module (kb:W ring)`; `u:P->W`; `(lm:num->P) l`;
    `(u:P->W) (lm (l:num))`; `z:int^2^2->P`] MLLIFT_COEFF_MAP_SMUL) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  X_GEN_TAC `w:P` THEN DISCH_TAC THEN
  USE_THEN "uh" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SPLITTING. A class z <> 0 of Hom(Gamma_H(L), Ap), Ap an integral      *)
(* domain, with <d> T_l z = lm l z for the primes l outside sp and the unit  *)
(* classes d with d d l in H. Over an algebraically closed field kb above Ap *)
(* (u the embedding) there is a class ze <> 0 with the same twisted system   *)
(* that is an eigenclass of every diamond and of the U_q, q in vq.           *)
(* ------------------------------------------------------------------------- *)

let MLXT_SPLIT = prove
 (`!(Ap:P ring) L (H:int->bool) (sp:num->bool) (vq:num->bool) (lm:num->P)
    (z:int^2^2->P).
        integral_domain Ap /\ ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        (!q. prime q /\ q divides L ==> q IN sp) /\
        (!v. v IN vq ==> prime v /\ v divides L) /\
        (!l. prime l /\ ~(l IN sp) ==> lm l IN ring_carrier Ap) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module Ap))) /\
        ~(z = group_id(FST(cohcarrier_h1 L H (ring_module Ap)))) /\
        (!l d. prime l /\ ~(l IN sp) /\
               d IN group_carrier(unit_group(integer_mod_ring L)) /\
               ring_mul (integer_mod_ring L)
                 (ring_mul (integer_mod_ring L) d d) ((&l:int) rem &L) IN H
               ==> cohcarrier_diamond L H d
                     (cohcarrier_hecke_t L H l (ring_module Ap) z) =
                   SND(cohcarrier_h1 L H (ring_module Ap)) (lm l) z)
        ==> ?(kb:((P#P->bool)#num) ring) u ze cd cq.
              algebraically_closed_field kb /\ ring_char kb = ring_char Ap /\
              ring_monomorphism (Ap,kb) u /\
              ze IN group_carrier(FST(cohcarrier_h1 L H (ring_module kb))) /\
              ~(ze = group_id(FST(cohcarrier_h1 L H (ring_module kb)))) /\
              (!l d. prime l /\ ~(l IN sp) /\
                     d IN group_carrier(unit_group(integer_mod_ring L)) /\
                     ring_mul (integer_mod_ring L)
                       (ring_mul (integer_mod_ring L) d d)
                       ((&l:int) rem &L) IN H
                     ==> cohcarrier_diamond L H d
                           (cohcarrier_hecke_t L H l (ring_module kb) ze) =
                         SND(cohcarrier_h1 L H (ring_module kb))
                           (u (lm l)) ze) /\
              (!e. e IN group_carrier(unit_group(integer_mod_ring L))
                   ==> cd e IN ring_carrier kb /\
                       cohcarrier_diamond L H e ze =
                       SND(cohcarrier_h1 L H (ring_module kb)) (cd e) ze) /\
              (!q. q IN vq
                   ==> cq q IN ring_carrier kb /\
                       cohcarrier_hecke_t L H q (ring_module kb) ze =
                       SND(cohcarrier_h1 L H (ring_module kb)) (cq q) ze)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["dom";"L0";"hs";"sq";"vq";"lmc";"zin";"znz";"zeq"]
        (CONJUNCTS th))) THEN
  MP_TAC(ISPEC `Ap:P ring` INTEGRAL_DOMAIN_ALGEBRAICALLY_CLOSED_EMBEDDING_BIGENOUGH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kb:((P#P->bool)#num) ring`
   (X_CHOOSE_THEN `u:P->(P#P->bool)#num`
     (CONJUNCTS_THEN2 (LABEL_TAC "acf")
       (CONJUNCTS_THEN2 (LABEL_TAC "chr") (LABEL_TAC "um"))))) THEN
  USE_THEN "acf" (LABEL_TAC "fld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "um" (LABEL_TAC "uh" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`kb:((P#P->bool)#num) ring`; `L:num`; `H:int->bool`;
                 `sp:num->bool`] MLXT_H1_OPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["mk";"homk";"ink";"link";"comk"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`Ap:P ring`; `L:num`; `H:int->bool`; `sp:num->bool`]
    MLXT_H1_OPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["ma";"homa";"ina";"lina";"coma"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`L:num`; `sp:num->bool`] MLXT_GENS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gl") (CONJUNCTS_THEN2
   (LABEL_TAC "gq") (LABEL_TAC "gd"))) THEN
  MP_TAC(ISPECL
   [`Ap:P ring`; `kb:((P#P->bool)#num) ring`; `u:P->(P#P->bool)#num`;
    `L:num`; `H:int->bool`; `sp:num->bool`; `lm:num->P`; `z:int^2^2->P`]
   MLXT_COEFF_TWISTED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zk:int^2^2->(P#P->bool)#num`
   (CONJUNCTS_THEN2 (LABEL_TAC "zkin") (CONJUNCTS_THEN2 (LABEL_TAC "zknz")
     (LABEL_TAC "zkeq")))) THEN
  SUBGOAL_THEN
   `finitely_generated_module kb
     (cohcarrier_h1 L H (ring_module (kb:((P#P->bool)#num) ring)))`
  (LABEL_TAC "fgk") THENL
   [MP_TAC(ISPECL
     [`kb:((P#P->bool)#num) ring`; `L:num`; `H:int->bool`;
      `FST(ring_module (kb:((P#P->bool)#num) ring))`;
      `SND(ring_module (kb:((P#P->bool)#num) ring))`]
     COHCARRIER_H1_FINITELY_GENERATED) THEN
    ASM_SIMP_TAC[PAIR; MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE;
                 FIELD_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:((P#P->bool)#num) ring`;
    `cohcarrier_h1 L H (ring_module (kb:((P#P->bool)#num) ring))`;
    `{ld:num#int |
        prime (FST ld) /\ ~(FST ld IN sp) /\
        SND ld IN group_carrier(unit_group(integer_mod_ring L)) /\
        ring_mul (integer_mod_ring L)
          (ring_mul (integer_mod_ring L) (SND ld) (SND ld))
          ((&(FST ld):int) rem &L) IN H}`;
    `\(ld:num#int) (x:int^2^2->(P#P->bool)#num).
        cohcarrier_op_family L H
          (ring_module (kb:((P#P->bool)#num) ring)) (INR (SND ld))
          (cohcarrier_op_family L H (ring_module kb) (INL (FST ld)) x)`;
    `\(ld:num#int). (u:P->(P#P->bool)#num) (lm (FST ld))`;
    `{t:num+int | t IN cohcarrier_gens L sp /\
                  ((?e:int. t = INR e) \/ (?q. q IN vq /\ t = INL q))}`;
    `cohcarrier_op_family L H (ring_module (kb:((P#P->bool)#num) ring))`;
    `zk:int^2^2->(P#P->bool)#num`]
   MLXT_COMMON_EIGENVECTOR_FAMILY) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; FST; SND] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`kb:((P#P->bool)#num) ring`;
          `cohcarrier_h1 L H (ring_module (kb:((P#P->bool)#num) ring))`;
          `cohcarrier_h1 L H (ring_module (kb:((P#P->bool)#num) ring))`;
          `cohcarrier_h1 L H (ring_module (kb:((P#P->bool)#num) ring))`;
          `cohcarrier_op_family L H
             (ring_module (kb:((P#P->bool)#num) ring)) (INL l)`;
          `cohcarrier_op_family L H
             (ring_module (kb:((P#P->bool)#num) ring)) (INR d)`]
         MODULE_HOMOMORPHISM_COMPOSE) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THEN USE_THEN "homk" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `Ap:P ring` THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `t:num+int` THEN STRIP_TAC THEN
      USE_THEN "homk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`t:num+int`; `l:num`; `d:int`; `x:int^2^2->(P#P->bool)#num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `(INL l:num+int) IN cohcarrier_gens L sp /\
        (INR d:num+int) IN cohcarrier_gens L sp`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `cohcarrier_op_family L H
          (ring_module (kb:((P#P->bool)#num) ring)) (INR d)
          (cohcarrier_op_family L H (ring_module kb) t
            (cohcarrier_op_family L H (ring_module kb) (INL l) x))` THEN
      CONJ_TAC THENL
       [USE_THEN "comk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "ink" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        AP_TERM_TAC THEN USE_THEN "comk" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC
       [`t:num+int`; `t':num+int`; `x:int^2^2->(P#P->bool)#num`] THEN
      STRIP_TAC THEN USE_THEN "comk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
      REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
      USE_THEN "zkeq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ze:int^2^2->(P#P->bool)#num`
   (CONJUNCTS_THEN2 (LABEL_TAC "zzin") (CONJUNCTS_THEN2 (LABEL_TAC "zznz")
     (CONJUNCTS_THEN2 (LABEL_TAC "zzeq")
       (X_CHOOSE_THEN `cf:num+int->(P#P->bool)#num` (LABEL_TAC "cfe") o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))))) THEN
  MAP_EVERY EXISTS_TAC
   [`kb:((P#P->bool)#num) ring`; `u:P->(P#P->bool)#num`;
    `ze:int^2^2->(P#P->bool)#num`;
    `\e:int. (cf:num+int->(P#P->bool)#num) (INR e)`;
    `\q:num. (cf:num+int->(P#P->bool)#num) (INL q)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
    MLXT_AT "zzeq" [`l:num`; `d:int`] MP_TAC THEN
    REWRITE_TAC[COHCARRIER_OP_FAMILY];
    X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    USE_THEN "cfe" (MP_TAC o SPEC `(INR e):num+int`) THEN
    REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "gd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISJ1_TAC THEN EXISTS_TAC `e:int` THEN REFL_TAC];
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "cfe" (MP_TAC o SPEC `(INL q):num+int`) THEN
    REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "gq" MATCH_MP_TAC THEN USE_THEN "vq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Section 3. THE EIGENVALUES OF A SPLIT CLASS.                              *)
(* ========================================================================= *)

(* Unit classes modulo L lie in the ring and are closed under products; a    *)
(* rearrangement of a product of three.                                      *)

let MLXT_UNIT_CLASSES = prove
 (`!L e e'.
        e IN group_carrier(unit_group(integer_mod_ring L)) /\
        e' IN group_carrier(unit_group(integer_mod_ring L))
        ==> e IN ring_carrier(integer_mod_ring L) /\
            ring_mul (integer_mod_ring L) e e' IN
            group_carrier(unit_group(integer_mod_ring L))`,
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  MESON_TAC[RING_UNIT_MUL; RING_UNIT_IN_CARRIER]);;

let MLXT_MUL_SWAP = prove
 (`!(r:A ring) d c.
        d IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r (ring_mul r d c) d = ring_mul r (ring_mul r d d) c`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ring_mul r d (ring_mul r d c):A` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_MUL];
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[]]);;

(* A goal a = b in the field kx: it is enough that a and b lie in kx and    *)
(* multiply the class ze <> 0 in the same way (the names kx, L, H, ze are    *)
(* those of the statements below).                                           *)

let MLXT_CANCEL_TAC : tactic =
  MATCH_MP_TAC(ISPECL
   [`kx:W ring`; `FST(cohcarrier_h1 L H (ring_module (kx:W ring)))`;
    `SND(cohcarrier_h1 L H (ring_module (kx:W ring)))`]
   MLXT_FIELD_SMUL_CANCEL) THEN
  EXISTS_TAC `ze:int^2^2->W` THEN ASM_REWRITE_TAC[PAIR];;

(* ------------------------------------------------------------------------- *)
(* A class ze <> 0 of Hom(Gamma_H(L), kx), kx a field, that is an eigenclass *)
(* of the diamonds (values cd e) with <d> T_l ze = tw l ze for the primes l  *)
(* outside sp and the classes d with d d l in H; H contains the n-th powers  *)
(* of the units, n odd. Then cd is multiplicative, 1 on H, its values are    *)
(* n-th roots of unity, and ze is an eigenclass of the T_l: the value ct l   *)
(* is tw l times a value of cd, and cd d ct l = tw l for the d as above.     *)
(* ------------------------------------------------------------------------- *)

let MLXT_EIGEN_DATA = prove
 (`!(kx:W ring) L (H:int->bool) (sp:num->bool) n (tw:num->W) (cd:int->W)
    (ze:int^2^2->W).
        field kx /\ ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\ ODD n /\
        (!u. u IN group_carrier(unit_group(integer_mod_ring L))
             ==> (u pow n) rem &L IN H) /\
        (!q. prime q /\ q divides L ==> q IN sp) /\
        (!l. prime l /\ ~(l IN sp) ==> tw l IN ring_carrier kx) /\
        ze IN group_carrier(FST(cohcarrier_h1 L H (ring_module kx))) /\
        ~(ze = group_id(FST(cohcarrier_h1 L H (ring_module kx)))) /\
        (!l d. prime l /\ ~(l IN sp) /\
               d IN group_carrier(unit_group(integer_mod_ring L)) /\
               ring_mul (integer_mod_ring L)
                 (ring_mul (integer_mod_ring L) d d) ((&l:int) rem &L) IN H
               ==> cohcarrier_diamond L H d
                     (cohcarrier_hecke_t L H l (ring_module kx) ze) =
                   SND(cohcarrier_h1 L H (ring_module kx)) (tw l) ze) /\
        (!e. e IN group_carrier(unit_group(integer_mod_ring L))
             ==> cd e IN ring_carrier kx /\
                 cohcarrier_diamond L H e ze =
                 SND(cohcarrier_h1 L H (ring_module kx)) (cd e) ze)
        ==> (!e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                    e' IN group_carrier(unit_group(integer_mod_ring L))
                    ==> cd (ring_mul (integer_mod_ring L) e e') =
                        ring_mul kx (cd e) (cd e')) /\
            (!e. e IN H ==> cd e = ring_1 kx) /\
            (!e. e IN group_carrier(unit_group(integer_mod_ring L))
                 ==> ring_pow kx (cd e) n = ring_1 kx) /\
            ?ct. (!l. prime l /\ ~(l IN sp)
                      ==> ct l IN ring_carrier kx /\
                          cohcarrier_hecke_t L H l (ring_module kx) ze =
                          SND(cohcarrier_h1 L H (ring_module kx)) (ct l) ze /\
                          (?e. e IN group_carrier
                                     (unit_group(integer_mod_ring L)) /\
                               ct l = ring_mul kx (tw l) (cd e))) /\
                 (!l d. prime l /\ ~(l IN sp) /\
                        d IN group_carrier(unit_group(integer_mod_ring L)) /\
                        ring_mul (integer_mod_ring L)
                          (ring_mul (integer_mod_ring L) d d)
                          ((&l:int) rem &L) IN H
                        ==> ring_mul kx (cd d) (ct l) = tw l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["fld";"L0";"hs";"odd";"hp";"sq";"twc";"zin";"znz";"zeq";"cdh"]
        (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`kx:W ring`; `L:num`; `H:int->bool`; `sp:num->bool`]
    MLXT_H1_OPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["mk";"homk";"ink";"link";"comk"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`L:num`; `sp:num->bool`] MLXT_GENS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gl") (CONJUNCTS_THEN2
   (LABEL_TAC "gq") (LABEL_TAC "gd"))) THEN
  SUBGOAL_THEN
   `(!e. e IN group_carrier(unit_group(integer_mod_ring L))
         ==> (cd:int->W) e IN ring_carrier kx) /\
    (!e. e IN group_carrier(unit_group(integer_mod_ring L))
         ==> cohcarrier_diamond L H e (ze:int^2^2->W) =
             SND(cohcarrier_h1 L H (ring_module kx)) (cd e) ze)`
  (CONJUNCTS_THEN2 (LABEL_TAC "cdc") (LABEL_TAC "cde")) THENL
   [CONJ_TAC THEN X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    MLXT_AT "cdh" [`e:int`] (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!e a (x:int^2^2->W).
        e IN group_carrier(unit_group(integer_mod_ring L)) /\
        a IN ring_carrier kx /\
        x IN group_carrier(FST(cohcarrier_h1 L H (ring_module kx)))
        ==> cohcarrier_diamond L H e
              (SND(cohcarrier_h1 L H (ring_module kx)) a x) =
            SND(cohcarrier_h1 L H (ring_module kx)) a
              (cohcarrier_diamond L H e x)) /\
    (!l a (x:int^2^2->W).
        prime l /\ ~(l IN sp) /\ a IN ring_carrier kx /\
        x IN group_carrier(FST(cohcarrier_h1 L H (ring_module kx)))
        ==> cohcarrier_hecke_t L H l (ring_module kx)
              (SND(cohcarrier_h1 L H (ring_module kx)) a x) =
            SND(cohcarrier_h1 L H (ring_module kx)) a
              (cohcarrier_hecke_t L H l (ring_module kx) x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "dlin") (LABEL_TAC "tlin")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "link" (MP_TAC o SPECL
       [`(INR e):num+int`; `a:W`; `x:int^2^2->W`]);
      USE_THEN "link" (MP_TAC o SPECL
       [`(INL l):num+int`; `a:W`; `x:int^2^2->W`])] THEN
    REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!e (x:int^2^2->W).
        e IN group_carrier(unit_group(integer_mod_ring L)) /\
        x IN group_carrier(FST(cohcarrier_h1 L H (ring_module kx)))
        ==> cohcarrier_diamond L H e x IN
            group_carrier(FST(cohcarrier_h1 L H (ring_module kx)))) /\
    (!l (x:int^2^2->W).
        prime l /\ ~(l IN sp) /\
        x IN group_carrier(FST(cohcarrier_h1 L H (ring_module kx)))
        ==> cohcarrier_hecke_t L H l (ring_module kx) x IN
            group_carrier(FST(cohcarrier_h1 L H (ring_module kx))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "din") (LABEL_TAC "tin")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "ink" (MP_TAC o SPECL [`(INR e):num+int`; `x:int^2^2->W`]);
      USE_THEN "ink" (MP_TAC o SPECL [`(INL l):num+int`; `x:int^2^2->W`])]
    THEN
    REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l d (x:int^2^2->W).
        prime l /\ ~(l IN sp) /\
        d IN group_carrier(unit_group(integer_mod_ring L)) /\
        x IN group_carrier(FST(cohcarrier_h1 L H (ring_module kx)))
        ==> cohcarrier_diamond L H d
              (cohcarrier_hecke_t L H l (ring_module kx) x) =
            cohcarrier_hecke_t L H l (ring_module kx)
              (cohcarrier_diamond L H d x)`
  (LABEL_TAC "dtc") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "comk" (MP_TAC o SPECL
     [`(INR d):num+int`; `(INL l):num+int`; `x:int^2^2->W`]) THEN
    REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kx:W ring`; `FST(cohcarrier_h1 L H (ring_module (kx:W ring)))`;
    `SND(cohcarrier_h1 L H (ring_module (kx:W ring)))`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(LABEL_TAC "mms") THEN
  MP_TAC(ISPECL
   [`kx:W ring`; `FST(cohcarrier_h1 L H (ring_module (kx:W ring)))`;
    `SND(cohcarrier_h1 L H (ring_module (kx:W ring)))`] MODULE_1_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(LABEL_TAC "m1") THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
   ["homk"; "ink"; "link"; "comk"; "cdh"] THEN
  SUBGOAL_THEN
   `!e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
           e' IN group_carrier(unit_group(integer_mod_ring L))
           ==> (cd:int->W) (ring_mul (integer_mod_ring L) e e') =
               ring_mul kx (cd e) (cd e')`
  (LABEL_TAC "cdm") THENL
   [MAP_EVERY X_GEN_TAC [`e:int`; `e':int`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`L:num`; `e:int`; `e':int`] MLXT_UNIT_CLASSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MLXT_CANCEL_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MLXT_AT "cde" [`ring_mul (integer_mod_ring L) e e'`]
      (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`kx:W ring`; `L:num`; `H:int->bool`; `FST(ring_module (kx:W ring))`;
      `SND(ring_module (kx:W ring))`; `e:int`; `e':int`; `ze:int^2^2->W`]
     COHCARRIER_DIAMOND_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE]; DISCH_THEN SUBST1_TAC] THEN
    MLXT_AT "cde" [`e':int`] SUBST1_TAC THEN
    MLXT_ATS "dlin" [`e:int`; `(cd:int->W) e'`; `ze:int^2^2->W`]
      SUBST1_TAC THEN
    MLXT_AT "cde" [`e:int`] SUBST1_TAC THEN
    MP_TAC(ISPECL [`kx:W ring`; `(cd:int->W) e`; `(cd:int->W) e'`]
      RING_MUL_SYM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN
    MLXT_ATS "mms" [`(cd:int->W) e'`; `(cd:int->W) e`; `ze:int^2^2->W`]
      ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. e IN (H:int->bool) ==> (cd:int->W) e = ring_1 kx`
  (LABEL_TAC "cd1") THENL
   [X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `e IN group_carrier(unit_group(integer_mod_ring L))`
    ASSUME_TAC THENL
     [USE_THEN "hs" (MP_TAC o CONJUNCT1 o REWRITE_RULE[subgroup_of]) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MLXT_CANCEL_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[RING_1]; ALL_TAC] THEN
    MLXT_AT "cde" [`e:int`] (SUBST1_TAC o SYM) THEN
    MLXT_AT "m1" [`ze:int^2^2->W`] SUBST1_TAC THEN
    MATCH_MP_TAC(ISPEC `kx:W ring` COHCARRIER_DIAMOND_OF_MEM) THEN
    MAP_EVERY EXISTS_TAC
     [`FST(ring_module (kx:W ring))`; `SND(ring_module (kx:W ring))`] THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN group_carrier(unit_group(integer_mod_ring L))
        ==> ring_pow kx ((cd:int->W) e) n = ring_1 kx`
  (LABEL_TAC "cdn") THENL
   [X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:num`; `H:int->bool`; `kx:W ring`; `cd:int->W`; `e:int`]
      MLRPB_DIAMOND_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o SPEC `n:num`) THEN
    USE_THEN "cd1" MATCH_MP_TAC THEN USE_THEN "hp" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ?c. prime l /\ ~(l IN sp)
            ==> c IN ring_carrier kx /\
                cohcarrier_hecke_t L H l (ring_module kx) (ze:int^2^2->W) =
                SND(cohcarrier_h1 L H (ring_module kx)) c ze /\
                (?e. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                     c = ring_mul kx (tw l) ((cd:int->W) e)) /\
                (!d. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                     ring_mul (integer_mod_ring L)
                       (ring_mul (integer_mod_ring L) d d)
                       ((&l:int) rem &L) IN H
                     ==> ring_mul kx (cd d) c = tw l)`
  (X_CHOOSE_THEN `ct:num->W` (LABEL_TAC "cte") o
   REWRITE_RULE[SKOLEM_THM]) THENL
   [X_GEN_TAC `l:num` THEN
    ASM_CASES_TAC `prime l /\ ~(l IN sp)` THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(l divides L)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(l IN (sp:num->bool))` THEN
      REWRITE_TAC[] THEN USE_THEN "sq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(&l:int) rem &L IN group_carrier(unit_group(integer_mod_ring L))`
    (LABEL_TAC "lu") THENL
     [MATCH_MP_TAC MLRPC_CLASS_IN_UNITS THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    MP_TAC(SPECL [`L:num`; `H:int->bool`; `n:num`; `(&l:int) rem &L`]
      MLRPB_SQRT_CLASS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "hp" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "d0u") (LABEL_TAC "d0h"))) THEN
    MP_TAC(SPECL [`L:num`; `d0:int`; `(&l:int) rem &L`]
      MLXT_UNIT_CLASSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d0c") (LABEL_TAC "e0u")) THEN
    MP_TAC(SPECL [`L:num`; `(&l:int) rem &L`; `d0:int`]
      MLXT_UNIT_CLASSES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "lc" o CONJUNCT1)] THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring L)
        (ring_mul (integer_mod_ring L) d0 ((&l:int) rem &L)) d0 IN
      (H:int->bool)`
    (LABEL_TAC "h0") THENL
     [MP_TAC(ISPECL [`integer_mod_ring L`; `d0:int`; `(&l:int) rem &L`]
        MLXT_MUL_SWAP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "d0h" ACCEPT_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `e0 = ring_mul (integer_mod_ring L) d0 ((&l:int) rem &L)` THEN
    MLXT_AT "tin" [`l:num`; `ze:int^2^2->W`] (LABEL_TAC "tzin") THEN
    EXISTS_TAC `ring_mul kx ((tw:num->W) l) ((cd:int->W) e0)` THEN
    SUBGOAL_THEN
     `ring_mul kx ((tw:num->W) l) ((cd:int->W) e0) IN ring_carrier kx`
    (LABEL_TAC "cc") THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `cohcarrier_hecke_t L H l (ring_module kx) (ze:int^2^2->W) =
      SND(cohcarrier_h1 L H (ring_module kx))
        (ring_mul kx (tw l) ((cd:int->W) e0)) ze`
    (LABEL_TAC "tz") THENL
     [MLXT_ATS "mms" [`(tw:num->W) l`; `(cd:int->W) e0`; `ze:int^2^2->W`]
        SUBST1_TAC THEN
      MLXT_AT "cde" [`e0:int`] (SUBST1_TAC o SYM) THEN
      MLXT_ATS "dlin" [`e0:int`; `(tw:num->W) l`; `ze:int^2^2->W`]
        (SUBST1_TAC o SYM) THEN
      MLXT_AT "zeq" [`l:num`; `d0:int`] (SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`kx:W ring`; `L:num`; `H:int->bool`; `FST(ring_module (kx:W ring))`;
        `SND(ring_module (kx:W ring))`; `e0:int`; `d0:int`;
        `cohcarrier_hecke_t L H l (ring_module kx) (ze:int^2^2->W)`]
       COHCARRIER_DIAMOND_MUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(ISPEC `kx:W ring` COHCARRIER_DIAMOND_OF_MEM) THEN
      MAP_EVERY EXISTS_TAC
       [`FST(ring_module (kx:W ring))`; `SND(ring_module (kx:W ring))`] THEN
      ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "cc" ACCEPT_TAC;
      USE_THEN "tz" ACCEPT_TAC;
      EXISTS_TAC `e0:int` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `d:int` THEN STRIP_TAC THEN
    MLXT_AT "zeq" [`l:num`; `d:int`] MP_TAC THEN
    MLXT_AT "dtc" [`l:num`; `d:int`; `ze:int^2^2->W`] SUBST1_TAC THEN
    MLXT_AT "cde" [`d:int`] SUBST1_TAC THEN
    MLXT_ATS "tlin" [`l:num`; `(cd:int->W) d`; `ze:int^2^2->W`]
      SUBST1_TAC THEN
    USE_THEN "tz" SUBST1_TAC THEN
    MLXT_ATS "mms"
     [`(cd:int->W) d`; `ring_mul kx ((tw:num->W) l) ((cd:int->W) e0)`;
      `ze:int^2^2->W`] (SUBST1_TAC o SYM) THEN
    DISCH_TAC THEN MLXT_CANCEL_TAC THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `ct:num->W` THEN CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MLXT_AT "cte" [`l:num`] (fun th -> REWRITE_TAC[th]);
    MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
    MLXT_AT "cte" [`l:num`]
     (MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 4. The ring generated over a complete discrete valuation ring by  *)
(* finitely many integral elements of a field, and its points.               *)
(* ------------------------------------------------------------------------- *)

(* The quotient map of a local ring by its maximal ideal is a residue map.   *)

let MLXT_RESIDUE_MAP_RING_COSET = prove
 (`!(r:A ring) j.
        local_ring r /\ maximal_ideal r j
        ==> residue_map (r,quotient_ring r j) (ring_coset r j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  ASM_SIMP_TAC[residue_map; RING_EPIMORPHISM_RING_COSET;
               RING_KERNEL_RING_COSET] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
    LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
  ASM_REWRITE_TAC[]);;

(* The ring R1 generated inside a field kb by the image of a complete        *)
(* discrete valuation ring Ap of characteristic 0 with finite residue field  *)
(* and a finite set ks of elements integral over Ap is a finite local domain *)
(* over Ap; so it has finitely many points chi i into complete discrete      *)
(* valuation rings ad i, finite over Ap, that are jointly injective.         *)

let MLXT_FINITE_DOMAIN_POINTS = prove
 (`!(Ap:P ring) (kb:W ring) (u:P->W) (ks:W->bool).
        DVR Ap /\
        (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
              FINITE(ring_carrier(quotient_ring Ap mp))) /\
        ring_char Ap = 0 /\ field kb /\ ring_monomorphism (Ap,kb) u /\
        FINITE ks /\ (!x. x IN ks ==> integral_element (Ap,kb) u x)
        ==> ?n (ad:num->((W->bool)#(W->bool)->bool) ring) hA chi.
              (!i. i < n
                   ==> DVR (ad i) /\
                       (?M. maximal_ideal (ad i) M /\
                            adically_complete (ad i) M /\
                            FINITE(ring_carrier(quotient_ring (ad i) M))) /\
                       ring_char (ad i) = 0 /\
                       ring_homomorphism (Ap,ad i) (hA i) /\
                       finite_algebra (Ap,ad i) (hA i) /\
                       (!c. c IN ring_carrier Ap /\ ring_unit (ad i) (hA i c)
                            ==> ring_unit Ap c) /\
                       ring_homomorphism
                        (subring_generated kb
                           (ks UNION IMAGE u (ring_carrier Ap)),ad i)
                        (chi i) /\
                       (!c. c IN ring_carrier Ap
                            ==> chi i (u c) = hA i c)) /\
              (!x. x IN ring_carrier
                         (subring_generated kb
                            (ks UNION IMAGE u (ring_carrier Ap))) /\
                   (!i. i < n ==> chi i x = ring_0 (ad i))
                   ==> x = ring_0 kb)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dvr") (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `mp:P->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "mon") STRIP_ASSUME_TAC))))) THEN
  USE_THEN "mon"
   (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `PID (Ap:P ring) /\ local_ring Ap /\ noetherian_ring Ap`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "dvr" MP_TAC THEN REWRITE_TAC[DVR] THEN
    MESON_TAC[PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Ap:P ring`; `kb:W ring`; `u:P->W`; `ks:W->bool`]
    FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `R1 = subring_generated (kb:W ring)
           (ks UNION IMAGE (u:P->W) (ring_carrier Ap))` THEN
  DISCH_THEN(LABEL_TAC "fin") THEN
  USE_THEN "fin" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[finite_algebra]) THEN
  SUBGOAL_THEN `integral_domain (R1:W ring)` ASSUME_TAC THENL
   [EXPAND_TAC "R1" THEN MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `local_ring (R1:W ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`Ap:P ring`; `R1:W ring`; `u:P->W`; `mp:P->bool`]
      FINITE_ALGEBRA_COMPLETE_DOMAIN_LOCAL_RING) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `radical (R1:W ring) {ring_0 R1} = {ring_0 R1}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RADICAL_PRIME_IDEAL THEN ASM_REWRITE_TAC[PRIME_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (Ap,R1:W ring) (u:P->W)` ASSUME_TAC THENL
   [REMOVE_THEN "mon" MP_TAC THEN ASM_REWRITE_TAC[ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier Ap /\ x IN ring_carrier R1 /\
          ring_mul R1 ((u:P->W) c) x = ring_0 R1
          ==> c = ring_0 Ap \/ x = ring_0 (R1:W ring)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:P`; `x:W`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R1:W ring`; `(u:P->W) c`; `x:W`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `Ap:P ring` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(DISJ_CASES_THEN2 MP_TAC (fun th -> REWRITE_TAC[th])) THEN
    MP_TAC(ISPECL [`Ap:P ring`; `R1:W ring`; `u:P->W`; `c:P`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Ap:P ring`; `quotient_ring (Ap:P ring) mp`; `ring_coset (Ap:P ring) mp`;
    `R1:W ring`; `u:P->W`]
   ISLOCALRING_EXISTS_FIN_POINTS_DVR_IINF_KER_EQ_BOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_KERNEL_RING_COSET; MLXT_RESIDUE_MAP_RING_COSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
    `ad:num->((W->bool)#(W->bool)->bool) ring` (X_CHOOSE_THEN
    `hA:num->P->(W->bool)#(W->bool)->bool` (X_CHOOSE_THEN
    `chi:num->W->(W->bool)#(W->bool)->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "p1")
      (CONJUNCTS_THEN2 (LABEL_TAC "p2") (K ALL_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `ad:num->((W->bool)#(W->bool)->bool) ring`;
    `hA:num->P->(W->bool)#(W->bool)->bool`;
    `chi:num->W->(W->bool)#(W->bool)->bool`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MLXT_AT "p1" [`i:num`] (fun th -> REWRITE_TAC[th]);
    X_GEN_TAC `x:W` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_0 (kb:W ring) = ring_0 (R1:W ring)` SUBST1_TAC THENL
     [EXPAND_TAC "R1" THEN REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
    USE_THEN "p2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 5. The character of an eigenclass is trivial at a prime where the *)
(* representation has trace 2 and determinant 1 on the inertia groups.       *)
(* ------------------------------------------------------------------------- *)

(* In the context of the values (an eigenform f with character chi, a ring   *)
(* homomorphism ph of its coefficients to a point ring a, the values dv of   *)
(* the diamonds on the unit classes, a representation rho over a with the    *)
(* traces dv d tv l): if rho has trace 2 and determinant 1 on the inertia    *)
(* groups at a prime q that divides L exactly once, then dv is 1 on the      *)
(* classes that are 1 modulo L DIV q. Where chi is ramified at q, an inertia *)
(* element sg that raises the q-th roots of unity to the power n satisfies   *)
(* (rho sg - dv d) (rho sg - dv (d [n])) = 0 for a class d with d d [n] in   *)
(* H; dv d dv (d [n]) = 1, so dv d = 1 by MLXT_MAT2_UNIPOTENT_SCALARS.       *)

let MLXT_INERTIA_CHARACTER_TRIVIAL = prove
 (mlrpc_tm
   (mlrpc_val_binders ^ "q. " ^
    "(" ^ mlrpc_val_ctx ^ ") /\\ " ^
    mlrpc_val_q ^ " /\\ " ^
    "(!c. c IN " ^ mlrpc_un ^ " ==> (dv:int->P) c IN ring_carrier a) /\\ " ^
    "(!v m sg. valuation_lies_over qb (v,m) q /\\ " ^
    "sg IN group_carrier(inertia_group " ^ mlrpc_q0 ^
    " I (subring_generated qb v) m) " ^
    "==> ring_matrix_trace a (rho sg) = ring_of_num a 2 /\\ " ^
    "ring_matrix_det a (rho sg) = ring_1 a) " ^
    "==> !n. coprime(n,L) /\\ (n == 1) (mod (L DIV q)) " ^
    "==> dv " ^ mlrpc_cl "n" ^ " = ring_1 a"),
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> LABEL_TAC "ctx" th THEN STRIP_ASSUME_TAC th) MP_TAC) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 6 cs)) THEN
    LABEL_TAC "dvc" (el 6 cs) THEN LABEL_TAC "in2" (el 7 cs)) THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (a:P ring)` ASSUME_TAC THENL
   [USE_THEN "ctx" (MP_TAC o el 1 o CONJUNCTS) THEN REWRITE_TAC[DVR] THEN
    MESON_TAC[PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&n:int) rem &L IN group_carrier(unit_group(integer_mod_ring L))`
  (LABEL_TAC "nu") THENL
   [MATCH_MP_TAC MLRPC_CLASS_IN_UNITS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `?d. coprime(d,L) /\ (d == 1) (mod (L DIV q)) /\
        ~((chi:num->complex) d = Cx(&1))`
  THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
      GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "ctx" (fun th ->
      MLRPC_INSTANCE_THEN (SUBST1_TAC o SYM)
       (SPEC `n:num` (el 22 (CONJUNCTS th)))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subring_generated complex_ring (gset:complex->bool)`; `a:P ring`;
      `ph:complex->P`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES]] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `a:P ring`; `j:P->bool`; `rho:(A->A)->P^2^2`; `L:num`;
    `chi:num->complex`; `f:complex->complex`; `p:num`; `ps:num->bool`;
    `gset:complex->bool`; `ph:complex->P`; `ex:num`; `H:int->bool`;
    `dv:int->P`; `tv:num->P`; `q:num`] MLRPC_VALUES_RAMIFIED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "rel" o CONJUNCT1) THEN
  MP_TAC(ISPEC `qb:A ring` MLRPC_QBAR_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`] MLPT_VALUATION_LIES_OVER_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->bool` (X_CHOOSE_THEN `mw:A->bool`
    (LABEL_TAC "wq"))) THEN
  SUBGOAL_THEN `coprime(n:num,q)` ASSUME_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!n q l:num. coprime(n,l) /\ q divides l ==> coprime(n,q)`) THEN
    EXISTS_TAC `L:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `w:A->bool`; `mw:A->bool`; `q:num`; `1`;
    `(&n:int) rem &(q EXP 1)`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[qbar_setting]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLRPC_CLASS_IN_UNITS THEN
      ASM_SIMP_TAC[EXP_1; PRIME_IMP_NZ]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:A->A` (CONJUNCTS_THEN2 (LABEL_TAC "sgi")
   (LABEL_TAC "sgp" o
    REWRITE_RULE[INT_OF_NUM_REM; NUM_OF_INT_OF_NUM; EXP_1] o CONJUNCT2))) THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier qb /\ ring_pow qb z q = ring_1 qb
          ==> sg z = ring_pow qb z n`
  (LABEL_TAC "sgn") THENL
   [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    MLXT_AT "sgp" [`z:A`] SUBST1_TAC THEN
    MATCH_MP_TAC MLRPC_RING_POW_CONG THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[CONG; MOD_MOD_REFL];
    ALL_TAC] THEN
  USE_THEN "ctx" (fun th ->
    MLRPC_INSTANCE_THEN (X_CHOOSE_THEN `d:int`
      (CONJUNCTS_THEN2 (LABEL_TAC "du") (LABEL_TAC "dh")))
     (SPEC `n:num` (el 23 (CONJUNCTS th)))) THEN
  USE_THEN "rel" (fun th ->
    MLRPC_INSTANCE_THEN (LABEL_TAC "r1")
     (SPECL [`w:A->bool`; `mw:A->bool`; `sg:A->A`; `n:num`; `d:int`] th)) THEN
  MP_TAC(SPECL [`L:num`; `d:int`; `(&n:int) rem &L`] MLXT_UNIT_CLASSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dc") (LABEL_TAC "dnu")) THEN
  MP_TAC(SPECL [`L:num`; `(&n:int) rem &L`; `d:int`] MLXT_UNIT_CLASSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "nc" o CONJUNCT1)] THEN
  MLXT_AT "dvc" [`(&n:int) rem &L`] (LABEL_TAC "dvn") THEN
  ABBREV_TAC `al = (dv:int->P) d` THEN
  ABBREV_TAC
   `be = (dv:int->P) (ring_mul (integer_mod_ring L) d ((&n:int) rem &L))` THEN
  SUBGOAL_THEN `(al:P) IN ring_carrier a /\ be IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "be"] THEN CONJ_TAC THEN
    USE_THEN "dvc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul a (al:P) be = ring_1 a` (LABEL_TAC "ab") THENL
   [MAP_EVERY EXPAND_TAC ["al"; "be"] THEN
    USE_THEN "ctx" (fun th ->
      MLRPC_INSTANCE_THEN (SUBST1_TAC o SYM)
       (SPECL [`d:int`; `ring_mul (integer_mod_ring L) d ((&n:int) rem &L)`]
         (el 20 (CONJUNCTS th)))) THEN
    MP_TAC(ISPECL [`integer_mod_ring L`; `d:int`; `d:int`; `(&n:int) rem &L`]
      RING_MUL_ASSOC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ctx" (fun th -> MATCH_MP_TAC(el 21 (CONJUNCTS th))) THEN
    USE_THEN "dh" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (a:P ring) ((rho:(A->A)->P^2^2) sg)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLTT_INERTIA_RING_MATRIX THEN
    MAP_EVERY EXISTS_TAC
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `j:P->bool`; `subring_generated (qb:A ring) w`; `mw:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:P ring`; `(rho:(A->A)->P^2^2) sg`; `al:P`; `be:P`]
    MLXT_MAT2_UNIPOTENT_SCALARS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "ctx" (MP_TAC o el 5 o CONJUNCTS) THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONV_TAC NUM_REDUCE_CONV;
      USE_THEN "in2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`w:A->bool`; `mw:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "al1")] THEN
  SUBGOAL_THEN `be:P = ring_1 a` (LABEL_TAC "be1") THENL
   [REMOVE_THEN "ab" MP_TAC THEN USE_THEN "al1" SUBST1_TAC THEN
    MP_TAC(ISPECL [`a:P ring`; `be:P`] RING_MUL_LID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ctx" (fun th ->
    MLRPC_INSTANCE_THEN MP_TAC
     (SPECL [`d:int`; `(&n:int) rem &L`] (el 20 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:P ring`; `(dv:int->P) ((&n:int) rem &L)`]
    RING_MUL_LID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* A unit class modulo L is the class of a number prime to L.                *)

let MLXT_CLASS_OF_NUM = prove
 (`!L c. ~(L = 0) /\ c IN group_carrier(unit_group(integer_mod_ring L))
         ==> ?n. c = &n /\ coprime(n,L) /\ (&n:int) rem &L = &n`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[MLCHI_IN_UNITS] THEN STRIP_TAC THEN
  EXISTS_TAC `num_of_int c` THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; num_coprime; INT_REM_LT]);;

(* A complete discrete valuation ring A1 with finite residue field and       *)
(* characteristic 0 that is a finite algebra over O has a copy Ac on every   *)
(* type into which the sequences of elements of O inject.                    *)

let MLXT_POINT_RING_COPY = prove
 (`!(O:R ring) (A1:B ring) (h:R->B) M1.
        finite_algebra (O,A1) h /\
        (?e:(num->R)->Q. !x y. e x = e y ==> x = y) /\
        DVR A1 /\ maximal_ideal A1 M1 /\ adically_complete A1 M1 /\
        FINITE(ring_carrier(quotient_ring A1 M1)) /\ ring_char A1 = 0
        ==> ?(Ac:Q ring) fc.
              ring_isomorphism (A1,Ac) fc /\ DVR Ac /\
              maximal_ideal Ac (IMAGE fc M1) /\
              adically_complete Ac (IMAGE fc M1) /\
              FINITE(ring_carrier(quotient_ring Ac (IMAGE fc M1))) /\
              ring_char Ac = 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`O:R ring`; `A1:B ring`; `h:R->B`]
    (INST_TYPE [`:Q`,`:C`] MLXT_FINITE_ALGEBRA_COPY)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Ac:Q ring` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `fc:B->Q` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`A1:B ring`; `Ac:Q ring`] ISOMORPHIC_RING_DVR) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`A1:B ring`; `Ac:Q ring`; `fc:B->Q`; `M1:B->bool`]
      MAXIMAL_IDEAL_ISOMORPHIC_IMAGE_EQ) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ADICALLY_COMPLETE_ISOMORPHIC_IMAGE THEN
    EXISTS_TAC `A1:B ring` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`A1:B ring`; `Ac:Q ring`; `fc:B->Q`; `M1:B->bool`]
      MLTT_FINITE_QUOTIENT_ISOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`A1:B ring`; `Ac:Q ring`] ISOMORPHIC_RING_CHAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[]]);;

(* The same at a point of a ring of eigenvalues. Let r1 be a ring with the   *)
(* values cd of the diamonds and a homomorphism ph of the coefficients of an *)
(* eigenform f with character chi, pi1 a homomorphism of r1 to a complete    *)
(* discrete valuation ring A1 that is finite over O, and rw a representation *)
(* over O, residually absolutely irreducible, with trace lam l at the        *)
(* Frobenius elements outside sp, where h1 (lam l) = pi1 (cd d ph (a_l(f)))  *)
(* for the classes d with d d [l] in H. If rw has trace 2 and determinant 1  *)
(* on the inertia groups at a prime v that divides L exactly once, v <> p,   *)
(* then pi1 (cd [n]) = 1 for the n prime to L that are 1 modulo L DIV v.     *)
(* (A1 is copied onto the type Q by MLXT_POINT_RING_COPY, and                *)
(* MLXT_INERTIA_CHARACTER_TRIVIAL is used at the copy.)                      *)

let MLXT_CHARACTER_TRIVIAL_AT_POINT = prove
 (`!(qb:A ring) (O:R ring) (k:K ring) (pl:R->K) p L sp (H:int->bool) v
    (r1:W ring) (A1:B ring) M1 (h1:R->B) (pi1:W->B) (rw:(A->A)->R^2^2)
    (rbar:(A->A)->K^2^2) (lam:num->R) (chi:num->complex)
    (f:complex->complex) gset (ph:complex->W) ex (cd:int->W).
        (?e:(num->R)->Q. !x y. e x = e y ==> x = y) /\
        qbar_setting qb /\ DVR O /\ residue_map (O,k) pl /\ prime p /\
        ~ring_unit O (ring_of_num O p) /\ ~(L = 0) /\ FINITE sp /\
        prime v /\ v divides L /\ ~(v EXP 2 divides L) /\ ~(v = p) /\
        (!n. coprime(n,L)
             ==> ?d. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                     ring_mul (integer_mod_ring L)
                       (ring_mul (integer_mod_ring L) d d) (&n rem &L)
                     IN H) /\
        DVR A1 /\ maximal_ideal A1 M1 /\ adically_complete A1 M1 /\
        FINITE(ring_carrier(quotient_ring A1 M1)) /\ ring_char A1 = 0 /\
        finite_algebra (O,A1) h1 /\
        (!c. c IN ring_carrier O /\ ring_unit A1 (h1 c) ==> ring_unit O c) /\
        ring_homomorphism (r1,A1) pi1 /\
        galois_rep_adic (subfield_generated qb {},qb) I O
          (ring_kernel (O,k) pl) rw /\
        residual_galois_rep (subfield_generated qb {},qb) I k rbar /\
        galois_rep_absolutely_irreducible
          (subfield_generated qb {},qb) I k rbar /\
        (!s. s IN group_carrier(galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pl (rw s) = rbar s) /\
        (!w m s. valuation_lies_over qb (w,m) v /\
                 s IN group_carrier
                       (inertia_group (subfield_generated qb {},qb) I
                          (subring_generated qb w) m)
                 ==> ring_matrix_trace O (rw s) = ring_of_num O 2 /\
                     ring_matrix_det O (rw s) = ring_1 O) /\
        (!l w m fb.
             prime l /\ ~(l IN sp) /\ valuation_lies_over qb (w,m) l /\
             is_frobenius_at (subfield_generated qb {},qb) I (w,m) l fb
             ==> ring_matrix_trace O (rw fb) = lam l /\
                 ring_matrix_det O (rw fb) = ring_of_num O l) /\
        dirichlet_character L chi /\ gamma1_eigenform_with L 2 chi f /\
        ring_homomorphism (subring_generated complex_ring gset,r1) ph /\
        (!l. prime l /\ ~(l IN sp)
             ==> qcoefficient (&1) f l IN
                 ring_carrier(subring_generated complex_ring gset)) /\
        qcoefficient (&1) f v IN
        ring_carrier(subring_generated complex_ring gset) /\
        (!d. coprime(d,L)
             ==> chi d IN
                 ring_carrier(subring_generated complex_ring gset)) /\
        (!d. coprime(d,L) ==> chi d pow (2 * ex + 1) = Cx(&1)) /\
        (!c. c IN group_carrier(unit_group(integer_mod_ring L))
             ==> cd c IN ring_carrier r1) /\
        (!c c'. c IN group_carrier(unit_group(integer_mod_ring L)) /\
                c' IN group_carrier(unit_group(integer_mod_ring L))
                ==> cd (ring_mul (integer_mod_ring L) c c') =
                    ring_mul r1 (cd c) (cd c')) /\
        (!c. c IN H ==> cd c = ring_1 r1) /\
        (!m. coprime(m,L) ==> ph (chi m) = cd (&m rem &L)) /\
        (!l d. prime l /\ ~(l IN sp) /\
               d IN group_carrier(unit_group(integer_mod_ring L)) /\
               ring_mul (integer_mod_ring L)
                 (ring_mul (integer_mod_ring L) d d) (&l rem &L) IN H
               ==> pi1 (ring_mul r1 (cd d) (ph (qcoefficient (&1) f l))) =
                   h1 (lam l))
        ==> !n. coprime(n,L) /\ (n == 1) (mod (L DIV v))
                ==> pi1 (cd (&n rem &L)) = ring_1 A1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
     (zip ["inj"; "qs"; "dvo"; "res"; "pp"; "pnu"; "ln0"; "fsp"; "pv";
           "vl"; "v2"; "vp"; "sq"; "dv1"; "mx1"; "ac1"; "fq1"; "ch1"; "fa1";
           "un1"; "hpi"; "adic"; "rres"; "irr"; "red"; "in2"; "frob"; "dch";
           "eig"; "hph"; "al"; "av"; "chs"; "chp"; "cdc"; "cdm"; "cdh";
           "phc"; "ee"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`O:R ring`; `A1:B ring`; `h1:R->B`; `M1:B->bool`]
    MLXT_POINT_RING_COPY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ac:Q ring` (X_CHOOSE_THEN `fc:B->Q`
   (CONJUNCTS_THEN2 (LABEL_TAC "iso") (CONJUNCTS_THEN2 (LABEL_TAC "dvc")
     STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `jc = IMAGE (fc:B->Q) M1` THEN
  USE_THEN "iso"
   (LABEL_TAC "hfc" o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "iso"
   (LABEL_TAC "mfc" o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  USE_THEN "fa1"
   (LABEL_TAC "hh1" o CONJUNCT1 o PURE_REWRITE_RULE[finite_algebra]) THEN
  SUBGOAL_THEN `ring_homomorphism (O,Ac:Q ring) ((fc:B->Q) o (h1:R->B))`
  (LABEL_TAC "hhq") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `A1:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (r1,Ac:Q ring) ((fc:B->Q) o (pi1:W->B))`
  (LABEL_TAC "hgq") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `A1:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:R ring`; `A1:B ring`; `Ac:Q ring`; `h1:R->B`; `fc:B->Q`]
    MLTT_ISOMORPHISM_COMPOSE_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "unq")] THEN
  SUBGOAL_THEN `ring_ideal (Ac:Q ring) jc` (LABEL_TAC "ijc") THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal (O:R ring) (ring_kernel (O,k) (pl:R->K))`
  (LABEL_TAC "mo") THENL
   [MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "mo" (LABEL_TAC "io" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  USE_THEN "adic"
   (LABEL_TAC "ghw" o CONJUNCT1 o PURE_REWRITE_RULE[galois_rep_adic]) THEN
  USE_THEN "rres" (LABEL_TAC "ghb" o CONJUNCT1 o CONJUNCT2 o
    PURE_REWRITE_RULE[residual_galois_rep]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier O /\ ~ring_unit O x
        ==> (fc:B->Q) ((h1:R->B) x) IN jc`
  (LABEL_TAC "nj") THENL
   [X_GEN_TAC `x:R` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Ac:Q ring`; `jc:Q->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ANTS_TAC THENL
     [USE_THEN "dvc" MP_TAC THEN SIMP_TAC[DVR]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`O:R ring`; `Ac:Q ring`; `(fc:B->Q) o (h1:R->B)`; `x:R`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[o_THM];
      DISCH_TAC THEN UNDISCH_TAC `~ring_unit (O:R ring) x` THEN
      REWRITE_TAC[] THEN USE_THEN "unq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_kernel (O,k) (pl:R->K) ==> (fc:B->Q) ((h1:R->B) x) IN jc`
  (LABEL_TAC "kj") THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN X_GEN_TAC `x:R` THEN
    STRIP_TAC THEN USE_THEN "nj" MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `x:R`]
      RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (Ac:Q ring) p IN jc` (LABEL_TAC "pj") THENL
   [MP_TAC(ISPECL [`O:R ring`; `Ac:Q ring`; `(fc:B->Q) o (h1:R->B)`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "nj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_adic (subfield_generated (qb:A ring) {},qb) I (Ac:Q ring) jc
      (\s. ring_matrix_map ((fc:B->Q) o (h1:R->B)) ((rw:(A->A)->R^2^2) s))`
  (LABEL_TAC "adq") THENL
   [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`O:R ring`; `ring_kernel (O,k) (pl:R->K)`] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_absolutely_irreducible (subfield_generated (qb:A ring) {},qb) I
      (quotient_ring (Ac:Q ring) jc)
      (\sg. ring_matrix_map (ring_coset Ac jc)
              (ring_matrix_map ((fc:B->Q) o (h1:R->B))
                 ((rw:(A->A)->R^2^2) sg)))`
  (LABEL_TAC "irq") THENL
   [MATCH_MP_TAC GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`O:R ring`; `ring_kernel (O,k) (pl:R->K)`] THEN
    ASM_REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE THEN
    EXISTS_TAC `rbar:(A->A)->K^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated complex_ring gset,Ac:Q ring)
      ((fc:B->Q) o (pi1:W->B) o (ph:complex->W))`
  (LABEL_TAC "hphq") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `A1:B ring` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `r1:W ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(p INSERT (sp:num->bool)) /\ p IN p INSERT sp /\
    (!l. ~(l IN p INSERT sp) ==> ~(l IN sp) /\ ~(l = p))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT] THEN MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `ps = p INSERT (sp:num->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fps")
   (CONJUNCTS_THEN2 (LABEL_TAC "pps") (LABEL_TAC "psp"))) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides L) /\ ~(l IN ps)
        ==> qcoefficient (&1) f l IN
            ring_carrier(subring_generated complex_ring gset)`
  (LABEL_TAC "alq") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MLXT_AT "psp" [`l:num`] STRIP_ASSUME_TAC THEN
    USE_THEN "al" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v divides (L DIV v))` (LABEL_TAC "nvd") THENL
   [REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
    USE_THEN "v2" MP_TAC THEN REWRITE_TAC[EXP_2] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!v t l:num. (v * t) * v = l ==> (v * v) divides l`) THEN
    EXISTS_TAC `t:num` THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    USE_THEN "vl" MP_TAC THEN REWRITE_TAC[DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  USE_THEN "vp" (LABEL_TAC "pnv" o GSYM) THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(unit_group(integer_mod_ring L))
        ==> (fc:B->Q) ((pi1:W->B) ((cd:int->W) c)) IN ring_carrier Ac`
  (LABEL_TAC "cdcq") THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r1:W ring`; `Ac:Q ring`; `(fc:B->Q) o (pi1:W->B)`;
                   `(cd:int->W) c`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "cdc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c c'. c IN group_carrier(unit_group(integer_mod_ring L)) /\
           c' IN group_carrier(unit_group(integer_mod_ring L))
           ==> (fc:B->Q) ((pi1:W->B)
                 ((cd:int->W) (ring_mul (integer_mod_ring L) c c'))) =
               ring_mul Ac (fc (pi1 (cd c))) (fc (pi1 (cd c')))`
  (LABEL_TAC "cdmq") THENL
   [MAP_EVERY X_GEN_TAC [`c:int`; `c':int`] THEN STRIP_TAC THEN
    MLXT_AT "cdm" [`c:int`; `c':int`] SUBST1_TAC THEN
    MP_TAC(ISPECL [`r1:W ring`; `Ac:Q ring`; `(fc:B->Q) o (pi1:W->B)`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN USE_THEN "cdc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN (H:int->bool)
        ==> (fc:B->Q) ((pi1:W->B) ((cd:int->W) c)) = ring_1 Ac`
  (LABEL_TAC "cdhq") THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    MLXT_AT "cdh" [`c:int`] SUBST1_TAC THEN
    MP_TAC(ISPECL [`r1:W ring`; `Ac:Q ring`; `(fc:B->Q) o (pi1:W->B)`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. coprime(m,L)
        ==> (fc:B->Q) ((pi1:W->B) ((ph:complex->W) ((chi:num->complex) m))) =
            fc (pi1 ((cd:int->W) (&m rem &L)))`
  (LABEL_TAC "phcq") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MLXT_AT "phc" [`m:num`] SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w m sg.
        valuation_lies_over (qb:A ring) (w,m) v /\
        sg IN group_carrier(inertia_group (subfield_generated qb {},qb) I
                (subring_generated qb w) m)
        ==> ring_matrix_trace (Ac:Q ring)
              (ring_matrix_map ((fc:B->Q) o (h1:R->B))
                 ((rw:(A->A)->R^2^2) sg)) = ring_of_num Ac 2 /\
            ring_matrix_det Ac (ring_matrix_map (fc o h1) (rw sg)) =
            ring_1 Ac`
  (LABEL_TAC "in2q") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (O:R ring) ((rw:(A->A)->R^2^2) sg)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLTT_INERTIA_RING_MATRIX THEN
      MAP_EVERY EXISTS_TAC
       [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
        `ring_kernel (O,k) (pl:R->K)`; `subring_generated (qb:A ring) w`;
        `m:A->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MLXT_AT "in2" [`w:A->bool`; `m:A->bool`; `sg:A->A`] STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL [`O:R ring`; `Ac:Q ring`; `(fc:B->Q) o (h1:R->B)`;
                   `(rw:(A->A)->R^2^2) sg`] RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`O:R ring`; `Ac:Q ring`; `(fc:B->Q) o (h1:R->B)`;
                   `(rw:(A->A)->R^2^2) sg`] RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`O:R ring`; `Ac:Q ring`; `(fc:B->Q) o (h1:R->B)`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    MP_TAC(ISPECL [`O:R ring`; `Ac:Q ring`; `(fc:B->Q) o (h1:R->B)`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l w m fb d.
        prime l /\ ~(l IN ps) /\ ~(l divides L) /\
        valuation_lies_over (qb:A ring) (w,m) l /\
        is_frobenius_at (subfield_generated qb {},qb) I (w,m) l fb /\
        d IN group_carrier(unit_group(integer_mod_ring L)) /\
        ring_mul (integer_mod_ring L) (ring_mul (integer_mod_ring L) d d)
          (&l rem &L) IN (H:int->bool)
        ==> ring_matrix_trace (Ac:Q ring)
              (ring_matrix_map ((fc:B->Q) o (h1:R->B))
                 ((rw:(A->A)->R^2^2) fb)) =
            ring_mul Ac (fc ((pi1:W->B) ((cd:int->W) d)))
              (fc (pi1 ((ph:complex->W) (qcoefficient (&1) f l)))) /\
            ring_matrix_det Ac (ring_matrix_map (fc o h1) (rw fb)) =
            ring_of_num Ac l`
  (LABEL_TAC "trq") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MLXT_AT "psp" [`l:num`] STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `O:R ring`;
      `ring_kernel (O,k) (pl:R->K)`; `Ac:Q ring`; `(fc:B->Q) o (h1:R->B)`;
      `rw:(A->A)->R^2^2`; `w:A->bool`; `m:A->bool`; `l:num`; `fb:A->A`;
      `lam:num->R`; `l:num`] MLTT_FROBENIUS_TRACE_DET_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "frob" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`w:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN REWRITE_TAC[] THEN
    MLXT_AT "ee" [`l:num`; `d:int`] (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r1:W ring`; `Ac:Q ring`; `(fc:B->Q) o (pi1:W->B)`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "cdc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated complex_ring (gset:complex->bool)` THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "al" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[o_THM] (ISPECL
   [`qb:A ring`; `Ac:Q ring`; `jc:Q->bool`;
    `\s:A->A. ring_matrix_map ((fc:B->Q) o (h1:R->B))
                ((rw:(A->A)->R^2^2) s)`;
    `L:num`; `chi:num->complex`; `f:complex->complex`; `p:num`;
    `ps:num->bool`; `gset:complex->bool`;
    `(fc:B->Q) o (pi1:W->B) o (ph:complex->W)`; `ex:num`; `H:int->bool`;
    `(fc:B->Q) o (pi1:W->B) o (cd:int->W)`;
    `\l:num. (fc:B->Q) ((pi1:W->B) ((ph:complex->W) (qcoefficient (&1) f l)))`;
    `v:num`] MLXT_INERTIA_CHARACTER_TRIVIAL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MLRPC_INSTANCE_THEN MP_TAC (SPEC `n:num` th)) THEN
  MP_TAC(ISPECL [`A1:B ring`; `Ac:Q ring`; `fc:B->Q`] RING_HOMOMORPHISM_1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  DISCH_TAC THEN
  USE_THEN "mfc" (MATCH_MP_TAC o CONJUNCT2 o
    PURE_REWRITE_RULE[ring_monomorphism]) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r1:W ring` THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "cdc" MATCH_MP_TAC THEN
  MATCH_MP_TAC MLRPC_CLASS_IN_UNITS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 6. The twisted system of a class is the system of a point of the  *)
(* Hecke algebra of Gamma_0(L).                                              *)
(* ------------------------------------------------------------------------- *)

(* The characteristic of the residue field is the prime that is not a unit.  *)

let MLXT_RESIDUE_CHAR = prove
 (`!(O:R ring) (k:K ring) pl p.
        residue_map (O,k) pl /\ prime p /\ ~ring_unit O (ring_of_num O p)
        ==> ring_char k = p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`] RING_CHAR_DIVIDES_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    MATCH_MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`]
      RESIDUE_MAP_FIELD) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `ring_of_num (O:R ring) p`]
    RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  FIRST_ASSUM(SUBST1_TAC o SPEC `p:num` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
    MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1 o
    GEN_REWRITE_RULE I [residue_map]) THEN
  REWRITE_TAC[]);;

(* The class of a number that is 1 modulo L.                                 *)

let MLXT_CLASS_ONE = prove
 (`!L l. (l == 1) (mod L)
         ==> (&l:int) rem &L = ring_1 (integer_mod_ring L)`,
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_REM_EQ; GSYM num_congruent]);;

(* THE POINT OF AN EIGENCLASS. Let O be a discrete valuation ring with       *)
(* residue map pl onto k, p prime and not a unit of O, vq a finite set of    *)
(* primes dividing L exactly once, none of them p, H = cohcarrier_tw_units   *)
(* p L vq, Ap a complete discrete valuation ring finite over O, u an         *)
(* embedding of Ap into a field kb, and ze <> 0 a class of Hom(Gamma_H(L),   *)
(* kb) that is an eigenclass of the diamonds (values cd) and of the U_q, q   *)
(* in vq (values cq), with <d> T_l ze = u (hAp (lam l)) ze for the primes l  *)
(* outside sp and the classes d with d d l in H. If rw is an adic            *)
(* representation over O, residually absolutely irreducible, with trace      *)
(* lam l and determinant l at the Frobenius elements outside sp, and trace 2 *)
(* and determinant 1 on the inertia groups at the primes of vq, then lam is  *)
(* the system of a ring homomorphism of gamma0_hecke_algebra L sp into O.    *)

let MLXT_EIGENCLASS_POINT = prove
 (`!(qb:A ring) (O:R ring) (k:K ring) (pl:R->K) p L sp vq (Ap:P ring)
    (hAp:R->P) (lam:num->R) (rw:(A->A)->R^2^2) (rbar:(A->A)->K^2^2)
    (kb:W ring) (u:P->W) (ze:int^2^2->W) (cd:int->W) (cq:num->W).
        (?e:(num->R)->Q. !x y. e x = e y ==> x = y) /\
        qbar_setting qb /\ DVR O /\ residue_map (O,k) pl /\
        prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
        ~(L = 0) /\ FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
        FINITE vq /\
        (!v. v IN vq
             ==> prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
                 ~(v = p)) /\
        DVR Ap /\
        (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
              FINITE(ring_carrier(quotient_ring Ap mp))) /\
        ring_char Ap = 0 /\ ring_homomorphism (O,Ap) hAp /\
        finite_algebra (O,Ap) hAp /\
        (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
        (!l. prime l /\ ~(l IN sp) ==> lam l IN ring_carrier O) /\
        field kb /\ ring_monomorphism (Ap,kb) u /\
        ze IN group_carrier
               (FST(cohcarrier_h1 L (cohcarrier_tw_units p L vq)
                      (ring_module kb))) /\
        ~(ze = group_id
                (FST(cohcarrier_h1 L (cohcarrier_tw_units p L vq)
                       (ring_module kb)))) /\
        (!l d. prime l /\ ~(l IN sp) /\
               d IN group_carrier(unit_group(integer_mod_ring L)) /\
               ring_mul (integer_mod_ring L)
                 (ring_mul (integer_mod_ring L) d d) ((&l:int) rem &L) IN
               cohcarrier_tw_units p L vq
               ==> cohcarrier_diamond L (cohcarrier_tw_units p L vq) d
                     (cohcarrier_hecke_t L (cohcarrier_tw_units p L vq) l
                        (ring_module kb) ze) =
                   SND(cohcarrier_h1 L (cohcarrier_tw_units p L vq)
                         (ring_module kb)) (u (hAp (lam l))) ze) /\
        (!e. e IN group_carrier(unit_group(integer_mod_ring L))
             ==> cd e IN ring_carrier kb /\
                 cohcarrier_diamond L (cohcarrier_tw_units p L vq) e ze =
                 SND(cohcarrier_h1 L (cohcarrier_tw_units p L vq)
                       (ring_module kb)) (cd e) ze) /\
        (!q. q IN vq
             ==> cq q IN ring_carrier kb /\
                 cohcarrier_hecke_t L (cohcarrier_tw_units p L vq) q
                   (ring_module kb) ze =
                 SND(cohcarrier_h1 L (cohcarrier_tw_units p L vq)
                       (ring_module kb)) (cq q) ze) /\
        galois_rep_adic (subfield_generated qb {},qb) I O
          (ring_kernel (O,k) pl) rw /\
        residual_galois_rep (subfield_generated qb {},qb) I k rbar /\
        galois_rep_absolutely_irreducible
          (subfield_generated qb {},qb) I k rbar /\
        (!s. s IN group_carrier(galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pl (rw s) = rbar s) /\
        (!q v m s.
             q IN vq /\ valuation_lies_over qb (v,m) q /\
             s IN group_carrier
                   (inertia_group (subfield_generated qb {},qb) I
                      (subring_generated qb v) m)
             ==> ring_matrix_trace O (rw s) = ring_of_num O 2 /\
                 ring_matrix_det O (rw s) = ring_1 O) /\
        (!l v m f.
             prime l /\ ~(l IN sp) /\ valuation_lies_over qb (v,m) l /\
             is_frobenius_at (subfield_generated qb {},qb) I (v,m) l f
             ==> ring_matrix_trace O (rw f) = lam l /\
                 ring_matrix_det O (rw f) = ring_of_num O l)
        ==> ?y. ring_homomorphism (gamma0_hecke_algebra L sp,O) y /\
                !l. prime l /\ ~(l IN sp)
                    ==> y (heckerest L (hecke l 2)) = lam l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
     (zip ["inj"; "qs"; "dvo"; "res"; "pp"; "p2"; "pnu"; "ln0"; "fsp";
           "sq"; "fvq"; "vqc"; "dvp"; "mpx"; "chp"; "hap"; "fap"; "unp";
           "lamc"; "fld"; "um"; "zzin"; "zznz"; "zzeq"; "cdz"; "cqz"; "adic";
           "rres"; "irr"; "red"; "in2"; "frob"]
          (CONJUNCTS th))) THEN
  USE_THEN "vqc" (fun th ->
    LABEL_TAC "vq3" (MESON[th]
     `!v. v IN vq ==> prime v /\ v divides L /\ ~(v EXP 2 divides L)`) THEN
    LABEL_TAC "vq2" (MESON[th] `!v. v IN vq ==> prime v /\ v divides L`)) THEN
  MP_TAC(SPECL [`p:num`; `L:num`; `vq:num->bool`] MLRPB_TW_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `H = cohcarrier_tw_units p L (vq:num->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hs") (CONJUNCTS_THEN2
   (LABEL_TAC "odd") (CONJUNCTS_THEN2 (LABEL_TAC "hp") (LABEL_TAC "h1")))) THEN
  USE_THEN "um"
   (LABEL_TAC "uh" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "fld" (LABEL_TAC "domk" o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `ring_char (kb:W ring) = 0` (LABEL_TAC "chk0") THENL
   [MP_TAC(ISPECL [`Ap:P ring`; `kb:W ring`; `u:P->W`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  USE_THEN "res" (LABEL_TAC "hpl" o
    MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1 o
    GEN_REWRITE_RULE I [residue_map]) THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `p:num`]
    MLXT_RESIDUE_CHAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "chk")] THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  SUBGOAL_THEN `ring_monomorphism (O,Ap) (hAp:R->P)` (LABEL_TAC "monop") THENL
   [REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
     [USE_THEN "hap" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MLRPB_DVR_HOMOMORPHISM_INJECTIVE THEN
    EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (O,kb) ((u:P->W) o (hAp:R->P))`
  (LABEL_TAC "monok") THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `Ap:P ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "monok"
   (LABEL_TAC "hok" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) ==> (hAp:R->P) (lam l) IN ring_carrier Ap`
  (LABEL_TAC "lmc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:R ring` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lamc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp)
        ==> (u:P->W) ((hAp:R->P) (lam l)) IN ring_carrier kb`
  (LABEL_TAC "twc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `Ap:P ring` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lmc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 (integer_mod_ring L) IN
    group_carrier(unit_group(integer_mod_ring L)) /\
    ring_1 (integer_mod_ring L) IN (H:int->bool)`
  (CONJUNCTS_THEN2 (LABEL_TAC "oneu") (LABEL_TAC "oneh")) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_1];
      MP_TAC(ISPECL [`unit_group(integer_mod_ring L)`; `H:int->bool`]
        IN_SUBGROUP_ID) THEN
      ASM_REWRITE_TAC[UNIT_GROUP]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[o_THM] (ISPECL
   [`kb:W ring`; `L:num`; `H:int->bool`; `sp:num->bool`; `p EXP L`;
    `(u:P->W) o (hAp:R->P) o (lam:num->R)`; `cd:int->W`; `ze:int^2^2->W`]
   MLXT_EIGEN_DATA)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cdm") (CONJUNCTS_THEN2
   (LABEL_TAC "cd1") (CONJUNCTS_THEN2 (LABEL_TAC "cdn")
   (X_CHOOSE_THEN `ct:num->W`
     (CONJUNCTS_THEN2 (LABEL_TAC "cte") (LABEL_TAC "ctw")))))) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) /\ (l == 1) (mod L)
        ==> (ct:num->W) l = u ((hAp:R->P) (lam l))`
  (LABEL_TAC "ct1") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`L:num`; `l:num`] MLXT_CLASS_ONE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "ctw"
     (MP_TAC o SPECL [`l:num`; `ring_1 (integer_mod_ring L)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
    MLXT_AT "cd1" [`ring_1 (integer_mod_ring L)`] SUBST1_TAC THEN
    MLXT_AT "cte" [`l:num`] (ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`kb:W ring`; `(ct:num->W) l`] RING_MUL_LID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. coprime(n,L)
        ==> ?d. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                ring_mul (integer_mod_ring L)
                  (ring_mul (integer_mod_ring L) d d) (&n rem &L) IN
                (H:int->bool)`
  (LABEL_TAC "sqr") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(&n:int) rem &L IN group_carrier(unit_group(integer_mod_ring L))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLRPC_CLASS_IN_UNITS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`L:num`; `H:int->bool`; `p EXP L`; `(&n:int) rem &L`]
      MLRPB_SQRT_CLASS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "hp" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m0. ~(m0 = 0)
         ==> ?l. prime l /\ ~(l IN sp) /\ (l == 1) (mod m0) /\
                 (l == 1) (mod L) /\
                 ~((ct:num->W) l = ring_of_num kb (l + 1))`
  (LABEL_TAC "ne") THENL
   [X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `rbar:(A->A)->K^2^2`; `p:num`; `m0 * L`;
      `sp:num->bool`] GALOIS_REP_FROBENIUS_CONG_1_TRACE_NE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `w:A->bool`
     (X_CHOOSE_THEN `mw:A->bool` (X_CHOOSE_THEN `fb:A->A`
       (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
         (zip ["lp"; "lsp"; "lnd"; "lcg"; "lw"; "lf"; "ltr"]
              (CONJUNCTS th))))))) THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(l == 1) (mod m0) /\ (l == 1) (mod L)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "lcg" MP_TAC THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MLXT_AT "ct1" [`l:num`] SUBST1_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(lam:num->R) l = ring_of_num O (l + 1)` ASSUME_TAC THENL
     [USE_THEN "monok" (MATCH_MP_TAC o CONJUNCT2 o
        PURE_REWRITE_RULE[ring_monomorphism]) THEN
      ASM_SIMP_TAC[RING_OF_NUM; o_THM] THEN
      MP_TAC(ISPECL [`O:R ring`; `kb:W ring`; `(u:P->W) o (hAp:R->P)`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "lf" (ASSUME_TAC o MATCH_MP MLRPC_FROBENIUS_IN_GALOIS) THEN
    SUBGOAL_THEN `ring_matrix (O:R ring) ((rw:(A->A)->R^2^2) fb)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLTT_FROBENIUS_RING_MATRIX THEN
      MAP_EVERY EXISTS_TAC
       [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
        `ring_kernel (O,k) (pl:R->K)`; `w:A->bool`; `mw:A->bool`; `l:num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ltr" MP_TAC THEN REWRITE_TAC[] THEN
    MLXT_AT "red" [`fb:A->A`] (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `(rw:(A->A)->R^2^2) fb`]
      RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MLXT_AT "frob" [`l:num`; `w:A->bool`; `mw:A->bool`; `fb:A->A`]
      (SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; GSYM ADD1; ring_of_num]);
    ALL_TAC] THEN
  ABBREV_TAC
   `ks = IMAGE (cd:int->W) (group_carrier(unit_group(integer_mod_ring L)))
         UNION IMAGE (cq:num->W) vq` THEN
  SUBGOAL_THEN `FINITE (ks:W->bool)` (LABEL_TAC "fks") THENL
   [EXPAND_TAC "ks" THEN REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
    MATCH_MP_TAC FINITE_IMAGE THEN ASM_SIMP_TAC[MLCHT_UNITS_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ks ==> integral_element (Ap,kb:W ring) (u:P->W) x`
  (LABEL_TAC "iks") THENL
   [EXPAND_TAC "ks" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    X_GEN_TAC `x:W` THEN DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THENL
     [MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_IMAGE THEN
      MAP_EVERY EXISTS_TAC [`p EXP L`; `ring_1 (Ap:P ring)`] THEN
      ASM_SIMP_TAC[RING_1; EXP_EQ_0; PRIME_IMP_NZ] THEN
      MLXT_AT "cdz" [`e:int`] (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      MLXT_AT "cdn" [`e:int`] SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLRPB_HECKE_EIGENVALUE_INTEGRAL THEN
      MAP_EVERY EXISTS_TAC
       [`L:num`; `H:int->bool`; `q:num`; `ze:int^2^2->W`] THEN
      ASM_REWRITE_TAC[] THEN
      MLXT_AT "cqz" [`q:num`] (fun th -> REWRITE_TAC[th]) THEN
      MLXT_AT "vq2" [`q:num`] (fun th -> SIMP_TAC[th; PRIME_IMP_NZ])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Ap:P ring`; `kb:W ring`; `u:P->W`; `ks:W->bool`]
    FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ap:P ring`; `kb:W ring`; `u:P->W`; `ks:W->bool`]
    MLXT_FINITE_DOMAIN_POINTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `R1 = subring_generated (kb:W ring)
           (ks UNION IMAGE (u:P->W) (ring_carrier Ap))` THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:num` (X_CHOOSE_THEN
    `ad:num->((W->bool)#(W->bool)->bool) ring` (X_CHOOSE_THEN
    `ha:num->P->(W->bool)#(W->bool)->bool` (X_CHOOSE_THEN
    `pt:num->W->(W->bool)#(W->bool)->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")))))) THEN
  DISCH_THEN(LABEL_TAC "hur" o CONJUNCT1 o
    PURE_REWRITE_RULE[finite_algebra]) THEN
  SUBGOAL_THEN
   `integral_domain (R1:W ring) /\ ring_char R1 = 0 /\
    ring_monomorphism (R1,kb) (\x:W. x) /\
    ring_mul R1 = ring_mul kb /\ ring_1 R1 = ring_1 kb /\
    ring_0 R1 = ring_0 kb /\ ring_of_num R1 = ring_of_num kb`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R1" THEN
    REWRITE_TAC[SUBRING_GENERATED; RING_CHAR_SUBRING_GENERATED;
                RING_MONOMORPHISM_INCLUSION;
                RING_OF_NUM_SUBRING_GENERATED] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
      USE_THEN "domk" ACCEPT_TAC;
      USE_THEN "chk0" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!e. e IN group_carrier(unit_group(integer_mod_ring L))
         ==> (cd:int->W) e IN ring_carrier R1) /\
    (!q. q IN vq ==> (cq:num->W) q IN ring_carrier R1)`
  (CONJUNCTS_THEN2 (LABEL_TAC "cdr") (LABEL_TAC "cqr")) THENL
   [MAP_EVERY EXPAND_TAC ["R1"; "ks"] THEN CONJ_TAC THEN GEN_TAC THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THENL
     [MLXT_AT "cdz" [`e:int`] (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      DISJ1_TAC THEN DISJ1_TAC THEN EXISTS_TAC `e:int` THEN
      ASM_REWRITE_TAC[];
      MLXT_AT "cqz" [`q:num`] (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      DISJ1_TAC THEN DISJ2_TAC THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) ==> ~(l IN vq) /\ ~(l divides L)`
  (LABEL_TAC "nvq") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l divides L)` ASSUME_TAC THENL
     [DISCH_TAC THEN MLXT_AT "sq" [`l:num`] MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MLXT_AT "vq2" [`l:num`] MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ctt = \m:num. if m IN vq then (cq:num->W) m else ct m` THEN
  SUBGOAL_THEN
   `(!m. m IN vq ==> (ctt:num->W) m = cq m) /\
    (!m. ~(m IN vq) ==> ctt m = ct m)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ctv") (LABEL_TAC "ctn")) THENL
   [EXPAND_TAC "ctt" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp)
        ==> (ctt:num->W) l = ct l /\ ct l IN ring_carrier R1`
  (LABEL_TAC "cttc") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MLXT_AT "nvq" [`l:num`] STRIP_ASSUME_TAC THEN
    MLXT_AT "ctn" [`l:num`] (fun th -> REWRITE_TAC[th]) THEN
    MLXT_AT "cte" [`l:num`] (X_CHOOSE_THEN `e:int`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`R1:W ring`; `(u:P->W) ((hAp:R->P) ((lam:num->R) l))`; `(cd:int->W) e`]
     RING_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `Ap:P ring` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "lmc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "cdr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. prime m /\ ~(m IN sp) \/ m IN vq
        ==> (prime m /\ ~(m divides L) \/ m divides L) /\
            (ctt:num->W) m IN ring_carrier R1`
  (LABEL_TAC "ts12") THENL
   [X_GEN_TAC `m:num` THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
     [MLXT_AT "nvq" [`m:num`] STRIP_ASSUME_TAC THEN
      MLXT_AT "cttc" [`m:num`] (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
      ASM_REWRITE_TAC[];
      MLXT_AT "vq2" [`m:num`] STRIP_ASSUME_TAC THEN
      MLXT_AT "ctv" [`m:num`] SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cqr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. prime m /\ ~(m IN sp) \/ m IN vq
        ==> cohcarrier_hecke_t L H m (ring_module kb) (ze:int^2^2->W) =
            SND(cohcarrier_h1 L H (ring_module kb)) (ctt m) ze`
  (LABEL_TAC "ts22") THENL
   [X_GEN_TAC `m:num` THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
     [MLXT_AT "cttc" [`m:num`] (SUBST1_TAC o CONJUNCT1) THEN
      MLXT_AT "cte" [`m:num`] (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
      MLXT_AT "ctv" [`m:num`] SUBST1_TAC THEN
      MLXT_AT "cqz" [`m:num`] (ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN group_carrier(unit_group(integer_mod_ring L))
        ==> cohcarrier_diamond L H e (ze:int^2^2->W) =
            SND(cohcarrier_h1 L H (ring_module kb)) (cd e) ze`
  (LABEL_TAC "cdz2") THENL
   [X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    MLXT_AT "cdz" [`e:int`] (ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  USE_THEN "ne" (MP_TAC o SPEC `1`) THEN REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:num` (fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
     (zip ["l0p"; "l0s"; "l0a"; "l0c"; "l0n"] (CONJUNCTS th)))) THEN
  SUBGOAL_THEN `~((ctt:num->W) l0 = ring_of_num kb (l0 + 1))`
  (LABEL_TAC "l0t") THENL
   [MLXT_AT "cttc" [`l0:num`] (SUBST1_TAC o CONJUNCT1) THEN
    USE_THEN "l0n" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[IN_UNION; IN_ELIM_THM] (ISPECL
   [`L:num`; `H:int->bool`;
    `{l | prime l /\ ~(l IN sp)} UNION (vq:num->bool)`; `vq:num->bool`;
    `R1:W ring`; `kb:W ring`; `\x:W. x`; `ctt:num->W`; `cd:int->W`;
    `ze:int^2^2->W`; `p EXP L`; `l0:num`] MLRPB_EIGENFORM_CORE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:num->complex` (X_CHOOSE_THEN
    `f:complex->complex` (X_CHOOSE_THEN `ph:complex->W`
     (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
       (zip ["dch"; "chH"; "eig"; "hph"; "pha"; "phc"]
            (CONJUNCTS th)))))) THEN
  USE_THEN "hph" (fun th ->
    let s = rand(rand(rator(rand(rator(concl th))))) in
    ABBREV_TAC(mk_eq(mk_var("gset",type_of s),s))) THEN
  SUBGOAL_THEN
   `(!m. prime m /\ ~(m IN sp) \/ m IN vq
         ==> qcoefficient (&1) f m IN
             ring_carrier(subring_generated complex_ring gset)) /\
    (!d. coprime(d,L)
         ==> (chi:num->complex) d IN
             ring_carrier(subring_generated complex_ring gset))`
  (CONJUNCTS_THEN2 (LABEL_TAC "gsa") (LABEL_TAC "gsc")) THENL
   [EXPAND_TAC "gset" THEN CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_UNION; IN_ELIM_THM] THENL
     [DISJ1_TAC THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp)
        ==> qcoefficient (&1) f l IN
            ring_carrier(subring_generated complex_ring gset)`
  (LABEL_TAC "gsl") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "gsa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. coprime(d,L) ==> (chi:num->complex) d pow (p EXP L) = Cx(&1)`
  (LABEL_TAC "chpw") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:num`; `chi:num->complex`; `d:num`; `p EXP L`]
      DIRICHLET_CHARACTER_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "chH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[COPRIME_LEXP] THEN
    MP_TAC(SPECL [`p:num`; `L:num`; `vq:num->bool`; `d:num`]
      MLRPC_TW_UNITS_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "odd" (X_CHOOSE_THEN `ex:num` (LABEL_TAC "pex" o SYM) o
    REWRITE_RULE[ODD_EXISTS; ADD1]) THEN
  SUBGOAL_THEN
   `!v n. v IN vq /\ coprime(n,L) /\ (n == 1) (mod (L DIV v))
          ==> (cd:int->W) (&n rem &L) = ring_1 kb`
  (LABEL_TAC "triv") THENL
   [MAP_EVERY X_GEN_TAC [`v:num`; `n:num`] THEN STRIP_TAC THEN
    MLXT_AT "vqc" [`v:num`] STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN
     `(&n:int) rem &L IN group_carrier(unit_group(integer_mod_ring L))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLRPC_CLASS_IN_UNITS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MLXT_AT "cdr" [`(&n:int) rem &L`] ASSUME_TAC THEN
    SUBGOAL_THEN
     `ring_sub R1 ((cd:int->W) (&n rem &L)) (ring_1 R1) = ring_0 kb`
    MP_TAC THENL
     [ALL_TAC;
      SUBGOAL_THEN `ring_0 (kb:W ring) = ring_0 (R1:W ring)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`R1:W ring`; `(cd:int->W) (&n rem &L)`; `ring_1 (R1:W ring)`]
       RING_SUB_EQ_0) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[RING_1] THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[]] THEN
    USE_THEN "p2" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MLXT_AT "p1" [`i:num`] (fun th ->
      MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
       (zip ["i1"; "i2"; "i3"; "i4"; "i5"; "i6"; "i7"; "i8"]
            (CONJUNCTS th))) THEN
    MP_TAC(ISPECL
     [`R1:W ring`; `(ad:num->((W->bool)#(W->bool)->bool) ring) i`;
      `(pt:num->W->(W->bool)#(W->bool)->bool) i`] RING_HOMOMORPHISM_SUB) THEN
    ANTS_TAC THENL [USE_THEN "i7" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(cd:int->W) (&n rem &L)`; `ring_1 (R1:W ring)`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_1] THEN ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`R1:W ring`; `(ad:num->((W->bool)#(W->bool)->bool) ring) i`;
      `(pt:num->W->(W->bool)#(W->bool)->bool) i`] RING_HOMOMORPHISM_1) THEN
    ANTS_TAC THENL [USE_THEN "i7" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(pt:num->W->(W->bool)#(W->bool)->bool) i ((cd:int->W) (&n rem &L)) =
      ring_1 (ad i)`
    SUBST1_TAC THENL
     [ALL_TAC; MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_1]] THEN
    USE_THEN "i2" (X_CHOOSE_THEN `mi:((W->bool)#(W->bool)->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `O:R ring`; `k:K ring`; `pl:R->K`; `p:num`; `L:num`;
      `sp:num->bool`; `H:int->bool`; `v:num`; `R1:W ring`;
      `(ad:num->((W->bool)#(W->bool)->bool) ring) i`;
      `mi:((W->bool)#(W->bool)->bool)->bool`;
      `(ha:num->P->(W->bool)#(W->bool)->bool) i o (hAp:R->P)`;
      `(pt:num->W->(W->bool)#(W->bool)->bool) i`; `rw:(A->A)->R^2^2`;
      `rbar:(A->A)->K^2^2`; `lam:num->R`; `chi:num->complex`;
      `f:complex->complex`; `gset:complex->bool`; `ph:complex->W`; `ex:num`;
      `cd:int->W`] MLXT_CHARACTER_TRIVIAL_AT_POINT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_ALGEBRA_TRANS THEN EXISTS_TAC `Ap:P ring` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[o_THM] THEN X_GEN_TAC `c:R` THEN STRIP_TAC THEN
        USE_THEN "unp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "i6" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `O:R ring` THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`w:A->bool`; `m:A->bool`; `s:A->A`] THEN
        STRIP_TAC THEN USE_THEN "in2" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`v:num`; `w:A->bool`; `m:A->bool`] THEN
        ASM_REWRITE_TAC[];
        USE_THEN "gsa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
        MLXT_AT "nvq" [`l:num`] STRIP_ASSUME_TAC THEN
        MLXT_AT "pha" [`l:num`] SUBST1_TAC THEN
        MLXT_AT "ctn" [`l:num`] SUBST1_TAC THEN
        MLXT_AT "ctw" [`l:num`; `d:int`] SUBST1_TAC THEN
        REWRITE_TAC[o_THM] THEN USE_THEN "i8" MATCH_MP_TAC THEN
        USE_THEN "lmc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l. prime l /\ ~(l IN sp) ==> (ctt:num->W) l IN ring_carrier R1) /\
    (!l. prime l /\ ~(l IN sp)
         ==> cohcarrier_hecke_t L H l (ring_module kb) (ze:int^2^2->W) =
             SND(cohcarrier_h1 L H (ring_module kb)) (ctt l) ze) /\
    (!m0. ~(m0 = 0)
          ==> ?l. prime l /\ ~(l IN sp) /\ (l == 1) (mod m0) /\
                  ~(ctt l = ring_of_num kb (l + 1)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "cttr")
    (CONJUNCTS_THEN2 (LABEL_TAC "cttz") (LABEL_TAC "ne2"))) THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MLXT_AT "ts12" [`l:num`] (ACCEPT_TAC o CONJUNCT2);
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MLXT_AT "ts22" [`l:num`] ACCEPT_TAC;
      X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
      MLXT_AT "ne" [`m0:num`] (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
      MLXT_AT "cttc" [`l:num`] (SUBST1_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[] (ISPECL
   [`L:num`; `H:int->bool`; `sp:num->bool`; `vq:num->bool`; `R1:W ring`;
    `kb:W ring`; `\x:W. x`; `ctt:num->W`; `cd:int->W`; `ze:int^2^2->W`;
    `p EXP L`] MLRPB_TWIST_CORE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vp:num->bool` (X_CHOOSE_THEN
    `y:((complex->complex)->complex->complex)->W`
    (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["vps"; "vpc"; "yh"; "yv"] (CONJUNCTS th))))) THEN
  SUBGOAL_THEN `vp:num->bool = {}` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN X_GEN_TAC `v:num` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(v:num) IN vq` ASSUME_TAC THENL
     [USE_THEN "vps" (MP_TAC o SPEC `v:num` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MLXT_AT "vpc" [`v:num`] (X_CHOOSE_THEN `c:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "cu") (CONJUNCTS_THEN2 (LABEL_TAC "cc")
       (LABEL_TAC "cn")))) THEN
    MP_TAC(SPECL [`L:num`; `c:int`] MLXT_CLASS_OF_NUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nr")))) THEN
    SUBGOAL_THEN `(n == 1) (mod (L DIV v))` ASSUME_TAC THENL
     [REWRITE_TAC[num_congruent] THEN USE_THEN "cc" ACCEPT_TAC; ALL_TAC] THEN
    REMOVE_THEN "cn" MP_TAC THEN REWRITE_TAC[] THEN
    MLXT_AT "triv" [`v:num`; `n:num`] MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "yh" (LABEL_TAC "yh" o
    REWRITE_RULE[NPRODUCT_CLAUSES; MULT_CLAUSES]) THEN
  REMOVE_THEN "yv" (LABEL_TAC "yv" o
    REWRITE_RULE[NPRODUCT_CLAUSES; MULT_CLAUSES]) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp)
        ==> (y:((complex->complex)->complex->complex)->W)
              (heckerest L (hecke l 2)) = u ((hAp:R->P) (lam l))`
  (LABEL_TAC "yval") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MLXT_AT "nvq" [`l:num`] STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `coprime(l:num,L)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    MLXT_AT "sqr" [`l:num`] (X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
    MLXT_AT "yv" [`l:num`; `d:int`] SUBST1_TAC THEN
    MLXT_AT "ctn" [`l:num`] SUBST1_TAC THEN
    SUBGOAL_THEN `ring_mul (R1:W ring) = ring_mul kb` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MLXT_AT "ctw" [`l:num`; `d:int`] ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (O,R1:W ring) ((u:P->W) o (hAp:R->P))`
  (LABEL_TAC "monor") THENL
   [REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `Ap:P ring` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "monok" (ACCEPT_TAC o CONJUNCT2 o
        PURE_REWRITE_RULE[ring_monomorphism])];
    ALL_TAC] THEN
  USE_THEN "monor"
   (LABEL_TAC "hor" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier (gamma0_hecke_algebra L sp)
        ==> ?b. b IN ring_carrier O /\
                ((u:P->W) o (hAp:R->P)) b =
                (y:((complex->complex)->complex->complex)->W) t`
  (LABEL_TAC "yim") THENL
   [SUBGOAL_THEN
     `IMAGE (y:((complex->complex)->complex->complex)->W)
        (ring_carrier (gamma0_hecke_algebra L sp)) SUBSET
      IMAGE ((u:P->W) o (hAp:R->P)) (ring_carrier O)`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN MESON_TAC[]] THEN
    MP_TAC(SPECL [`L:num`; `sp:num->bool`] MLT1_HA_GENERATED) THEN
    ANTS_TAC THENL [USE_THEN "sq" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL
     [`gamma0_hecke_algebra L sp`; `R1:W ring`;
      `y:((complex->complex)->complex->complex)->W`;
      `{mlt1_ttl L sp q | q | prime q /\ ~(q IN sp)}`]
     SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `mlt1_ttl L sp q = heckerest L (hecke q 2)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC MLT1_TTL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[] THEN
      MLXT_AT "nvq" [`q:num`] (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `mlt1_ttl L sp q = heckerest L (hecke q 2)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC MLT1_TTL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(lam:num->R) q` THEN
      REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
       [MLXT_AT "yval" [`q:num`] ACCEPT_TAC;
        MLXT_AT "lamc" [`q:num`] ACCEPT_TAC];
      MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `O:R ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gamma0_hecke_algebra L sp`; `R1:W ring`; `O:R ring`;
    `y:((complex->complex)->complex->complex)->W`; `(u:P->W) o (hAp:R->P)`]
   MLRPB_RING_HOMOMORPHISM_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:((complex->complex)->complex->complex)->R`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yy"))) THEN
  EXISTS_TAC `y1:((complex->complex)->complex->complex)->R` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  MLXT_AT "nvq" [`l:num`] STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `heckerest L (hecke l 2) IN ring_carrier(gamma0_hecke_algebra L sp)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "monok" (MATCH_MP_TAC o CONJUNCT2 o
    PURE_REWRITE_RULE[ring_monomorphism]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `gamma0_hecke_algebra L sp` THEN ASM_REWRITE_TAC[];
    MLXT_AT "lamc" [`l:num`] ACCEPT_TAC;
    MLXT_AT "yy" [`heckerest L (hecke l 2)`] SUBST1_TAC THEN
    REWRITE_TAC[o_THM] THEN MLXT_AT "yval" [`l:num`] ACCEPT_TAC]);;

(* THE POINT OF A TWISTED CLASS: the same for a class z <> 0 of              *)
(* Hom(Gamma_H(L), Ap) with <d> T_l z = hAp (lam l) z for the primes l       *)
(* outside sp and the classes d with d d l in H (MLXT_SPLIT gives an         *)
(* eigenclass over an algebraically closed field above Ap).                  *)

let MLXT_TWISTED_CLASS_POINT = prove
 (`!(qb:A ring) (O:R ring) (k:K ring) (pl:R->K) p L sp vq (Ap:P ring)
    (hAp:R->P) (lam:num->R) (z:int^2^2->P) (rw:(A->A)->R^2^2)
    (rbar:(A->A)->K^2^2).
        (?e:(num->R)->Q. !x y. e x = e y ==> x = y) /\
        qbar_setting qb /\ DVR O /\ residue_map (O,k) pl /\
        prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
        ~(L = 0) /\ FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
        FINITE vq /\
        (!v. v IN vq
             ==> prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
                 ~(v = p)) /\
        DVR Ap /\
        (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
              FINITE(ring_carrier(quotient_ring Ap mp))) /\
        ring_char Ap = 0 /\ ring_homomorphism (O,Ap) hAp /\
        finite_algebra (O,Ap) hAp /\
        (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
        (!l. prime l /\ ~(l IN sp) ==> lam l IN ring_carrier O) /\
        z IN group_carrier
              (FST(cohcarrier_h1 L (cohcarrier_tw_units p L vq)
                     (ring_module Ap))) /\
        ~(z = group_id
               (FST(cohcarrier_h1 L (cohcarrier_tw_units p L vq)
                      (ring_module Ap)))) /\
        (!l d. prime l /\ ~(l IN sp) /\
               d IN group_carrier(unit_group(integer_mod_ring L)) /\
               ring_mul (integer_mod_ring L)
                 (ring_mul (integer_mod_ring L) d d) ((&l:int) rem &L) IN
               cohcarrier_tw_units p L vq
               ==> cohcarrier_diamond L (cohcarrier_tw_units p L vq) d
                     (cohcarrier_hecke_t L (cohcarrier_tw_units p L vq) l
                        (ring_module Ap) z) =
                   SND(cohcarrier_h1 L (cohcarrier_tw_units p L vq)
                         (ring_module Ap)) (hAp (lam l)) z) /\
        galois_rep_adic (subfield_generated qb {},qb) I O
          (ring_kernel (O,k) pl) rw /\
        residual_galois_rep (subfield_generated qb {},qb) I k rbar /\
        galois_rep_absolutely_irreducible
          (subfield_generated qb {},qb) I k rbar /\
        (!s. s IN group_carrier(galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pl (rw s) = rbar s) /\
        (!q v m s.
             q IN vq /\ valuation_lies_over qb (v,m) q /\
             s IN group_carrier
                   (inertia_group (subfield_generated qb {},qb) I
                      (subring_generated qb v) m)
             ==> ring_matrix_trace O (rw s) = ring_of_num O 2 /\
                 ring_matrix_det O (rw s) = ring_1 O) /\
        (!l v m f.
             prime l /\ ~(l IN sp) /\ valuation_lies_over qb (v,m) l /\
             is_frobenius_at (subfield_generated qb {},qb) I (v,m) l f
             ==> ring_matrix_trace O (rw f) = lam l /\
                 ring_matrix_det O (rw f) = ring_of_num O l)
        ==> ?y. ring_homomorphism (gamma0_hecke_algebra L sp,O) y /\
                !l. prime l /\ ~(l IN sp)
                    ==> y (heckerest L (hecke l 2)) = lam l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
     (zip ["inj"; "qs"; "dvo"; "res"; "pp"; "p2"; "pnu"; "ln0"; "fsp";
           "sq"; "fvq"; "vqc"; "dvp"; "mpx"; "chp"; "hap"; "fap"; "unp";
           "lamc"; "zin"; "znz"; "zeq"; "adic"; "rres"; "irr"; "red"; "in2";
           "frob"] (CONJUNCTS th))) THEN
  USE_THEN "vqc" (fun th ->
    LABEL_TAC "vq2" (MESON[th] `!v. v IN vq ==> prime v /\ v divides L`)) THEN
  MP_TAC(SPECL [`p:num`; `L:num`; `vq:num->bool`] MLRPB_TW_UNITS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "hs" o CONJUNCT1)] THEN
  SUBGOAL_THEN `integral_domain (Ap:P ring)` (LABEL_TAC "domp") THENL
   [USE_THEN "dvp" MP_TAC THEN REWRITE_TAC[DVR] THEN
    MESON_TAC[PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) ==> (hAp:R->P) (lam l) IN ring_carrier Ap`
  (LABEL_TAC "lmc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:R ring` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lamc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[o_THM] (ISPECL
   [`Ap:P ring`; `L:num`; `cohcarrier_tw_units p L (vq:num->bool)`;
    `sp:num->bool`; `vq:num->bool`; `(hAp:R->P) o (lam:num->R)`;
    `z:int^2^2->P`] MLXT_SPLIT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kb:((P#P->bool)#num) ring`
   (X_CHOOSE_THEN `u:P->(P#P->bool)#num`
   (X_CHOOSE_THEN `ze:int^2^2->(P#P->bool)#num`
   (X_CHOOSE_THEN `cd:int->(P#P->bool)#num`
   (X_CHOOSE_THEN `cq:num->(P#P->bool)#num`
     (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
       (zip ["acf"; "chk"; "um"; "zzin"; "zznz"; "zzeq"; "cdz"; "cqz"]
            (CONJUNCTS th)))))))) THEN
  USE_THEN "acf"
   (LABEL_TAC "fld" o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `O:R ring`; `k:K ring`; `pl:R->K`; `p:num`; `L:num`;
    `sp:num->bool`; `vq:num->bool`; `Ap:P ring`; `hAp:R->P`; `lam:num->R`;
    `rw:(A->A)->R^2^2`; `rbar:(A->A)->K^2^2`; `kb:((P#P->bool)#num) ring`;
    `u:P->(P#P->bool)#num`; `ze:int^2^2->(P#P->bool)#num`;
    `cd:int->(P#P->bool)#num`; `cq:num->(P#P->bool)#num`]
   MLXT_EIGENCLASS_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 7. For the level of a point of the image ring: the level N DIV m. *)
(* ------------------------------------------------------------------------- *)

(* The product m of a finite set s of primes whose squares, and not their    *)
(* cubes, divide N: m divides N, and every prime of s divides N DIV m        *)
(* exactly once.                                                             *)

let MLXT_NPRODUCT_COPRIME = prove
 (`!s. FINITE s
       ==> (!q. q IN s ==> prime q)
           ==> !v. prime v /\ ~(v IN s) ==> coprime(v,nproduct s (\q. q))`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; COPRIME_1; FORALL_IN_INSERT; IN_INSERT;
           DE_MORGAN_THM; COPRIME_RMUL] THEN
  MESON_TAC[DISTINCT_PRIME_COPRIME]);;

let MLXT_NPRODUCT_DIVIDES = prove
 (`!N s. FINITE s
         ==> (!q. q IN s ==> prime q /\ q divides N)
             ==> nproduct s (\q. q) divides N`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; DIVIDES_1; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN STRIP_TAC THEN
  STRIP_TAC THEN MATCH_MP_TAC DIVIDES_MUL THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPEC `s:num->bool` MLXT_NPRODUCT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MLXT_NPRODUCT_LEVEL = prove
 (`!N s. ~(N = 0) /\ FINITE s /\
         (!q. q IN s
              ==> prime q /\ q EXP 2 divides N /\ ~(q EXP 3 divides N))
         ==> nproduct s (\q. q) divides N /\
             ~(N DIV nproduct s (\q. q) = 0) /\
             (!q. q divides N DIV nproduct s (\q. q) ==> q divides N) /\
             (!v. v IN s
                  ==> v divides N DIV nproduct s (\q. q) /\
                      ~(v EXP 2 divides N DIV nproduct s (\q. q)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hq"))) THEN
  ABBREV_TAC `m = nproduct s (\q:num. q)` THEN
  SUBGOAL_THEN `m divides N` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    MP_TAC(SPECL [`N:num`; `s:num->bool`] MLXT_NPRODUCT_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MLXT_AT "hq" [`q:num`] STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `q EXP 2 divides N` THEN REWRITE_TAC[EXP_2] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ABBREV_TAC `t = N DIV m` THEN
  SUBGOAL_THEN `N = t * m` (LABEL_TAC "nt") THENL
   [EXPAND_TAC "t" THEN UNDISCH_TAC `m divides N` THEN
    REWRITE_TAC[DIVIDES_DIV_MULT] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(N = 0)` THEN
    USE_THEN "nt" SUBST1_TAC THEN REWRITE_TAC[MULT_CLAUSES];
    USE_THEN "nt" SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  MLXT_AT "hq" [`v:num`] STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`\q:num. q`; `s:num->bool`; `v:num`] NPRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m' = nproduct (s DELETE v) (\q:num. q)` THEN
  DISCH_THEN(LABEL_TAC "mv" o SYM) THEN
  SUBGOAL_THEN `coprime(v:num,m')` ASSUME_TAC THENL
   [EXPAND_TAC "m'" THEN
    MP_TAC(SPEC `s DELETE (v:num)` MLXT_NPRODUCT_COPRIME) THEN
    REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      MLXT_AT "hq" [`q:num`] (fun th -> REWRITE_TAC[th]);
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `v divides t` ASSUME_TAC THENL
   [UNDISCH_TAC `v EXP 2 divides N` THEN USE_THEN "nt" SUBST1_TAC THEN
    USE_THEN "mv" SUBST1_TAC THEN REWRITE_TAC[EXP_2] THEN
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!v t m' c:num. coprime(v,m') /\ t * m' = v * c ==> v divides t`) THEN
    MAP_EVERY EXISTS_TAC [`m':num`; `c:num`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`v:num`; `t * m':num`; `v * c:num`] EQ_MULT_LCANCEL) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    POP_ASSUM MP_TAC THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(v EXP 3 divides N)` THEN REWRITE_TAC[] THEN
  USE_THEN "nt" SUBST1_TAC THEN USE_THEN "mv" SUBST1_TAC THEN
  UNDISCH_TAC `v EXP 2 divides t` THEN
  REWRITE_TAC[EXP_2; NUM_RING `v EXP 3 = v * v * v`] THEN
  CONV_TAC NUMBER_RULE);;

the_interface := ml_aut_xi_tw_saved_interface;;
type_invention_error := ml_aut_xi_tw_saved_tie;;
