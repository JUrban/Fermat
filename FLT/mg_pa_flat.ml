(* ========================================================================= *)
(* FLATNESS ON THE POINTS OF THE HECKE ALGEBRAS, AT A PRIME p THAT DOES NOT  *)
(* DIVIDE THE LEVEL.                                                         *)
(*                                                                           *)
(* The end of the file is the flatness statement that modularity lifting     *)
(* takes as an input (the antecedent of POINTS_ES3_FLAT_AT, FLT/             *)
(* datumflat.ml):                                                            *)
(*                                                                           *)
(*   MG_PA_FLAT   k an algebraic closure of the rationals (qbar_setting k),  *)
(*      p an odd prime, sp a finite set that contains p and the primes of N, *)
(*      a a complete discrete valuation ring of characteristic 0 with finite *)
(*      residue field and p in its maximal ideal j, chi a point of           *)
(*      gamma0_hecke_algebra N sp in a. Then EVERY adic representation rho   *)
(*      over a with absolutely irreducible residual representation, trace    *)
(*      chi(T_l) and determinant l at the Frobenius elements at the primes l *)
(*      outside sp, is flat at p when p does not divide N.                   *)
(*                                                                           *)
(* It is proved from two theorems:                                           *)
(*   MG_ACL_SA_FLAT_MODEL (FLT/mg_acl_joins.ml)   the group                  *)
(*      J_0(N)[l^n], l not dividing N, is a flat Galois module over Z_(l)    *)
(*      (the finite flat model of the torsion of the Jacobian);              *)
(*   MG_EP_NEWFORM (FLT/mg_eigenplane_rep.ml)   the eigenplane of a          *)
(*      newform f of level M over a complete discrete valuation ring O: a    *)
(*      representation rc over O ITSELF with the Frobenius traces of f, and  *)
(*      a homomorphism lat of O^2 into a finite power of the Tate module of  *)
(*      J_0(M) that is saturated (lat x vanishes at the level n exactly when *)
(*      x is p^n y) and carries the action of rc to the Galois action.       *)
(*                                                                           *)
(* The statements of the file, in its order.                                 *)
(*  GENERAL LEMMAS (no notion of the area)                                   *)
(*   GROUP_EPIMORPHISM_FACTOR_MONOMORPHISM   a homomorphism f with the       *)
(*      kernel of an epimorphism q is fb o q for a monomorphism fb.          *)
(*   TATE_MODULE_COMPONENT_HOMOMORPHISM   the component at n of the Tate     *)
(*      module of an abelian group G is a homomorphism into G[p^n].          *)
(*   GROUP_EPIMORPHISM_RESIDUE_VECTOR, RESIDUE_VECTOR_PRINCIPAL_KERNEL       *)
(*      reduction of vectors along a ring epimorphism is onto; modulo a      *)
(*      principal ideal (c) its kernel is c a^n.                             *)
(*   FLAT_GALOIS_MODULE_COIMAGE   if f is an equivariant homomorphism of G   *)
(*      into a flat Galois module, and q an equivariant epimorphism of G     *)
(*      onto H with the same kernel, then H is a flat Galois module.         *)
(*   FLAT_GALOIS_MODULE_TATE_LATTICE_LEVEL   the level n of the theorem      *)
(*      after it: (a/p^n a)^N with the reduction of r is a flat Galois       *)
(*      module over Z_(p).                                                   *)
(*   GALOIS_REP_FLAT_AT_TATE_LATTICE   THE LATTICE THEOREM. Let G be an      *)
(*      abelian group with an action of the Galois group such that every     *)
(*      G[p^n] is a flat Galois module over Z_(p). Let r be a family of      *)
(*      matrices over a local Noetherian ring a (a/j finite, p in j) and     *)
(*      lat a homomorphism of a^N into a finite power of the Tate module of  *)
(*      G, saturated, that carries the action of r to that of the Galois     *)
(*      group. Then r is flat at p.                                          *)
(*   ABELIAN_GROUP_JZERO   jzero k h n is an abelian group.                  *)
(*  FLATNESS AT A PRIME p THAT DOES NOT DIVIDE THE LEVEL                     *)
(*   MG_PA_EP_POINT   the eigenplane at a point chi of the Hecke algebra of  *)
(*      level N (from MG_EP_NEWFORM by MLPT_POINT_NEWFORM of FLT/            *)
(*      ml_aut_point.ml).                                                    *)
(*   MG_PA_FLAT_OF_LATTICE   the lattice theorem at G = J_0(M0), p not       *)
(*      dividing M0, with MG_ACL_SA_FLAT_MODEL.                              *)
(*   MG_PA_FLAT_EXISTS   the existence form: at a point chi there is a       *)
(*      representation rc over a itself with the traces chi(T_l), unramified *)
(*      outside p N, that is flat at p.                                      *)
(*   MG_PA_FLAT   the statement above, and MG_PA_FLAT3, MG_PA_TOP_22, _23,   *)
(*      MG_PA_TOP3_22, _23, _G2: the statement at 3 and the instances at the *)
(*      types at which modularity lifting uses it.                           *)
(*                                                                           *)
(* The proofs. The lattice theorem: for every n the map x |-> (lat x i n) i  *)
(* is a homomorphism of a^N into the d-fold product of G[p^n] whose kernel   *)
(* is p^n a^N (saturation), that is the kernel of the reduction onto         *)
(* (a/p^n a)^N; the product is flat (FLAT_GALOIS_MODULE_PRODUCT), so is its  *)
(* subgroup (FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE; the descent hypothesis *)
(* is RAT_LOCALIZED_AT_DESCENT). An ideal J with a/J finite contains a power *)
(* of j, so some p^n, and (a/J)^N is a quotient of (a/p^n a)^N               *)
(* (FLAT_GALOIS_MODULE_FREE_PUSHFORWARD). MG_PA_FLAT: the representation rc  *)
(* of the point and the given rho are adic over a with the same traces and   *)
(* determinants at the Frobenius elements outside sp, and rho is residually  *)
(* absolutely irreducible: they are conjugate over a (GALOIS_REP_ADIC_EQUIV_ *)
(* OF_CHARPOLY_FROBENIUS_UNCOND, FLT/galrepfrob.ml), and flatness            *)
(* passes to a conjugate (GALOIS_REP_FLAT_AT_EQUIV, FLT/ml_p_level3          *)
(* .ml). No ring beside a and no irreducibility over the fraction field are  *)
(* needed.                                                                   *)
(*                                                                           *)
(* The inputs are in the form with a homomorphism h of the rational field    *)
(* into k, the end in the form of modularity lifting (the prime subfield     *)
(* with I): for a field k with qbar_setting there is h                       *)
(* (RATIONAL_FIELD_EMBEDDING_CHAR_0), k is algebraic over the rational field *)
(* by h (ALGEBRAIC_EXTENSION_FROM_PRIME_SUBFIELD) and the two Galois groups  *)
(* are equal (GALOIS_GROUP_RATIONAL), so are the notions that depend on the  *)
(* base through the Galois group only.                                       *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface of the parser at its end. No new constant.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 18 theorems of this file are kept.  *)

let mg_pa_flat_saved_tie = !type_invention_error;;
(* The needs lines, each with what the file is cited for:                    *)
(*   FLT/ml_p_level3.ml     GALOIS_REP_FLAT_AT_EQUIV; its chain has          *)
(*                               ml_aut_point.ml (MLPT_POINT_NEWFORM),       *)
(*                               galrepfrob.ml (GALOIS_REP_ADIC_EQUIV_OF_    *)
(*                               CHARPOLY_FROBENIUS_UNCOND), flatrep.ml,     *)
(*                               finflat.ml, framedlocal.ml (RESIDUE_VECTOR_ *)
(*                               SURJECTIVE) and ml_inputs.ml                *)
(*   Library/agm.ml              (Elliptic/ecdensity.ml takes it off the     *)
(*                               list of loaded files, and FLT/              *)
(*                               jzerofrobmodl.ml needs it)                  *)
(*   FLT/jzerohecke.ml      jzero, hecke_operator_along                      *)
(*   FLT/curvefrobendo.ml, modcurve_basechangeauto.ml, jonediamondcomm       *)
(*   .ml, modcurve_jqcoeff.ml, modcurve_x0degree.ml, modcurve_mazurff.ml,    *)
(*   modcurve_jqfrob.ml, jzerofrobmodl.ml   the chain of jzerofrobmodl.ml    *)
(*                               (jzero_c in the definition of FLT/          *)
(*                               mg_pa_defs.ml)                              *)
(*   FLT/relgrouplaw.ml, smoothmorphisms.ml, ml_inputs_transport.ml          *)
(*                               the other files of FLT/mg_pa_defs.ml        *)
(*   FLT/mg_pa_defs.ml      jzero_reduction_modl (the definition)            *)
(*   FLT/mg_eigenplane_rep.ml   MG_EP_NEWFORM                                *)
(*   FLT/mg_acl_joins.ml    MG_ACL_SA_FLAT_MODEL                             *)
(*   FLT/curvemultidegree.ml (the first line), moduletracedet.ml,            *)
(*   mg_jzero_torsion_module.ml, hopforders.ml                               *)
(*                               for the order of the load only (the first   *)
(*                               is read before ANT/number_field_places.ml)  *)
(*   FLT/jzerocusp.ml       MODULAR_FUNCTION_FIELD_BAR_FIELD_EXTENSION       *)
(*   FLT/valuationtr26.ml   ALGEBRAIC_EXTENSION_FROM_PRIME_SUBFIELD          *)
(* The calls of prioritize between the lines fix the order of the numeral    *)
(* priorities under which each file is first read.                           *)
type_invention_error := false;;
needs "FLT/curvemultidegree.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/moduletracedet.ml";;
type_invention_error := false;;
needs "FLT/mg_eigenplane_rep.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_jzero_torsion_module.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/hopforders.ml";;
type_invention_error := false;;
needs "FLT/mg_acl_joins.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/ml_p_level3.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/curvefrobendo.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_basechangeauto.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/jonediamondcomm.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_mazurff.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jqfrob.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/jzerofrobmodl.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/ml_inputs_transport.ml";;
type_invention_error := false;;
needs "FLT/mg_pa_defs.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/jzerocusp.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationtr26.ml";;
type_invention_error := true;;

let mg_pa_flat_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* The conjuncts of a theorem as assumptions with the given labels.          *)

let mg_pa_flat_labels (labs:string list) : thm_tactic =
  fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c) (zip labs (CONJUNCTS th));;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The first isomorphism theorem in the form of a factor: a homomorphism f   *)
(* of G whose kernel is the kernel of an epimorphism q of G onto H is fb o q *)
(* for a monomorphism fb of H.                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_EPIMORPHISM_FACTOR_MONOMORPHISM = prove
 (`!(G:A group) (H:B group) (L:C group) (q:A->B) (f:A->C).
        group_epimorphism(G,H) q /\ group_homomorphism(G,L) f /\
        (!x. x IN group_carrier G
             ==> (f x = group_id L <=> q x = group_id H))
        ==> ?fb. group_monomorphism(H,L) fb /\
                 !x. x IN group_carrier G ==> fb(q x) = f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "epi")
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "ker"))) THEN
  USE_THEN "epi" (fun th ->
    LABEL_TAC "qh" (CONJUNCT1(GEN_REWRITE_RULE I [group_epimorphism] th)) THEN
    LABEL_TAC "qs" (CONJUNCT2(GEN_REWRITE_RULE I [group_epimorphism] th))) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> ((f:A->C) x = f y <=> (q:A->B) x = q y)`
  (LABEL_TAC "eq") THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`L:C group`; `(f:A->C) x`; `(f:A->C) y`]
      GROUP_DIV_EQ_ID) THEN
    MP_TAC(ISPECL [`H:B group`; `(q:A->B) x`; `(q:A->B) y`]
      GROUP_DIV_EQ_ID) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_VALUE_IN_CARRIER]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_VALUE_IN_CARRIER]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_DIV th)]) THEN
    USE_THEN "qh" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_DIV th)]) THEN
    USE_THEN "ker" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:A. x IN group_carrier G`; `f:A->C`; `q:A->B`]
    FUNCTION_FACTORS_LEFT_GEN) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [USE_THEN "eq" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fb:B->C` (LABEL_TAC "fb")) THEN
  EXISTS_TAC `fb:B->C` THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "fb" (fun th -> MESON_TAC[th])] THEN
  REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EPIMORPHISM_FACTOR THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `q:A->B`; `f:A->C`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "fb" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "qs" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REMOVE_THEN "fb" (MP_TAC o SPEC `x:A`) THEN
  REMOVE_THEN "ker" (MP_TAC o SPEC `x:A`) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The component at n of the Tate module of an abelian group G is a          *)
(* homomorphism into the group of the elements of G that p^n kills.          *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_COMPONENT_HOMOMORPHISM = prove
 (`!(G:A group) p n.
        abelian_group G
        ==> group_homomorphism
             (tate_module G p,
              subgroup_generated G
               {z | z IN group_carrier G /\
                    group_pow G z (p EXP n) = group_id G})
             (\x. x n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[TATE_MODULE_MUL_ID; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[IN_TATE_MODULE] THEN
  X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reduction of vectors along a ring epimorphism is an epimorphism of the    *)
(* free modules (RESIDUE_VECTOR_RING_HOMOMORPHISM with                       *)
(* RESIDUE_VECTOR_SURJECTIVE).                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_EPIMORPHISM_RESIDUE_VECTOR = prove
 (`!n (a:A ring) (b:B ring) (f:A->B).
        ring_epimorphism(a,b) f
        ==> group_epimorphism
             (FST(free_module a {i:num | i < n}),
              FST(free_module b {i:num | i < n}))
             (residue_vector n f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`]
    RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]);
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `y:num->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`; `y:num->B`]
      RESIDUE_VECTOR_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the reduction of vectors modulo a principal ideal (c): a    *)
(* vector of a^n reduces to 0 exactly when it is c y for a vector y.         *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_VECTOR_PRINCIPAL_KERNEL = prove
 (`!n (a:A ring) c x.
        c IN ring_carrier a /\
        x IN group_carrier(FST(free_module a {i:num | i < n}))
        ==> (residue_vector n (ring_coset a (ideal_generated a {c})) x =
             group_id(FST(free_module
                           (quotient_ring a (ideal_generated a {c}))
                           {i:num | i < n})) <=>
             ?y. y IN group_carrier(FST(free_module a {i:num | i < n})) /\
                 x = SND(free_module a {i:num | i < n}) c y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `EXTENSIONAL {i:num | i < n} (x:num->A) /\
    (!i. i < n ==> x i IN ring_carrier a)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:num->A) IN group_carrier(FST(free_module a {i:num | i < n}))` THEN
    SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal a (ideal_generated a {c:A})` ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  REWRITE_TAC[residue_vector; FREE_MODULE_OPERATIONS; RESTRICTION_EXTENSION;
              IN_ELIM_THM; o_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
               IN_IDEAL_GENERATED_SING_EQ] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o REWRITE_RULE
     [ring_divides; RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM;
      SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->A` (LABEL_TAC "z")) THEN
    EXISTS_TAC `RESTRICTION {i:num | i < n} (z:num->A)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      USE_THEN "z" (fun th -> SIMP_TAC[th]);
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `{i:num | i < n}` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      USE_THEN "z" (fun th -> ASM_SIMP_TAC[th])];
    DISCH_THEN(X_CHOOSE_THEN `y:num->A`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe"))) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:num->A) i = ring_mul a c (y i)` SUBST1_TAC THENL
     [USE_THEN "xe" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [th]) THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_REWRITE_TAC[RING_DIVIDES_REFL] THEN
    MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The coimage of an equivariant homomorphism into a flat Galois module is   *)
(* flat. Let M with the action m be a flat Galois module, G a group with a   *)
(* family t of maps, f a homomorphism of G into M and q an epimorphism of G  *)
(* onto H with the kernel of f, both carrying t to the actions m and m'.     *)
(* Then H with m' is a flat Galois module: f is fb o q for a monomorphism fb *)
(* of H into M (GROUP_EPIMORPHISM_FACTOR_MONOMORPHISM), equivariant, and     *)
(* FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE applies.                          *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_COIMAGE = prove
 (`!(r:A ring) (w:D ring) (u:A->D) (M:V group) m (G:X group) t (H:W group)
    m' (q:X->W) (f:X->V).
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!sg. sg IN group_carrier(galois_group(r,w) u) ==> sg y = y)
             ==> ?c e. c IN ring_carrier r /\ e IN ring_carrier r /\
                       ~(e = ring_0 r) /\ ring_mul w (u e) y = u c) /\
        flat_galois_module (r,w) u M m /\
        group_epimorphism (G,H) q /\ group_homomorphism (G,M) f /\
        (!x. x IN group_carrier G
             ==> (f x = group_id M <=> q x = group_id H)) /\
        (!sg x. sg IN group_carrier(galois_group(r,w) u) /\
                x IN group_carrier G
                ==> t sg x IN group_carrier G /\
                    q(t sg x) = m' sg (q x) /\
                    f(t sg x) = m sg (f x))
        ==> flat_galois_module (r,w) u H m'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_flat_labels
   ["pid"; "fld"; "mono"; "desc"; "flat"; "epi"; "hom"; "ker"; "eqv"]) THEN
  MP_TAC(ISPECL [`G:X group`; `H:W group`; `M:V group`; `q:X->W`; `f:X->V`]
    GROUP_EPIMORPHISM_FACTOR_MONOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fb:W->V`
   (CONJUNCTS_THEN2 (LABEL_TAC "fbmono") (LABEL_TAC "fb"))) THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE THEN
  MAP_EVERY EXISTS_TAC [`M:V group`; `m:(D->D)->V->V`; `fb:W->V`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`sg:D->D`; `y:W`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x:X. x IN group_carrier G /\ (q:X->W) x = y`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "epi" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    UNDISCH_TAC `(y:W) IN group_carrier H` THEN SET_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN `(q:X->W) x = y` (SUBST_ALL_TAC o SYM) THEN
  REMOVE_THEN "eqv" (MP_TAC o SPECL [`sg:D->D`; `x:X`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_VALUE_IN_CARRIER THEN
    EXISTS_TAC `G:X group` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "epi" (ACCEPT_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM);
    USE_THEN "fb" (fun th -> ASM_SIMP_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The lattice theorem at one level n. G an abelian group whose subgroup     *)
(* G[p^n] with the action act is a flat Galois module over Z_(p), r a family *)
(* of matrices over a ring a, lat a homomorphism of a^N into the d-fold      *)
(* product of the Tate module of G that vanishes at the level n exactly on   *)
(* p^n a^N and carries r to act at the level n. Then (a/p^n a)^N with the    *)
(* reduction of r is a flat Galois module over Z_(p). The Galois group is    *)
(* that of flat_galois_module: the automorphisms that fix Z_(p).             *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_TATE_LATTICE_LEVEL = prove
 (`!(l:B ring) (a:R ring) (r:(B->B)->R^N^N) p (G:V group) act d
    (lat:(num->R)->num->num->V) n.
        ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        ~(d = 0) /\
        (!sg. sg IN group_carrier
                     (galois_group
                       (subring_generated l (rat_localized_at l p),l)
                       (\x. x))
              ==> ring_matrix a (r sg)) /\
        abelian_group G /\
        flat_galois_module
          (subring_generated l (rat_localized_at l p),l) (\x. x)
          (subgroup_generated G
            {z | z IN group_carrier G /\
                 group_pow G z (p EXP n) = group_id G}) act /\
        group_homomorphism
          (FST(free_module a {i:num | i < dimindex(:N)}),
           product_group {i:num | i < d} (\i. tate_module G p)) lat /\
        (!x. x IN group_carrier(FST(free_module a {i:num | i < dimindex(:N)}))
             ==> ((!i. i < d ==> lat x i n = group_id G) <=>
                  ?y. y IN group_carrier
                            (FST(free_module a {i:num | i < dimindex(:N)})) /\
                      x = SND(free_module a {i:num | i < dimindex(:N)})
                            (ring_of_num a (p EXP n)) y)) /\
        (!sg x i.
             sg IN group_carrier
                    (galois_group
                      (subring_generated l (rat_localized_at l p),l)
                      (\x. x)) /\
             x IN group_carrier
                   (FST(free_module a {i:num | i < dimindex(:N)})) /\
             i < d
             ==> lat (matrix_action a r sg x) i n = act sg (lat x i n))
        ==> flat_galois_module
              (subring_generated l (rat_localized_at l p),l) (\x. x)
              (FST(free_module
                    (quotient_ring a
                      (ideal_generated a {ring_of_num a (p EXP n)}))
                    {i:num | i < dimindex(:N)}))
              (matrix_action
                 (quotient_ring a
                   (ideal_generated a {ring_of_num a (p EXP n)}))
                 (\sg. ring_matrix_map
                         (ring_coset a
                           (ideal_generated a {ring_of_num a (p EXP n)}))
                         (r sg)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_flat_labels
   ["ch"; "gx"; "pr"; "dz"; "mat"; "ab"; "flat"; "hom"; "sat"; "gal"]) THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [USE_THEN "gx" (fun th -> MESON_TAC
     [th; GALOIS_IMP_ALGEBRAIC_EXTENSION; ALGEBRAIC_IMP_FIELD_EXTENSION;
      field_extension]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  (* the d-fold product of G[p^n] is flat *)
  SUBGOAL_THEN
   `flat_galois_module
      (subring_generated l (rat_localized_at l p),l) (\x:B. x)
      (product_group {i:num | i < d}
        (\i:num. subgroup_generated (G:V group)
                  {z | z IN group_carrier G /\
                       group_pow G z (p EXP n) = group_id G}))
      (\sg (x:num->V). RESTRICTION {i:num | i < d}
                         (\i. (act:(B->B)->V->V) sg (x i)))`
  (LABEL_TAC "prodflat") THENL
   [MP_TAC(ISPECL
     [`subring_generated l (rat_localized_at l p:B->bool)`; `l:B ring`;
      `\x:B. x`; `{i:num | i < d}`;
      `\i:num. subgroup_generated (G:V group)
                {z | z IN group_carrier G /\
                     group_pow G z (p EXP n) = group_id G}`;
      `\i:num. (act:(B->B)->V->V)`]
     FLAT_GALOIS_MODULE_PRODUCT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `0` THEN UNDISCH_TAC `~(d = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  (* the reduction modulo p^n is onto *)
  SUBGOAL_THEN
   `group_epimorphism
     (FST(free_module (a:R ring) {i:num | i < dimindex(:N)}),
      FST(free_module
           (quotient_ring a (ideal_generated a {ring_of_num a (p EXP n)}))
           {i:num | i < dimindex(:N)}))
     (residue_vector (dimindex(:N))
       (ring_coset a (ideal_generated a {ring_of_num a (p EXP n)})))`
  (LABEL_TAC "resepi") THENL
   [MATCH_MP_TAC GROUP_EPIMORPHISM_RESIDUE_VECTOR THEN
    MATCH_MP_TAC RING_EPIMORPHISM_RING_COSET THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  (* the lattice map at the level n is a homomorphism into the product *)
  SUBGOAL_THEN
   `group_homomorphism
     (FST(free_module (a:R ring) {i:num | i < dimindex(:N)}),
      product_group {i:num | i < d}
        (\i:num. subgroup_generated (G:V group)
                  {z | z IN group_carrier G /\
                       group_pow G z (p EXP n) = group_id G}))
     (\x. RESTRICTION {i:num | i < d}
            (\i. (lat:(num->R)->num->num->V) x i n))`
  (LABEL_TAC "lathom") THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(\x:num->R. (lat:(num->R)->num->num->V) x i n) =
      (\t:num->V. t n) o (\x. lat x i)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tate_module (G:V group) p` THEN
    ASM_SIMP_TAC[TATE_MODULE_COMPONENT_HOMOMORPHISM] THEN
    USE_THEN "hom" (MP_TAC o SPEC `i:num` o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM_COMPONENTWISE]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  (* its kernel is p^n a^N, the kernel of the reduction *)
  SUBGOAL_THEN
   `!x. x IN group_carrier
              (FST(free_module (a:R ring) {i:num | i < dimindex(:N)}))
        ==> (RESTRICTION {i:num | i < d}
               (\i. (lat:(num->R)->num->num->V) x i n) =
             group_id
              (product_group {i:num | i < d}
                (\i:num. subgroup_generated (G:V group)
                          {z | z IN group_carrier G /\
                               group_pow G z (p EXP n) = group_id G})) <=>
             residue_vector (dimindex(:N))
               (ring_coset a (ideal_generated a {ring_of_num a (p EXP n)}))
               x =
             group_id
              (FST(free_module
                    (quotient_ring a
                      (ideal_generated a {ring_of_num a (p EXP n)}))
                    {i:num | i < dimindex(:N)})))`
  (LABEL_TAC "kers") THENL
   [X_GEN_TAC `x:num->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`dimindex(:N)`; `a:R ring`; `ring_of_num (a:R ring) (p EXP n)`;
      `x:num->R`] RESIDUE_VECTOR_PRINCIPAL_KERNEL) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "sat" (MP_TAC o SPEC `x:num->R`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[PRODUCT_GROUP; CONJUNCT2 SUBGROUP_GENERATED;
                RESTRICTION_EXTENSION; IN_ELIM_THM];
    ALL_TAC] THEN
  (* both maps carry the action of r *)
  SUBGOAL_THEN
   `!sg x. sg IN group_carrier
                  (galois_group
                    (subring_generated l (rat_localized_at l p),l)
                    (\x:B. x)) /\
           x IN group_carrier
                 (FST(free_module (a:R ring) {i:num | i < dimindex(:N)}))
           ==> matrix_action a (r:(B->B)->R^N^N) sg x IN
               group_carrier
                (FST(free_module a {i:num | i < dimindex(:N)})) /\
               residue_vector (dimindex(:N))
                 (ring_coset a (ideal_generated a {ring_of_num a (p EXP n)}))
                 (matrix_action a r sg x) =
               matrix_action
                 (quotient_ring a
                   (ideal_generated a {ring_of_num a (p EXP n)}))
                 (\sg. ring_matrix_map
                         (ring_coset a
                           (ideal_generated a {ring_of_num a (p EXP n)}))
                         (r sg)) sg
                 (residue_vector (dimindex(:N))
                   (ring_coset a
                     (ideal_generated a {ring_of_num a (p EXP n)})) x) /\
               RESTRICTION {i:num | i < d}
                 (\i. (lat:(num->R)->num->num->V)
                        (matrix_action a r sg x) i n) =
               RESTRICTION {i:num | i < d}
                 (\i. (act:(B->B)->V->V) sg
                        (RESTRICTION {i:num | i < d} (\i. lat x i n) i))`
  (LABEL_TAC "eqv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MATRIX_ACTION_RESIDUE THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED];
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated l (rat_localized_at l p:B->bool)`; `l:B ring`;
    `\x:B. x`;
    `product_group {i:num | i < d}
       (\i:num. subgroup_generated (G:V group)
                 {z | z IN group_carrier G /\
                      group_pow G z (p EXP n) = group_id G})`;
    `\sg (x:num->V). RESTRICTION {i:num | i < d}
                       (\i. (act:(B->B)->V->V) sg (x i))`;
    `FST(free_module (a:R ring) {i:num | i < dimindex(:N)})`;
    `matrix_action (a:R ring) (r:(B->B)->R^N^N)`;
    `FST(free_module
          (quotient_ring a
            (ideal_generated a {ring_of_num (a:R ring) (p EXP n)}))
          {i:num | i < dimindex(:N)})`;
    `matrix_action
       (quotient_ring a
         (ideal_generated a {ring_of_num (a:R ring) (p EXP n)}))
       (\sg. ring_matrix_map
               (ring_coset a (ideal_generated a {ring_of_num a (p EXP n)}))
               ((r:(B->B)->R^N^N) sg))`;
    `residue_vector (dimindex(:N))
       (ring_coset a
         (ideal_generated a {ring_of_num (a:R ring) (p EXP n)}))`;
    `\x. RESTRICTION {i:num | i < d}
           (\i. (lat:(num->R)->num->num->V) x i n)`]
   FLAT_GALOIS_MODULE_COIMAGE) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION]);;

(* ------------------------------------------------------------------------- *)
(* THE LATTICE THEOREM. Let l be a field of characteristic 0, Galois over    *)
(* its prime field, p a prime, G an abelian group with a family act of maps  *)
(* such that every G[p^n] with act is a flat Galois module over Z_(p). Let a *)
(* be a local Noetherian ring with a proper ideal j, a/j finite, p in j, r a *)
(* family of matrices over a, and lat a homomorphism of a^N into the d-fold  *)
(* product of the Tate module of G such that lat x vanishes at the level n   *)
(* exactly when x is p^n y (a saturated lattice) and lat (r sg x) = act sg   *)
(* (lat x) at every level. Then r is flat at p: (a/p^n a)^N is flat by the   *)
(* theorem above, an ideal J with a/J finite contains a power of j and so    *)
(* some p^n, and (a/J)^N is a quotient of (a/p^n a)^N                        *)
(* (FLAT_GALOIS_MODULE_FREE_PUSHFORWARD). d is not 0 since p is no unit.     *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_FLAT_AT_TATE_LATTICE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N) p
    (G:V group) act d (lat:(num->R)->num->num->V).
        ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        FINITE(ring_carrier(quotient_ring a j)) /\ ring_of_num a p IN j /\
        (!sg. sg IN group_carrier(galois_group(subfield_generated l {},l) I)
              ==> ring_matrix a (r sg)) /\
        abelian_group G /\
        (!n. flat_galois_module
               (subring_generated l (rat_localized_at l p),l) (\x. x)
               (subgroup_generated G
                 {z | z IN group_carrier G /\
                      group_pow G z (p EXP n) = group_id G}) act) /\
        group_homomorphism
          (FST(free_module a {i:num | i < dimindex(:N)}),
           product_group {i:num | i < d} (\i. tate_module G p)) lat /\
        (!x n. x IN group_carrier
                     (FST(free_module a {i:num | i < dimindex(:N)}))
               ==> ((!i. i < d ==> lat x i n = group_id G) <=>
                    ?y. y IN group_carrier
                              (FST(free_module a
                                     {i:num | i < dimindex(:N)})) /\
                        x = SND(free_module a {i:num | i < dimindex(:N)})
                              (ring_of_num a (p EXP n)) y)) /\
        (!sg x i n.
             sg IN group_carrier(galois_group(subfield_generated l {},l) I) /\
             x IN group_carrier
                   (FST(free_module a {i:num | i < dimindex(:N)})) /\
             i < d
             ==> lat (matrix_action a r sg x) i n = act sg (lat x i n))
        ==> galois_rep_flat_at (k,l) h a j r p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_flat_labels
   ["ch"; "gx"; "pr"; "loc"; "noe"; "prop"; "fin"; "pj"; "mat"; "ab";
    "flat"; "hom"; "sat"; "gal"]) THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [USE_THEN "gx" (fun th -> MESON_TAC
     [th; GALOIS_IMP_ALGEBRAIC_EXTENSION; ALGEBRAIC_IMP_FIELD_EXTENSION;
      field_extension]);
    ALL_TAC] THEN
  (* the Galois group of flat_galois_module is that of the prime subfield *)
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th])) THEN
  REWRITE_TAC[galois_rep_flat_at] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `J:R->bool` THEN STRIP_TAC THEN
  (* d is not 0: else the vector of ones is p y, and p is a unit *)
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "sat" (MP_TAC o SPECL
     [`RESTRICTION {i:num | i < dimindex(:N)} (\i:num. ring_1 (a:R ring))`;
      `1`]) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; RING_1];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE
     [LT; EXP_1; FREE_MODULE_OPERATIONS; RESTRICTION_EXTENSION;
      IN_ELIM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num->R`
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `0`))) THEN
    REWRITE_TAC[ARITH_RULE `0 < m <=> 1 <= m`; DIMINDEX_GE_1] THEN
    DISCH_THEN(LABEL_TAC "one") THEN
    USE_THEN "prop" (STRIP_ASSUME_TAC o
      REWRITE_RULE[proper_ideal; PSUBSET]) THEN
    SUBGOAL_THEN `ring_1 (a:R ring) IN j` ASSUME_TAC THENL
     [REMOVE_THEN "one" SUBST1_TAC THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < dimindex(:N)}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; ARITH_RULE `0 < m <=> 1 <= m`;
                      DIMINDEX_GE_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] RING_IDEAL_EQ_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* J contains a power of j, so some p^n *)
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `J:R->bool`]
    IDEAL_POW_SUBSET_FINITE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN
   `ideal_generated a {ring_of_num (a:R ring) (p EXP n)} SUBSET J`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[RING_OF_NUM_EXP] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "prop" (fun th -> MESON_TAC[th; proper_ideal]);
    ALL_TAC] THEN
  (* the level p^n *)
  MP_TAC(ISPECL
   [`l:B ring`; `a:R ring`; `r:(B->B)->R^N^N`; `p:num`; `G:V group`;
    `act:(B->B)->V->V`; `d:num`; `lat:(num->R)->num->num->V`; `n:num`]
   FLAT_GALOIS_MODULE_TATE_LATTICE_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  (* (a/J)^N is a quotient of (a/p^n a)^N *)
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`; `a:R ring`; `\x:R. x`;
    `ideal_generated a {ring_of_num (a:R ring) (p EXP n)}`; `J:R->bool`;
    `r:(B->B)->R^N^N`] MATRIX_ACTION_QUOTIENT_MAP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; RING_MATRIX_MAP_ID;
               RING_IDEAL_IDEAL_GENERATED] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `ideal_generated a {ring_of_num (a:R ring) (p EXP n)} SUBSET J` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `fj = ring_quotient_lift a
          (ideal_generated a {ring_of_num (a:R ring) (p EXP n)})
          (ring_coset a (J:R->bool) o (\x:R. x))` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated l (rat_localized_at l p:B->bool)`; `l:B ring`;
    `\x:B. x`; `dimindex(:N)`;
    `quotient_ring a (ideal_generated a {ring_of_num (a:R ring) (p EXP n)})`;
    `quotient_ring a (J:R->bool)`; `fj:(R->bool)->R->bool`;
    `matrix_action
       (quotient_ring a
         (ideal_generated a {ring_of_num (a:R ring) (p EXP n)}))
       (\sg. ring_matrix_map
               (ring_coset a (ideal_generated a {ring_of_num a (p EXP n)}))
               ((r:(B->B)->R^N^N) sg))`;
    `matrix_action (quotient_ring a (J:R->bool))
       (\sg. ring_matrix_map (ring_coset a J) ((r:(B->B)->R^N^N) sg))`]
   FLAT_GALOIS_MODULE_FREE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  CONJ_TAC THEN X_GEN_TAC `sg:B->B` THENL
   [DISCH_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
    EXISTS_TAC `a:R ring` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN SET_TAC[];
    X_GEN_TAC `v:num->R->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* jzero k h n is an abelian group, for a field k.                           *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_JZERO = prove
 (`!(k:B ring) (h:real->B) n. field k ==> abelian_group(jzero k h n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jzero] THEN
  MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `n:num`]
    MODULAR_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  ASM_SIMP_TAC[field_extension]);;

(* ========================================================================= *)
(* Flatness at a prime p that does not divide the level.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The eigenplane at a point chi of the Hecke algebra of level N in O: the   *)
(* point has a newform f0 of a level M0 dividing N and a monomorphism e of   *)
(* the ring of its eigenvalues into O with e(a_l(f0)) = chi(T_l)             *)
(* (MLPT_POINT_NEWFORM), and MG_EP_NEWFORM at f0 and e gives the             *)
(* representation and the lattice.                                           *)
(* ------------------------------------------------------------------------- *)

let MG_PA_EP_POINT = prove
 (`!(k:Q ring) (h:real->Q) (O:B ring) N p sp j
   (chi:((complex->complex)->complex->complex)->B).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ FINITE sp /\
     (!q. prime q /\ q divides N ==> q IN sp) /\
     DVR O /\ maximal_ideal O j /\ adically_complete O j /\
     FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
     ring_of_num O p IN j /\
     ring_homomorphism (gamma0_hecke_algebra N sp,O) chi
     ==> ?M0 (rc:(Q->Q)->B^2^2) (d:num) lat.
           M0 divides N /\
           galois_rep_adic (rational_field,k) h O j rc /\
           (!l v m sg.
               prime l /\ ~(l divides N) /\ ~(l IN sp) /\ ~(l = p) /\
               valuation_lies_over k (v,m) l /\
               is_frobenius_at (rational_field,k) h (v,m) l sg
               ==> ring_matrix_trace O (rc sg) =
                   chi(heckerest N (hecke l 2)) /\
                   ring_matrix_det O (rc sg) = ring_of_num O l) /\
           (!l. prime l /\ ~(l divides N) /\ ~(l = p)
                ==> galois_rep_unramified_at (rational_field,k) h
                      (general_linear_group O) rc l) /\
           group_homomorphism
            (FST(free_module O {i:num | i < dimindex(:2)}),
             product_group {i:num | i < d}
               (\i. tate_module (jzero k h M0) p)) lat /\
           (!x n. x IN group_carrier
                        (FST(free_module O {i:num | i < dimindex(:2)}))
                  ==> ((!i. i < d ==> lat x i n = group_id(jzero k h M0)) <=>
                       ?y. y IN group_carrier
                                 (FST(free_module O
                                        {i:num | i < dimindex(:2)})) /\
                           x = SND(free_module O {i:num | i < dimindex(:2)})
                                 (ring_of_num O (p EXP n)) y)) /\
           (!sg x i n.
               sg IN group_carrier(galois_group(rational_field,k) h) /\
               x IN group_carrier
                     (FST(free_module O {i:num | i < dimindex(:2)})) /\
               i < d
               ==> lat (matrix_action O rc sg x) i n =
                   IMAGE (frag_extend
                           (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                         (lat x i n)) /\
           (!l x i n.
               prime l /\ ~(l divides N) /\ ~(l IN sp) /\
               x IN group_carrier
                     (FST(free_module O {i:num | i < dimindex(:2)})) /\
               i < d
               ==> lat (SND(free_module O {i:num | i < dimindex(:2)})
                         (chi(heckerest N (hecke l 2))) x) i n =
                   hecke_operator_along k h M0 l (lat x i n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `O:B ring`;
                 `chi:((complex->complex)->complex->complex)->B`]
        MLPT_POINT_NEWFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
   (X_CHOOSE_THEN `e:complex->B` (mg_pa_flat_labels
     ["dv"; "nf"; "a1"; "ne"; "mono"; "ev"])))) THEN
  SUBGOAL_THEN `!q. ~(q divides N) ==> ~(q divides M0)` (LABEL_TAC "nd")
  THENL [USE_THEN "dv" (fun th -> MESON_TAC[th; DIVIDES_TRANS]); ALL_TAC] THEN
  SUBGOAL_THEN `~(M0 = 0)` ASSUME_TAC THENL
   [USE_THEN "dv" MP_TAC THEN UNDISCH_TAC `~(N = 0)` THEN
    MESON_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides M0 ==> q IN sp` ASSUME_TAC THENL
   [USE_THEN "nd" MP_TAC THEN
    UNDISCH_TAC `!q. prime q /\ q divides N ==> q IN sp` THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:Q ring`; `h:real->Q`; `O:B ring`; `M0:num`; `f0:complex->complex`;
    `p:num`; `sp:num->bool`; `j:B->bool`; `e:complex->B`]
   MG_EP_NEWFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rc:(Q->Q)->B^2^2` (X_CHOOSE_THEN `d:num`
   (X_CHOOSE_THEN `lat:(num->B)->num->num->
       ((((1->num)->Q)#((1->num)->Q)->bool)->bool)frag->bool`
     (mg_pa_flat_labels
       ["adic"; "tr"; "unr"; "hom"; "sat"; "gal"; "hk"])))) THEN
  MAP_EVERY EXISTS_TAC
   [`M0:num`; `rc:(Q->Q)->B^2^2`; `d:num`;
    `lat:(num->B)->num->num->
       ((((1->num)->Q)#((1->num)->Q)->bool)->bool)frag->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`] THEN
    STRIP_TAC THEN REMOVE_THEN "ev" (MP_TAC o SPEC `l:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "tr" (MP_TAC o SPECL
     [`l:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "unr" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`l:num`; `x:num->B`; `i:num`; `n:num`] THEN
    STRIP_TAC THEN REMOVE_THEN "ev" (MP_TAC o SPEC `l:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "hk" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lattice theorem at the Jacobian J_0(M0), p not dividing M0: its       *)
(* torsion groups J_0(M0)[p^n] are flat Galois modules over Z_(p)            *)
(* (MG_ACL_SA_FLAT_MODEL), so a family rc of invertible matrices over a      *)
(* complete discrete valuation ring a with a saturated lattice in a power of *)
(* the Tate module of J_0(M0) that carries rc to the Galois action is flat   *)
(* at p.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MG_PA_FLAT_OF_LATTICE = prove
 (`!(k:A ring) (h:real->A) (a:P ring) j (rc:(A->A)->P^2^2) M0 p d lat.
        qbar_setting k /\ algebraic_extension (rational_field,k) h /\
        ~(M0 = 0) /\ prime p /\ ~(p divides M0) /\
        DVR a /\ maximal_ideal a j /\
        FINITE(ring_carrier(quotient_ring a j)) /\ ring_of_num a p IN j /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) rc /\
        group_homomorphism
         (FST(free_module a {i:num | i < dimindex(:2)}),
          product_group {i:num | i < d}
            (\i. tate_module (jzero k h M0) p)) lat /\
        (!x n. x IN group_carrier
                     (FST(free_module a {i:num | i < dimindex(:2)}))
               ==> ((!i. i < d ==> lat x i n = group_id(jzero k h M0)) <=>
                    ?y. y IN group_carrier
                              (FST(free_module a
                                     {i:num | i < dimindex(:2)})) /\
                        x = SND(free_module a {i:num | i < dimindex(:2)})
                              (ring_of_num a (p EXP n)) y)) /\
        (!sg x i n.
            sg IN group_carrier(galois_group(subfield_generated k {},k) I) /\
            x IN group_carrier
                  (FST(free_module a {i:num | i < dimindex(:2)})) /\
            i < d
            ==> lat (matrix_action a rc sg x) i n =
                IMAGE (frag_extend
                        (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                      (lat x i n))
        ==> galois_rep_flat_at (subfield_generated k {},k) I a j rc p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_flat_labels
   ["qb"; "alg"; "m0"; "pr"; "pm"; "dvr"; "max"; "fin"; "pj"; "rhom";
    "hom"; "sat"; "gal"]) THEN
  USE_THEN "qb" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `local_ring (a:P ring) /\ noetherian_ring a /\ proper_ideal a j`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "dvr" MP_TAC THEN USE_THEN "max" MP_TAC THEN
    REWRITE_TAC[DVR] THEN
    MESON_TAC[PID_IMP_NOETHERIAN_RING; MAXIMAL_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
         ==> ring_matrix (a:P ring) ((rc:(A->A)->P^2^2) sg)`
  ASSUME_TAC THENL
   [USE_THEN "rhom" (fun th ->
      MESON_TAC[th; GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]);
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(jzero (k:A ring) (h:real->A) M0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_JZERO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `a:P ring`;
    `j:P->bool`; `rc:(A->A)->P^2^2`; `p:num`;
    `jzero (k:A ring) (h:real->A) M0`;
    `\sg:A->A. IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))`;
    `d:num`;
    `lat:(num->P)->num->num->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`]
   GALOIS_REP_FLAT_AT_TATE_LATTICE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `M0:num`; `p:num`; `n:num`]
   MG_ACL_SA_FLAT_MODEL) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The existence form, in the form of the tops (qbar_setting k, the prime    *)
(* subfield with I): at a point chi of the Hecke algebra of level N in a, p  *)
(* not dividing N, there is a representation rc over a ITSELF, adic, with    *)
(* trace chi(T_l) and determinant l at the Frobenius elements at the primes  *)
(* l outside sp other than p, unramified at the primes l <> p that do not    *)
(* divide N, and FLAT at p. Proof: k has an embedding h of the rational      *)
(* field and is algebraic over it by h, the Galois group over the rational   *)
(* field is that over the prime subfield, and with it the adic               *)
(* representations, the Frobenius elements and the unramified                *)
(* representations; then MG_PA_EP_POINT and MG_PA_FLAT_OF_LATTICE.           *)
(* ------------------------------------------------------------------------- *)

let MG_PA_FLAT_EXISTS = prove
 (`!(k:A ring) p.
     qbar_setting k /\ prime p
     ==> !N sp.
           FINITE sp /\ (!q. prime q /\ q divides N ==> q IN sp)
           ==> !(a:P ring) j chi.
                 DVR a /\ maximal_ideal a j /\ adically_complete a j /\
                 FINITE(ring_carrier(quotient_ring a j)) /\
                 ring_char a = 0 /\ ring_of_num a p IN j /\
                 ring_homomorphism (gamma0_hecke_algebra N sp,a) chi /\
                 ~(p divides N)
                 ==> ?rc:(A->A)->P^2^2.
                       galois_rep_adic (subfield_generated k {},k) I a j
                         rc /\
                       (!l v m f.
                           prime l /\ ~(l divides N) /\ ~(l IN sp) /\
                           ~(l = p) /\
                           valuation_lies_over k (v,m) l /\
                           is_frobenius_at (subfield_generated k {},k) I
                             (v,m) l f
                           ==> ring_matrix_trace a (rc f) =
                               chi(heckerest N (hecke l 2)) /\
                               ring_matrix_det a (rc f) = ring_of_num a l) /\
                       (!l. prime l /\ ~(l divides N) /\ ~(l = p)
                            ==> galois_rep_unramified_at
                                  (subfield_generated k {},k) I
                                  (general_linear_group a) rc l) /\
                       galois_rep_flat_at
                         (subfield_generated k {},k) I a j rc p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_flat_labels
   ["dvr"; "max"; "cpl"; "fin"; "ch0"; "pj"; "chi"; "pn"]) THEN
  (* the forms: an embedding h of the rational field *)
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `algebraic_extension (rational_field,k) (h:real->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_EXTENSION_FROM_PRIME_SUBFIELD THEN
    ASM_SIMP_TAC[field_extension; FIELD_RATIONAL_FIELD;
                 GALOIS_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gg") THEN
  (* the notions over the rational field are those over the prime subfield *)
  SUBGOAL_THEN
   `(!v m l sg.
        is_frobenius_at (rational_field,k) (h:real->A) (v,m) l sg <=>
        is_frobenius_at (subfield_generated k {},k) I (v,m) l sg) /\
    (!(r:(A->A)->P^2^2) l.
        galois_rep_unramified_at (rational_field,k) (h:real->A)
          (general_linear_group (a:P ring)) r l <=>
        galois_rep_unramified_at (subfield_generated k {},k) I
          (general_linear_group a) r l) /\
    (!(r:(A->A)->P^2^2).
        galois_rep_adic (rational_field,k) (h:real->A) (a:P ring) j r <=>
        galois_rep_adic (subfield_generated k {},k) I a j r)`
  (CONJUNCTS_THEN2 (LABEL_TAC "frobeq")
    (CONJUNCTS_THEN2 (LABEL_TAC "unreq") (LABEL_TAC "adeq"))) THENL
   [REWRITE_TAC[is_frobenius_at; galois_rep_unramified_at;
                decomposition_group; inertia_group; galois_rep_adic;
                galois_rep_adic_continuous; galois_rep_finite_level] THEN
    USE_THEN "gg" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* the eigenplane of the point, read over the prime subfield *)
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `a:P ring`; `N:num`; `p:num`; `sp:num->bool`;
    `j:P->bool`; `chi:((complex->complex)->complex->complex)->P`]
   MG_PA_EP_POINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "pn" (fun th -> MESON_TAC[th; DIVIDES_0]);
    ALL_TAC] THEN
  USE_THEN "adeq" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "frobeq" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "unreq" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "gg" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `rc:(A->A)->P^2^2`
   (X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN
     `lat:(num->P)->num->num->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`
     (mg_pa_flat_labels
       ["dv"; "adic"; "tr"; "unr"; "hom"; "sat"; "gal"; "hk"]))))) THEN
  EXISTS_TAC `rc:(A->A)->P^2^2` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "adic" ACCEPT_TAC;
    USE_THEN "tr" ACCEPT_TAC;
    USE_THEN "unr" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(M0 = 0) /\ ~(p divides M0)` STRIP_ASSUME_TAC THENL
   [USE_THEN "dv" MP_TAC THEN USE_THEN "pn" MP_TAC THEN
    MESON_TAC[DIVIDES_TRANS; DIVIDES_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:A->A),
      general_linear_group (a:P ring)) (rc:(A->A)->P^2^2)`
  ASSUME_TAC THENL
   [USE_THEN "adic" (ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [galois_rep_adic]);
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `a:P ring`; `j:P->bool`; `rc:(A->A)->P^2^2`;
    `M0:num`; `p:num`; `d:num`;
    `lat:(num->P)->num->num->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`]
   MG_PA_FLAT_OF_LATTICE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE FLATNESS STATEMENT (the antecedent of POINTS_ES3_FLAT_AT, FLT/        *)
(* datumflat.ml, closed over the fields and the rings as modularity lifting  *)
(* uses it). The representation rc of the point                              *)
(* (MG_PA_FLAT_EXISTS) and the given rho are adic over a with the same       *)
(* traces and determinants at the Frobenius elements at the primes outside   *)
(* sp (such a prime does not divide N and is not p), and rho is residually   *)
(* absolutely irreducible: they are conjugate over a (GALOIS_REP_ADIC_EQUIV_ *)
(* OF_CHARPOLY_FROBENIUS_UNCOND), and flatness passes to a conjugate         *)
(* (GALOIS_REP_FLAT_AT_EQUIV). The condition that p is odd is not used.      *)
(* ------------------------------------------------------------------------- *)

(* The statement asks that p is odd. *)
let MG_PA_FLAT = prove
 (`!(k:A ring) p.
     qbar_setting k /\ prime p /\ ~(p = 2)
     ==> !N sp.
           FINITE sp /\ p IN sp /\ (!q. prime q /\ q divides N ==> q IN sp)
           ==> !(a:P ring) j ev chi.
                 DVR a /\ maximal_ideal a j /\ adically_complete a j /\
                 FINITE(ring_carrier(quotient_ring a j)) /\
                 ring_char a = 0 /\ ring_of_num a p IN j /\
                 ring_homomorphism (gamma0_hecke_algebra N sp,a) chi /\
                 (!l. ev l = chi(heckerest N (hecke l 2)))
                 ==> !rho:(A->A)->P^2^2.
                       galois_rep_adic (subfield_generated k {},k) I a j
                         rho /\
                       galois_rep_absolutely_irreducible
                         (subfield_generated k {},k) I (quotient_ring a j)
                         (\s. ring_matrix_map (ring_coset a j) (rho s)) /\
                       (!l v m f.
                           prime l /\ ~(l divides N) /\ ~(l IN sp) /\
                           valuation_lies_over k (v,m) l /\
                           is_frobenius_at (subfield_generated k {},k) I
                             (v,m) l f
                           ==> ring_matrix_trace a (rho f) = ev l /\
                               ring_matrix_det a (rho f) = ring_of_num a l)
                       ==> ~(p divides N)
                           ==> galois_rep_flat_at
                                 (subfield_generated k {},k) I a j rho p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_flat_labels
   ["dvr"; "max"; "cpl"; "fin"; "ch0"; "pj"; "chi"; "ev"]) THEN
  X_GEN_TAC `rho:(A->A)->P^2^2` THEN
  DISCH_THEN(mg_pa_flat_labels ["radic"; "rirr"; "rtr"]) THEN
  DISCH_THEN(LABEL_TAC "pn") THEN
  (* the representation of the point *)
  MP_TAC(SPECL [`k:A ring`; `p:num`] MG_PA_FLAT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`N:num`; `sp:num->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`a:P ring`; `j:P->bool`;
    `chi:((complex->complex)->complex->complex)->P`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rc:(A->A)->P^2^2` (mg_pa_flat_labels
   ["cadic"; "ctr"; "cunr"; "cflat"])) THEN
  SUBGOAL_THEN `local_ring (a:P ring) /\ noetherian_ring a`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "dvr" MP_TAC THEN REWRITE_TAC[DVR] THEN
    MESON_TAC[PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:A->A),
      general_linear_group (a:P ring)) (rho:(A->A)->P^2^2) /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) (I:A->A),
      general_linear_group (a:P ring)) (rc:(A->A)->P^2^2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "radic" MP_TAC THEN USE_THEN "cadic" MP_TAC THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  (* rho and rc are conjugate over a *)
  SUBGOAL_THEN
   `galois_rep_equiv (subfield_generated k {},k) (I:A->A) (a:P ring)
      (rc:(A->A)->P^2^2) rho`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_SYM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND THEN
    MAP_EVERY EXISTS_TAC [`j:P->bool`; `sp:num->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(t:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated (k:A ring) {},k) I
          (v,m) l (t:A->A)` THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (a:P ring) ((rho:(A->A)->P^2^2) t) /\
      ring_matrix a ((rc:(A->A)->P^2^2) t)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`a:P ring`; `(rho:(A->A)->P^2^2) t`; `(rc:(A->A)->P^2^2) t`]
     RING_MATRIX_CHARPOLY_EQ_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~(l divides N) /\ ~(l = p)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((l:num) IN sp)` THEN UNDISCH_TAC `(p:num) IN sp` THEN
      UNDISCH_TAC `prime l` THEN
      UNDISCH_TAC `!q. prime q /\ q divides N ==> q IN sp` THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "rtr" (MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`]) THEN
    REMOVE_THEN "ctr" (MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_FLAT_AT_EQUIV THEN
  EXISTS_TAC `rc:(A->A)->P^2^2` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The text at p = 3 (the text PA0_FLAT3 of the interface, closed over k     *)
(* alone), and the instances of the two texts at the types: the field of     *)
(* type real#num, the rings of the points of the trace rings (PT), of the    *)
(* points of the local Hecke algebras (PX) and, at 3, the ring of type T6.   *)
(* They are the texts PA0_TOP_22, PA0_TOP_23, PA0_TOP3_22, PA0_TOP3_23,      *)
(* PA0_TOP3_G2 of the interface.                                             *)
(* ------------------------------------------------------------------------- *)

let MG_PA_FLAT3 = prove
 (`!(k:A ring).
     qbar_setting k
     ==> !N sp.
           FINITE sp /\ 3 IN sp /\ (!q. prime q /\ q divides N ==> q IN sp)
           ==> !(a:P ring) j ev chi.
                 DVR a /\ maximal_ideal a j /\ adically_complete a j /\
                 FINITE(ring_carrier(quotient_ring a j)) /\
                 ring_char a = 0 /\ ring_of_num a 3 IN j /\
                 ring_homomorphism (gamma0_hecke_algebra N sp,a) chi /\
                 (!l. ev l = chi(heckerest N (hecke l 2)))
                 ==> !rho:(A->A)->P^2^2.
                       galois_rep_adic (subfield_generated k {},k) I a j
                         rho /\
                       galois_rep_absolutely_irreducible
                         (subfield_generated k {},k) I (quotient_ring a j)
                         (\s. ring_matrix_map (ring_coset a j) (rho s)) /\
                       (!l v m f.
                           prime l /\ ~(l divides N) /\ ~(l IN sp) /\
                           valuation_lies_over k (v,m) l /\
                           is_frobenius_at (subfield_generated k {},k) I
                             (v,m) l f
                           ==> ring_matrix_trace a (rho f) = ev l /\
                               ring_matrix_det a (rho f) = ring_of_num a l)
                       ==> ~(3 divides N)
                           ==> galois_rep_flat_at
                                 (subfield_generated k {},k) I a j rho 3`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `3`] MG_PA_FLAT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
  REWRITE_TAC[ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_pa_flat_saved_interface;;
type_invention_error := mg_pa_flat_saved_tie;;
