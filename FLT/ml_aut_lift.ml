(* ========================================================================= *)
(* Modularity lifting, the automorphic side: EIGENVECTORS UNDER              *)
(* CHANGE OF COEFFICIENTS AND THE LOCALIZED MODULE. A system th : num+int    *)
(* -> k (INL l the value of T_l, INR d the value of the diamond of d)        *)
(* "occurs in H^1(Gamma_H(M), k) outside sp" (ml_h1_eigen, FLT/ml_aut_       *)
(* defs.ml) when some nonzero class is an eigenvector of the T_l, l a prime  *)
(* outside sp not dividing M, with the values th(INL l). The notion of       *)
(* FLT/iaavoid.ml is ia_modular_level ro M sp k pl th: the                   *)
(* localization of H^1(Gamma_0(M), ro) at th is not zero, where th has       *)
(* values at ALL generators (also U_q for q dividing M, and the diamonds).   *)
(* The four main statements:                                                 *)
(*                                                                           *)
(*   ML_H1_EIGEN_FIELD_EXT  occurrence does not depend on the field: for a   *)
(*                          homomorphism j : k -> k' of fields, th occurs    *)
(*                          over k iff j o th occurs over k'                 *)
(*   ML_AUT_LIFT            an eigenvector over k of ONE T_l (l a prime not  *)
(*                          dividing M) with eigenvalue <> l + 1 is the      *)
(*                          reduction of a class over any ring ro mapped     *)
(*                          onto k (level Gamma_0(M); no auxiliary prime)    *)
(*   ML_AUT_EIGEN           ia_modular_level ro M sp k pl th ==> th occurs   *)
(*                          in H^1(Gamma_0(M), k) (ro a discrete valuation   *)
(*                          ring with residue map pl)                        *)
(*   ML_AUT_LIFT_ML         a non-Eisenstein system th0 over a finite field  *)
(*                          k0 that occurs in H^1(Gamma_0(M), k0) extends,   *)
(*                          over every such ro whose residue field has       *)
(*                          p EXP (n * e) elements, to a system th with      *)
(*                          ia_modular_level ro M sp k pl th                 *)
(*                                                                           *)
(* HOW THE PROOFS GO.                                                        *)
(*  (0) The change of coefficients cohcarrier_coeff_map M H rho, for a       *)
(*      homomorphism rho of the GROUPS of two modules: it maps classes to    *)
(*      classes, is additive, semilinear when rho is, commutes with T_l      *)
(*      (COHCARRIER_HECKE_T_COMP_COEFF) and with the diamonds, and is        *)
(*      injective when rho is (MLLIFT_COEFF_MAP_..., MLLIFT_EIGEN_ASCENT).   *)
(*  (1) Descent of the field (MLLIFT_EIGEN_DESCENT): Gamma_H(M) is finitely  *)
(*      generated, so the values of a class x' over k' span a finitely       *)
(*      generated k-submodule uu of k'; a k-linear functional fu on uu with  *)
(*      fu(x' z0) = 1 (MODULE_FUNCTIONAL_EXISTS) gives the class fu o x'     *)
(*      over k, not zero, with the same eigenvalues: the eigen equations are *)
(*      k-linear. With (0) for j this is ML_H1_EIGEN_FIELD_EXT.              *)
(*  (2) ML_AUT_LIFT: T_l multiplies the values at elements of finite order   *)
(*      by l + 1, so the eigenvector vanishes there, so it is a              *)
(*      k-combination of integral classes, and the image of the              *)
(*      reduction from ro is a k-submodule that contains these.              *)
(*  (3) ML_AUT_EIGEN, by contradiction: without an eigenvector over k a      *)
(*      polynomial q in the operators with q(th) <> 0 kills H^1(k)           *)
(*      (COHCARRIER_HECKEDATA_EXISTS_ANNIHILATOR_POLY_OF_NO_EIGENVECTOR); a  *)
(*      lift p of q maps H^1(ro) into w H^1(ro), w a uniformizer; hence      *)
(*      H^1(ro) = n H^1(ro) for the kernel n of the evaluation at th, and    *)
(*      the determinant trick gives a polynomial outside n that kills        *)
(*      H^1(ro) (MLLIFT_ANNIHILATOR): the localized module is zero.          *)
(*  (4) ML_AUT_LIFT_ML: over an algebraic closure kc of k0 the eigenspace    *)
(*      holds a simultaneous eigenvector of the U_q (commuting operators);   *)
(*      its eigenvalues lie in a finite layer of kc, which fixes n           *)
(*      (MLLIFT_STAGE1). For k with p EXP (n * e) elements and j : k0 -> k   *)
(*      the eigenvector is carried into an algebraic closure of k by an      *)
(*      extension of j, its eigenvalues land in the image of k, and (1)      *)
(*      brings it down to k (MLLIFT_STAGE2). (2) lifts it to ro (a prime l0  *)
(*      = 1 mod M with th0(T_l0) <> l0 + 1 comes from ml_non_eisenstein),    *)
(*      and a lift of a simultaneous eigenvector is killed by no polynomial  *)
(*      outside n (MLLIFT_NONZERO_LOCALIZED).                                *)
(*                                                                           *)
(* The first section holds eight general lemmas (they do not mention the     *)
(* carrier). No new constant; the file assumes nothing.                      *)
(* MLLIFT_TORSION_ZERO: an eigenvector of T_l with an eigenvalue other than  *)
(* l + 1 vanishes on the elements of finite order. The file pins the numeral *)
(* priorities after its needs lines and restores the interface at its end.   *)
(*                                                                           *)
(* THE NEEDS LINES. Every line is used; one name that needs it:              *)
(*   ml_aut_defs.ml       the constants ml_h1_eigen, ml_non_eisenstein       *)
(*   cohihara.ml          cohcarrier_coeff_map, COHCARRIER_H1_VALUES         *)
(*   cohuqtop.ml          COHCARRIER_HECKE_T_TOP_APPLY_EQ_SMUL_OF_IS_OF_     *)
(*                        FIN_ORDER                                          *)
(*   cohh1torsspan.ml     COHCARRIER_MEM_SPAN_INT_OF_FORALL_IS_OF_FIN_       *)
(*                        ORDER_APPLY_EQ_ZERO                                *)
(*   cohh1fg.ml           COHCARRIER_H1_FINITELY_GENERATED                   *)
(*   heckedatapoly.ml     COHCARRIER_HECKEDATA_EXISTS_ANNIHILATOR_POLY_OF_   *)
(*                        NO_EIGENVECTOR                                     *)
(*   cohcarriercomp.ml    COHCARRIER_DIAMOND_TOP                             *)
(*   heckeopcomm.ml       COHCARRIER_HECKE_T_COMP_COEFF                      *)
(*   iaavoid.ml           the constant ia_modular_level                      *)
(*   finite_fields.ml     FINITE_FIELD_LAYERS_COVER                          *)
(*   representations.ml   MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_SUBMODULE  *)
(* The files of FLT stand first and the two library files last: the          *)
(* files of FLT do not pin their numeral priorities, so they are read        *)
(* in the order in which they load one another.                              *)
(* ========================================================================= *)

let ml_aut_lift_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_defs.ml";;
type_invention_error := false;;
needs "FLT/cohihara.ml";;
type_invention_error := false;;
needs "FLT/cohparaeis.ml";;
needs "FLT/cohcarrier_index.ml";;
type_invention_error := false;;
needs "FLT/cohh1torsspan.ml";;
type_invention_error := false;;
needs "FLT/cohh1fg.ml";;
type_invention_error := false;;
needs "FLT/heckedatapoly.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_commute.ml";;
type_invention_error := false;;
needs "FLT/heckeopcomm.ml";;
type_invention_error := false;;
needs "FLT/iaavoid.ml";;
type_invention_error := false;;
needs "Library/finite_fields.ml";;
type_invention_error := false;;
needs "Library/representations.ml";;
type_invention_error := true;;

let ml_aut_lift_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A localized module is not zero exactly when some element of the module is *)
(* killed by no member of the multiplicative system.                         *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_MODULE_LOCALIZATION_NONTRIVIAL = prove
 (`!(r:A ring) s (mo:B group#(A->B->B)).
        ring_multsys r s /\ module r mo
        ==> (~(group_carrier(FST(module_localization r s mo)) =
               {group_id(FST(module_localization r s mo))}) <=>
             ?x. x IN group_carrier(FST mo) /\
                 !t. t IN s ==> ~(SND mo t x = group_id(FST mo)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_1 r IN (s:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_multsys]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `i IN c /\ ((?w:D. w IN c /\ ~(w = i)) <=> q)
    ==> (~(c = {i}) <=> q)`) THEN
  REWRITE_TAC[GROUP_ID] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `mo:B group#(A->B->B)`]
    MODULE_LOCALIZATION_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:B#A->bool` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
     MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `mo:B group#(A->B->B)`;
                   `x:B`; `a:A`] MODULE_LOCALEQUIV_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `x:B` THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `module_localequiv (r:A ring) s (mo:B group#(A->B->B)) (x,ring_1 r)` THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:B`; `ring_1 r:A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `mo:B group#(A->B->B)`;
                   `x:B`; `ring_1 r:A`] MODULE_LOCALEQUIV_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The identity as a ring homomorphism, in the form I that poly_extend       *)
(* (k,k) I takes in FLT/heckedatapoly.ml.                                    *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_RING_HOMOMORPHISM_I = prove
 (`!r:A ring. ring_homomorphism (r,r) I`,
  REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID]);;

(* ------------------------------------------------------------------------- *)
(* (x / y) y = x in a group, and its module form: if a y = b y1 then         *)
(* y = (1 - a) y + b y1 (the step "M = j M" of Nakayama arguments).          *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_GROUP_DIV_MUL = prove
 (`!G x y:A.
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_div G x y) y = x`,
  REWRITE_TAC[group_div] THEN
  SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID]);;

let MLLIFT_MODULE_SPLIT = prove
 (`!r G (e:A->B->B) a b y y1.
        module r (G,e) /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        y IN group_carrier G /\ y1 IN group_carrier G /\ e a y = e b y1
        ==> y = group_mul G (e (ring_sub r (ring_1 r) a) y) (e b y1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th; MATCH_MP MODULE_1_SMUL th;
                 RING_1]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLLIFT_GROUP_DIV_MUL THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A prime congruent to 1 modulo M does not divide M.                        *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_NOT_DIVIDES = prove
 (`!l M. prime l /\ (l == 1) (mod M) ==> ~(l divides M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `l divides 1` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
    REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]]);;

(* ------------------------------------------------------------------------- *)
(* Finite fields: an element y with y^(p^n) = y of a ring kc, carried by a   *)
(* ring homomorphism ps into a field kd over a field k with p^(n e)          *)
(* elements, lies in the image of k.                                         *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_FINITE_FIELD_LAYER_IMAGE = prove
 (`!(kc:C ring) (kd:D ring) (ps:C->D) (k:K ring) (j1:K->D) p n e y.
        ring_homomorphism (kc,kd) ps /\ field kd /\
        field k /\ FINITE(ring_carrier k) /\ ring_homomorphism (k,kd) j1 /\
        CARD(ring_carrier k) = p EXP (n * e) /\
        y IN ring_carrier kc /\ ring_pow kc y (p EXP n) = y
        ==> ?a. a IN ring_carrier k /\ j1 a = ps y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(ps:C->D) y IN ring_carrier kd` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow kd ((ps:C->D) y) (p EXP n) = ps y` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kc:C ring`; `kd:D ring`; `ps:C->D`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`y:C`; `p EXP n`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j1:K->D`; `k:K ring`; `kd:D ring`]
    FINITE_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `(ps:C->D) y`) THEN
  MATCH_MP_TAC(TAUT `q' /\ (p' ==> r') ==> (p' <=> q') ==> r'`) THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kd:D ring`; `p:num`; `n:num`; `(ps:C->D) y`]
    FINITE_FIELD_LAYER_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e:num` o CONJUNCT1) THEN
  MESON_TAC[MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* A point of a polynomial ring over ro with values in a field k onto which  *)
(* pl maps ro: for p outside the kernel n of the point and w in the kernel   *)
(* of pl there is c0 in ro with 1 - c0 p in n and c0 w in n.                 *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_KERNEL_ELEMENTS = prove
 (`!(ro:R ring) (k:K ring) (pl:R->K) (s:J->bool) (c:J->K) p w.
        field k /\ ring_homomorphism (ro,k) pl /\
        IMAGE pl (ring_carrier ro) = ring_carrier k /\
        (!i. i IN s ==> c i IN ring_carrier k) /\
        p IN ring_carrier(poly_ring ro s) /\
        ~(poly_extend (ro,k) pl c p = ring_0 k) /\
        w IN ring_carrier ro /\ pl w = ring_0 k
        ==> ?c0. c0 IN ring_carrier ro /\
                 ring_sub (poly_ring ro s) (ring_1(poly_ring ro s))
                   (ring_mul (poly_ring ro s) (poly_const ro c0) p) IN
                 ring_kernel (poly_ring ro s,k) (poly_extend (ro,k) pl c) /\
                 poly_const ro (ring_mul ro c0 w) IN
                 ring_kernel (poly_ring ro s,k) (poly_extend (ro,k) pl c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (ro:R ring) (s:J->bool),(k:K ring))
                      (poly_extend (ro,k) pl (c:J->K))`
  (LABEL_TAC "PE") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c0:R. c0 IN ring_carrier ro /\ (pl:R->K) c0 IN ring_carrier k /\
           ring_mul k (pl c0) (poly_extend (ro,k) pl (c:J->K) p) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field (k:K ring)` THEN REWRITE_TAC[field] THEN
    DISCH_THEN(MP_TAC o
      SPEC `poly_extend (ro:R ring,k:K ring) pl (c:J->K) p` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[POLY_EXTEND] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:K` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `IMAGE (pl:R->K) (ring_carrier ro) = ring_carrier k` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `u:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:R` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c0:R` THEN ASM_SMT_TAC[RING_MUL_SYM; POLY_EXTEND];
    ALL_TAC] THEN
  EXISTS_TAC `c0:R` THEN
  ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL; POLY_CONST] THEN
  USE_THEN "PE" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_1 th;
                 RING_1; RING_MUL; POLY_CONST; POLY_EXTEND_CONST;
                 RING_SUB_REFL]) THEN
  MP_TAC(ISPECL [`ro:R ring`; `k:K ring`; `pl:R->K`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`c0:R`; `w:R`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Hecke data: a polynomial in commuting operators acts on a simultaneous    *)
(* eigenvector by its value at the eigenvalues.                              *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_HECKEDATA_EIGENVECTOR = prove
 (`!(r:A ring) (gp:B group) (e:A->B->B) (s:J->bool) op (c:J->A) x.
        module r (gp,e) /\
        (!i. i IN s ==> module_homomorphism r ((gp,e),(gp,e)) (op i)) /\
        (!i j y. i IN s /\ j IN s /\ y IN group_carrier gp
                 ==> op i (op j y) = op j (op i y)) /\
        (!i. i IN s ==> c i IN ring_carrier r) /\
        x IN group_carrier gp /\ (!i. i IN s ==> op i x = e (c i) x)
        ==> !p. p IN ring_carrier(poly_ring r s)
                ==> cohcarrier_heckedata_op_alg_hom r (gp,e) s op p x =
                    e (poly_extend (r,r) I c p) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gp:B group`; `e:A->B->B`; `s:J->bool`;
                 `op:J->B->B`]
    COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "HOM") (CONJUNCTS_THEN2
   (LABEL_TAC "OPS") (CONJUNCTS_THEN2 (LABEL_TAC "VAR")
     (LABEL_TAC "CONST")))) THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (r:A ring) (s:J->bool),r)
                      (poly_extend (r,r) I (c:J->A))`
  (LABEL_TAC "PE") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; MLLIFT_RING_HOMOMORPHISM_I; I_THM];
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR; MLLIFT_RING_HOMOMORPHISM_I];
    MAP_EVERY X_GEN_TAC [`p:(J->num)->A`; `q:(J->num)->A`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "OPS" (MP_TAC o SPECL
     [`p:(J->num)->A`; `q:(J->num)->A`; `x:B`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    USE_THEN "PE" (MP_TAC o SPECL [`p:(J->num)->A`; `q:(J->num)->A`] o
      MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `gp:B group`; `e:A->B->B`]
      MODULE_ADD_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[POLY_EXTEND];
    MAP_EVERY X_GEN_TAC [`p:(J->num)->A`; `q:(J->num)->A`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "OPS" (MP_TAC o SPECL
     [`p:(J->num)->A`; `q:(J->num)->A`; `x:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REMOVE_THEN "HOM" (MP_TAC o SPEC `p:(J->num)->A`) THEN
    ASM_REWRITE_TAC[module_homomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`poly_extend (r:A ring,r) I (c:J->A) q`; `x:B`] o
     CONJUNCT2 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "PE" (MP_TAC o SPECL [`p:(J->num)->A`; `q:(J->num)->A`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `gp:B group`; `e:A->B->B`]
      MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`poly_extend (r:A ring,r) I (c:J->A) q`;
      `poly_extend (r:A ring,r) I (c:J->A) p`; `x:B`]) THEN
    ASM_REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    REWRITE_TAC[POLY_EXTEND]]);;

(* ========================================================================= *)
(* THE CARRIER AND THE CHANGE OF COEFFICIENTS. cohcarrier_h1 M H mo is the   *)
(* group of the extensional homomorphisms from Gamma_H(M) to the group of    *)
(* the module mo; cohcarrier_coeff_map M H rho is f |-> rho o f. For a       *)
(* homomorphism rho of the GROUPS of two modules (over any two rings of      *)
(* scalars) it maps classes to classes, is additive, semilinear when rho     *)
(* is, commutes with the Hecke and diamond operators, and is injective when  *)
(* rho is. (The tree has the case of a module homomorphism over one ring:    *)
(* FLT/cohihara.ml.)                                                         *)
(* ========================================================================= *)

let MLLIFT_IN_H1 = prove
 (`!(r:R ring) M (H:int->bool) (mo:B group#(R->B->B)).
        H subgroup_of unit_group(integer_mod_ring M) /\ module r mo
        ==> !x. x IN group_carrier(FST(cohcarrier_h1 M H mo)) <=>
                x IN EXTENSIONAL (cohcarrier_gamma_h M H) /\
                group_homomorphism
                 (subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h M H),FST mo) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `mo:B group#(R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM]);;

let MLLIFT_H1_VALUES = prove
 (`!(r:R ring) M (H:int->bool) (mo:B group#(R->B->B)) x z.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r mo /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
        z IN cohcarrier_gamma_h M H
        ==> x z IN group_carrier(FST mo)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `FST(mo:B group#(R->B->B))`; `SND(mo:B group#(R->B->B))`;
                 `x:int^2^2->B`; `z:int^2^2`] COHCARRIER_H1_VALUES) THEN
  REWRITE_TAC[PAIR]);;

let MLLIFT_H1_OPS = prove
 (`!M (H:int->bool) (mo:B group#(R->B->B)).
        group_id(FST(cohcarrier_h1 M H mo)) =
        RESTRICTION (cohcarrier_gamma_h M H) (\z. group_id(FST mo)) /\
        group_mul(FST(cohcarrier_h1 M H mo)) =
        (\x y. RESTRICTION (cohcarrier_gamma_h M H)
                 (\z. group_mul (FST mo) (x z) (y z))) /\
        SND(cohcarrier_h1 M H mo) =
        (\a x. RESTRICTION (cohcarrier_gamma_h M H) (\z. SND mo a (x z)))`,
  REWRITE_TAC[FORALL_PAIR_THM; COHCARRIER_H1_OPS; FST; SND]);;

let MLLIFT_COEFF_MAP_IN_H1 = prove
 (`!(r:R ring) (r':S ring) M (H:int->bool) (mo:B group#(R->B->B))
    (mo':C group#(S->C->C)) rho x.
        H subgroup_of unit_group(integer_mod_ring M) /\
        module r mo /\ module r' mo' /\
        group_homomorphism (FST mo,FST mo') rho /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo))
        ==> cohcarrier_coeff_map M H rho x IN
            group_carrier(FST(cohcarrier_h1 M H mo'))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `mo:B group#(R->B->B)`] MLLIFT_IN_H1) THEN
  MP_TAC(ISPECL [`r':S ring`; `M:num`; `H:int->bool`;
                 `mo':C group#(S->C->C)`] MLLIFT_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[cohcarrier_coeff_map; RESTRICTION_IN_EXTENSIONAL] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `FST(mo:B group#(R->B->B))` THEN ASM_REWRITE_TAC[]);;

let MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM = prove
 (`!(r:R ring) (r':S ring) M (H:int->bool) (mo:B group#(R->B->B))
    (mo':C group#(S->C->C)) rho.
        H subgroup_of unit_group(integer_mod_ring M) /\
        module r mo /\ module r' mo' /\
        group_homomorphism (FST mo,FST mo') rho
        ==> group_homomorphism
             (FST(cohcarrier_h1 M H mo),FST(cohcarrier_h1 M H mo'))
             (cohcarrier_coeff_map M H rho)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLLIFT_COEFF_MAP_IN_H1 THEN
    MAP_EVERY EXISTS_TAC
     [`r:R ring`; `r':S ring`; `mo:B group#(R->B->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2->B`; `y:int^2^2->B`] THEN STRIP_TAC THEN
  REWRITE_TAC[MLLIFT_H1_OPS; cohcarrier_coeff_map; FUN_EQ_THM;
              RESTRICTION; o_THM] THEN
  X_GEN_TAC `z:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  CONJ_TAC THEN MATCH_MP_TAC MLLIFT_H1_VALUES THEN
  MAP_EVERY EXISTS_TAC [`r:R ring`; `M:num`; `H:int->bool`] THEN
  ASM_REWRITE_TAC[]);;

let MLLIFT_COEFF_MAP_SMUL = prove
 (`!(r:R ring) M (H:int->bool) (mo:B group#(R->B->B))
    (mo':C group#(S->C->C)) rho a a' x.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r mo /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
        (!v. v IN group_carrier(FST mo)
             ==> rho(SND mo a v) = SND mo' a' (rho v))
        ==> cohcarrier_coeff_map M H rho (SND(cohcarrier_h1 M H mo) a x) =
            SND(cohcarrier_h1 M H mo') a' (cohcarrier_coeff_map M H rho x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MLLIFT_H1_OPS; cohcarrier_coeff_map; FUN_EQ_THM;
              RESTRICTION; o_THM] THEN
  X_GEN_TAC `z:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC MLLIFT_H1_VALUES THEN
  MAP_EVERY EXISTS_TAC [`r:R ring`; `M:num`; `H:int->bool`] THEN
  ASM_REWRITE_TAC[]);;

let MLLIFT_COEFF_MAP_HECKE_T = prove
 (`!(r:R ring) (r':S ring) M (H:int->bool) l (mo:B group#(R->B->B))
    (mo':C group#(S->C->C)) rho x.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r mo /\ module r' mo' /\
        group_homomorphism (FST mo,FST mo') rho /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo))
        ==> cohcarrier_hecke_t M H l mo' (cohcarrier_coeff_map M H rho x) =
            cohcarrier_coeff_map M H rho (cohcarrier_hecke_t M H l mo x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_coeff_map] THEN
  MATCH_MP_TAC COHCARRIER_HECKE_T_COMP_COEFF THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN];
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MLLIFT_H1_VALUES THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `M:num`; `H:int->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let MLLIFT_COEFF_MAP_OP_FAMILY = prove
 (`!(r:R ring) (r':S ring) M (H:int->bool) (sp:num->bool)
    (mo:B group#(R->B->B)) (mo':C group#(S->C->C)) rho x t.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r mo /\ module r' mo' /\
        group_homomorphism (FST mo,FST mo') rho /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
        t IN cohcarrier_gens M sp
        ==> cohcarrier_op_family M H mo' t (cohcarrier_coeff_map M H rho x) =
            cohcarrier_coeff_map M H rho (cohcarrier_op_family M H mo t x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THENL
   [MATCH_MP_TAC MLLIFT_COEFF_MAP_HECKE_T THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `r':S ring`] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    MATCH_MP_TAC MLLIFT_COEFF_MAP_HECKE_T THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `r':S ring`] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    REWRITE_TAC[cohcarrier_diamond] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC COHCARRIER_COEFF_MAP_DIAMOND_RAW THEN
    MP_TAC(SPECL [`M:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o SELECT_RULE)]);;

let MLLIFT_COEFF_MAP_ID = prove
 (`!M (H:int->bool) (mo:B group#(R->B->B)) (mo':C group#(S->C->C)) rho.
        group_homomorphism (FST mo,FST mo') rho
        ==> cohcarrier_coeff_map M H rho
              (group_id(FST(cohcarrier_h1 M H mo))) =
            group_id(FST(cohcarrier_h1 M H mo'))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MLLIFT_H1_OPS; cohcarrier_coeff_map; FUN_EQ_THM;
              RESTRICTION; o_THM] THEN
  X_GEN_TAC `z:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID));;

let MLLIFT_COEFF_MAP_INJECTIVE = prove
 (`!(r:R ring) M (H:int->bool) (mo:B group#(R->B->B)) (rho:B->C) x y.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r mo /\
        (!u v. u IN group_carrier(FST mo) /\ v IN group_carrier(FST mo) /\
               rho u = rho v
               ==> u = v) /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
        y IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
        cohcarrier_coeff_map M H rho x = cohcarrier_coeff_map M H rho y
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `mo:B group#(R->B->B)`] MLLIFT_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `x:int^2^2->B` th) THEN
                       MP_TAC(SPEC `y:int^2^2->B` th)) THEN
  ASM_REWRITE_TAC[IN_EXTENSIONAL] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:int^2^2` THEN
  ASM_CASES_TAC `(z:int^2^2) IN cohcarrier_gamma_h M H` THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLLIFT_H1_VALUES THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `M:num`; `H:int->bool`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLLIFT_H1_VALUES THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `M:num`; `H:int->bool`] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o C AP_THM `z:int^2^2`) THEN
    ASM_REWRITE_TAC[cohcarrier_coeff_map; RESTRICTION; o_THM]]);;

let MLLIFT_COEFF_MAP_NONZERO = prove
 (`!(r:R ring) M (H:int->bool) (mo:B group#(R->B->B))
    (mo':C group#(S->C->C)) rho x.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r mo /\
        group_homomorphism (FST mo,FST mo') rho /\
        (!u v. u IN group_carrier(FST mo) /\ v IN group_carrier(FST mo) /\
               rho u = rho v
               ==> u = v) /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
        ~(x = group_id(FST(cohcarrier_h1 M H mo)))
        ==> ~(cohcarrier_coeff_map M H rho x =
              group_id(FST(cohcarrier_h1 M H mo')))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MLLIFT_COEFF_MAP_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`r:R ring`; `M:num`; `H:int->bool`; `mo:B group#(R->B->B)`;
    `rho:B->C`] THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MLLIFT_COEFF_MAP_ID THEN ASM_REWRITE_TAC[]);;

let MLLIFT_COEFF_MAP_I = prove
 (`!M (H:int->bool) (y:int^2^2->B).
        y IN EXTENSIONAL (cohcarrier_gamma_h M H)
        ==> cohcarrier_coeff_map M H (\v. v) y = y`,
  REWRITE_TAC[IN_EXTENSIONAL; cohcarrier_coeff_map; FUN_EQ_THM;
              RESTRICTION; o_THM] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* T_l on classes with values in a subgroup u of the group of a module is    *)
(* the restriction of T_l (cohcarrier_hecke_t uses the group of the module   *)
(* only through the sum over the cosets).                                    *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_HECKE_T_SUBGROUP = prove
 (`!(r:R ring) (r':S ring) M (H:int->bool) l (gp:B group) (e:R->B->B) u
    (e':S->B->B) x.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (gp,e) /\ module r' (subgroup_generated gp u,e') /\
        x IN group_carrier
              (FST(cohcarrier_h1 M H (subgroup_generated gp u,e')))
        ==> cohcarrier_hecke_t M H l (subgroup_generated gp u,e') x =
            cohcarrier_hecke_t M H l (gp,e) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r':S ring`; `r:R ring`; `M:num`; `H:int->bool`; `l:num`;
    `(subgroup_generated gp u,e'):B group#(S->B->B)`;
    `(gp,e):B group#(R->B->B)`; `\v:B. v`; `x:int^2^2->B`]
   MLLIFT_COEFF_MAP_HECKE_T) THEN
  ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_coeff_map M H (\v:B. v) (x:int^2^2->B) = x /\
    cohcarrier_coeff_map M H (\v:B. v)
     (cohcarrier_hecke_t M H l (subgroup_generated gp u,(e':S->B->B)) x) =
    cohcarrier_hecke_t M H l (subgroup_generated gp u,e') x`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MLLIFT_COEFF_MAP_I THENL
     [MP_TAC(ISPECL
       [`r':S ring`; `M:num`; `H:int->bool`;
        `(subgroup_generated gp u,e'):B group#(S->B->B)`] MLLIFT_IN_H1) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `x:int^2^2->B`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION_IN_EXTENSIONAL]];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* Eigenvectors go to eigenvectors: if T_l x = a x and rho(a v) = a' rho(v)  *)
(* then T_l (rho o x) = a' (rho o x).                                        *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_EIGEN_ASCENT = prove
 (`!(r:R ring) (r':S ring) M (H:int->bool) l (mo:B group#(R->B->B))
    (mo':C group#(S->C->C)) rho a a' x.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r mo /\ module r' mo' /\
        group_homomorphism (FST mo,FST mo') rho /\
        (!v. v IN group_carrier(FST mo)
             ==> rho(SND mo a v) = SND mo' a' (rho v)) /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
        cohcarrier_hecke_t M H l mo x = SND(cohcarrier_h1 M H mo) a x
        ==> cohcarrier_hecke_t M H l mo' (cohcarrier_coeff_map M H rho x) =
            SND(cohcarrier_h1 M H mo') a' (cohcarrier_coeff_map M H rho x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `r':S ring`; `M:num`; `H:int->bool`; `l:num`;
    `mo:B group#(R->B->B)`; `mo':C group#(S->C->C)`; `rho:B->C`;
    `x:int^2^2->B`] MLLIFT_COEFF_MAP_HECKE_T) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MLLIFT_COEFF_MAP_SMUL THEN EXISTS_TAC `r:R ring` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A class that is not zero has a value that is not zero, and the values of  *)
(* a class lie in every subgroup that contains its values on a finite        *)
(* generating set of Gamma_H(M) (COHCARRIER_GAMMA_H_FINITELY_GENERATED).     *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_H1_NONZERO_VALUE = prove
 (`!(r:R ring) M (H:int->bool) (mo:B group#(R->B->B)) x.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r mo /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
        ~(x = group_id(FST(cohcarrier_h1 M H mo)))
        ==> ?z. z IN cohcarrier_gamma_h M H /\ ~(x z = group_id(FST mo))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `mo:B group#(R->B->B)`] MLLIFT_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:int^2^2->B`) THEN
  ASM_REWRITE_TAC[IN_EXTENSIONAL] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  REWRITE_TAC[TAUT `~(p /\ ~q) <=> p ==> q`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[MLLIFT_H1_OPS; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `z:int^2^2` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let MLLIFT_H1_VALUES_FINITELY_GENERATED = prove
 (`!(r:R ring) M (H:int->bool) (mo:B group#(R->B->B)) x.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r mo /\ x IN group_carrier(FST(cohcarrier_h1 M H mo))
        ==> ?b. FINITE b /\ b SUBSET group_carrier(FST mo) /\
                !u. u subgroup_of FST mo /\ b SUBSET u
                    ==> !z. z IN cohcarrier_gamma_h M H ==> x z IN u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`]
    COHCARRIER_GAMMA_H_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[finitely_generated_group] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M (H:int->bool))) =
    cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `mo:B group#(R->B->B)`] MLLIFT_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:int^2^2->B`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `IMAGE (x:int^2^2->B) (cohcarrier_gamma_h M H INTER u0)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN ASM_SIMP_TAC[FINITE_INTER];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MLLIFT_H1_VALUES THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `M:num`; `H:int->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `FST(mo:B group#(R->B->B))`; `x:int^2^2->B`;
    `cohcarrier_gamma_h M (H:int->bool) INTER u0`]
   SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[INTER_SUBSET] THEN
  SUBGOAL_THEN
   `subgroup_generated
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M (H:int->bool)))
     (cohcarrier_gamma_h M H INTER u0) =
    subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`; `u0:int^2^2->bool`]
     SUBGROUP_GENERATED_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`FST(mo:B group#(R->B->B))`; `u:B->bool`;
    `IMAGE (x:int^2^2->B) (cohcarrier_gamma_h M H INTER u0)`]
   SUBGROUP_GENERATED_MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Descent of the field of coefficients. For a homomorphism j : k -> k' of   *)
(* a field k into a ring k' and a class x' <> 0 over k': the values of x'    *)
(* span a finitely generated k-submodule uu of k', x' is a class with        *)
(* values in uu, and some k-linear functional fu on uu has fu(x' z0) = 1.    *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_FUNCTIONAL_ON_VALUES = prove
 (`!M (H:int->bool) (k:A ring) (k':B ring) (j:A->B) x'.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        field k /\ ring_homomorphism (k,k') j /\
        x' IN group_carrier(FST(cohcarrier_h1 M H (ring_module k'))) /\
        ~(x' = group_id(FST(cohcarrier_h1 M H (ring_module k'))))
        ==> ?uu fu z0.
              module k (subgroup_generated (ring_additive_group k') uu,
                        (\a v. ring_mul k' (j a) v)) /\
              x' IN group_carrier
                     (FST(cohcarrier_h1 M H
                           (subgroup_generated (ring_additive_group k') uu,
                            (\(a:A) v. ring_mul k' (j a) v)))) /\
              group_homomorphism
               (subgroup_generated (ring_additive_group k') uu,
                ring_additive_group k) fu /\
              (!a v. a IN ring_carrier k /\
                     v IN group_carrier
                           (subgroup_generated (ring_additive_group k') uu)
                     ==> fu (ring_mul k' (j a) v) = ring_mul k a (fu v)) /\
              z0 IN cohcarrier_gamma_h M H /\ fu (x' z0) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `j:A->B`]
    MODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k':B ring`; `M:num`; `H:int->bool`;
                 `ring_module (k':B ring)`; `x':int^2^2->B`]
    MLLIFT_H1_VALUES_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k':B ring`; `M:num`; `H:int->bool`;
                 `ring_module (k':B ring)`; `x':int^2^2->B`]
    MLLIFT_H1_NONZERO_VALUE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `uu = module_span (k:A ring)
          (ring_additive_group (k':B ring),
           (\a v. ring_mul k' ((j:A->B) a) v)) b` THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(ring_additive_group (k':B ring),
      (\a v. ring_mul k' ((j:A->B) a) v)):B group#(A->B->B)`;
    `b:B->bool`] SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_additive_group (k':B ring)`;
    `(\a v. ring_mul k' ((j:A->B) a) v):A->B->B`; `b:B->bool`]
   MODULE_SPAN_SUPERSET) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `uu:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_additive_group (k':B ring)`;
    `(\a v. ring_mul k' ((j:A->B) a) v):A->B->B`; `uu:B->bool`]
   MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (ring_additive_group (k':B ring)) uu) =
    uu`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module (k:A ring)
     (subgroup_generated (ring_additive_group (k':B ring)) uu,
      (\a v. ring_mul k' ((j:A->B) a) v))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `ring_additive_group (k':B ring)`;
      `(\a v. ring_mul k' ((j:A->B) a) v):A->B->B`; `uu:B->bool`]
     FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subgroup_generated (ring_additive_group (k':B ring)) uu`;
    `(\a v. ring_mul k' ((j:A->B) a) v):A->B->B`; `(x':int^2^2->B) z0`]
   MODULE_FUNCTIONAL_EXISTS) THEN
  ASM_SIMP_TAC[CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `fu:B->A` (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[ring_module; module_homomorphism])
   ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`uu:B->bool`; `fu:B->A`; `z0:int^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:int->bool`;
    `(subgroup_generated (ring_additive_group (k':B ring)) uu,
      (\a v. ring_mul k' ((j:A->B) a) v)):B group#(A->B->B)`]
   MLLIFT_IN_H1) THEN
  MP_TAC(ISPECL [`k':B ring`; `M:num`; `H:int->bool`;
                 `ring_module (k':B ring)`] MLLIFT_IN_H1) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; FST; RING_MODULE_FST_SND] THEN
  DISCH_THEN(MP_TAC o SPEC `x':int^2^2->B`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP]);;

let MLLIFT_EIGEN_DESCENT = prove
 (`!M (H:int->bool) (k:A ring) (k':B ring) (j:A->B) (s:num->bool)
    (c:num->A) x'.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        field k /\ ring_homomorphism (k,k') j /\
        (!l. l IN s ==> ~(l = 0) /\ c l IN ring_carrier k) /\
        x' IN group_carrier(FST(cohcarrier_h1 M H (ring_module k'))) /\
        ~(x' = group_id(FST(cohcarrier_h1 M H (ring_module k')))) /\
        (!l. l IN s
             ==> cohcarrier_hecke_t M H l (ring_module k') x' =
                 SND(cohcarrier_h1 M H (ring_module k')) (j(c l)) x')
        ==> ?x. x IN group_carrier(FST(cohcarrier_h1 M H (ring_module k))) /\
                ~(x = group_id(FST(cohcarrier_h1 M H (ring_module k)))) /\
                !l. l IN s
                    ==> cohcarrier_hecke_t M H l (ring_module k) x =
                        SND(cohcarrier_h1 M H (ring_module k)) (c l) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`; `k:A ring`; `k':B ring`;
                 `j:A->B`; `x':int^2^2->B`] MLLIFT_FUNCTIONAL_ON_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:B->bool` (X_CHOOSE_THEN `fu:B->A`
   (X_CHOOSE_THEN `z0:int^2^2` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `cohcarrier_coeff_map M H (fu:B->A) x'` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:A`,`:R`] MLLIFT_COEFF_MAP_IN_H1) THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `k:A ring`;
      `(subgroup_generated (ring_additive_group (k':B ring)) uu,
        (\a v. ring_mul k' ((j:A->B) a) v)):B group#(A->B->B)`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; FST; RING_MODULE_FST_SND];
    DISCH_THEN(MP_TAC o C AP_THM `z0:int^2^2`) THEN
    ASM_REWRITE_TAC[MLLIFT_H1_OPS; cohcarrier_coeff_map; RESTRICTION;
                    o_THM; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:A`,`:R`] MLLIFT_EIGEN_ASCENT) THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `k:A ring`;
      `(subgroup_generated (ring_additive_group (k':B ring)) uu,
        (\a v. ring_mul k' ((j:A->B) a) v)):B group#(A->B->B)`;
      `(c:num->A) l`] THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; FST; SND; RING_MODULE_FST_SND] THEN
    MP_TAC(ISPECL
     [`k':B ring`; `k:A ring`; `M:num`; `H:int->bool`; `l:num`;
      `ring_additive_group (k':B ring)`; `ring_mul (k':B ring)`;
      `uu:B->bool`; `(\a v. ring_mul k' ((j:A->B) a) v):A->B->B`;
      `x':int^2^2->B`] MLLIFT_HECKE_T_SUBGROUP) THEN
    ASM_SIMP_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ring_module; COHCARRIER_H1_OPS]]);;

(* ========================================================================= *)
(* L1: an eigensystem with values in a field k occurs in                     *)
(* H^1(Gamma_H(M), k) if and only if it occurs over an extension field.      *)
(* ========================================================================= *)

let ML_H1_EIGEN_FIELD_EXT = prove
 (`!M (H:int->bool) (k:A ring) (k':B ring) (j:A->B) (sp:num->bool)
   (th:num+int->A).
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     field k /\ field k' /\ ring_homomorphism (k,k') j /\
     (!t. th t IN ring_carrier k)
     ==> (ml_h1_eigen M H k' sp (j o th) <=> ml_h1_eigen M H k sp th)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_h1_eigen; o_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x':int^2^2->B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`M:num`; `H:int->bool`; `k:A ring`; `k':B ring`; `j:A->B`;
      `{l | prime l /\ ~(l IN (sp:num->bool)) /\ ~(l divides M)}`;
      `\l. (th:num+int->A) (INL l)`; `x':int^2^2->B`]
     MLLIFT_EIGEN_DESCENT) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ring_additive_group (k:A ring),ring_additive_group (k':B ring))
     (j:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN ring_carrier (k:A ring) /\ v IN ring_carrier k /\
          (j:A->B) u = j v
          ==> u = v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `j:A->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; ring_monomorphism];
    ALL_TAC] THEN
  EXISTS_TAC `cohcarrier_coeff_map M H (j:A->B) x` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:A`,`:R`] MLLIFT_COEFF_MAP_IN_H1) THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `k':B ring`; `ring_module (k:A ring)`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND];
    MATCH_MP_TAC(INST_TYPE [`:A`,`:R`] MLLIFT_COEFF_MAP_NONZERO) THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_module (k:A ring)`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:A`,`:R`] MLLIFT_EIGEN_ASCENT) THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `k':B ring`; `ring_module (k:A ring)`;
      `(th:num+int->A) (INL l)`] THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; PRIME_IMP_NZ; RING_MODULE_FST_SND;
                 RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* L2: LIFTING. An eigenvector of ONE operator T_l (l a prime not dividing   *)
(* M) with eigenvalue a <> l + 1 in H^1(Gamma_0(M), k) vanishes on the       *)
(* elements of finite order (T_l multiplies the values there by l + 1:       *)
(* COHCARRIER_HECKE_T_TOP_APPLY_EQ_SMUL_OF_IS_OF_FIN_ORDER), so it is a      *)
(* k-combination of integral classes (COHCARRIER_MEM_SPAN_INT_OF_FORALL_IS_  *)
(* OF_FIN_ORDER_APPLY_EQ_ZERO), and these lift along any ring homomorphism   *)
(* onto k.                                                                   *)
(* ========================================================================= *)

let MLLIFT_TORSION_ZERO = prove
 (`!M l (k:A ring) x a s n.
     ~(M = 0) /\ prime l /\ ~(l divides M) /\ field k /\
     x IN group_carrier(FST(cohcarrier_h1 M
            (group_carrier(unit_group(integer_mod_ring M)))
            (ring_module k))) /\
     a IN ring_carrier k /\ ~(a = ring_of_num k (l + 1)) /\
     cohcarrier_hecke_t M (group_carrier(unit_group(integer_mod_ring M))) l
       (ring_module k) x =
     SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (ring_module k)) a x /\
     s IN cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M))) /\
     ~(n = 0) /\
     group_pow (special_linear_group integer_ring) s n =
     group_id (special_linear_group integer_ring)
     ==> x s = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `l:num`; `FST(ring_module (k:A ring))`;
    `SND(ring_module (k:A ring))`; `x:int^2^2->A`; `s:int^2^2`; `n:num`]
   COHCARRIER_HECKE_T_TOP_APPLY_EQ_SMUL_OF_IS_OF_FIN_ORDER) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `FST(ring_module (k:A ring))`; `SND(ring_module (k:A ring))`;
    `x:int^2^2->A`; `s:int^2^2`] COHCARRIER_H1_VALUES) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; CARRIER_SUBGROUP_OF] THEN
  REWRITE_TAC[ring_module; COHCARRIER_H1_OPS; RING_ADDITIVE_GROUP] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  REWRITE_TAC[GSYM ring_module] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow (ring_additive_group (k:A ring)) ((x:int^2^2->A) s) (l + 1) =
    ring_mul k (ring_of_num k (l + 1)) (x s)`
  SUBST1_TAC THENL
   [SPEC_TAC(`l + 1`,`m:num`) THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[group_pow; RING_ADDITIVE_GROUP; RING_OF_NUM_0; RING_MUL_LZERO;
                 ring_of_num; RING_ADD_RDISTRIB; RING_OF_NUM; RING_MUL_LID;
                 RING_1] THEN
    ASM_SMT_TAC[RING_ADD_SYM; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k a (ring_of_num k (l + 1)):A`;
                 `(x:int^2^2->A) s`] FIELD_MUL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_SUB_RDISTRIB; RING_SUB_EQ_0;
               RING_MUL]);;

let MLLIFT_COEFF_MAP_IMAGE_SUBMODULE = prove
 (`!(ro:R ring) (k:A ring) (pl:R->A) M (H:int->bool).
        H subgroup_of unit_group(integer_mod_ring M) /\
        ring_homomorphism (ro,k) pl /\
        IMAGE pl (ring_carrier ro) = ring_carrier k
        ==> submodule k (cohcarrier_h1 M H (ring_module k))
             (IMAGE (cohcarrier_coeff_map M H pl)
                    (group_carrier
                      (FST(cohcarrier_h1 M H (ring_module ro)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBMODULE_GEN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[group_image] SUBGROUP_GROUP_IMAGE) THEN
    MATCH_MP_TAC MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`ro:R ring`; `k:A ring`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a':R. a' IN ring_carrier ro /\ (pl:R->A) a' = a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (pl:R->A) (ring_carrier ro) = ring_carrier k` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `SND(cohcarrier_h1 M H (ring_module (ro:R ring))) a' y` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLLIFT_COEFF_MAP_SMUL THEN
    EXISTS_TAC `ro:R ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`;
                   `ring_module (ro:R ring)`] MODULE_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
    ASM_REWRITE_TAC[]]);;

let MLLIFT_INT_CLASS_LIFT = prove
 (`!(ro:R ring) (k:A ring) (pl:R->A) M (H:int->bool) y.
        H subgroup_of unit_group(integer_mod_ring M) /\
        ring_homomorphism (ro,k) pl /\
        y IN group_carrier(FST(cohcarrier_h1 M H (ring_module integer_ring)))
        ==> cohcarrier_coeff_map M H (ring_of_int ro) y IN
            group_carrier(FST(cohcarrier_h1 M H (ring_module ro))) /\
            cohcarrier_coeff_map M H pl
             (cohcarrier_coeff_map M H (ring_of_int ro) y) =
            RESTRICTION (cohcarrier_gamma_h M H) (\z. ring_of_int k (y z))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:int`,`:R`] MLLIFT_COEFF_MAP_IN_H1) THEN
    MAP_EVERY EXISTS_TAC
     [`integer_ring`; `ro:R ring`; `ring_module integer_ring`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    REWRITE_TAC[cohcarrier_coeff_map; FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `z:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT)]);;

let ML_AUT_LIFT = prove
 (`!M l (ro:R ring) (k:A ring) (pl:R->A) x a.
     ~(M = 0) /\ prime l /\ ~(l divides M) /\
     ring_homomorphism (ro,k) pl /\
     IMAGE pl (ring_carrier ro) = ring_carrier k /\ field k /\
     x IN group_carrier(FST(cohcarrier_h1 M
            (group_carrier(unit_group(integer_mod_ring M)))
            (ring_module k))) /\
     a IN ring_carrier k /\ ~(a = ring_of_num k (l + 1)) /\
     cohcarrier_hecke_t M (group_carrier(unit_group(integer_mod_ring M))) l
       (ring_module k) x =
     SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (ring_module k)) a x
     ==> ?y. y IN group_carrier(FST(cohcarrier_h1 M
                 (group_carrier(unit_group(integer_mod_ring M)))
                 (ring_module ro))) /\
             cohcarrier_coeff_map M
               (group_carrier(unit_group(integer_mod_ring M))) pl y = x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `tp:int->bool`; `x:int^2^2->A`]
    COHCARRIER_MEM_SPAN_INT_OF_FORALL_IS_OF_FIN_ORDER_APPLY_EQ_ZERO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:int^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`M:num`; `l:num`; `k:A ring`; `x:int^2^2->A`; `a:A`;
                   `z:int^2^2`; `n:num`] MLLIFT_TORSION_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GSYM LT_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `!t. s SUBSET t /\ ((x:D) IN t ==> q) ==> (x IN s ==> q)`) THEN
  EXISTS_TAC
   `IMAGE (cohcarrier_coeff_map M tp (pl:R->A))
          (group_carrier(FST(cohcarrier_h1 M tp (ring_module (ro:R ring)))))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLLIFT_COEFF_MAP_IMAGE_SUBMODULE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `w:int^2^2->A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `y:int^2^2->int` STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `cohcarrier_coeff_map M tp (ring_of_int (ro:R ring)) y` THEN
      MP_TAC(ISPECL [`ro:R ring`; `k:A ring`; `pl:R->A`; `M:num`;
                     `tp:int->bool`; `y:int^2^2->int`]
        MLLIFT_INT_CLASS_LIFT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]]);;

(* ========================================================================= *)
(* THE HECKE DATA OF THE CARRIER AND THE LOCALIZED MODULE. The module        *)
(* cohcarrier_ml_at ro M H sp k pl th is the localization of H^1 over the    *)
(* polynomial ring on cohcarrier_gens M sp (T_l for the primes l outside sp  *)
(* not dividing M, U_q for the primes q dividing M, the diamonds) at the     *)
(* kernel of the evaluation at th (FLT/heckedata.ml, heckeinst.ml).          *)
(* ========================================================================= *)

let MLLIFT_HECKEDATA_HYPS = prove
 (`!(r:R ring) M (H:int->bool) (sp:num->bool).
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> module r (FST(cohcarrier_h1 M H (ring_module r)),
                      SND(cohcarrier_h1 M H (ring_module r))) /\
            (!t. t IN cohcarrier_gens M sp
                 ==> module_homomorphism r
                      ((FST(cohcarrier_h1 M H (ring_module r)),
                        SND(cohcarrier_h1 M H (ring_module r))),
                       (FST(cohcarrier_h1 M H (ring_module r)),
                        SND(cohcarrier_h1 M H (ring_module r))))
                      (cohcarrier_op_family M H (ring_module r) t)) /\
            (!t t' x.
                t IN cohcarrier_gens M sp /\ t' IN cohcarrier_gens M sp /\
                x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r)))
                ==> cohcarrier_op_family M H (ring_module r) t
                      (cohcarrier_op_family M H (ring_module r) t' x) =
                    cohcarrier_op_family M H (ring_module r) t'
                      (cohcarrier_op_family M H (ring_module r) t x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[PAIR] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN REWRITE_TAC[ring_module] THEN
    MATCH_MP_TAC COHCARRIER_OP_FAMILY_HOMOMORPHISM THEN
    EXISTS_TAC `sp:num->bool` THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_module] THEN
    MATCH_MP_TAC COHCARRIER_OP_FAMILY_COMM THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `sp:num->bool`] THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction along a ring homomorphism pl : ro -> k commutes with the        *)
(* polynomials in the operators (COHCARRIER_HECKEDATA_OP_ALG_HOM_REDUCTION   *)
(* for the coefficient change cohcarrier_coeff_map M H pl).                  *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_REDUCTION = prove
 (`!(ro:R ring) (k:K ring) (pl:R->K) M (H:int->bool) (sp:num->bool) p y.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        ring_homomorphism (ro,k) pl /\
        p IN ring_carrier(poly_ring ro (cohcarrier_gens M sp)) /\
        y IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
        ==> cohcarrier_coeff_map M H pl
             (cohcarrier_heckedata_op_alg_hom ro
               (FST(cohcarrier_h1 M H (ring_module ro)),
                SND(cohcarrier_h1 M H (ring_module ro)))
               (cohcarrier_gens M sp)
               (cohcarrier_op_family M H (ring_module ro)) p y) =
            cohcarrier_heckedata_op_alg_hom k
               (FST(cohcarrier_h1 M H (ring_module k)),
                SND(cohcarrier_h1 M H (ring_module k)))
               (cohcarrier_gens M sp)
               (cohcarrier_op_family M H (ring_module k)) (pl o p)
               (cohcarrier_coeff_map M H pl y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  MP_TAC(ISPECL [`k:K ring`; `M:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(ring_module (ro:R ring)),FST(ring_module (k:K ring))) (pl:R->K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MODULE_FST_SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `pl:R->K`;
    `FST(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `FST(cohcarrier_h1 M H (ring_module (k:K ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (k:K ring)))`;
    `cohcarrier_gens M (sp:num->bool)`;
    `cohcarrier_op_family M H (ring_module (ro:R ring))`;
    `cohcarrier_op_family M H (ring_module (k:K ring))`;
    `cohcarrier_coeff_map M H (pl:R->K)`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`ro:R ring`; `k:K ring`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    MAP_EVERY X_GEN_TAC [`a:R`; `x:int^2^2->R`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MLLIFT_COEFF_MAP_SMUL THEN EXISTS_TAC `ro:R ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:num+int`; `x:int^2^2->R`] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLLIFT_COEFF_MAP_OP_FAMILY THEN
    MAP_EVERY EXISTS_TAC [`ro:R ring`; `k:K ring`; `sp:num->bool`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE]]);;

(* ------------------------------------------------------------------------- *)
(* The carrier over a noetherian ring is finitely generated over the         *)
(* polynomial ring of the Hecke data (it is over the constants).             *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_HECKEDATA_FINITELY_GENERATED = prove
 (`!(ro:R ring) M (H:int->bool) (sp:num->bool).
        noetherian_ring ro /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M)
        ==> finitely_generated_module
             (poly_ring ro (cohcarrier_gens M sp))
             (FST(cohcarrier_h1 M H (ring_module ro)),
              cohcarrier_heckedata_op_alg_hom ro
               (FST(cohcarrier_h1 M H (ring_module ro)),
                SND(cohcarrier_h1 M H (ring_module ro)))
               (cohcarrier_gens M sp)
               (cohcarrier_op_family M H (ring_module ro)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module (poly_ring (ro:R ring) (cohcarrier_gens M sp))
      (FST(cohcarrier_h1 M H (ring_module ro)),
       cohcarrier_heckedata_op_alg_hom ro
        (FST(cohcarrier_h1 M H (ring_module ro)),
         SND(cohcarrier_h1 M H (ring_module ro)))
        (cohcarrier_gens M sp)
        (cohcarrier_op_family M H (ring_module ro)))`
  (ASSUME_TAC o REWRITE_RULE[]) THENL
   [MP_TAC(ISPECL
     [`ro:R ring`; `FST(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
      `SND(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
      `cohcarrier_gens M (sp:num->bool)`;
      `cohcarrier_op_family M H (ring_module (ro:R ring))`]
     MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ASM_REWRITE_TAC[cohcarrier_heckedata_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module (ro:R ring)
      (FST(cohcarrier_h1 M H (ring_module ro)),
       SND(cohcarrier_h1 M H (ring_module ro)))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`ro:R ring`; `M:num`; `H:int->bool`; `FST(ring_module (ro:R ring))`;
      `SND(ring_module (ro:R ring))`] COHCARRIER_H1_FINITELY_GENERATED) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE;
                    FINITELY_GENERATED_RING_MODULE];
    ALL_TAC] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(int^2^2->R)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
  REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (ro:R ring) (cohcarrier_gens M sp)`;
      `(FST(cohcarrier_h1 M H (ring_module (ro:R ring))),
        cohcarrier_heckedata_op_alg_hom ro
         (FST(cohcarrier_h1 M H (ring_module ro)),
          SND(cohcarrier_h1 M H (ring_module ro)))
         (cohcarrier_gens M sp)
         (cohcarrier_op_family M H (ring_module ro)))`;
      `b:(int^2^2->R)->bool`] SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:R`; `x:int^2^2->R`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:int^2^2->R) IN
    group_carrier(FST(cohcarrier_h1 M H (ring_module (ro:R ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (ro:R ring) (cohcarrier_gens M sp)`;
      `FST(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
      `cohcarrier_heckedata_op_alg_hom (ro:R ring)
         (FST(cohcarrier_h1 M H (ring_module ro)),
          SND(cohcarrier_h1 M H (ring_module ro)))
         (cohcarrier_gens M sp)
         (cohcarrier_op_family M H (ring_module ro))`;
      `b:(int^2^2->R)->bool`] MODULE_SPAN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `FST(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `cohcarrier_gens M (sp:num->bool)`;
    `cohcarrier_op_family M H (ring_module (ro:R ring))`;
    `a:R`; `x:int^2^2->R`] COHCARRIER_HECKEDATA_SMUL_CONST) THEN
  ASM_REWRITE_TAC[cohcarrier_heckedata_module; SND] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`poly_ring (ro:R ring) (cohcarrier_gens M sp)`;
    `(FST(cohcarrier_h1 M H (ring_module (ro:R ring))),
      cohcarrier_heckedata_op_alg_hom ro
       (FST(cohcarrier_h1 M H (ring_module ro)),
        SND(cohcarrier_h1 M H (ring_module ro)))
       (cohcarrier_gens M sp)
       (cohcarrier_op_family M H (ring_module ro)))`;
    `b:(int^2^2->R)->bool`] SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[submodule] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[POLY_CONST]);;

(* ------------------------------------------------------------------------- *)
(* ia_modular_level in elementary terms: the localized module is not zero    *)
(* if and only if some class is killed by no polynomial in the operators     *)
(* whose value at th is not zero.                                            *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_MODULAR_LEVEL = prove
 (`!(ro:R ring) M (sp:num->bool) (k:K ring) (pl:R->K) (th:num+int->K).
        ~(M = 0) /\ field k /\ ring_homomorphism (ro,k) pl /\
        (!t. th t IN ring_carrier k)
        ==> (ia_modular_level ro M sp k pl th <=>
             ?y. y IN group_carrier
                       (FST(cohcarrier_h1 M
                             (group_carrier(unit_group(integer_mod_ring M)))
                             (ring_module ro))) /\
                 !p. p IN ring_carrier(poly_ring ro (cohcarrier_gens M sp)) /\
                     ~(poly_extend (ro,k) pl th p = ring_0 k)
                     ==> ~(cohcarrier_heckedata_op_alg_hom ro
                            (FST(cohcarrier_h1 M
                                  (group_carrier
                                    (unit_group(integer_mod_ring M)))
                                  (ring_module ro)),
                             SND(cohcarrier_h1 M
                                  (group_carrier
                                    (unit_group(integer_mod_ring M)))
                                  (ring_module ro)))
                            (cohcarrier_gens M sp)
                            (cohcarrier_op_family M
                              (group_carrier(unit_group(integer_mod_ring M)))
                              (ring_module ro)) p y =
                           group_id
                            (FST(cohcarrier_h1 M
                                  (group_carrier
                                    (unit_group(integer_mod_ring M)))
                                  (ring_module ro)))))`,
  REPEAT STRIP_TAC THEN
  PURE_REWRITE_TAC[ia_modular_level; cohcarrier_ml_at;
                   cohcarrier_heckedata_ml] THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`; `M:num`; `tp:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[]) THEN
  MP_TAC(ISPECL
   [`poly_ring (ro:R ring) (cohcarrier_gens M sp)`;
    `ring_carrier(poly_ring (ro:R ring) (cohcarrier_gens M sp)) DIFF
     cohcarrier_heckedata_mtheta ro (cohcarrier_gens M sp) (k:K ring) pl th`;
    `cohcarrier_heckedata_module (ro:R ring)
      (FST(cohcarrier_h1 M tp (ring_module ro)),
       SND(cohcarrier_h1 M tp (ring_module ro)))
      (cohcarrier_gens M sp)
      (cohcarrier_op_family M tp (ring_module ro))`]
   MLLIFT_MODULE_LOCALIZATION_NONTRIVIAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_COHCARRIER_HECKEDATA_MODULE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[cohcarrier_heckedata_module; FST; SND] THEN
  REWRITE_TAC[cohcarrier_heckedata_mtheta; ring_kernel; IN_DIFF;
              IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ========================================================================= *)
(* L3: FROM THE LOCALIZED MODULE TO AN EIGENVECTOR. If no class over k is an *)
(* eigenvector of the T_l (l outside sp, not dividing M) with the values of  *)
(* th, some polynomial q over k with q(th) <> 0 kills H^1(Gamma_0(M), k)     *)
(* (COHCARRIER_HECKEDATA_EXISTS_ANNIHILATOR_POLY_OF_NO_EIGENVECTOR). A lift  *)
(* p of q to ro maps H^1(Gamma_0(M), ro) into w H^1 (w a uniformizer), so    *)
(* H^1 = n H^1 for the kernel n of the evaluation at th, and the determinant *)
(* trick gives a polynomial outside n that kills H^1: the localized module   *)
(* is zero.                                                                  *)
(* ========================================================================= *)

let MLLIFT_ANNIHILATOR_RESIDUAL = prove
 (`!M (sp:num->bool) (k:K ring) (th:num+int->K).
        ~(M = 0) /\ field k /\ (!t. th t IN ring_carrier k) /\
        ~(ml_h1_eigen M (group_carrier(unit_group(integer_mod_ring M)))
            k sp th)
        ==> ?q. q IN ring_carrier(poly_ring k (cohcarrier_gens M sp)) /\
                ~(poly_extend (k,k) I th q = ring_0 k) /\
                !x. x IN group_carrier
                          (FST(cohcarrier_h1 M
                                (group_carrier(unit_group(integer_mod_ring M)))
                                (ring_module k)))
                    ==> cohcarrier_heckedata_op_alg_hom k
                         (FST(cohcarrier_h1 M
                               (group_carrier(unit_group(integer_mod_ring M)))
                               (ring_module k)),
                          SND(cohcarrier_h1 M
                               (group_carrier(unit_group(integer_mod_ring M)))
                               (ring_module k)))
                         (cohcarrier_gens M sp)
                         (cohcarrier_op_family M
                           (group_carrier(unit_group(integer_mod_ring M)))
                           (ring_module k)) q x =
                        group_id
                         (FST(cohcarrier_h1 M
                               (group_carrier(unit_group(integer_mod_ring M)))
                               (ring_module k)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `M:num`; `tp:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[]) THEN
  MATCH_MP_TAC
    COHCARRIER_HECKEDATA_EXISTS_ANNIHILATOR_POLY_OF_NO_EIGENVECTOR THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `M:num`]
      PERIOD_MODULE_FINITE_ADD_MONOID_HOM_GAMMA0_COMPLEX) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  X_GEN_TAC `v:int^2^2->K` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EIG")) THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ml_h1_eigen M tp (k:K ring) sp th)` THEN
  REWRITE_TAC[ml_h1_eigen] THEN EXISTS_TAC `v:int^2^2->K` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  USE_THEN "EIG" (MP_TAC o SPEC `INL l:num+int`) THEN
  REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
  DISJ1_TAC THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]);;

let MLLIFT_DIVISIBLE = prove
 (`!(ro:R ring) M (sp:num->bool) (k:K ring) (pl:R->K) p.
        DVR ro /\ field k /\ ring_homomorphism (ro,k) pl /\
        IMAGE pl (ring_carrier ro) = ring_carrier k /\ ~(M = 0) /\
        p IN ring_carrier(poly_ring ro (cohcarrier_gens M sp)) /\
        (!x. x IN group_carrier
                   (FST(cohcarrier_h1 M
                         (group_carrier(unit_group(integer_mod_ring M)))
                         (ring_module k)))
             ==> cohcarrier_heckedata_op_alg_hom k
                  (FST(cohcarrier_h1 M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        (ring_module k)),
                   SND(cohcarrier_h1 M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        (ring_module k)))
                  (cohcarrier_gens M sp)
                  (cohcarrier_op_family M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module k)) (pl o p) x =
                 group_id
                  (FST(cohcarrier_h1 M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        (ring_module k))))
        ==> ?w. w IN ring_carrier ro /\ pl w = ring_0 k /\
                !y. y IN group_carrier
                          (FST(cohcarrier_h1 M
                                (group_carrier(unit_group(integer_mod_ring M)))
                                (ring_module ro)))
                    ==> ?y1. y1 IN group_carrier
                                (FST(cohcarrier_h1 M
                                  (group_carrier
                                    (unit_group(integer_mod_ring M)))
                                  (ring_module ro))) /\
                             cohcarrier_heckedata_op_alg_hom ro
                              (FST(cohcarrier_h1 M
                                    (group_carrier
                                      (unit_group(integer_mod_ring M)))
                                    (ring_module ro)),
                               SND(cohcarrier_h1 M
                                    (group_carrier
                                      (unit_group(integer_mod_ring M)))
                                    (ring_module ro)))
                              (cohcarrier_gens M sp)
                              (cohcarrier_op_family M
                                (group_carrier
                                  (unit_group(integer_mod_ring M)))
                                (ring_module ro)) p y =
                             SND(cohcarrier_h1 M
                                  (group_carrier
                                    (unit_group(integer_mod_ring M)))
                                  (ring_module ro)) w y1`,
  REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`; `k:K ring`; `pl:R->K`]
    DVR_RESIDUE_FIELD_UNIT_AND_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:R` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `w:R` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `M:num`; `tp:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `FST(cohcarrier_h1 M tp (ring_module (ro:R ring)))`;
    `SND(cohcarrier_h1 M tp (ring_module (ro:R ring)))`;
    `cohcarrier_gens M (sp:num->bool)`;
    `cohcarrier_op_family M tp (ring_module (ro:R ring))`]
   MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
  ASM_REWRITE_TAC[cohcarrier_heckedata_module] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:(num+int->num)->R`; `y:int^2^2->R`] o
    MATCH_MP MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `M:num`; `tp:int->bool`; `w:R`;
    `cohcarrier_heckedata_op_alg_hom (ro:R ring)
      (FST(cohcarrier_h1 M tp (ring_module ro)),
       SND(cohcarrier_h1 M tp (ring_module ro)))
      (cohcarrier_gens M sp)
      (cohcarrier_op_family M tp (ring_module ro)) p y`]
   COHCARRIER_H1_EXISTS_DIV_OF_DIVISIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ro:R ring`; `M:num`; `tp:int->bool`; `ring_module (ro:R ring)`;
      `cohcarrier_heckedata_op_alg_hom (ro:R ring)
        (FST(cohcarrier_h1 M tp (ring_module ro)),
         SND(cohcarrier_h1 M tp (ring_module ro)))
        (cohcarrier_gens M sp)
        (cohcarrier_op_family M tp (ring_module ro)) p y`;
      `z:int^2^2`] MLLIFT_H1_VALUES) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `pl:R->K`; `M:num`; `tp:int->bool`;
    `sp:num->bool`; `p:(num+int->num)->R`; `y:int^2^2->R`]
   MLLIFT_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cohcarrier_coeff_map M tp (pl:R->K) y IN
    group_carrier(FST(cohcarrier_h1 M tp (ring_module (k:K ring))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLLIFT_COEFF_MAP_IN_H1 THEN
    MAP_EVERY EXISTS_TAC
     [`ro:R ring`; `k:K ring`; `ring_module (ro:R ring)`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `z:int^2^2`) THEN
  ASM_REWRITE_TAC[MLLIFT_H1_OPS; cohcarrier_coeff_map; RESTRICTION; o_THM;
                  RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]);;

let MLLIFT_IDEAL_PRODUCT = prove
 (`!(ro:R ring) M (H:int->bool) (sp:num->bool) (k:K ring) (pl:R->K)
    (th:num+int->K) p w.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        field k /\ ring_homomorphism (ro,k) pl /\
        IMAGE pl (ring_carrier ro) = ring_carrier k /\
        (!t. th t IN ring_carrier k) /\
        p IN ring_carrier(poly_ring ro (cohcarrier_gens M sp)) /\
        ~(poly_extend (ro,k) pl th p = ring_0 k) /\
        w IN ring_carrier ro /\ pl w = ring_0 k /\
        (!y. y IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
             ==> ?y1. y1 IN group_carrier
                             (FST(cohcarrier_h1 M H (ring_module ro))) /\
                      cohcarrier_heckedata_op_alg_hom ro
                       (FST(cohcarrier_h1 M H (ring_module ro)),
                        SND(cohcarrier_h1 M H (ring_module ro)))
                       (cohcarrier_gens M sp)
                       (cohcarrier_op_family M H (ring_module ro)) p y =
                      SND(cohcarrier_h1 M H (ring_module ro)) w y1)
        ==> module_ideal_product
              (poly_ring ro (cohcarrier_gens M sp))
              (FST(cohcarrier_h1 M H (ring_module ro)),
               cohcarrier_heckedata_op_alg_hom ro
                (FST(cohcarrier_h1 M H (ring_module ro)),
                 SND(cohcarrier_h1 M H (ring_module ro)))
                (cohcarrier_gens M sp)
                (cohcarrier_op_family M H (ring_module ro)))
              (cohcarrier_heckedata_mtheta ro (cohcarrier_gens M sp) k pl th)
              (group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))) =
            group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `FST(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `cohcarrier_gens M (sp:num->bool)`;
    `cohcarrier_op_family M H (ring_module (ro:R ring))`]
   MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
  ASM_REWRITE_TAC[cohcarrier_heckedata_module] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `FST(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `cohcarrier_gens M (sp:num->bool)`;
    `cohcarrier_op_family M H (ring_module (ro:R ring))`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (LABEL_TAC "OPS") (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "CONST")))) THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `pl:R->K`; `cohcarrier_gens M (sp:num->bool)`;
    `th:num+int->K`; `p:(num+int->num)->R`; `w:R`]
   MLLIFT_KERNEL_ELEMENTS) THEN
  ASM_REWRITE_TAC[GSYM cohcarrier_heckedata_mtheta] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:R` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_ideal (poly_ring (ro:R ring) (cohcarrier_gens M sp))
     (cohcarrier_heckedata_mtheta ro (cohcarrier_gens M sp)
        (k:K ring) pl th)`
  ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_heckedata_mtheta] THEN
    MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_SUBSET THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBMODULE_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:int^2^2->R`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:int^2^2->R` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`poly_ring (ro:R ring) (cohcarrier_gens M sp)`;
    `FST(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `cohcarrier_heckedata_op_alg_hom (ro:R ring)
      (FST(cohcarrier_h1 M H (ring_module ro)),
       SND(cohcarrier_h1 M H (ring_module ro)))
      (cohcarrier_gens M sp)
      (cohcarrier_op_family M H (ring_module ro))`;
    `ring_mul (poly_ring (ro:R ring) (cohcarrier_gens M sp))
       (poly_const ro c0) p`;
    `poly_const (ro:R ring) (ring_mul ro c0 w):(num+int->num)->R`;
    `y:int^2^2->R`; `y1:int^2^2->R`] MLLIFT_MODULE_SPLIT) THEN
  ASM_SIMP_TAC[RING_MUL; POLY_CONST] THEN ANTS_TAC THENL
   [REMOVE_THEN "OPS" (MP_TAC o SPECL
     [`poly_const (ro:R ring) c0:(num+int->num)->R`;
      `p:(num+int->num)->R`; `y:int^2^2->R`]) THEN
    ASM_REWRITE_TAC[POLY_CONST] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `SND(cohcarrier_h1 M H (ring_module (ro:R ring))) w y1 IN
      group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`ro:R ring`; `FST(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
        `SND(cohcarrier_h1 M H (ring_module (ro:R ring)))`]
       MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "CONST" (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`ro:R ring`; `FST(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
      `SND(cohcarrier_h1 M H (ring_module (ro:R ring)))`]
     MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th])] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (ro:R ring) (cohcarrier_gens M sp)`;
      `(FST(cohcarrier_h1 M H (ring_module (ro:R ring))),
        cohcarrier_heckedata_op_alg_hom ro
         (FST(cohcarrier_h1 M H (ring_module ro)),
          SND(cohcarrier_h1 M H (ring_module ro)))
         (cohcarrier_gens M sp)
         (cohcarrier_op_family M H (ring_module ro)))`;
      `cohcarrier_heckedata_mtheta (ro:R ring) (cohcarrier_gens M sp)
         (k:K ring) pl th`;
      `group_carrier(FST(cohcarrier_h1 M H (ring_module (ro:R ring))))`]
     SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "CONST" (MP_TAC o SPECL
     [`ring_mul (ro:R ring) c0 w`; `y1:int^2^2->R`]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[]]);;

let MLLIFT_ANNIHILATOR = prove
 (`!(ro:R ring) M (sp:num->bool) (k:K ring) (pl:R->K) (th:num+int->K).
        DVR ro /\ field k /\ ring_homomorphism (ro,k) pl /\
        IMAGE pl (ring_carrier ro) = ring_carrier k /\ ~(M = 0) /\
        (!t. th t IN ring_carrier k) /\
        ~(ml_h1_eigen M (group_carrier(unit_group(integer_mod_ring M)))
            k sp th)
        ==> ?a. a IN ring_carrier(poly_ring ro (cohcarrier_gens M sp)) /\
                ~(poly_extend (ro,k) pl th a = ring_0 k) /\
                !y. y IN group_carrier
                          (FST(cohcarrier_h1 M
                                (group_carrier(unit_group(integer_mod_ring M)))
                                (ring_module ro)))
                    ==> cohcarrier_heckedata_op_alg_hom ro
                         (FST(cohcarrier_h1 M
                               (group_carrier(unit_group(integer_mod_ring M)))
                               (ring_module ro)),
                          SND(cohcarrier_h1 M
                               (group_carrier(unit_group(integer_mod_ring M)))
                               (ring_module ro)))
                         (cohcarrier_gens M sp)
                         (cohcarrier_op_family M
                           (group_carrier(unit_group(integer_mod_ring M)))
                           (ring_module ro)) a y =
                        group_id
                         (FST(cohcarrier_h1 M
                               (group_carrier(unit_group(integer_mod_ring M)))
                               (ring_module ro)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `sp:num->bool`; `k:K ring`; `th:num+int->K`]
    MLLIFT_ANNIHILATOR_RESIDUAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(num+int->num)->K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `pl:R->K`; `cohcarrier_gens M (sp:num->bool)`;
    `q:(num+int->num)->K`] POLY_RING_LIFT_SURJECTIVE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(num+int->num)->R` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(poly_extend (ro:R ring,k:K ring) pl (th:num+int->K) p = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ro:R ring`; `k:K ring`; `k:K ring`; `pl:R->K`; `I:K->K`;
      `th:num+int->K`; `p:(num+int->num)->R`]
     POLY_EXTEND_COMPOSE_COEFFS) THEN
    ASM_REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I; I_O_ID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `M:num`; `sp:num->bool`; `k:K ring`; `pl:R->K`;
    `p:(num+int->num)->R`] MLLIFT_DIVISIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:R` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `sp:num->bool`; `k:K ring`; `pl:R->K`; `th:num+int->K`;
    `p:(num+int->num)->R`; `w:R`] MLLIFT_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `sp:num->bool`] MLLIFT_HECKEDATA_HYPS) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring (ro:R ring) (cohcarrier_gens M sp),(k:K ring))
     (poly_extend (ro,k) pl (th:num+int->K))`
  (LABEL_TAC "PE") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (ro:R ring) (cohcarrier_gens M sp)`;
    `FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (ring_module (ro:R ring)))`;
    `cohcarrier_heckedata_op_alg_hom (ro:R ring)
      (FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (ring_module ro)),
       SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (ring_module ro)))
      (cohcarrier_gens M sp)
      (cohcarrier_op_family M
        (group_carrier(unit_group(integer_mod_ring M))) (ring_module ro))`;
    `cohcarrier_heckedata_mtheta (ro:R ring) (cohcarrier_gens M sp)
       (k:K ring) pl th`] MODULE_DETERMINANT_TRICK) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`ro:R ring`;
        `FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
              (ring_module (ro:R ring)))`;
        `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
              (ring_module (ro:R ring)))`;
        `cohcarrier_gens M (sp:num->bool)`;
        `cohcarrier_op_family M
          (group_carrier(unit_group(integer_mod_ring M)))
          (ring_module (ro:R ring))`]
       MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
      ASM_REWRITE_TAC[cohcarrier_heckedata_module];
      MATCH_MP_TAC(REWRITE_RULE[] MLLIFT_HECKEDATA_FINITELY_GENERATED) THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
      ASM_SMT_TAC[DVR; PID_IMP_NOETHERIAN_RING];
      REWRITE_TAC[cohcarrier_heckedata_mtheta] THEN
      MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num+int->num)->R`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[cohcarrier_heckedata_mtheta; ring_kernel; IN_ELIM_THM] THEN
  USE_THEN "PE" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_1 th;
                 RING_1; RING_SUB_EQ_0; POLY_EXTEND]) THEN
  STRIP_TAC THEN EXISTS_TAC `a:(num+int->num)->R` THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL]);;

let ML_AUT_EIGEN = prove
 (`!(ro:R ring) M (sp:num->bool) (k:K ring) (pl:R->K) (th:num+int->K).
     DVR ro /\ residue_map (ro,k) pl /\ ~(M = 0) /\
     (!t. th t IN ring_carrier k) /\
     ia_modular_level ro M sp k pl th
     ==> ml_h1_eigen M (group_carrier(unit_group(integer_mod_ring M)))
           k sp th`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [residue_map]) THEN
  REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `M:num`; `sp:num->bool`; `k:K ring`; `pl:R->K`;
    `th:num+int->K`] MLLIFT_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num+int->num)->R` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `M:num`; `sp:num->bool`; `k:K ring`; `pl:R->K`;
    `th:num+int->K`] MLLIFT_MODULAR_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->R` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `a:(num+int->num)->R`))) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* L4: FROM AN EIGENVECTOR OVER A FINITE FIELD k0 TO THE LOCALIZED MODULE.   *)
(* The localized module needs values of the system at ALL generators (also   *)
(* U_q for the primes q dividing M): stage 1 finds a simultaneous            *)
(* eigenvector of the U_q in the eigenspace over an algebraic closure of k0  *)
(* (MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_SUBMODULE); its eigenvalues lie  *)
(* in a finite layer, which fixes the exponent n. Stage 2 transports the     *)
(* eigenvector to an algebraic closure of k over the given j (ALGEBRAIC_     *)
(* CLOSURE_EXTEND_HOMOMORPHISM) and descends it to k (MLLIFT_EIGEN_DESCENT); *)
(* L2 lifts it to ro, and a lift of a simultaneous eigenvector is killed by  *)
(* no polynomial outside the kernel of th.                                   *)
(* ========================================================================= *)

let MLLIFT_GENS = prove
 (`!M (sp:num->bool).
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides M)
             ==> INL l IN cohcarrier_gens M sp) /\
        (!q. prime q /\ q divides M ==> INL q IN cohcarrier_gens M sp) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring M))
             ==> INR d IN cohcarrier_gens M sp)`,
  REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]);;

let MLLIFT_HECKE_T_HOMOMORPHISM = prove
 (`!(r:R ring) M (H:int->bool) l.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> module_homomorphism r
             (cohcarrier_h1 M H (ring_module r),
              cohcarrier_h1 M H (ring_module r))
             (cohcarrier_hecke_t M H l (ring_module r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_module] THEN
  MATCH_MP_TAC COHCARRIER_HECKE_T_HOMOMORPHISM THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE]);;

let MLLIFT_HECKE_T_COMM = prove
 (`!(r:R ring) M (H:int->bool) (sp:num->bool) l l' x.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        INL l IN cohcarrier_gens M sp /\ INL l' IN cohcarrier_gens M sp /\
        x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r)))
        ==> cohcarrier_hecke_t M H l (ring_module r)
              (cohcarrier_hecke_t M H l' (ring_module r) x) =
            cohcarrier_hecke_t M H l' (ring_module r)
              (cohcarrier_hecke_t M H l (ring_module r) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`INL l:num+int`; `INL l':num+int`; `x:int^2^2->R`] o
   CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY]);;

(* ------------------------------------------------------------------------- *)
(* The eigenspace of the T_l (l a prime outside sp not dividing M) for the   *)
(* values c l is a submodule of H^1.                                         *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_EIGENSPACE_SUBMODULE = prove
 (`!(r:R ring) M (H:int->bool) (sp:num->bool) (c:num->R).
        H subgroup_of unit_group(integer_mod_ring M) /\
        (!l. c l IN ring_carrier r)
        ==> submodule r (cohcarrier_h1 M H (ring_module r))
             {x | x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r))) /\
                  !l. prime l /\ ~(l IN sp) /\ ~(l divides M)
                      ==> cohcarrier_hecke_t M H l (ring_module r) x =
                          SND(cohcarrier_h1 M H (ring_module r)) (c l) x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module (r:R ring) (cohcarrier_h1 M H (ring_module r))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r))) /\
         !l. prime l /\ ~(l IN sp) /\ ~(l divides M)
             ==> cohcarrier_hecke_t M H l (ring_module r) x =
                 SND(cohcarrier_h1 M H (ring_module (r:R ring))) (c l) x} =
    INTERS
     (group_carrier(FST(cohcarrier_h1 M H (ring_module r))) INSERT
      {{x | x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r))) /\
            cohcarrier_hecke_t M H l (ring_module r) x =
            SND(cohcarrier_h1 M H (ring_module r)) (c l) x} |
       l | prime l /\ ~(l IN sp) /\ ~(l divides M)})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTERS; FORALL_IN_INSERT; FORALL_IN_GSPEC;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBMODULE_INTERS THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:R ring`; `FST(cohcarrier_h1 M H (ring_module (r:R ring)))`;
      `SND(cohcarrier_h1 M H (ring_module (r:R ring)))`]
     SUBMODULE_CARRIER) THEN
    ASM_REWRITE_TAC[PAIR];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBMODULE_EQUALIZER THEN
    EXISTS_TAC `cohcarrier_h1 M H (ring_module (r:R ring))` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLLIFT_HECKE_T_HOMOMORPHISM THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN ASM_REWRITE_TAC[]]]);;

let MLLIFT_EIGENSPACE_STABLE = prove
 (`!(r:R ring) M (H:int->bool) (sp:num->bool) (c:num->R) q x.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        (!l. c l IN ring_carrier r) /\ prime q /\ q divides M /\
        x IN {x | x IN group_carrier
                        (FST(cohcarrier_h1 M H (ring_module r))) /\
                  !l. prime l /\ ~(l IN sp) /\ ~(l divides M)
                      ==> cohcarrier_hecke_t M H l (ring_module r) x =
                          SND(cohcarrier_h1 M H (ring_module r)) (c l) x}
        ==> cohcarrier_hecke_t M H q (ring_module r) x IN
            {x | x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r))) /\
                 !l. prime l /\ ~(l IN sp) /\ ~(l divides M)
                     ==> cohcarrier_hecke_t M H l (ring_module r) x =
                         SND(cohcarrier_h1 M H (ring_module r)) (c l) x}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `q:num`]
    MLLIFT_HECKE_T_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `sp:num->bool`; `l:num`; `q:num`;
    `x:int^2^2->R`] MLLIFT_HECKE_T_COMM) THEN
  ASM_SIMP_TAC[MLLIFT_GENS] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Stage 1: over an algebraically closed field, the eigenspace of the T_l    *)
(* holds a simultaneous eigenvector of the U_q, q a prime dividing M.        *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_COMMON_EIGENVECTOR = prove
 (`!M (sp:num->bool) (kc:Q ring) (c:num->Q) x0.
        ~(M = 0) /\ algebraically_closed_field kc /\
        (!l. c l IN ring_carrier kc) /\
        x0 IN group_carrier
               (FST(cohcarrier_h1 M
                     (group_carrier(unit_group(integer_mod_ring M)))
                     (ring_module kc))) /\
        ~(x0 = group_id
                (FST(cohcarrier_h1 M
                      (group_carrier(unit_group(integer_mod_ring M)))
                      (ring_module kc)))) /\
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides M)
             ==> cohcarrier_hecke_t M
                   (group_carrier(unit_group(integer_mod_ring M))) l
                   (ring_module kc) x0 =
                 SND(cohcarrier_h1 M
                      (group_carrier(unit_group(integer_mod_ring M)))
                      (ring_module kc)) (c l) x0)
        ==> ?v be.
              v IN group_carrier
                    (FST(cohcarrier_h1 M
                          (group_carrier(unit_group(integer_mod_ring M)))
                          (ring_module kc))) /\
              ~(v = group_id
                     (FST(cohcarrier_h1 M
                           (group_carrier(unit_group(integer_mod_ring M)))
                           (ring_module kc)))) /\
              (!l. prime l /\ ~(l IN sp) /\ ~(l divides M)
                   ==> cohcarrier_hecke_t M
                         (group_carrier(unit_group(integer_mod_ring M))) l
                         (ring_module kc) v =
                       SND(cohcarrier_h1 M
                            (group_carrier(unit_group(integer_mod_ring M)))
                            (ring_module kc)) (c l) v) /\
              (!q. prime q /\ q divides M
                   ==> be q IN ring_carrier kc /\
                       cohcarrier_hecke_t M
                         (group_carrier(unit_group(integer_mod_ring M))) q
                         (ring_module kc) v =
                       SND(cohcarrier_h1 M
                            (group_carrier(unit_group(integer_mod_ring M)))
                            (ring_module kc)) (be q) v)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`kc:Q ring`; `cohcarrier_h1 M tp (ring_module (kc:Q ring))`;
    `{cohcarrier_hecke_t M tp q (ring_module (kc:Q ring)) |
      q | prime q /\ q divides M}`;
    `{x | x IN group_carrier(FST(cohcarrier_h1 M tp
                                  (ring_module (kc:Q ring)))) /\
          !l. prime l /\ ~(l IN sp) /\ ~(l divides M)
              ==> cohcarrier_hecke_t M tp l (ring_module kc) x =
                  SND(cohcarrier_h1 M tp (ring_module kc))
                   ((c:num->Q) l) x}`]
   MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_SUBMODULE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE];
      MP_TAC(ISPECL [`kc:Q ring`; `M:num`]
        PERIOD_MODULE_FINITE_ADD_MONOID_HOM_GAMMA0_COMPLEX) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLLIFT_EIGENSPACE_SUBMODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(SET_RULE
       `!x:D. x IN s /\ ~(x = a) ==> ~(s = {a})`) THEN
      EXISTS_TAC `x0:int^2^2->Q` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `q:num` THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MLLIFT_HECKE_T_HOMOMORPHISM THEN
        ASM_SIMP_TAC[PRIME_IMP_NZ];
        X_GEN_TAC `x:int^2^2->Q` THEN DISCH_TAC THEN
        MATCH_MP_TAC MLLIFT_EIGENSPACE_STABLE THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MLLIFT_HECKE_T_COMM THEN EXISTS_TAC `sp:num->bool` THEN
      ASM_SIMP_TAC[MLLIFT_GENS]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE
   [FORALL_IN_GSPEC; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:int^2^2->Q` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `be:num->Q`)))) THEN
  MAP_EVERY EXISTS_TAC [`v:int^2^2->Q`; `be:num->Q`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Stage 1 for a finite field k0 of characteristic p: an algebraic closure   *)
(* kc of k0, a simultaneous eigenvector v of the T_l and the U_q over kc,    *)
(* and an exponent n <> 0 such that the eigenvalues be q of the U_q lie in   *)
(* the subfield with p EXP n elements.                                       *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_STAGE1 = prove
 (`!M p (sp:num->bool) (k0:L ring) (th0:num+int->L).
     ~(M = 0) /\ prime p /\ field k0 /\ FINITE(ring_carrier k0) /\
     ring_char k0 = p /\ (!t. th0 t IN ring_carrier k0) /\
     ml_h1_eigen M (group_carrier(unit_group(integer_mod_ring M)))
       k0 sp th0
     ==> ?n (kc:(L#num)ring) (j0:L->L#num) v be.
           ~(n = 0) /\ algebraic_closure (k0,kc) j0 /\
           v IN group_carrier
                 (FST(cohcarrier_h1 M
                       (group_carrier(unit_group(integer_mod_ring M)))
                       (ring_module kc))) /\
           ~(v = group_id
                  (FST(cohcarrier_h1 M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        (ring_module kc)))) /\
           (!l. prime l /\ ~(l IN sp) /\ ~(l divides M)
                ==> cohcarrier_hecke_t M
                      (group_carrier(unit_group(integer_mod_ring M))) l
                      (ring_module kc) v =
                    SND(cohcarrier_h1 M
                         (group_carrier(unit_group(integer_mod_ring M)))
                         (ring_module kc)) (j0(th0(INL l))) v) /\
           (!q. prime q /\ q divides M
                ==> be q IN ring_carrier kc /\
                    ring_pow kc (be q) (p EXP n) = be q /\
                    cohcarrier_hecke_t M
                      (group_carrier(unit_group(integer_mod_ring M))) q
                      (ring_module kc) v =
                    SND(cohcarrier_h1 M
                         (group_carrier(unit_group(integer_mod_ring M)))
                         (ring_module kc)) (be q) v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k0:L ring` EXISTS_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`kc:(L#num)ring`; `j0:L->L#num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (k0:L ring,kc:(L#num)ring) j0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension;
                  ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. (j0:L->L#num) ((th0:num+int->L) t) IN ring_carrier kc`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `k0:L ring`; `kc:(L#num)ring`; `j0:L->L#num`; `sp:num->bool`;
    `th0:num+int->L`] ML_H1_EIGEN_FIELD_EXT) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  REWRITE_TAC[ml_h1_eigen; o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:int^2^2->L#num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`M:num`; `sp:num->bool`; `kc:(L#num)ring`;
    `\l. (j0:L->L#num) ((th0:num+int->L) (INL l))`;
    `x1:int^2^2->L#num`]
   MLLIFT_COMMON_EIGENVECTOR) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:int^2^2->L#num`
   (X_CHOOSE_THEN `be:num->L#num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`j0:L->L#num`; `k0:L ring`; `kc:(L#num)ring`;
    `IMAGE (be:num->L#num) {q | prime q /\ q divides M}`]
   FINITE_FIELD_LAYERS_COVER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{q | q divides M}` THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k0:L ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`(f:num) * nn`; `kc:(L#num)ring`; `j0:L->L#num`; `v:int^2^2->L#num`;
    `be:num->L#num`] THEN
  ASM_REWRITE_TAC[MULT_EQ_0; GSYM EXP_EXP] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Stage 2: the data of stage 1 give, for every finite field k with          *)
(* p EXP (n * e) elements and every homomorphism j : k0 -> k, a              *)
(* simultaneous eigenvector over k with the values j(th0(T_l)) at the T_l    *)
(* and values b q in k at the U_q.                                           *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_STAGE2 = prove
 (`!M p (sp:num->bool) (k0:L ring) (th0:num+int->L) n (kc:(L#num)ring)
    (j0:L->L#num) v be (k:K ring) (j:L->K) e.
     ~(M = 0) /\ (!t. th0 t IN ring_carrier k0) /\
     algebraic_closure (k0,kc) j0 /\
     v IN group_carrier
           (FST(cohcarrier_h1 M
                 (group_carrier(unit_group(integer_mod_ring M)))
                 (ring_module kc))) /\
     ~(v = group_id
            (FST(cohcarrier_h1 M
                  (group_carrier(unit_group(integer_mod_ring M)))
                  (ring_module kc)))) /\
     (!l. prime l /\ ~(l IN sp) /\ ~(l divides M)
          ==> cohcarrier_hecke_t M
                (group_carrier(unit_group(integer_mod_ring M))) l
                (ring_module kc) v =
              SND(cohcarrier_h1 M
                   (group_carrier(unit_group(integer_mod_ring M)))
                   (ring_module kc)) (j0(th0(INL l))) v) /\
     (!q. prime q /\ q divides M
          ==> be q IN ring_carrier kc /\
              ring_pow kc (be q) (p EXP n) = be q /\
              cohcarrier_hecke_t M
                (group_carrier(unit_group(integer_mod_ring M))) q
                (ring_module kc) v =
              SND(cohcarrier_h1 M
                   (group_carrier(unit_group(integer_mod_ring M)))
                   (ring_module kc)) (be q) v) /\
     field k /\ FINITE(ring_carrier k) /\ ring_homomorphism (k0,k) j /\
     CARD(ring_carrier k) = p EXP (n * e)
     ==> ?x b.
           x IN group_carrier
                 (FST(cohcarrier_h1 M
                       (group_carrier(unit_group(integer_mod_ring M)))
                       (ring_module k))) /\
           ~(x = group_id
                  (FST(cohcarrier_h1 M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        (ring_module k)))) /\
           (!l. prime l /\ ~(l IN sp) /\ ~(l divides M)
                ==> cohcarrier_hecke_t M
                      (group_carrier(unit_group(integer_mod_ring M))) l
                      (ring_module k) x =
                    SND(cohcarrier_h1 M
                         (group_carrier(unit_group(integer_mod_ring M)))
                         (ring_module k)) (j(th0(INL l))) x) /\
           (!q. prime q /\ q divides M
                ==> b q IN ring_carrier k /\
                    cohcarrier_hecke_t M
                      (group_carrier(unit_group(integer_mod_ring M))) q
                      (ring_module k) x =
                    SND(cohcarrier_h1 M
                         (group_carrier(unit_group(integer_mod_ring M)))
                         (ring_module k)) (b q) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "VL") (CONJUNCTS_THEN2 (LABEL_TAC "VQ")
     STRIP_ASSUME_TAC))))))) THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:K ring` EXISTS_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; algebraic_closure] THEN
  MAP_EVERY X_GEN_TAC [`kd:(K#num)ring`; `j1:K->K#num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,kd:(K#num)ring) j1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension;
                  ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:L ring`; `kc:(L#num)ring`; `kd:(K#num)ring`; `j0:L->L#num`;
    `(j1:K->K#num) o (j:L->K)`] ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:K ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:L#num->K#num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "PSJ"))) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ring_additive_group (kc:(L#num)ring),
      ring_additive_group (kd:(K#num)ring)) (ps:L#num->K#num)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a1 a2. a1 IN ring_carrier (kc:(L#num)ring) /\ a2 IN ring_carrier kc /\
            (ps:L#num->K#num) a1 = ps a2
            ==> a1 = a2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kc:(L#num)ring`; `kd:(K#num)ring`; `ps:L#num->K#num`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_coeff_map M tp (ps:L#num->K#num) v IN
    group_carrier(FST(cohcarrier_h1 M tp (ring_module (kd:(K#num)ring))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:L#num`,`:R`] MLLIFT_COEFF_MAP_IN_H1) THEN
    MAP_EVERY EXISTS_TAC
     [`kc:(L#num)ring`; `kd:(K#num)ring`; `ring_module (kc:(L#num)ring)`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(cohcarrier_coeff_map M tp (ps:L#num->K#num) v =
      group_id(FST(cohcarrier_h1 M tp (ring_module (kd:(K#num)ring)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:L#num`,`:R`] MLLIFT_COEFF_MAP_NONZERO) THEN
    MAP_EVERY EXISTS_TAC
     [`kc:(L#num)ring`; `ring_module (kc:(L#num)ring)`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l a. ~(l = 0) /\ a IN ring_carrier (kc:(L#num)ring) /\
          cohcarrier_hecke_t M tp l (ring_module kc) v =
          SND(cohcarrier_h1 M tp (ring_module kc)) a v
          ==> cohcarrier_hecke_t M tp l (ring_module (kd:(K#num)ring))
                (cohcarrier_coeff_map M tp (ps:L#num->K#num) v) =
              SND(cohcarrier_h1 M tp (ring_module kd)) (ps a)
                (cohcarrier_coeff_map M tp ps v)`
  (LABEL_TAC "ASC") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:L#num`,`:R`] MLLIFT_EIGEN_ASCENT) THEN
    MAP_EVERY EXISTS_TAC
     [`kc:(L#num)ring`; `kd:(K#num)ring`; `ring_module (kc:(L#num)ring)`;
      `a:L#num`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`kc:(L#num)ring`; `kd:(K#num)ring`; `ps:L#num->K#num`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ q divides M
        ==> ?a. a IN ring_carrier (k:K ring) /\
                (j1:K->K#num) a = ps ((be:num->L#num) q)`
  MP_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC MLLIFT_FINITE_FIELD_LAYER_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`kc:(L#num)ring`; `kd:(K#num)ring`; `p:num`; `n:num`; `e:num`] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `b:num->K` (LABEL_TAC "B") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  MP_TAC(ISPECL
   [`M:num`; `tp:int->bool`; `k:K ring`; `kd:(K#num)ring`; `j1:K->K#num`;
    `{l | prime l /\
          (~(l IN (sp:num->bool)) /\ ~(l divides M) \/ l divides M)}`;
    `\l. if l divides M then (b:num->K) l
         else (j:L->K) ((th0:num+int->L) (INL l))`;
    `cohcarrier_coeff_map M tp (ps:L#num->K#num) v`]
   MLLIFT_EIGEN_DESCENT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      X_GEN_TAC `l:num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_CASES_TAC `l divides M` THEN ASM_REWRITE_TAC[] THENL
       [REMOVE_THEN "B" (MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
        USE_THEN "ASC" MATCH_MP_TAC THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
        DISCH_TAC THEN
        REMOVE_THEN "PSJ" (MP_TAC o SPEC `(th0:num+int->L) (INL l)`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "ASC" MATCH_MP_TAC THEN ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                      ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension;
                      ring_monomorphism]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "XE")))) THEN
  MAP_EVERY EXISTS_TAC [`x:int^2^2->K`; `b:num->K`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  REMOVE_THEN "XE" (MP_TAC o SPEC `l:num`) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A class over ro whose reduction is a nonzero simultaneous eigenvector of  *)
(* ALL the generators with the values th is killed by no polynomial outside  *)
(* the kernel of th: the localized module is not zero.                       *)
(* ------------------------------------------------------------------------- *)

let MLLIFT_NONZERO_LOCALIZED = prove
 (`!(ro:R ring) M (sp:num->bool) (k:K ring) (pl:R->K) (th:num+int->K) y.
        ~(M = 0) /\ field k /\ ring_homomorphism (ro,k) pl /\
        (!t. th t IN ring_carrier k) /\
        y IN group_carrier
              (FST(cohcarrier_h1 M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module ro))) /\
        ~(cohcarrier_coeff_map M
            (group_carrier(unit_group(integer_mod_ring M))) pl y =
          group_id
           (FST(cohcarrier_h1 M
                 (group_carrier(unit_group(integer_mod_ring M)))
                 (ring_module k)))) /\
        (!t. t IN cohcarrier_gens M sp
             ==> cohcarrier_op_family M
                   (group_carrier(unit_group(integer_mod_ring M)))
                   (ring_module k) t
                   (cohcarrier_coeff_map M
                     (group_carrier(unit_group(integer_mod_ring M))) pl y) =
                 SND(cohcarrier_h1 M
                      (group_carrier(unit_group(integer_mod_ring M)))
                      (ring_module k)) (th t)
                   (cohcarrier_coeff_map M
                     (group_carrier(unit_group(integer_mod_ring M))) pl y))
        ==> ia_modular_level ro M sp k pl th`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `M:num`; `sp:num->bool`; `k:K ring`; `pl:R->K`;
    `th:num+int->K`] MLLIFT_MODULAR_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `y:int^2^2->R` THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:(num+int->num)->R` THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `M:num`; `tp:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(ring_module (ro:R ring)),FST(ring_module (k:K ring))) (pl:R->K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MODULE_FST_SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_coeff_map M tp (pl:R->K) y IN
    group_carrier(FST(cohcarrier_h1 M tp (ring_module (k:K ring))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLLIFT_COEFF_MAP_IN_H1 THEN
    MAP_EVERY EXISTS_TAC
     [`ro:R ring`; `k:K ring`; `ring_module (ro:R ring)`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `pl:R->K`; `M:num`; `tp:int->bool`;
    `sp:num->bool`; `p:(num+int->num)->R`; `y:int^2^2->R`]
   MLLIFT_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`M:num`; `tp:int->bool`; `ring_module (ro:R ring)`;
    `ring_module (k:K ring)`; `pl:R->K`] MLLIFT_COEFF_MAP_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `FST(cohcarrier_h1 M tp (ring_module (k:K ring)))`;
    `SND(cohcarrier_h1 M tp (ring_module (k:K ring)))`;
    `cohcarrier_gens M (sp:num->bool)`;
    `cohcarrier_op_family M tp (ring_module (k:K ring))`;
    `th:num+int->K`; `cohcarrier_coeff_map M tp (pl:R->K) y`]
   MLLIFT_HECKEDATA_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(pl:R->K) o (p:(num+int->num)->R)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `ro:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `k:K ring`; `pl:R->K`; `I:K->K`;
    `th:num+int->K`; `p:(num+int->num)->R`]
   POLY_EXTEND_COMPOSE_COEFFS) THEN
  ASM_REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I; I_O_ID] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `FST(cohcarrier_h1 M tp (ring_module (k:K ring)))`;
    `SND(cohcarrier_h1 M tp (ring_module (k:K ring)))`;
    `poly_extend (ro:R ring,k:K ring) pl (th:num+int->K) p`;
    `cohcarrier_coeff_map M tp (pl:R->K) y`]
   FIELD_MODULE_SMUL_EQ_ID) THEN
  ASM_REWRITE_TAC[POLY_EXTEND]);;

(* ------------------------------------------------------------------------- *)
(* L4: a non-Eisenstein system over a finite field k0 of characteristic p    *)
(* that occurs in H^1(Gamma_0(M), k0) extends, over every discrete           *)
(* valuation ring whose residue field k has p EXP (n * e) elements and       *)
(* receives k0, to a system th on all generators (some values at the U_q, 1  *)
(* at the diamonds) with nonzero localized module.                           *)
(* ------------------------------------------------------------------------- *)

let ML_AUT_LIFT_ML = prove
 (`!M p (sp:num->bool) (k0:L ring) (th0:num+int->L).
     ~(M = 0) /\ prime p /\ field k0 /\ FINITE(ring_carrier k0) /\
     ring_char k0 = p /\ (!t. th0 t IN ring_carrier k0) /\
     ml_non_eisenstein k0 sp th0 /\
     ml_h1_eigen M (group_carrier(unit_group(integer_mod_ring M)))
       k0 sp th0
     ==> ?n. ~(n = 0) /\
             !(ro:R ring) (k:K ring) (pl:R->K) (j:L->K).
                DVR ro /\ residue_map (ro,k) pl /\ FINITE(ring_carrier k) /\
                ring_homomorphism (k0,k) j /\
                (?e. CARD(ring_carrier k) = p EXP (n * e))
                ==> ?th:num+int->K.
                      (!t. th t IN ring_carrier k) /\
                      (!l. prime l /\ ~(l IN sp) /\ ~(l divides M)
                           ==> th(INL l) = j(th0(INL l))) /\
                      (!d. th(INR d) = ring_1 k) /\
                      ia_modular_level ro M sp k pl th`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `M:num` o
    GEN_REWRITE_RULE I [ml_non_eisenstein]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`l0:num`; `M:num`] MLLIFT_NOT_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `p:num`; `sp:num->bool`; `k0:L ring`; `th0:num+int->L`]
   MLLIFT_STAGE1) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `kc:(L#num)ring`; `j0:L->L#num`; `v:int^2^2->L#num`;
    `be:num->L#num`] THEN
  STRIP_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`ro:R ring`; `k:K ring`; `pl:R->K`; `j:L->K`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_TAC `e:num`))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [residue_map]) THEN
  REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `p:num`; `sp:num->bool`; `k0:L ring`; `th0:num+int->L`;
    `n:num`; `kc:(L#num)ring`; `j0:L->L#num`; `v:int^2^2->L#num`;
    `be:num->L#num`; `k:K ring`; `j:L->K`; `e:num`] MLLIFT_STAGE2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2->K`
   (X_CHOOSE_THEN `b:num->K` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(!l:num. ?l':num. (INL l:num+int) = INL l') /\
    (!d:int. ~(?l:num. (INR d:num+int) = INL l))`
  STRIP_ASSUME_TAC THENL
   [MESON_TAC[distinctness "sum"]; ALL_TAC] THEN
  ABBREV_TAC
   `th = \t:num+int.
           if ?l:num. t = INL l
           then (if prime (OUTL t) /\ (OUTL t) divides M
                 then (b:num->K) (OUTL t) else (j:L->K) (th0 t))
           else ring_1 k` THEN
  SUBGOAL_THEN
   `(!l. (th:num+int->K) (INL l) =
         if prime l /\ l divides M then b l
         else (j:L->K) ((th0:num+int->L) (INL l))) /\
    (!d. th (INR d) = ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN ASM_REWRITE_TAC[OUTL]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. (th:num+int->K) t IN ring_carrier k` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_SUM_THM] THEN ASM_REWRITE_TAC[RING_1] THEN
    X_GEN_TAC `l:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `th:num+int->K` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`M:num`; `l0:num`; `ro:R ring`; `k:K ring`; `pl:R->K`; `x:int^2^2->K`;
    `(j:L->K) ((th0:num+int->L) (INL l0))`] ML_AUT_LIFT) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_TAC THEN
      UNDISCH_TAC
       `~((th0:num+int->L) (INL l0) = ring_of_num k0 (l0 + 1))` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k0:L ring`; `k:K ring`; `j:L->K`]
        FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; ring_monomorphism] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->R` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MLLIFT_NONZERO_LOCALIZED THEN
  EXISTS_TAC `y:int^2^2->R` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
  X_GEN_TAC `t:num+int` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:K ring`; `M:num`; `FST(ring_module (k:K ring))`;
      `SND(ring_module (k:K ring))`; `d:int`; `x:int^2^2->K`]
     COHCARRIER_DIAMOND_TOP) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`k:K ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
      `ring_module (k:K ring)`] MODULE_COHCARRIER_H1) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL_GEN) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := ml_aut_lift_saved_interface;;
type_invention_error := ml_aut_lift_saved_tie;;
