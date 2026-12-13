(* ========================================================================= *)
(* Kahler differentials (Matsumura, sections 25-26; Eisenbud, chapter 16).   *)
(* For an r-algebra h: r -> s and an s-module M, derivation (r,s) h M D says *)
(* that D: s -> M is additive, satisfies the Leibniz rule                    *)
(* D(x y) = x Dy + y Dx and kills the image of r. The module of              *)
(* differentials Omega_{s/r} is kahler_module (r,s) h, the free s-module on  *)
(* the elements of s modulo the derivation relations, with the universal     *)
(* derivation kahler_d (r,s) h. Every r-derivation D factors uniquely        *)
(* through it, as kahler_lift (r,s) h M D, so                                *)
(* Der_r(s,M) = Hom_s(Omega_{s/r},M).                                        *)
(*                                                                           *)
(* Derivations into M are the sections of the trivial extension s * M        *)
(* (trivial_extension_ring). So the derivations of a polynomial ring take    *)
(* any values on the variables, and those of a localization S^-1 s extend    *)
(* uniquely from s; Omega is free on the dX_v for r[X_s], for its            *)
(* localizations and for its fraction ring (for a field k, the rational      *)
(* function field k(X_s)). The partial derivatives poly_partial r s v of     *)
(* polynomials give the coordinates of dp in the basis dX_v, and for         *)
(* t = r[X_s]/j, Omega_{t/r} is the free t-module on the dX_v modulo the     *)
(* reduced gradients of the p IN j (the Jacobian presentation). Omega        *)
(* commutes with localization, S^-1 Omega_{s/r} = Omega_{S^-1 s/r}, and      *)
(* with base change, Omega_{s (x)_r r'/r'} = (s (x)_r r') (x)_s Omega_{s/r}. *)
(* It depends on the base only through its image, is carried along ring      *)
(* isomorphisms, and is spanned by the dx for x in a set of algebra          *)
(* generators, so it is a finitely generated module for a finite-type        *)
(* algebra. For a purely transcendental field extension l = k(s), s          *)
(* algebraically independent, Omega_{l/k} is free on the dx, x IN s; by the  *)
(* chain rule D(p(x)) = p'(x) Dx, Omega_{l/k} = 0 for a separable algebraic  *)
(* extension (separable_extension, from Library/fieldtheory.ml). The         *)
(* first and second fundamental exact sequences (Matsumura 25.1, 25.2) are   *)
(* proved in span form and in tensor form: for r -> s -> t,                  *)
(* t (x)_s Omega_{s/r} -> Omega_{t/r} -> Omega_{t/s} -> 0 is exact, the      *)
(* kernel of the second map being spanned by the d(g y); for t = s/j,        *)
(* t (x)_s Omega_{s/r} -> Omega_{t/r} is onto with kernel spanned by the     *)
(* 1 (x) dx, x IN j (the image of j/j^2), and Omega_{s/r} -> Omega_{t/r} is  *)
(* onto with kernel spanned by j Omega_{s/r} and the dx, x IN j.             *)
(* ========================================================================= *)

needs "Algebra/algebras.ml";;
needs "Library/fieldtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Derivations. For an r-algebra h: r -> s and an s-module M, an             *)
(* r-derivation D: s -> M is additive, satisfies the Leibniz rule            *)
(* D(x y) = x Dy + y Dx, and kills the image of r (Matsumura, section 25).   *)
(* ------------------------------------------------------------------------- *)

let derivation = new_definition
 `derivation (r:A ring,s:B ring) (h:A->B) (M:C group#(B->C->C)) (D:B->C) <=>
        (!x. x IN ring_carrier s ==> D x IN group_carrier(FST M)) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> D(ring_add s x y) = group_mul (FST M) (D x) (D y)) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> D(ring_mul s x y) =
                   group_mul (FST M) (SND M x (D y)) (SND M y (D x))) /\
        (!a. a IN ring_carrier r ==> D(h a) = group_id(FST M))`;;

let DERIVATION_IN_CARRIER = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !x. x IN ring_carrier s ==> D x IN group_carrier(FST M)`,
  SIMP_TAC[derivation]);;

let DERIVATION_ADD = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !x y. x IN ring_carrier s /\ y IN ring_carrier s
                  ==> D(ring_add s x y) = group_mul (FST M) (D x) (D y)`,
  SIMP_TAC[derivation]);;

let DERIVATION_MUL = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !x y. x IN ring_carrier s /\ y IN ring_carrier s
                  ==> D(ring_mul s x y) =
                      group_mul (FST M) (SND M x (D y)) (SND M y (D x))`,
  SIMP_TAC[derivation]);;

let DERIVATION_ALGEBRA_MAP = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !a. a IN ring_carrier r ==> D(h a) = group_id(FST M)`,
  SIMP_TAC[derivation]);;

let DERIVATION_IMP_GROUP_HOMOMORPHISM = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> group_homomorphism (ring_additive_group s,FST M) D`,
  SIMP_TAC[derivation; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
           FORALL_IN_IMAGE]);;

let DERIVATION_0 = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D ==> D(ring_0 s) = group_id(FST M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
    MATCH_MP DERIVATION_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP]);;

let DERIVATION_NEG = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !x. x IN ring_carrier s
                ==> D(ring_neg s x) = group_inv (FST M) (D x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV o
    MATCH_MP DERIVATION_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP]);;

let DERIVATION_SUB = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !x y. x IN ring_carrier s /\ y IN ring_carrier s
                  ==> D(ring_sub s x y) = group_div (FST M) (D x) (D y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ring_sub; group_div] THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP DERIVATION_ADD th; MATCH_MP DERIVATION_NEG th;
             RING_NEG]));;

(* ------------------------------------------------------------------------- *)
(* DEEP_ASM_SIMP_TAC with the basic module laws instantiated to each module  *)
(* assumption, as in MODULE_ASM_SIMP_TAC, and the derivation laws to each    *)
(* derivation assumption (GEN_MODULE_DEEP_ASM_SIMP_TAC of modules.ml).       *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_ASM_SIMP_TAC =
  GEN_MODULE_DEEP_ASM_SIMP_TAC
   [DERIVATION_IN_CARRIER; DERIVATION_ADD; DERIVATION_MUL;
    DERIVATION_ALGEBRA_MAP; DERIVATION_0; DERIVATION_NEG; DERIVATION_SUB];;

let DERIVATION_1 = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        module s M /\ derivation (r,s) h M D
        ==> D(ring_1 s) = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`; `D:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ring_1 s:B`; `ring_1 s:B`] o
    MATCH_MP DERIVATION_MUL) THEN
  REWRITE_TAC[RING_1; FST; SND] THEN
  SUBGOAL_THEN `ring_mul s (ring_1 s) (ring_1 s) = ring_1(s:B ring)`
  SUBST1_TAC THENL [SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(D:B->C)(ring_1 s) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `ring_1 s:B` o
                MATCH_MP DERIVATION_IN_CARRIER) THEN
    REWRITE_TAC[RING_1; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->C->C) (ring_1 s) (D(ring_1 s)) = D(ring_1 s)`
  SUBST1_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[GROUP_MUL_LCANCEL; GROUP_MUL_RID; GROUP_ID]);;

let DERIVATION_ALGEBRA_SMUL = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D a x.
        ring_homomorphism(r,s) h /\ module s M /\ derivation (r,s) h M D /\
        a IN ring_carrier r /\ x IN ring_carrier s
        ==> D(ring_mul s (h a) x) = SND M (h a) (D x)`,
  REWRITE_TAC[FORALL_PAIR_THM; derivation; FST; SND] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    MODULE_ASM_SIMP_TAC[GROUP_MUL_RID]]);;

let DERIVATION_EQ = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D D'.
        derivation (r,s) h M D /\ (!x. x IN ring_carrier s ==> D' x = D x) /\
        IMAGE h (ring_carrier r) SUBSET ring_carrier s
        ==> derivation (r,s) h M D'`,
  REWRITE_TAC[derivation; SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL]);;

let DERIVATION_COMPOSE = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) (N:D group#(B->D->D)) D f.
        module s M /\ derivation (r,s) h M D /\ module_homomorphism s (M,N) f
        ==> derivation (r,s) h N (f o D)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`;
    `H:D group`; `g:B->D->D`; `D:B->C`; `f:C->D`] THEN
  REWRITE_TAC[derivation; FST; SND; o_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MODULE_ASM_SIMP_TAC[]);;

let DERIVATION_MODULE_HOMOMORPHISM_COMPOSE = prove
 (`!r s t (h:A->B) (rho:B->C) (M:D group#(C->D->D)) (N:E group#(C->E->E))
    D f.
        ring_homomorphism(s,t) rho /\ module t M /\
        derivation (r,s) h (FST M,\a. SND M (rho a)) D /\
        module_homomorphism t (M,N) f
        ==> derivation (r,s) h (FST N,\a. SND N (rho a)) (f o D)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `rho:B->C`;
    `G:D group`; `g:C->D->D`; `H:E group`; `k:C->E->E`; `D:B->D`;
    `f:D->E`] THEN
  REWRITE_TAC[derivation; module_homomorphism; group_homomorphism; o_THM;
              FST; SND; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN ring_carrier s ==> (rho:B->C) x IN ring_carrier t`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!a x. a IN ring_carrier t /\ x IN group_carrier G
                      ==> (g:C->D->D) a x IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Derivations of s into itself, that is with M = ring_module s. Their       *)
(* iterates are additive and commute with the integers, D(x^(n+1)) = (n+1)   *)
(* x^n D(x), the iterate D^n of x^(m+n) b is a multiple of x^m, and D^n(x^n  *)
(* b) = n! D(x)^n b + x c (DERIVATION_ITER_POW_LEADING). On a finite         *)
(* product, D(prod_t f t) is the sum over t of D(f t) times the product of   *)
(* the f t' for t' <> t (DERIVATION_RING_PRODUCT), in particular for         *)
(* products of powers (DERIVATION_RING_PRODUCT_POW), and D(sum_i h(c_i) y_i) *)
(* = sum_i h(c_i) D(y_i) (DERIVATION_RING_SUM_SMUL).                         *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_RING_MODULE = prove
 (`!k s (h:A->B) D.
        derivation (k,s) h (ring_module s) D <=>
        (!x. x IN ring_carrier s ==> D x IN ring_carrier s) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> D(ring_add s x y) = ring_add s (D x) (D y)) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> D(ring_mul s x y) =
                   ring_add s (ring_mul s x (D y)) (ring_mul s y (D x))) /\
        (!a. a IN ring_carrier k ==> D(h a) = ring_0 s)`,
  REWRITE_TAC[derivation; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]);;

let DERIVATION_RING_MODULE_ITER = prove
 (`!k s (h:A->B) D.
        ring_homomorphism(k,s) h /\ derivation (k,s) h (ring_module s) D
        ==> !n. (!x. x IN ring_carrier s ==> ITER n D x IN ring_carrier s) /\
                (!x y. x IN ring_carrier s /\ y IN ring_carrier s
                       ==> ITER n D (ring_add s x y) =
                           ring_add s (ITER n D x) (ITER n D y)) /\
                (!m x. x IN ring_carrier s
                       ==> ITER n D (ring_mul s (ring_of_num s m) x) =
                           ring_mul s (ring_of_num s m) (ITER n D x))`,
  REWRITE_TAC[DERIVATION_RING_MODULE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m x. x IN ring_carrier s
          ==> (D:B->B)(ring_mul s (ring_of_num s m) x) =
              ring_mul s (ring_of_num s m) (D x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(D:B->B)(ring_of_num s m) = ring_0 s` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `m:num` o
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      ASM_SIMP_TAC[RING_OF_NUM; RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL]];
    ALL_TAC] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ITER; RING_ADD; RING_MUL; RING_OF_NUM]);;

let DERIVATION_RING_MODULE_POW = prove
 (`!k s (h:A->B) D x n.
        ring_homomorphism(k,s) h /\ derivation (k,s) h (ring_module s) D /\
        x IN ring_carrier s
        ==> D(ring_pow s x (SUC n)) =
            ring_mul s (ring_of_num s (SUC n))
                       (ring_mul s (ring_pow s x n) (D x))`,
  REWRITE_TAC[DERIVATION_RING_MODULE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(D:B->B)(ring_1 s) = ring_0 s` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:B->B) x IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; ring_of_num] THEN ASM_SIMP_TAC[RING_1] THEN
    UNDISCH_TAC `(D:B->B) x IN ring_carrier s` THEN
    UNDISCH_TAC `(x:B) IN ring_carrier s` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ring_pow] THEN
  ASM_SIMP_TAC[RING_POW] THEN
  SUBGOAL_THEN
   `ring_of_num s (SUC(SUC n)):B = ring_add s
    (ring_of_num s (SUC n)) (ring_1 s)`
  SUBST1_TAC THENL [REWRITE_TAC[ring_of_num]; ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  SUBGOAL_THEN `ring_pow s (x:B) n IN ring_carrier s` MP_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num s (SUC n):B IN ring_carrier s` MP_TAC THENL
   [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  UNDISCH_TAC `(D:B->B) x IN ring_carrier s` THEN
  UNDISCH_TAC `(x:B) IN ring_carrier s` THEN
  SPEC_TAC(`ring_of_num s (SUC n):B`,`N:B`) THEN
  SPEC_TAC(`ring_pow s (x:B) n`,`X:B`) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC);;

let DERIVATION_RING_PRODUCT = prove
 (`!k s (h:A->B) D (f:K->B) tt.
        ring_homomorphism(k,s) h /\ derivation (k,s) h (ring_module s) D /\
        FINITE tt /\ (!t. t IN tt ==> f t IN ring_carrier s)
        ==> D(ring_product s tt f) =
            ring_sum s tt
             (\t. ring_mul s (ring_product s (tt DELETE t) f) (D(f t)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:B->B`)) THEN
  SPEC_TAC(`tt:K->bool`,`tt:K->bool`) THEN MATCH_MP_TAC
    FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES; NOT_IN_EMPTY] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `u:K->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES; RING_PRODUCT; RING_SUM;
               RING_MUL] THEN
  SUBGOAL_THEN `(a INSERT u) DELETE (a:K) = u` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum s u
     (\t. ring_mul s (ring_product s ((a INSERT u) DELETE t) f)
                     ((D:B->B)(f t))) =
    ring_mul s (f(a:K))
     (ring_sum s u (\t. ring_mul s (ring_product s (u DELETE t) f) (D(f t))))`
  SUBST1_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`s:B ring`;
      `\t. ring_mul s (ring_product s ((u:K->bool) DELETE t) (f:K->B))
                      ((D:B->B)(f t))`;
      `(f:K->B) a`; `u:K->bool`] RING_SUM_LMUL)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a INSERT u) DELETE (t:K) = a INSERT (u DELETE t)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_PRODUCT];
    MATCH_MP_TAC RING_ADD_SYM THEN
    ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; RING_SUM]]);;

let DERIVATION_RING_PRODUCT_POW = prove
 (`!k s (h:A->B) D (x:K->B) nu tt.
        ring_homomorphism(k,s) h /\ derivation (k,s) h (ring_module s) D /\
        FINITE tt /\ (!t. t IN tt ==> x t IN ring_carrier s)
        ==> D(ring_product s tt (\t. ring_pow s (x t) (nu t))) =
            ring_sum s tt
             (\t. ring_mul s (ring_of_num s (nu t))
                   (ring_mul s
                     (ring_product s tt
                       (\t'. ring_pow s (x t')
                        (if t' = t then nu t' - 1 else nu t')))
                     (D(x t))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:B->B`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`;
                 `\t. ring_pow s ((x:K->B) t) (nu t)`; `tt:K->bool`]
         DERIVATION_RING_PRODUCT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_product s (tt DELETE t) (\t'. ring_pow s ((x:K->B) t')
                                      (if t' = t then nu t' - 1 else nu t')) =
    ring_product s (tt DELETE t) (\t'. ring_pow s (x t') (nu t'))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`;
                 `\t'. ring_pow s ((x:K->B) t')
                         (if t' = t then nu t' - 1 else nu t')`;
                 `tt:K->bool`; `t:K`] RING_PRODUCT_DELETE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o REWRITE_RULE[]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = ring_product s (tt DELETE t)
              (\t'. ring_pow s ((x:K->B) t') (nu t'))` THEN
  SUBGOAL_THEN `(P:B) IN ring_carrier s` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  MP_TAC(SPEC `(nu:K->num) t` num_CASES) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[ring_pow; RING_OF_NUM_0] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL;
                 RING_POW] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUC_SUB1] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`;
                 `(x:K->B) t`; `n:num`]
         DERIVATION_RING_MODULE_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(D:B->B)(x(t:K)) IN ring_carrier s` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow s ((x:K->B) t) n IN ring_carrier s` MP_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `SUC n`] RING_OF_NUM) THEN
  UNDISCH_TAC `(P:B) IN ring_carrier s` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN
  SPEC_TAC(`ring_pow s ((x:K->B) t) n`,`y:B`) THEN
  SPEC_TAC(`(D:B->B)(x(t:K))`,`z:B`) THEN
  SPEC_TAC(`ring_of_num s (SUC n):B`,`c:B`) THEN
  RING_TAC);;

let DERIVATION_RING_SUM_SMUL = prove
 (`!k s (h:A->B) D (c:L->A) (y:L->B) E.
        ring_homomorphism(k,s) h /\ derivation (k,s) h (ring_module s) D /\
        FINITE E /\
        (!i. i IN E ==> c i IN ring_carrier k /\ y i IN ring_carrier s)
        ==> D(ring_sum s E (\i. ring_mul s (h(c i)) (y i))) =
            ring_sum s E (\i. ring_mul s (h(c i)) (D(y i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_0) THEN
  REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:B->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    check (fun th -> concl th = `ring_homomorphism(k:A ring,s:B ring) h`)) THEN
  SPEC_TAC(`E:L->bool`,`E:L->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_SUM; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUM; RING_MUL_RZERO; RING_ADD_RZERO]);;

let DERIVATION_ITER_POW_MUL = prove
 (`!k s (h:A->B) D x.
        ring_homomorphism(k,s) h /\ derivation (k,s) h (ring_module s) D /\
        x IN ring_carrier s
        ==> !n m b. b IN ring_carrier s
                    ==> ?c. c IN ring_carrier s /\
                            ITER n D (ring_mul s (ring_pow s x (m + n)) b) =
                            ring_mul s (ring_pow s x m) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`]
    DERIVATION_RING_MODULE_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`; `x:B`]
    DERIVATION_RING_MODULE_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [DERIVATION_RING_MODULE]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ITER; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `b:B`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(D:B->B) x IN ring_carrier s /\ (D:B->B) b IN ring_carrier s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B)(ring_mul s (ring_pow s x (m + SUC n)) b) =
    ring_mul s (ring_pow s x (m + n))
     (ring_add s (ring_mul s x (D b))
                 (ring_mul s (ring_of_num s (SUC(m + n)))
                  (ring_mul s b (D x))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_SIMP_TAC[RING_POW] THEN
    REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN `ring_pow s (x:B) (m + n) IN ring_carrier s` MP_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num s (SUC(m + n)):B IN ring_carrier s` MP_TAC THENL
     [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    UNDISCH_TAC `(D:B->B) b IN ring_carrier s` THEN
    UNDISCH_TAC `(D:B->B) x IN ring_carrier s` THEN
    UNDISCH_TAC `(b:B) IN ring_carrier s` THEN
    UNDISCH_TAC `(x:B) IN ring_carrier s` THEN
    SPEC_TAC(`ring_of_num s (SUC(m + n)):B`,`N:B`) THEN
    SPEC_TAC(`ring_pow s (x:B) (m + n)`,`X:B`) THEN
    SPEC_TAC(`(D:B->B) x`,`Dx:B`) THEN SPEC_TAC(`(D:B->B) b`,`Db:B`) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `ring_add s (ring_mul s x ((D:B->B) b))
               (ring_mul s (ring_of_num s (SUC(m + n)))
                (ring_mul s b (D x)))`]) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ITER_ALT]);;

let DERIVATION_ITER_POW_LEADING = prove
 (`!k s (h:A->B) D x.
        ring_homomorphism(k,s) h /\ derivation (k,s) h (ring_module s) D /\
        x IN ring_carrier s
        ==> !n b. b IN ring_carrier s
                  ==> ?c. c IN ring_carrier s /\
                          ITER n D (ring_mul s (ring_pow s x n) b) =
                          ring_add s
                           (ring_mul s (ring_of_num s (FACT n))
                                       (ring_mul s (ring_pow s (D x) n) b))
                           (ring_mul s x c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`]
    DERIVATION_RING_MODULE_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`; `x:B`]
    DERIVATION_ITER_POW_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`; `x:B`]
    DERIVATION_RING_MODULE_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [DERIVATION_RING_MODULE]) THEN
  SUBGOAL_THEN `(D:B->B) x IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ITER; ring_pow; FACT; RING_OF_NUM_1] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `ring_0 s:B` THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LID; RING_MUL_RZERO; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `b:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(D:B->B) b IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul s (ring_pow s x (1 + n)) ((D:B->B) b) IN ring_carrier s /\
    ring_mul s (ring_pow s x n) (ring_mul s ((D:B->B) x) b) IN
    ring_carrier s /\
    ring_mul s ((D:B->B) x) b IN ring_carrier s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B)(ring_mul s (ring_pow s x (SUC n)) b) =
    ring_add s (ring_mul s (ring_pow s x (1 + n)) (D b))
               (ring_mul s (ring_of_num s (SUC n))
                           (ring_mul s (ring_pow s x n) (ring_mul s (D x) b)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    REWRITE_TAC[ARITH_RULE `1 + n = SUC n`] THEN
    SUBGOAL_THEN `ring_pow s (x:B) (SUC n) IN ring_carrier s /\
                  ring_pow s (x:B) n IN ring_carrier s /\
                  ring_of_num s (SUC n):B IN ring_carrier s`
    MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
    UNDISCH_TAC `(D:B->B) b IN ring_carrier s` THEN
    UNDISCH_TAC `(D:B->B) x IN ring_carrier s` THEN
    UNDISCH_TAC `(b:B) IN ring_carrier s` THEN
    SPEC_TAC(`ring_of_num s (SUC n):B`,`N:B`) THEN
    SPEC_TAC(`ring_pow s (x:B) n`,`X:B`) THEN
    SPEC_TAC(`ring_pow s (x:B) (SUC n)`,`X1:B`) THEN
    SPEC_TAC(`(D:B->B) x`,`Dx:B`) THEN SPEC_TAC(`(D:B->B) b`,`Db:B`) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ITER_ALT] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul s ((D:B->B) x) b`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `1`; `(D:B->B) b`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c1:B` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_add s c1 (ring_mul s (ring_of_num s (SUC n)) c2):B` THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM; RING_POW_1] THEN
  REWRITE_TAC[FACT; RING_OF_NUM_MUL; ring_pow] THEN
  SUBGOAL_THEN `ring_pow s ((D:B->B) x) n IN ring_carrier s /\
                ring_of_num s (SUC n):B IN ring_carrier s /\
                ring_of_num s (FACT n):B IN ring_carrier s`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
  UNDISCH_TAC `(c1:B) IN ring_carrier s` THEN
  UNDISCH_TAC `(c2:B) IN ring_carrier s` THEN
  UNDISCH_TAC `(D:B->B) x IN ring_carrier s` THEN
  UNDISCH_TAC `(b:B) IN ring_carrier s` THEN
  UNDISCH_TAC `(x:B) IN ring_carrier s` THEN
  SPEC_TAC(`ring_of_num s (FACT n):B`,`Ff:B`) THEN
  SPEC_TAC(`ring_of_num s (SUC n):B`,`N:B`) THEN
  SPEC_TAC(`ring_pow s ((D:B->B) x) n`,`Y:B`) THEN
  SPEC_TAC(`(D:B->B) x`,`Dx:B`) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The derivation relations of a map u from s into an s-module M: the        *)
(* elements whose vanishing says that u is an r-derivation. Quotienting by   *)
(* their span makes u a derivation, and every homomorphism f such that       *)
(* f o u is a derivation kills that span.                                    *)
(* ------------------------------------------------------------------------- *)

let derivation_relations = new_definition
 `derivation_relations (r:A ring,s:B ring) (h:A->B) (M:C group#(B->C->C))
                       (u:B->C) =
        {group_div (FST M) (u(ring_add s x y)) (group_mul (FST M) (u x) (u y)) |
         x,y | x IN ring_carrier s /\ y IN ring_carrier s} UNION
        {group_div (FST M) (u(ring_mul s x y))
                   (group_mul (FST M) (SND M x (u y)) (SND M y (u x))) |
         x,y | x IN ring_carrier s /\ y IN ring_carrier s} UNION
        {u(h a) | a IN ring_carrier r}`;;

let DERIVATION_RELATIONS = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) u.
        module s M /\ (!x. x IN ring_carrier s ==> u x IN group_carrier(FST M))
        ==> (derivation (r,s) h M u <=>
             derivation_relations (r,s) h M u SUBSET {group_id(FST M)})`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[derivation; derivation_relations; UNION_SUBSET; FST; SND] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
  DERIVATION_ASM_SIMP_TAC[GROUP_DIV_EQ_ID; GROUP_MUL; RING_ADD; RING_MUL]);;

let DERIVATION_RELATIONS_SUBSET = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) u.
        module s M /\ IMAGE h (ring_carrier r) SUBSET ring_carrier s /\
        (!x. x IN ring_carrier s ==> u x IN group_carrier(FST M))
        ==> derivation_relations (r,s) h M u SUBSET group_carrier(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[derivation_relations; UNION_SUBSET; FST; SND] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  DERIVATION_ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; RING_ADD; RING_MUL]);;

let DERIVATION_RELATIONS_INC = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) u.
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> group_div (FST M) (u(ring_add s x y))
                             (group_mul (FST M) (u x) (u y)) IN
                   derivation_relations (r,s) h M u) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> group_div (FST M) (u(ring_mul s x y))
                    (group_mul (FST M) (SND M x (u y)) (SND M y (u x))) IN
                   derivation_relations (r,s) h M u) /\
        (!a. a IN ring_carrier r
             ==> u(h a) IN derivation_relations (r,s) h M u)`,
  REWRITE_TAC[derivation_relations; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]);;

let DERIVATION_QUOTIENT_RELATIONS = prove
 (`!r s (h:A->B) W (w:B->C->C) u.
        module s (W,w) /\ IMAGE h (ring_carrier r) SUBSET ring_carrier s /\
        (!x. x IN ring_carrier s ==> u x IN group_carrier W)
        ==> derivation (r,s) h
             (quotient_module (W,w)
               (module_span s (W,w) (derivation_relations (r,s) h (W,w) u)))
             (\x. right_coset W
                   (module_span s (W,w) (derivation_relations (r,s) h (W,w) u))
                   (u x))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `n = module_span s (W:C group,w:B->C->C)
         (derivation_relations (r,s) (h:A->B) (W,w) u)` THEN
  SUBGOAL_THEN `submodule s (W:C group,w:B->C->C) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN derivation_relations (r,s) (h:A->B) (W:C group,w:B->C->C) u
        ==> z IN n`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN EXPAND_TAC "n" THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(W:C group,w:B->C->C)`;
                   `u:B->C`] DERIVATION_RELATIONS_SUBSET) THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:C->bool) normal_subgroup_of W` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `W:C group`; `w:B->C->C`; `n:C->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[quotient_module; derivation; FST; SND] THEN
  ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(W:C group,w:B->C->C)`;
                 `u:B->C`] DERIVATION_RELATIONS_INC) THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  DERIVATION_ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; RIGHT_COSET_EQ; GROUP_MUL;
                      QUOTIENT_GROUP; RIGHT_COSET_EQ_SUBGROUP; RING_ADD;
                      RING_MUL]);;

let DERIVATION_QUOTIENT_DESCENT = prove
 (`!r s (h:A->B) j (M:C group#((B->bool)->C->C)) D.
        ring_homomorphism(r,s) h /\ ring_ideal s j /\
        derivation (r,s) h (FST M,\a. SND M (ring_coset s j a)) D /\
        (!x. x IN j ==> D x = group_id(FST M))
        ==> (!x. x IN ring_carrier s ==> D(@z. z IN ring_coset s j x) = D x) /\
            derivation (r,quotient_ring s j) (ring_coset s j o h) M
                       (\y. D(@z. z IN y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s ==> (D:B->C)(@z. z IN ring_coset s j x) = D x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `j:B->bool`; `x:B`] RING_COSET_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `z = @y:B. y IN ring_coset s j x` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`z:B`; `x:B`] o MATCH_MP DERIVATION_SUB) THEN
    ASM_REWRITE_TAC[FST] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
    REWRITE_TAC[FST] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_DIV_EQ_ID];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [derivation]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
  REWRITE_TAC[derivation; o_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC; IMP_CONJ;
               RIGHT_FORALL_IMP_THM; QUOTIENT_RING_ADD; QUOTIENT_RING_MUL;
               RING_ADD; RING_MUL] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]]);;

let DERIVATION_RELATIONS_KERNEL = prove
 (`!r s (h:A->B) W (w:B->C->C) P (g:B->D->D) u f.
        module s (W,w) /\ module s (P,g) /\
        (!x. x IN ring_carrier s ==> u x IN group_carrier W) /\
        module_homomorphism s ((W,w),(P,g)) f /\
        derivation (r,s) h (P,g) (\x. f(u x))
        ==> module_span s (W,w) (derivation_relations (r,s) h (W,w) u)
            SUBSET group_kernel (W,P) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  CONJ_TAC THENL [ASM_SMT_TAC[SUBMODULE_GROUP_KERNEL]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; derivation_relations; IN_UNION; IN_ELIM_THM;
              group_kernel; FST; SND] THEN
  X_GEN_TAC `z:C` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o REWRITE_RULE[FST; SND] o
    GEN_REWRITE_RULE I [derivation]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th) THEN
                       ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DERIVATION_ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; GROUP_DIV_REFL; RING_ADD;
                      RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The module of Kahler differentials Omega_{s/r} of an r-algebra h: r -> s: *)
(* the free s-module on the elements of s modulo the span of the derivation  *)
(* relations of the basis vectors, with the universal derivation             *)
(* kahler_d (r,s) h, which sends x to the coset of the basis vector e_x.     *)
(* ------------------------------------------------------------------------- *)

let kahler_relations = new_definition
 `kahler_relations (r:A ring,s:B ring) (h:A->B) =
        module_span s (free_module s (ring_carrier s))
         (derivation_relations (r,s) h (free_module s (ring_carrier s))
                               (free_module_basis s (ring_carrier s)))`;;

let kahler_module = new_definition
 `kahler_module (r:A ring,s:B ring) (h:A->B) =
        quotient_module (free_module s (ring_carrier s))
                        (kahler_relations (r,s) h)`;;

let kahler_d = new_definition
 `kahler_d (r:A ring,s:B ring) (h:A->B) (x:B) =
        right_coset (FST(free_module s (ring_carrier s)))
                    (kahler_relations (r,s) h)
                    (free_module_basis s (ring_carrier s) x)`;;

let SUBMODULE_KAHLER_RELATIONS = prove
 (`!r s (h:A->B).
        submodule s (free_module s (ring_carrier s))
                  (kahler_relations (r,s) h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kahler_relations] THEN
  MP_TAC(ISPECL [`s:B ring`; `free_module s (ring_carrier s:B->bool)`]
    SUBMODULE_MODULE_SPAN) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN SIMP_TAC[]);;

let MODULE_KAHLER_MODULE = prove
 (`!r s (h:A->B). module s (kahler_module (r,s) h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kahler_module] THEN
  MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
  REWRITE_TAC[MODULE_FREE_MODULE; SUBMODULE_KAHLER_RELATIONS]);;

let NORMAL_SUBGROUP_KAHLER_RELATIONS = prove
 (`!r s (h:A->B).
        kahler_relations (r,s) h normal_subgroup_of
        FST(free_module s (ring_carrier s))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `FST(free_module s (ring_carrier s:B->bool))`;
    `SND(free_module s (ring_carrier s:B->bool))`;
    `kahler_relations (r,s) (h:A->B)`] SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`s:B ring`; `FST(free_module s (ring_carrier s:B->bool))`;
    `SND(free_module s (ring_carrier s:B->bool))`]
   MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE; SUBMODULE_KAHLER_RELATIONS] THEN
  SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]);;

let CARRIER_KAHLER_MODULE = prove
 (`!r s (h:A->B).
        group_carrier(FST(kahler_module (r,s) h)) =
        IMAGE (right_coset (FST(free_module s (ring_carrier s)))
                           (kahler_relations (r,s) h))
              (group_carrier(FST(free_module s (ring_carrier s))))`,
  REWRITE_TAC[kahler_module; QUOTIENT_MODULE_ALT] THEN
  SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_KAHLER_RELATIONS; SIMPLE_IMAGE;
           ETA_AX]);;

let DERIVATION_KAHLER_D = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h
        ==> derivation (r,s) h (kahler_module (r,s) h) (kahler_d (r,s) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `FST(free_module s (ring_carrier s:B->bool))`;
                 `SND(free_module s (ring_carrier s:B->bool))`;
                 `free_module_basis s (ring_carrier s:B->bool)`]
    DERIVATION_QUOTIENT_RELATIONS) THEN
  REWRITE_TAC[PAIR; GSYM kahler_relations; GSYM kahler_module] THEN
  ANTS_TAC THENL
   [SIMP_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    ASM_SMT_TAC[ring_homomorphism];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; kahler_d]]);;

let MODULE_SPAN_KAHLER_D = prove
 (`!r s (h:A->B).
        module_span s (kahler_module (r,s) h)
         {kahler_d (r,s) h x | x | x IN ring_carrier s} =
        group_carrier(FST(kahler_module (r,s) h))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{kahler_d (r,s) (h:A->B) x | x | x IN ring_carrier s} =
    IMAGE (right_coset (FST(free_module s (ring_carrier s)))
                       (kahler_relations (r,s) h))
          (IMAGE (free_module_basis s (ring_carrier s)) (ring_carrier s))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; kahler_d];
    ALL_TAC] THEN
  REWRITE_TAC[CARRIER_KAHLER_MODULE] THEN REWRITE_TAC[kahler_module] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `FST(free_module s (ring_carrier s:B->bool))`;
    `SND(free_module s (ring_carrier s:B->bool))`;
    `kahler_relations (r,s) (h:A->B)`;
    `IMAGE (free_module_basis s (ring_carrier s:B->bool)) (ring_carrier s)`]
   MODULE_SPAN_QUOTIENT_MODULE) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE; SUBMODULE_KAHLER_RELATIONS] THEN
  SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
  REWRITE_TAC[MODULE_SPAN_FREE_MODULE_BASIS]);;

let MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) f f'.
        module s M /\
        module_homomorphism s (kahler_module (r,s) h,M) f /\
        module_homomorphism s (kahler_module (r,s) h,M) f' /\
        (!x. x IN ring_carrier s
             ==> f(kahler_d (r,s) h x) = f'(kahler_d (r,s) h x))
        ==> !z. z IN group_carrier(FST(kahler_module (r,s) h)) ==> f z = f' z`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `P:C group`; `g:B->C->C`;
    `f:((B->B)->bool)->C`; `f':((B->B)->bool)->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
    `SND(kahler_module (r,s) (h:A->B))`; `P:C group`; `g:B->C->C`;
    `f:((B->B)->bool)->C`; `f':((B->B)->bool)->C`;
    `{kahler_d (r,s) (h:A->B) x | x | x IN ring_carrier s}`]
   MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE; MODULE_SPAN_KAHLER_D] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The universal property: every r-derivation D: s -> M factors uniquely as  *)
(* f o kahler_d with f s-linear, and kahler_lift is that f. Conversely       *)
(* f o kahler_d is a derivation for every s-linear f, and kahler_lift        *)
(* recovers f on Omega: Der_r(s,M) = Hom_s(Omega_{s/r},M) (Matsumura 25).    *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_UNIVERSAL = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        ring_homomorphism(r,s) h /\ module s M /\ derivation (r,s) h M D
        ==> ?f. module_homomorphism s (kahler_module (r,s) h,M) f /\
                (!x. x IN ring_carrier s ==> f(kahler_d (r,s) h x) = D x) /\
                (!f'. module_homomorphism s (kahler_module (r,s) h,M) f' /\
                      (!x. x IN ring_carrier s
                           ==> f'(kahler_d (r,s) h x) = D x)
                      ==> !z. z IN group_carrier(FST(kahler_module (r,s) h))
                              ==> f' z = f z)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `P:C group`; `g:B->C->C`; `D:B->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `ring_carrier s:B->bool`; `P:C group`;
                 `g:B->C->C`; `D:B->C`] FREE_MODULE_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[FST] o
      MATCH_MP DERIVATION_IN_CARRIER);
    DISCH_THEN(X_CHOOSE_THEN `k:(B->B)->C` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`;
    `FST(free_module s (ring_carrier s:B->bool))`;
    `SND(free_module s (ring_carrier s:B->bool))`;
    `P:C group`; `g:B->C->C`; `free_module_basis s (ring_carrier s:B->bool)`;
    `k:(B->B)->C`] DERIVATION_RELATIONS_KERNEL) THEN
  REWRITE_TAC[PAIR; GSYM kahler_relations] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    MATCH_MP_TAC DERIVATION_EQ THEN EXISTS_TAC `D:B->C` THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[ring_homomorphism];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `FST(free_module s (ring_carrier s:B->bool))`;
    `SND(free_module s (ring_carrier s:B->bool))`;
    `kahler_relations (r,s) (h:A->B)`; `P:C group`; `g:B->C->C`;
    `k:(B->B)->C`] QUOTIENT_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE; SUBMODULE_KAHLER_RELATIONS;
                  GSYM kahler_module] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:((B->B)->bool)->C` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> f(kahler_d (r,s) (h:A->B) x) = (D:B->C) x`
  ASSUME_TAC THENL
   [REWRITE_TAC[kahler_d] THEN ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `f':((B->B)->bool)->C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(P:C group,g:B->C->C)`;
                 `f':((B->B)->bool)->C`; `f:((B->B)->bool)->C`]
    MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
  ASM_SIMP_TAC[]);;

let kahler_lift = new_definition
 `kahler_lift (r:A ring,s:B ring) (h:A->B) (M:C group#(B->C->C)) (D:B->C) =
        RESTRICTION (group_carrier(FST(kahler_module (r,s) h)))
         (@f. module_homomorphism s (kahler_module (r,s) h,M) f /\
              !x. x IN ring_carrier s ==> f(kahler_d (r,s) h x) = D x)`;;

let KAHLER_LIFT = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        ring_homomorphism(r,s) h /\ module s M /\ derivation (r,s) h M D
        ==> module_homomorphism s (kahler_module (r,s) h,M)
                                (kahler_lift (r,s) h M D) /\
            (!x. x IN ring_carrier s
                 ==> kahler_lift (r,s) h M D (kahler_d (r,s) h x) = D x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D:B->C`] KAHLER_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:((B->B)->bool)->C` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[kahler_lift] THEN
  W(fun (asl,w) -> let t = find_term is_select w in
                   ABBREV_TAC(mk_eq(mk_var("k",type_of t),t))) THEN
  SUBGOAL_THEN
   `module_homomorphism s (kahler_module (r,s) (h:A->B),M:C group#(B->C->C))
      k /\
    !x. x IN ring_carrier s ==> k(kahler_d (r,s) h x) = (D:B->C) x`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `f0:((B->B)->bool)->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
    DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
  ASM_SIMP_TAC[RESTRICTION] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
    `SND(kahler_module (r,s) (h:A->B))`;
    `FST(M:C group#(B->C->C))`; `SND(M:C group#(B->C->C))`;
    `k:((B->B)->bool)->C`;
    `RESTRICTION (group_carrier(FST(kahler_module (r,s) (h:A->B))))
                 (k:((B->B)->bool)->C)`]
   MODULE_HOMOMORPHISM_EQ) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[RESTRICTION]);;

let DERIVATION_MODULE_HOMOMORPHISM_KAHLER_D = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) f.
        ring_homomorphism(r,s) h /\
        module_homomorphism s (kahler_module (r,s) h,M) f
        ==> derivation (r,s) h M (f o kahler_d (r,s) h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DERIVATION_COMPOSE THEN
  EXISTS_TAC `kahler_module (r,s) (h:A->B)` THEN
  ASM_SIMP_TAC[MODULE_KAHLER_MODULE; DERIVATION_KAHLER_D]);;

let KAHLER_LIFT_COMPOSE = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) f.
        ring_homomorphism(r,s) h /\ module s M /\
        module_homomorphism s (kahler_module (r,s) h,M) f
        ==> !z. z IN group_carrier(FST(kahler_module (r,s) h))
                ==> kahler_lift (r,s) h M (f o kahler_d (r,s) h) z = f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `kahler_lift (r,s) (h:A->B) (M:C group#(B->C->C))
                  ((f:((B->B)->bool)->C) o kahler_d (r,s) h)`;
                 `f:((B->B)->bool)->C`]
    MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `(f:((B->B)->bool)->C) o kahler_d (r,s) (h:A->B)`]
                   KAHLER_LIFT) THEN
  ASM_SIMP_TAC[DERIVATION_MODULE_HOMOMORPHISM_KAHLER_D; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The trivial extension s * M of a ring s by an s-module M (Matsumura,      *)
(* section 25): the pairs (x,m), added componentwise, with                   *)
(* (x,m) (y,n) = (x y,x n + y m). A ring homomorphism f into it with         *)
(* FST o f the identity is x |-> (x,D x) for a derivation D = SND o f. For   *)
(* M = ring_module s its carrier and operations are explicit                 *)
(* (TRIVIAL_EXTENSION_RING_MODULE).                                          *)
(* ------------------------------------------------------------------------- *)

let trivial_extension_ring = new_definition
 `trivial_extension_ring (s:B ring) (M:C group#(B->C->C)) =
        ring(ring_carrier s CROSS group_carrier(FST M),
             (ring_0 s,group_id(FST M)),
             (ring_1 s,group_id(FST M)),
             (\p. ring_neg s (FST p),group_inv (FST M) (SND p)),
             (\p q. ring_add s (FST p) (FST q),
                    group_mul (FST M) (SND p) (SND q)),
             (\p q. ring_mul s (FST p) (FST q),
                    group_mul (FST M) (SND M (FST p) (SND q))
                                      (SND M (FST q) (SND p))))`;;

let TRIVIAL_EXTENSION_RING = prove
 (`!s (M:C group#(B->C->C)).
        module s M
        ==> ring_carrier(trivial_extension_ring s M) =
            ring_carrier s CROSS group_carrier(FST M) /\
            ring_0(trivial_extension_ring s M) = (ring_0 s,group_id(FST M)) /\
            ring_1(trivial_extension_ring s M) = (ring_1 s,group_id(FST M)) /\
            ring_neg(trivial_extension_ring s M) =
            (\p. ring_neg s (FST p),group_inv (FST M) (SND p)) /\
            ring_add(trivial_extension_ring s M) =
            (\p q. ring_add s (FST p) (FST q),
                   group_mul (FST M) (SND p) (SND q)) /\
            ring_mul(trivial_extension_ring s M) =
            (\p q. ring_mul s (FST p) (FST q),
                   group_mul (FST M) (SND M (FST p) (SND q))
                                     (SND M (FST q) (SND p)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl trivial_extension_ring)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM trivial_extension_ring] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ; FST; SND] THEN
    MODULE_NORM_TAC[RING_ADD_LDISTRIB; RING_ADD_LZERO; RING_ADD_LNEG;
                    RING_MUL_LID; RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL;
                    RING_MUL_AC; RING_ADD_AC];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add;
                    ring_mul]]);;

let RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST = prove
 (`!s (M:C group#(B->C->C)).
        module s M ==> ring_homomorphism(trivial_extension_ring s M,s) FST`,
  SIMP_TAC[ring_homomorphism; TRIVIAL_EXTENSION_RING; SUBSET; FORALL_IN_IMAGE;
           FORALL_PAIR_THM; IN_CROSS; FST]);;

let RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION = prove
 (`!s (M:C group#(B->C->C)).
        module s M
        ==> ring_homomorphism(s,trivial_extension_ring s M)
                             (\x. x,group_id(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_homomorphism; TRIVIAL_EXTENSION_RING; SUBSET;
               FORALL_IN_IMAGE; IN_CROSS; FST; SND] THEN
  MODULE_NORM_TAC[GROUP_INV_ID; RING_NEG; RING_ADD; RING_MUL]);;

let RING_HOMOMORPHISM_TRIVIAL_EXTENSION_DERIVATION = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) f.
        module s M /\
        ring_homomorphism(s,trivial_extension_ring s M) f /\
        (!x. x IN ring_carrier s ==> FST(f x) = x) /\
        (!a. a IN ring_carrier r ==> SND(f(h a)) = group_id(FST M))
        ==> derivation (r,s) h M (SND o f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP TRIVIAL_EXTENSION_RING th]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS_FST_SND] THEN STRIP_TAC THEN
  REWRITE_TAC[derivation; o_THM] THEN ASM_SIMP_TAC[]);;

let TRIVIAL_EXTENSION_RING_MODULE = prove
 (`!s:B ring.
        ring_carrier(trivial_extension_ring s (ring_module s)) =
        ring_carrier s CROSS ring_carrier s /\
        ring_0(trivial_extension_ring s (ring_module s)) =
          (ring_0 s,ring_0 s) /\
        ring_1(trivial_extension_ring s (ring_module s)) =
          (ring_1 s,ring_0 s) /\
        ring_add(trivial_extension_ring s (ring_module s)) =
        (\p q. ring_add s (FST p) (FST q),ring_add s (SND p) (SND q)) /\
        ring_mul(trivial_extension_ring s (ring_module s)) =
        (\p q. ring_mul s (FST p) (FST q),
               ring_add s (ring_mul s (FST p) (SND q))
                          (ring_mul s (FST q) (SND p)))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `ring_module s:B group#(B->B->B)`]
    TRIVIAL_EXTENSION_RING) THEN
  REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial rings: r-derivations of r[X_v | v IN s] into a module are      *)
(* determined by their values on the variables, which can be anything. So    *)
(* Omega of the polynomial ring is free on the dX_v (Matsumura, example in   *)
(* section 25). The derivation comes from the homomorphism into the trivial  *)
(* extension sending X_v to (X_v,m v).                                       *)
(* ------------------------------------------------------------------------- *)

let POLY_RING_DERIVATION_EQ = prove
 (`!r (s:V->bool) (M:C group#(((V->num)->A)->C->C)) D D'.
        derivation (r,poly_ring r s) (poly_const r) M D /\
        derivation (r,poly_ring r s) (poly_const r) M D' /\
        (!v. v IN s ==> D(poly_var r v) = D'(poly_var r v))
        ==> !p. p IN ring_carrier(poly_ring r s) ==> D p = D' p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`;
                 `\p. p IN ring_carrier(poly_ring r (s:V->bool)) /\
                      (D:((V->num)->A)->C) p = D' p`] POLY_RING_INDUCT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN
    DERIVATION_ASM_SIMP_TAC[POLY_CONST; POLY_VAR; RING_ADD; RING_MUL];
    SIMP_TAC[]]);;

let POLY_RING_DERIVATION_EXISTS = prove
 (`!r (s:V->bool) (M:C group#(((V->num)->A)->C->C)) (m:V->C).
        module (poly_ring r s) M /\
        (!v. v IN s ==> m v IN group_carrier(FST M))
        ==> ?D. derivation (r,poly_ring r s) (poly_const r) M D /\
                !v. v IN s ==> D(poly_var r v) = m v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRIVIAL_EXTENSION_RING) THEN
  ABBREV_TAC
   `f = poly_extend (r,trivial_extension_ring (poly_ring r (s:V->bool))
                         (M:C group#(((V->num)->A)->C->C)))
         (\a:A. (poly_const r a:(V->num)->A),group_id(FST M))
         (\v:V. (poly_var r v:(V->num)->A),(m:V->C) v)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,trivial_extension_ring (poly_ring r (s:V->bool))
                         (M:C group#(((V->num)->A)->C->C)))
     (\a:A. (poly_const r a:(V->num)->A),group_id(FST M))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\a:A. (poly_const r a:(V->num)->A),
             group_id(FST(M:C group#(((V->num)->A)->C->C)))) =
      (\x:(V->num)->A. x,group_id(FST M)) o poly_const r`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (s:V->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST;
                 RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (s:V->bool),
                      trivial_extension_ring (poly_ring r s)
                       (M:C group#(((V->num)->A)->C->C)))
                     (f:((V->num)->A)->((V->num)->A)#C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[IN_CROSS; POLY_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:V. v IN s
          ==> (f:((V->num)->A)->((V->num)->A)#C) (poly_var r v) =
              (poly_var (r:A ring) v,(m:V->C) v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_VAR o lhand o snd) THEN
    ASM_SIMP_TAC[IN_CROSS; POLY_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> (f:((V->num)->A)->((V->num)->A)#C) (poly_const r a) =
              (poly_const r a,
               group_id(FST(M:C group#(((V->num)->A)->C->C))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_CONST o lhand o snd) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (r:A ring) (s:V->bool))
        ==> FST((f:((V->num)->A)->((V->num)->A)#C) p) = p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`; `s:V->bool`;
                   `poly_const r:A->(V->num)->A`; `poly_var r:V->(V->num)->A`;
                   `FST o (f:((V->num)->A)->((V->num)->A)#C)`; `p:(V->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`; `s:V->bool`;
                   `poly_const r:A->(V->num)->A`; `poly_var r:V->(V->num)->A`;
                   `I:((V->num)->A)->((V->num)->A)`; `p:(V->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_I; o_THM;
                 I_THM] THEN
    DISCH_TAC THEN ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `trivial_extension_ring (poly_ring (r:A ring) (s:V->bool))
                   (M:C group#(((V->num)->A)->C->C))` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `SND o (f:((V->num)->A)->((V->num)->A)#C)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_DERIVATION THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[o_THM]]);;

let KAHLER_MODULE_POLY_RING = prove
 (`!(r:A ring) (s:V->bool).
        ?f. module_isomorphism (poly_ring r s)
             (kahler_module (r,poly_ring r s) (poly_const r),
              free_module (poly_ring r s) s) f /\
            !v. v IN s
                ==> f(kahler_d (r,poly_ring r s) (poly_const r)
                               (poly_var r v)) =
                    free_module_basis (poly_ring r s) s v`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`;
                 `free_module (poly_ring (r:A ring) (s:V->bool)) s`;
                 `free_module_basis (poly_ring (r:A ring) (s:V->bool)) s`]
    POLY_RING_DERIVATION_EXISTS) THEN
  SIMP_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:((V->num)->A)->(V->(V->num)->A)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
                 `poly_const (r:A ring):A->(V->num)->A`]
    DERIVATION_KAHLER_D) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
                 `poly_const (r:A ring):A->(V->num)->A`;
                 `free_module (poly_ring (r:A ring) (s:V->bool)) s`;
                 `D:((V->num)->A)->(V->(V->num)->A)`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; MODULE_FREE_MODULE] THEN
  ABBREV_TAC
   `f = kahler_lift (r,poly_ring r (s:V->bool)) (poly_const r)
         (free_module (poly_ring r s) s)
           (D:((V->num)->A)->(V->(V->num)->A))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (s:V->bool)`; `s:V->bool`;
    `FST(kahler_module (r,poly_ring (r:A ring) (s:V->bool)) (poly_const r))`;
    `SND(kahler_module (r,poly_ring (r:A ring) (s:V->bool)) (poly_const r))`;
    `\v:V. kahler_d (r,poly_ring (r:A ring) (s:V->bool)) (poly_const r)
                    (poly_var r v)`]
   FREE_MODULE_UNIVERSAL) THEN
  REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
    SIMP_TAC[POLY_VAR];
    DISCH_THEN(X_CHOOSE_THEN
     `g:(V->(V->num)->A)->((((V->num)->A)->((V->num)->A))->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))] THEN
  EXISTS_TAC
   `f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A)` THEN
  ASM_SIMP_TAC[POLY_VAR] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (s:V->bool)`;
    `kahler_module (r,poly_ring (r:A ring) (s:V->bool)) (poly_const r)`;
    `free_module (poly_ring (r:A ring) (s:V->bool)) s`;
    `f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A)`;
    `g:(V->(V->num)->A)->((((V->num)->A)->((V->num)->A))->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
      `poly_const (r:A ring):A->(V->num)->A`;
      `kahler_module (r,poly_ring (r:A ring) (s:V->bool)) (poly_const r)`;
      `(g:(V->(V->num)->A)->((((V->num)->A)->((V->num)->A))->bool)) o
       (f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A))`;
      `\x:(((V->num)->A)->((V->num)->A))->bool. x`]
     MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
    REWRITE_TAC[o_THM; MODULE_KAHLER_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `free_module (poly_ring (r:A ring) (s:V->bool)) s` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `derivation (r,poly_ring r (s:V->bool)) (poly_const r)
       (kahler_module (r,poly_ring r s) (poly_const r))
       (((g:(V->(V->num)->A)->((((V->num)->A)->((V->num)->A))->bool)) o
         (f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A))) o
        kahler_d (r,poly_ring (r:A ring) s) (poly_const r))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DERIVATION_MODULE_HOMOMORPHISM_KAHLER_D THEN
      REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `free_module (poly_ring (r:A ring) (s:V->bool)) s` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:V->bool`;
      `kahler_module (r,poly_ring (r:A ring) (s:V->bool)) (poly_const r)`;
      `((g:(V->(V->num)->A)->((((V->num)->A)->((V->num)->A))->bool)) o
        (f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A))) o
       kahler_d (r,poly_ring (r:A ring) (s:V->bool)) (poly_const r)`;
      `kahler_d (r,poly_ring (r:A ring) (s:V->bool)) (poly_const r)`]
     POLY_RING_DERIVATION_EQ) THEN
    ASM_SIMP_TAC[o_THM; POLY_VAR];
    MP_TAC(ISPECL
     [`poly_ring (r:A ring) (s:V->bool)`; `s:V->bool`;
      `free_module (poly_ring (r:A ring) (s:V->bool)) s`;
      `(f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A)) o
       (g:(V->(V->num)->A)->((((V->num)->A)->((V->num)->A))->bool))`;
      `\x:V->(V->num)->A. x`]
     MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    ASM_SIMP_TAC[o_THM; MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID;
                 POLY_VAR] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `kahler_module (r,poly_ring (r:A ring) (s:V->bool))
                      (poly_const r)`) THEN
      ASM_SIMP_TAC[POLY_VAR];
      SIMP_TAC[]]]);;

let ISOMORPHIC_KAHLER_MODULE_POLY_RING = prove
 (`!(r:A ring) (s:V->bool).
        isomorphic_module (poly_ring r s)
         (kahler_module (r,poly_ring r s) (poly_const r),
          free_module (poly_ring r s) s)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  MESON_TAC[KAHLER_MODULE_POLY_RING]);;

(* ------------------------------------------------------------------------- *)
(* Towers r -> s -> t (h, then g): an s-derivation of t is an r-derivation   *)
(* for g o h that kills the image of s, and conversely.                      *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_ALGEBRA_TOWER = prove
 (`!r s t (h:A->B) (g:B->C) (M:D group#(C->D->D)) D.
        IMAGE h (ring_carrier r) SUBSET ring_carrier s
        ==> (derivation (s,t) g M D <=>
             derivation (r,t) (g o h) M D /\
             !y. y IN ring_carrier s ==> D(g y) = group_id(FST M))`,
  REWRITE_TAC[derivation; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The first fundamental exact sequence (Matsumura 25.1), in span form: for  *)
(* r -> s -> t, the t-linear map Omega_{t/r} -> Omega_{t/s} with             *)
(* d x |-> d x is onto, and its kernel is the span of the d(g y) for y IN s, *)
(* that is, the image of t (x) Omega_{s/r}.                                  *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_FIRST_FUNDAMENTAL = prove
 (`!r s t (h:A->B) (g:B->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,t) g
        ==> module_epimorphism t
             (kahler_module (r,t) (g o h),kahler_module (s,t) g)
             (kahler_lift (r,t) (g o h) (kahler_module (s,t) g)
                          (kahler_d (s,t) g)) /\
            group_kernel
             (FST(kahler_module (r,t) (g o h)),FST(kahler_module (s,t) g))
             (kahler_lift (r,t) (g o h) (kahler_module (s,t) g)
                          (kahler_d (s,t) g)) =
            module_span t (kahler_module (r,t) (g o h))
             {kahler_d (r,t) (g o h) (g y) | y | y IN ring_carrier s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,t) ((g:B->C) o (h:A->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier r) SUBSET ring_carrier s`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier s ==> (g:B->C) y IN ring_carrier t`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`] DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (h:A->B)`]
    DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `derivation (r,t) ((g:B->C) o (h:A->B)) (kahler_module (s,t) g)
               (kahler_d (s,t) g)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `g:B->C`;
                   `kahler_module (s,t) (g:B->C)`; `kahler_d (s,t) (g:B->C)`]
      DERIVATION_ALGEBRA_TOWER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (h:A->B)`;
                 `kahler_module (s,t) (g:B->C)`; `kahler_d (s,t) (g:B->C)`]
    KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
  ABBREV_TAC
   `b = kahler_lift (r,t) ((g:B->C) o (h:A->B)) (kahler_module (s,t) g)
                    (kahler_d (s,t) g)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`t:C ring`; `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
    `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
    `FST(kahler_module (s,t) (g:B->C))`; `SND(kahler_module (s,t) (g:B->C))`;
    `b:((C->C)->bool)->((C->C)->bool)`]
   MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (h:A->B)`;
                 `kahler_module (r,t) ((g:B->C) o (h:A->B))`;
                 `kahler_d (r,t) ((g:B->C) o (h:A->B))`]
    DERIVATION_IN_CARRIER) THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`;
                 `kahler_module (s,t) (g:B->C)`; `kahler_d (s,t) (g:B->C)`]
    DERIVATION_IN_CARRIER) THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`;
                 `kahler_module (s,t) (g:B->C)`; `kahler_d (s,t) (g:B->C)`]
    DERIVATION_ALGEBRA_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN MATCH_MP_TAC
    SUBSET_ANTISYM THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM MODULE_SPAN_KAHLER_D] THEN
    MP_TAC(ISPECL
     [`t:C ring`; `FST(kahler_module (s,t) (g:B->C))`;
      `SND(kahler_module (s,t) (g:B->C))`;
      `{kahler_d (s,t) (g:B->C) x | x | x IN ring_carrier t}`;
      `IMAGE (b:((C->C)->bool)->((C->C)->bool))
             (group_carrier(FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))))`]
     MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `kahler_module (r,t) ((g:B->C) o (h:A->B))` THEN
      ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
      MP_TAC(ISPECL
       [`t:C ring`; `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
        `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`]
          SUBMODULE_CARRIER) THEN
      REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_IMAGE] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = module_span t (kahler_module (r,t) ((g:B->C) o (h:A->B)))
         {kahler_d (r,t) (g o h) (g y) | y | y IN ring_carrier s}` THEN
  SUBGOAL_THEN
   `submodule t (kahler_module (r,t) ((g:B->C) o (h:A->B))) n`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    MP_TAC(ISPECL [`t:C ring`; `kahler_module (r,t) ((g:B->C) o (h:A->B))`]
      SUBMODULE_MODULE_SPAN) THEN
    REWRITE_TAC[MODULE_KAHLER_MODULE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier s
        ==> kahler_d (r,t) ((g:B->C) o (h:A->B)) (g y) IN n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "n" THEN
    MP_TAC(ISPECL
     [`t:C ring`; `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `{kahler_d (r,t) ((g:B->C) o (h:A->B)) (g y) | y | y IN ring_carrier s}`]
     MODULE_SPAN_SUPERSET) THEN
    REWRITE_TAC[PAIR; SUBSET; FORALL_IN_GSPEC] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`t:C ring`; `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `n:((C->C)->bool)->bool`] SUBMODULE_IMP_SUBGROUP) THEN
    MP_TAC(ISPECL
     [`t:C ring`; `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`]
        MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(n:((C->C)->bool)->bool) normal_subgroup_of
      FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`
    ASSUME_TAC THENL
    [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    ABBREV_TAC `q = quotient_module
                (kahler_module (r,t) ((g:B->C) o (h:A->B))) n` THEN
    ABBREV_TAC
     `p = right_coset (FST(kahler_module (r,t) ((g:B->C) o (h:A->B))))
                      (n:((C->C)->bool)->bool)` THEN
    MP_TAC(ISPECL
     [`t:C ring`; `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `n:((C->C)->bool)->bool`] MODULE_EPIMORPHISM_RIGHT_COSET) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
    SUBGOAL_THEN `module t (q:(((C->C)->bool)->bool) group#
                              (C->(((C->C)->bool)->bool)->
                                  (((C->C)->bool)->bool)))`
    ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
      ASM_REWRITE_TAC[MODULE_KAHLER_MODULE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_id(FST(q:(((C->C)->bool)->bool) group#
                     (C->(((C->C)->bool)->bool)->(((C->C)->bool)->bool)))) =
      (n:((C->C)->bool)->bool)`
    ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `derivation (s,t) (g:B->C) q
       ((p:((C->C)->bool)->(((C->C)->bool)->bool)) o
        kahler_d (r,t) ((g:B->C) o (h:A->B)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `g:B->C`;
        `q:(((C->C)->bool)->bool) group#
           (C->(((C->C)->bool)->bool)->(((C->C)->bool)->bool))`;
        `(p:((C->C)->bool)->(((C->C)->bool)->bool)) o
         kahler_d (r,t) ((g:B->C) o (h:A->B))`]
       DERIVATION_ALGEBRA_TOWER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC DERIVATION_COMPOSE THEN
        EXISTS_TAC `kahler_module (r,t) ((g:B->C) o (h:A->B))` THEN
        ASM_REWRITE_TAC[MODULE_KAHLER_MODULE];
        X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
        EXPAND_TAC "p" THEN
        W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ_SUBGROUP o snd) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`s:B ring`; `t:C ring`; `g:B->C`;
      `q:(((C->C)->bool)->bool) group#
         (C->(((C->C)->bool)->bool)->(((C->C)->bool)->bool))`;
      `(p:((C->C)->bool)->(((C->C)->bool)->bool)) o
       kahler_d (r,t) ((g:B->C) o (h:A->B))`] KAHLER_LIFT) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    ABBREV_TAC
     `k = kahler_lift (s,t) (g:B->C)
           (q:(((C->C)->bool)->bool) group#
              (C->(((C->C)->bool)->bool)->(((C->C)->bool)->bool)))
           ((p:((C->C)->bool)->(((C->C)->bool)->bool)) o
            kahler_d (r,t) ((g:B->C) o (h:A->B)))` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `t:C ring`; `(g:B->C) o (h:A->B)`;
      `q:(((C->C)->bool)->bool) group#
         (C->(((C->C)->bool)->bool)->(((C->C)->bool)->bool))`;
      `(k:((C->C)->bool)->(((C->C)->bool)->bool)) o
       (b:((C->C)->bool)->((C->C)->bool))`;
      `p:((C->C)->bool)->(((C->C)->bool)->bool)`]
     MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
    ASM_SIMP_TAC[o_THM] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `kahler_module (s,t) (g:B->C)`) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`t:C ring`; `FST(kahler_module (s,t) (g:B->C))`;
      `SND(kahler_module (s,t) (g:B->C))`;
      `FST(q:(((C->C)->bool)->bool) group#
             (C->(((C->C)->bool)->bool)->(((C->C)->bool)->bool)))`;
      `SND(q:(((C->C)->bool)->bool) group#
             (C->(((C->C)->bool)->bool)->(((C->C)->bool)->bool)))`;
      `k:((C->C)->bool)->(((C->C)->bool)->bool)`]
     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `z:(C->C)->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:(C->C)->bool`) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN DISCH_THEN(MP_TAC o SYM) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ_SUBGROUP o
      lhand o snd) THEN
    ASM_SIMP_TAC[];
    EXPAND_TAC "n" THEN
    MP_TAC(ISPECL
     [`t:C ring`; `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `{kahler_d (r,t) ((g:B->C) o (h:A->B)) (g y) | y | y IN ring_carrier s}`;
      `group_kernel (FST(kahler_module (r,t) ((g:B->C) o (h:A->B))),
                     FST(kahler_module (s,t) g))
                    (b:((C->C)->bool)->((C->C)->bool))`]
     MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`t:C ring`; `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
        `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
        `FST(kahler_module (s,t) (g:B->C))`;
        `SND(kahler_module (s,t) (g:B->C))`;
        `b:((C->C)->bool)->((C->C)->bool)`] SUBMODULE_GROUP_KERNEL) THEN
      ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; group_kernel] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Units of the trivial extension: (x,m) is a unit iff x is, with inverse    *)
(* (1/x,-(1/x)^2 m). Derivations at inverses: D(1/u) = -(1/u)^2 Du. And      *)
(* derivations restrict along ring homomorphisms.                            *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_TRIVIAL_EXTENSION = prove
 (`!s (M:C group#(B->C->C)) x m.
        module s M /\ x IN ring_carrier s /\ m IN group_carrier(FST M)
        ==> (ring_unit (trivial_extension_ring s M) (x,m) <=> ring_unit s x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:B ring`; `G:C group`; `e:B->C->C`; `x:B`; `m:C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP TRIVIAL_EXTENSION_RING) THEN
  ASM_REWRITE_TAC[ring_unit; EXISTS_PAIR_THM; IN_CROSS; FST; SND; PAIR_EQ] THEN
  EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!w. w IN group_carrier G ==> (e:B->C->C) x (e y w) = w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`] MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`; `w:C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`y:B`; `group_inv G ((e:B->C->C) y (e y m))`] THEN
  MODULE_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV]);;

let DERIVATION_INV = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D u.
        module s M /\ derivation (r,s) h M D /\ ring_unit s u
        ==> D(ring_inv s u) =
            group_inv (FST M)
              (SND M (ring_inv s u) (SND M (ring_inv s u) (D u)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`; `D:B->C`;
    `u:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(G:C group,e:B->C->C)`;
                 `D:B->C`] DERIVATION_1) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(u:B) IN ring_carrier s /\ ring_inv s u IN ring_carrier s /\
    ring_mul s u (ring_inv s u) = ring_1 s /\
    ring_mul s (ring_inv s u) u = ring_1 s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; RING_MUL_RINV; RING_MUL_LINV; ring_unit];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`u:B`; `ring_inv s u:B`] o
    REWRITE_RULE[FST; SND] o MATCH_MP DERIVATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
              MATCH_MP DERIVATION_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(e:B->C->C) u (D(ring_inv s u)) =
    group_inv G (e (ring_inv s u) ((D:B->C) u))`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_RINV_EQ o snd) THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_inv s u:B`; `u:B`; `(D:B->C)(ring_inv s u)`]) THEN
  ASM_SIMP_TAC[] THEN MODULE_ASM_SIMP_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let DERIVATION_RESTRICT = prove
 (`!r s s' (h:A->B) (f:B->D) (M:C group#(D->C->C)) D.
        ring_homomorphism(s,s') f /\ derivation (r,s') (f o h) M D
        ==> derivation (r,s) h (FST M,\a. SND M (f a)) (D o f)`,
  REWRITE_TAC[derivation; ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM;
              FST; SND] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Derivations of a localization S^-1 s into an S^-1 s-module M are          *)
(* determined by their values on the a/1, and every derivation of s into M   *)
(* (an s-module through a |-> a/1) extends: s -> S^-1 s * M,                 *)
(* a |-> (a/1,D a), sends S to units, so it factors through S^-1 s.          *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_LOCALIZATION_EQ = prove
 (`!r s S (h:A->(B#B)->bool) (M:C group#(((B#B)->bool)->C->C)) D D'.
        ring_multsys s S /\ module (ring_localization s S) M /\
        derivation (r,ring_localization s S) h M D /\
        derivation (r,ring_localization s S) h M D' /\
        (!a. a IN ring_carrier s
             ==> D(ring_fractionate s S a) = D'(ring_fractionate s S a))
        ==> !z. z IN ring_carrier(ring_localization s S) ==> D z = D' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_LOCALIZATION_CARRIER th]) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_LOCALEQUIV_SPLIT; ring_div] THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_multsys; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (ring_localization s S) (ring_fractionate s S (b:B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_fractionate] THEN MATCH_MP_TAC RING_UNIT_LOCALEQUIV THEN
    ASM_MESON_TAC[ring_multsys];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization s (S:B->bool)`;
                 `h:A->(B#B)->bool`; `M:C group#(((B#B)->bool)->C->C)`;
                 `D:((B#B)->bool)->C`; `ring_fractionate s S (b:B)`]
    DERIVATION_INV) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization s (S:B->bool)`;
                 `h:A->(B#B)->bool`; `M:C group#(((B#B)->bool)->C->C)`;
                 `D':((B#B)->bool)->C`; `ring_fractionate s S (b:B)`]
    DERIVATION_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  DERIVATION_ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; RING_INV]);;

let DERIVATION_LOCALIZATION_EXISTS = prove
 (`!r s (h:A->B) S (M:C group#(((B#B)->bool)->C->C)) D.
        ring_homomorphism(r,s) h /\ ring_multsys s S /\
        module (ring_localization s S) M /\
        derivation (r,s) h (FST M,\a. SND M (ring_fractionate s S a)) D
        ==> ?D'. derivation (r,ring_localization s S)
                            (ring_fractionate s S o h) M D' /\
                 !a. a IN ring_carrier s
                     ==> D'(ring_fractionate s S a) = D a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRIVIAL_EXTENSION_RING) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `module s (FST(M:C group#(((B#B)->bool)->C->C)),
              \a. SND M (ring_fractionate s S a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `ring_localization s (S:B->bool)`;
                   `ring_fractionate s (S:B->bool)`;
                   `FST(M:C group#(((B#B)->bool)->C->C))`;
                   `SND(M:C group#(((B#B)->bool)->C->C))`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,trivial_extension_ring (ring_localization s S) M)
      (\a:B. ring_fractionate s S a,
             (D:B->C) a)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> rand(concl th) = `ring_fractionate s (S:B->bool)`)) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; IN_CROSS;
                    PAIR_EQ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                   `(FST(M:C group#(((B#B)->bool)->C->C)),
                     \a. SND M (ring_fractionate s S a))`; `D:B->C`]
      DERIVATION_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DERIVATION_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `S:B->bool`;
    `trivial_extension_ring (ring_localization s S)
                            (M:C group#(((B#B)->bool)->C->C))`;
    `\a:B. ring_fractionate s S a,(D:B->C) a`] RING_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_multsys; SUBSET]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_UNIT_TRIVIAL_EXTENSION o snd) THEN
    DERIVATION_ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ring_fractionate] THEN
    MATCH_MP_TAC RING_UNIT_LOCALEQUIV THEN ASM_SMT_TAC[ring_multsys];
    DISCH_THEN(X_CHOOSE_THEN `f:((B#B)->bool)->((B#B)->bool)#C`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(ring_localization s S)
        ==> FST((f:((B#B)->bool)->((B#B)->bool)#C) z) = z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`s:B ring`; `S:B->bool`; `ring_localization s (S:B->bool)`;
      `FST o (f:((B#B)->bool)->((B#B)->bool)#C)`;
      `I:((B#B)->bool)->((B#B)->bool)`]
     RING_LOCALIZATION_HOMOMORPHISM_UNIQUE) THEN
    ASM_SIMP_TAC[o_THM; I_THM; RING_HOMOMORPHISM_I] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `trivial_extension_ring (ring_localization s S)
                 (M:C group#(((B#B)->bool)->C->C))` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST];
    ALL_TAC] THEN
  EXISTS_TAC `SND o (f:((B#B)->bool)->((B#B)->bool)#C)` THEN
  ASM_SIMP_TAC[o_THM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_DERIVATION THEN
  ASM_SIMP_TAC[o_THM] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> rand(concl th) = `h:A->B`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DERIVATION_ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A criterion for Omega_{s/r} to be free on dx_i: some derivation into the  *)
(* free module sends x_i to e_i, and derivations into Omega are determined   *)
(* by their values on the x_i. It applies to polynomial rings and their      *)
(* localizations, so to rational function fields (purely transcendental      *)
(* extensions): Omega is free on the dX_v.                                   *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_FREE_BASIS = prove
 (`!r s (h:A->B) (k:K->bool) (x:K->B).
        ring_homomorphism(r,s) h /\
        (!i. i IN k ==> x i IN ring_carrier s) /\
        (?D. derivation (r,s) h (free_module s k) D /\
             !i. i IN k ==> D(x i) = free_module_basis s k i) /\
        (!D D'. derivation (r,s) h (kahler_module (r,s) h) D /\
                derivation (r,s) h (kahler_module (r,s) h) D' /\
                (!i. i IN k ==> D(x i) = D'(x i))
                ==> !y. y IN ring_carrier s ==> D y = D' y)
        ==> ?f. module_isomorphism s
          (kahler_module (r,s) h,free_module s k) f /\
                !i. i IN k
                    ==> f(kahler_d (r,s) h (x i)) = free_module_basis s k i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `D:B->(K->B)` STRIP_ASSUME_TAC)
    (fun uniq ->
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `free_module (s:B ring) (k:K->bool)`; `D:B->(K->B)`]
    KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  ABBREV_TAC
   `f = kahler_lift (r,s) (h:A->B) (free_module s (k:K->bool)) D` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `k:K->bool`; `FST(kahler_module (r,s) (h:A->B))`;
    `SND(kahler_module (r,s) (h:A->B))`;
    `\i:K. kahler_d (r,s) (h:A->B) (x i)`] FREE_MODULE_UNIVERSAL) THEN
  REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g:(K->B)->((B->B)->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))] THEN
  EXISTS_TAC `f:((B->B)->bool)->(K->B)` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `kahler_module (r,s) (h:A->B)`;
    `free_module (s:B ring) (k:K->bool)`; `f:((B->B)->bool)->(K->B)`;
    `g:(K->B)->((B->B)->bool)`] MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`; `kahler_module (r,s) (h:A->B)`;
      `(g:(K->B)->((B->B)->bool)) o (f:((B->B)->bool)->(K->B))`;
      `\z:(B->B)->bool. z`] MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
    REWRITE_TAC[o_THM; MODULE_KAHLER_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `free_module (s:B ring) (k:K->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `derivation (r,s) (h:A->B) (kahler_module (r,s) h)
       (((g:(K->B)->((B->B)->bool)) o (f:((B->B)->bool)->(K->B))) o
        kahler_d (r,s) h)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DERIVATION_MODULE_HOMOMORPHISM_KAHLER_D THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `free_module (s:B ring) (k:K->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`((g:(K->B)->((B->B)->bool)) o (f:((B->B)->bool)->(K->B))) o
       kahler_d (r,s) (h:A->B)`; `kahler_d (r,s) (h:A->B)`] uniq) THEN
    ASM_SIMP_TAC[o_THM];
    MP_TAC(ISPECL
     [`s:B ring`; `k:K->bool`; `free_module (s:B ring) (k:K->bool)`;
      `(f:((B->B)->bool)->(K->B)) o (g:(K->B)->((B->B)->bool))`;
      `\y:K->B. y`] MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    ASM_SIMP_TAC[o_THM; MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `kahler_module (r,s) (h:A->B)`) THEN
      ASM_SIMP_TAC[];
      SIMP_TAC[]]])))));;

let KAHLER_MODULE_LOCALIZATION_POLY_RING = prove
 (`!(k:A ring) (s:V->bool) S.
        ring_multsys (poly_ring k s) S
        ==> ?f. module_isomorphism (ring_localization (poly_ring k s) S)
                 (kahler_module (k,ring_localization (poly_ring k s) S)
                                (ring_fractionate (poly_ring k s) S o
                                 poly_const k),
                  free_module (ring_localization (poly_ring k s) S) s) f /\
                !v. v IN s
                    ==> f(kahler_d (k,ring_localization (poly_ring k s) S)
                                   (ring_fractionate (poly_ring k s) S o
                                    poly_const k)
                                   (ring_fractionate (poly_ring k s) S
                                                     (poly_var k v))) =
                        free_module_basis (ring_localization (poly_ring k s) S)
                                          s v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KAHLER_MODULE_FREE_BASIS THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (k:A ring) (s:V->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_FRACTIONATE];
    ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; POLY_VAR];
    MP_TAC(ISPECL
     [`k:A ring`; `s:V->bool`;
      `(FST(free_module (ring_localization (poly_ring (k:A ring) (s:V->bool)) S)
                       s),
        \a. SND(free_module (ring_localization (poly_ring k s) S) s)
                (ring_fractionate (poly_ring k s) S a))`;
      `free_module_basis (ring_localization (poly_ring (k:A ring) (s:V->bool))
                                            S) s`]
     POLY_RING_DERIVATION_EXISTS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`poly_ring (k:A ring) (s:V->bool)`;
          `ring_localization (poly_ring (k:A ring) (s:V->bool)) S`;
          `ring_fractionate (poly_ring (k:A ring) (s:V->bool)) S`;
          `FST(free_module (ring_localization (poly_ring (k:A ring)
                                                         (s:V->bool)) S) s)`;
          `SND(free_module (ring_localization (poly_ring (k:A ring)
                                                         (s:V->bool)) S) s)`]
         MODULE_RESTRICT_SCALARS) THEN
        ASM_SIMP_TAC[PAIR; MODULE_FREE_MODULE; RING_HOMOMORPHISM_FRACTIONATE];
        SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
      DISCH_THEN(X_CHOOSE_THEN
        `D0:((V->num)->A)->(V->((((V->num)->A)#((V->num)->A))->bool))`
        STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `poly_ring (k:A ring) (s:V->bool)`;
      `poly_const (k:A ring):A->(V->num)->A`; `S:((V->num)->A)->bool`;
      `free_module (ring_localization (poly_ring (k:A ring) (s:V->bool)) S) s`;
      `D0:((V->num)->A)->(V->((((V->num)->A)#((V->num)->A))->bool))`]
     DERIVATION_LOCALIZATION_EXISTS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; MODULE_FREE_MODULE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_VAR];
    MAP_EVERY X_GEN_TAC
     [`D:((((V->num)->A)#((V->num)->A))->bool)->
         ((((((V->num)->A)#((V->num)->A))->bool)->
           ((((V->num)->A)#((V->num)->A))->bool))->bool)`;
      `D':((((V->num)->A)#((V->num)->A))->bool)->
          ((((((V->num)->A)#((V->num)->A))->bool)->
            ((((V->num)->A)#((V->num)->A))->bool))->bool)`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC DERIVATION_LOCALIZATION_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `ring_fractionate (poly_ring (k:A ring) (s:V->bool)) S o poly_const k`;
      `kahler_module (k,ring_localization (poly_ring (k:A ring) (s:V->bool)) S)
                     (ring_fractionate (poly_ring k s) S o poly_const k)`] THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:V->bool`;
      `(FST(kahler_module (k,ring_localization (poly_ring (k:A ring)
                                                         (s:V->bool)) S)
                          (ring_fractionate (poly_ring k s) S o poly_const k)),
        \a. SND(kahler_module (k,ring_localization (poly_ring k s) S)
                              (ring_fractionate (poly_ring k s) S o
                               poly_const k))
                (ring_fractionate (poly_ring k s) S a))`;
      `(D:((((V->num)->A)#((V->num)->A))->bool)->
        ((((((V->num)->A)#((V->num)->A))->bool)->
          ((((V->num)->A)#((V->num)->A))->bool))->bool)) o
       ring_fractionate (poly_ring (k:A ring) (s:V->bool)) S`;
      `(D':((((V->num)->A)#((V->num)->A))->bool)->
        ((((((V->num)->A)#((V->num)->A))->bool)->
          ((((V->num)->A)#((V->num)->A))->bool))->bool)) o
       ring_fractionate (poly_ring (k:A ring) (s:V->bool)) S`]
     POLY_RING_DERIVATION_EQ) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC DERIVATION_RESTRICT THEN
    EXISTS_TAC `ring_localization (poly_ring (k:A ring) (s:V->bool)) S` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE]]);;

let KAHLER_MODULE_RATIONAL_FUNCTION_FIELD = prove
 (`!(k:A ring) (s:V->bool).
        ?f. module_isomorphism (fraction_ring(poly_ring k s))
             (kahler_module (k,fraction_ring(poly_ring k s))
               (ring_fractionate (poly_ring k s)
                  {a | ring_regular (poly_ring k s) a} o poly_const k),
              free_module (fraction_ring(poly_ring k s)) s) f /\
            !v. v IN s
                ==> f(kahler_d (k,fraction_ring(poly_ring k s))
                       (ring_fractionate (poly_ring k s)
                          {a | ring_regular (poly_ring k s) a} o poly_const k)
                       (ring_fractionate (poly_ring k s)
                          {a | ring_regular (poly_ring k s) a}
                          (poly_var k v))) =
                    free_module_basis (fraction_ring(poly_ring k s)) s v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fraction_ring] THEN
  MATCH_MP_TAC KAHLER_MODULE_LOCALIZATION_POLY_RING THEN
  REWRITE_TAC[RING_MULTSYS_REGULAR]);;

(* ------------------------------------------------------------------------- *)
(* The chain rule for a polynomial p over r evaluated at x: D(p(x)) =        *)
(* p'(x) Dx. So if every x is a root of some p with p'(x) a unit, every      *)
(* derivation vanishes and Omega = 0; this covers separable algebraic field  *)
(* extensions, where p is the minimal polynomial (Matsumura 26.3 direction). *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_POLY_EXTEND = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D x p.
        ring_homomorphism(r,s) h /\ module s M /\ derivation (r,s) h M D /\
        x IN ring_carrier s /\ p IN ring_carrier(poly_ring r (:1))
        ==> D(poly_extend (r,s) h (\v. x) p) =
            SND M (poly_extend (r,s) h (\v. x) (poly_deriv r p)) (D x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`; `D:B->C`;
    `x:B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (:1),s)
    (poly_extend (r,s) (h:A->B) (\v:1. x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
    ASSUME_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
      (CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] th)))) THEN
  SUBGOAL_THEN
   `!p q. p IN ring_carrier(poly_ring r (:1)) /\
          q IN ring_carrier(poly_ring r (:1))
          ==> poly_deriv r (ring_add (poly_ring r (:1)) p q) =
              ring_add (poly_ring r (:1)) (poly_deriv r p) (poly_deriv r q) /\
              poly_deriv r (ring_mul (poly_ring r (:1)) p q) =
              ring_add (poly_ring r (:1))
               (ring_mul (poly_ring r (:1)) (poly_deriv (r:A ring) p) q)
               (ring_mul (poly_ring r (:1)) p (poly_deriv r q))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN
    SIMP_TAC[POLY_DERIV_ADD; POLY_DERIV_MUL; RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:1))
        ==> p IN ring_carrier(poly_ring r (:1)) /\
            (D:B->C)(poly_extend (r,s) (h:A->B) (\v:1. x) p) =
            (e:B->C->C) (poly_extend (r,s) h (\v. x) (poly_deriv r p)) (D x)`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC POLY_RING_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_EXTEND_CONST; POLY_DERIV_CONST;
                 POLY_EXTEND_0] THEN
    DERIVATION_ASM_SIMP_TAC[];
    X_GEN_TAC `i:1` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i = one` SUBST1_TAC THENL [MESON_TAC[one]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_VAR; IN_UNIV; POLY_EXTEND_VAR; POLY_DERIV_VAR;
                 POLY_EXTEND_CONST; RING_1] THEN
    SUBGOAL_THEN `(h:A->B)(ring_1 r) = ring_1 s` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
    DERIVATION_ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(1->num)->A`; `q:(1->num)->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; POLY_DERIV_IN_CARRIER] THEN
    DERIVATION_ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER];
    MAP_EVERY X_GEN_TAC [`p:(1->num)->A`; `q:(1->num)->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; POLY_DERIV_IN_CARRIER] THEN
    DERIVATION_ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER; RING_MUL] THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(poly_ring r (:1))
          ==> poly_extend (r,s) (h:A->B) (\v:1. x) p IN ring_carrier s /\
              poly_extend (r,s) h (\v:1. x) (poly_deriv r p) IN ring_carrier s`
    ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`]
      MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[abelian_group] THEN DISCH_TAC THEN
    DERIVATION_ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]);;

let KAHLER_MODULE_TRIVIAL_SIMPLE_ROOTS = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h /\
        (!x. x IN ring_carrier s
             ==> ?p. p IN ring_carrier(poly_ring r (:1)) /\
                     poly_extend (r,s) h (\v. x) p = ring_0 s /\
                     ring_unit s (poly_extend (r,s) h (\v. x) (poly_deriv r p)))
        ==> trivial_group(FST(kahler_module (r,s) h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> kahler_d (r,s) (h:A->B) x = group_id(FST(kahler_module (r,s) h))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                   `kahler_module (r,s) (h:A->B)`; `kahler_d (r,s) (h:A->B)`;
                   `x:B`; `p:(1->num)->A`] DERIVATION_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DERIVATION_0 th]) THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    MP_TAC(ISPECL [`s:B ring`; `kahler_module (r,s) (h:A->B)`;
                   `poly_extend (r,s) (h:A->B) (\v:1. x) (poly_deriv r p)`;
                   `kahler_d (r,s) (h:A->B) x`] MODULE_SMUL_UNIT_EQ_ID) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MODULE_KAHLER_MODULE; MATCH_MP DERIVATION_IN_CARRIER th]);
    ALL_TAC] THEN
  REWRITE_TAC[trivial_group] THEN
  MATCH_MP_TAC(SET_RULE
   `(z:(B->B)->bool) IN t /\ t SUBSET {z} ==> t = {z}`) THEN
  REWRITE_TAC[GROUP_ID] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM MODULE_SPAN_KAHLER_D] THEN
  MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                 `SND(kahler_module (r,s) (h:A->B))`;
                 `{kahler_d (r,s) (h:A->B) x | x | x IN ring_carrier s}`;
                 `{group_id(FST(kahler_module (r,s) (h:A->B)))}`]
    MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                   `SND(kahler_module (r,s) (h:A->B))`] SUBMODULE_TRIVIAL) THEN
    REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN SIMP_TAC[];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[]]);;

let KAHLER_MODULE_SEPARABLE_EXTENSION = prove
 (`!k l (h:A->B).
        algebraic_extension (k,l) h /\
        (!x. x IN ring_carrier l
             ==> poly_separable k (minimal_polynomial (k,l) h x))
        ==> trivial_group(FST(kahler_module (k,l) h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[algebraic_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MATCH_MP_TAC KAHLER_MODULE_TRIVIAL_SIMPLE_ROOTS THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k (:1),l)
    (poly_extend (k,l) (h:A->B) (\v:1. x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SMT_TAC[ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `minimal_polynomial (k,l) (h:A->B) x` THEN
  ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER; MINIMAL_POLYNOMIAL_VANISHES;
               FIELD_UNIT] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> rand(concl th) =
                       `poly_extend (k,l) (h:A->B) (\v:1. x)`)) THEN
    ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER; MINIMAL_POLYNOMIAL_IN_CARRIER];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (poly_ring k (:1)) (minimal_polynomial (k,l) h x)
                 (poly_deriv k (minimal_polynomial (k,l) (h:A->B) x))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_DIVIDES; POLY_DERIV_IN_CARRIER;
                 MINIMAL_POLYNOMIAL_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o
    check (can (find_term (fun t -> try fst(dest_const t) = "poly_separable"
                                    with Failure _ -> false)) o concl)) THEN
  ASM_REWRITE_TAC[poly_separable; ring_coprime] THEN
  DISCH_THEN(MP_TAC o SPEC `minimal_polynomial (k,l) (h:A->B) x` o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_DIVIDES_REFL; MINIMAL_POLYNOMIAL_IN_CARRIER] THEN
  ASM_SMT_TAC[MINIMAL_POLYNOMIAL_IRREDUCIBLE; ring_irreducible]);;

let TRIVIAL_KAHLER_MODULE_SEPARABLE_EXTENSION = prove
 (`!k l (h:A->B).
        separable_extension (k,l) h
        ==> trivial_group(FST(kahler_module (k,l) h))`,
  REWRITE_TAC[separable_extension; separable_element] THEN
  MATCH_ACCEPT_TAC KAHLER_MODULE_SEPARABLE_EXTENSION);;

(* ------------------------------------------------------------------------- *)
(* The second fundamental exact sequence (Matsumura 25.2), in span form: for *)
(* an ideal j of s and t = s/j, the s-linear map Omega_{s/r} -> Omega_{t/r}, *)
(* d x |-> d(x + j), is onto, and its kernel is the span of j Omega_{s/r}    *)
(* and the d x for x IN j. So Omega_{t/r} = Omega_{s/r}/(j Omega + s dj),    *)
(* the cokernel of j/j^2 -> t (x) Omega_{s/r}.                               *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_SECOND_FUNDAMENTAL = prove
 (`!r s (h:A->B) j.
        ring_homomorphism(r,s) h /\ ring_ideal s j
        ==> module_epimorphism s
             (kahler_module (r,s) h,
              (FST(kahler_module (r,quotient_ring s j) (ring_coset s j o h)),
               \a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o h))
                      (ring_coset s j a)))
             (kahler_lift (r,s) h
               (FST(kahler_module (r,quotient_ring s j) (ring_coset s j o h)),
                \a. SND(kahler_module (r,quotient_ring s j)
                                      (ring_coset s j o h))
                       (ring_coset s j a))
               (kahler_d (r,quotient_ring s j) (ring_coset s j o h) o
                ring_coset s j)) /\
            group_kernel
             (FST(kahler_module (r,s) h),
              FST(kahler_module (r,quotient_ring s j) (ring_coset s j o h)))
             (kahler_lift (r,s) h
               (FST(kahler_module (r,quotient_ring s j) (ring_coset s j o h)),
                \a. SND(kahler_module (r,quotient_ring s j)
                                      (ring_coset s j o h))
                       (ring_coset s j a))
               (kahler_d (r,quotient_ring s j) (ring_coset s j o h) o
                ring_coset s j)) =
            module_span s (kahler_module (r,s) h)
             ({SND(kahler_module (r,s) h) a z | a,z |
               a IN j /\ z IN group_carrier(FST(kahler_module (r,s) h))} UNION
              {kahler_d (r,s) h x | x | x IN j})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,quotient_ring s j) (ring_coset s j o (h:A->B))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN j ==> ring_coset s j x = ring_0(quotient_ring s j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    ASM_MESON_TAC[RING_COSET_EQ_IDEAL; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier s
          ==> ring_coset s j x IN ring_carrier(quotient_ring s j)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring s (j:B->bool)`;
                 `ring_coset s j o (h:A->B)`] DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `module s
                (FST(kahler_module (r,quotient_ring s j)
                     (ring_coset s j o (h:A->B))),
       \a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))
         (ring_coset s j a))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (j:B->bool)`;
                   `ring_coset s (j:B->bool)`;
                   `FST(kahler_module (r,quotient_ring s j)
                        (ring_coset s j o (h:A->B)))`;
                   `SND(kahler_module (r,quotient_ring s j)
                        (ring_coset s j o (h:A->B)))`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `derivation (r,s) (h:A->B)
                (FST(kahler_module (r,quotient_ring s j)
                     (ring_coset s j o (h:A->B))),
       \a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))
         (ring_coset s j a))
         (kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B)) o
          ring_coset s j)` ASSUME_TAC THENL
   [MATCH_MP_TAC DERIVATION_RESTRICT THEN
    EXISTS_TAC `quotient_ring s (j:B->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `(FST(kahler_module (r,quotient_ring s j)
                       (ring_coset s j o (h:A->B))),
       \a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))
         (ring_coset s j a))`;
       `kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B)) o
        ring_coset s j`]
    KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  ABBREV_TAC `psi0 = kahler_lift (r,s) (h:A->B)
              (FST(kahler_module (r,quotient_ring s j)
                   (ring_coset s j o (h:A->B))),
       \a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))
         (ring_coset s j a))
         (kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B)) o
          ring_coset s j)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
    `SND(kahler_module (r,s) (h:A->B))`;
    `FST(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
    `\a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))
     (ring_coset s (j:B->bool) a)`;
    `psi0:((B->B)->bool)->((((B->bool)->(B->bool))->bool))`]
   MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
    `SND(kahler_module (r,s) (h:A->B))`;
    `FST(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
    `\a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))
     (ring_coset s (j:B->bool) a)`;
    `psi0:((B->B)->bool)->((((B->bool)->(B->bool))->bool))`]
   MODULE_HOMOMORPHISM_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `kahler_module (r,s) (h:A->B)`;
                 `kahler_d (r,s) (h:A->B)`] DERIVATION_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring s (j:B->bool)`;
                 `ring_coset s j o (h:A->B)`;
                 `kahler_module (r,quotient_ring s j)
                  (ring_coset s j o (h:A->B))`;
                 `kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B))`]
    DERIVATION_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN MATCH_MP_TAC
    SUBSET_ANTISYM THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM MODULE_SPAN_KAHLER_D] THEN
    MP_TAC(ISPECL
     [`quotient_ring s (j:B->bool)`;
      `FST(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
      `SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
      `{kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B)) y | y |
        y IN ring_carrier(quotient_ring s j)}`;
      `IMAGE (psi0:((B->B)->bool)->((((B->bool)->(B->bool))->bool)))
       (group_carrier(FST(kahler_module (r,s) (h:A->B))))`]
        MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:B ring`; `kahler_module (r,s) (h:A->B)`;
                     `(FST(kahler_module (r,quotient_ring s j)
                           (ring_coset s j o (h:A->B))),
       \a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))
         (ring_coset s j a))`;
       `psi0:((B->B)->bool)->((((B->bool)->(B->bool))->bool))`;
                     `group_carrier(FST(kahler_module (r,s) (h:A->B)))`]
                       SUBMODULE_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN ANTS_TAC THENL
       [MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                       `SND(kahler_module (r,s) (h:A->B))`]
               SUBMODULE_CARRIER) THEN
        REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`FST(kahler_module (r,quotient_ring s j)
                          (ring_coset s j o (h:A->B)))`;
                     `quotient_ring s (j:B->bool)`;
                     `SND(kahler_module (r,quotient_ring s j)
                          (ring_coset s j o (h:A->B)))`;
                     `IMAGE
                      (psi0:((B->B)->bool)->((((B->bool)->(B->bool))->bool)))
                      (group_carrier(FST(kahler_module (r,s) (h:A->B))))`]
        submodule) THEN
      MP_TAC(ISPECL [`FST(kahler_module (r,quotient_ring s j)
                          (ring_coset s j o (h:A->B)))`; `s:B ring`;
                     `\a. SND(kahler_module (r,quotient_ring s j)
                              (ring_coset s j o (h:A->B)))
                      (ring_coset s (j:B->bool) a)`;
                     `IMAGE
                      (psi0:((B->B)->bool)->((((B->bool)->(B->bool))->bool)))
                      (group_carrier(FST(kahler_module (r,s) (h:A->B))))`]
        submodule) THEN
      REWRITE_TAC[PAIR] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC; IMP_CONJ;
                   RIGHT_FORALL_IMP_THM];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `w:((((B->bool)->(B->bool))->bool))` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:B->bool` STRIP_ASSUME_TAC)) THEN
      UNDISCH_TAC `y IN ring_carrier(quotient_ring s (j:B->bool))` THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `kahler_d (r,s) (h:A->B) x` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                 `SND(kahler_module (r,s) (h:A->B))`]
         MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module s
                (FST(kahler_module (r,s) (h:A->B)),
                 SND(kahler_module (r,s) (h:A->B)))` ASSUME_TAC THENL
   [REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `module (quotient_ring s j)
                (FST(kahler_module (r,quotient_ring s j)
                     (ring_coset s j o (h:A->B))),
                 SND(kahler_module (r,quotient_ring s j)
                     (ring_coset s j o (h:A->B))))` ASSUME_TAC THENL
   [REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ABBREV_TAC `n = module_span s (kahler_module (r,s) (h:A->B))
                ({SND(kahler_module (r,s) (h:A->B)) a z | a,z |
         a IN j /\ z IN group_carrier(FST(kahler_module (r,s) (h:A->B)))} UNION
        {kahler_d (r,s) (h:A->B) x | x | x IN j})` THEN
    SUBGOAL_THEN `submodule s (kahler_module (r,s) (h:A->B))
                  (n:((B->B)->bool)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN
      MP_TAC(ISPECL [`s:B ring`; `kahler_module (r,s) (h:A->B)`]
             SUBMODULE_MODULE_SPAN) THEN
      REWRITE_TAC[MODULE_KAHLER_MODULE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!a z. a IN j /\ z IN group_carrier(FST(kahler_module (r,s) (h:A->B))) ==>
       SND(kahler_module (r,s) (h:A->B)) a z IN (n:((B->B)->bool)->bool)) /\
      (!x. x IN j ==> kahler_d (r,s) (h:A->B) x IN n)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN
      MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                     `SND(kahler_module (r,s) (h:A->B))`;
                     `({SND(kahler_module (r,s) (h:A->B)) a z | a,z |
         a IN j /\ z IN group_carrier(FST(kahler_module (r,s) (h:A->B)))} UNION
        {kahler_d (r,s) (h:A->B) x | x | x IN j})`]
        MODULE_SPAN_SUPERSET) THEN
      REWRITE_TAC[PAIR; SUBSET; IN_UNION; IN_ELIM_THM] THEN
      ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
      X_GEN_TAC `w:((B->B)->bool)` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `(a:B) IN ring_carrier s` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        DERIVATION_ASM_SIMP_TAC[];
        SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        DERIVATION_ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                   `SND(kahler_module (r,s) (h:A->B))`;
                   `n:((B->B)->bool)->bool`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(n:((B->B)->bool)->bool) normal_subgroup_of
                  FST(kahler_module (r,s) (h:A->B))` ASSUME_TAC THENL
     [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                   `SND(kahler_module (r,s) (h:A->B))`;
                   `n:((B->B)->bool)->bool`]
      MODULE_EPIMORPHISM_RIGHT_COSET) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_EPIMORPHISM_GEN] THEN STRIP_TAC THEN
    SUBGOAL_THEN `module s
                  (quotient_module (kahler_module (r,s) (h:A->B))
                   (n:((B->B)->bool)->bool))` ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
      ASM_REWRITE_TAC[MODULE_KAHLER_MODULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `module s
                  (FST(quotient_module (kahler_module (r,s) (h:A->B))
                       (n:((B->B)->bool)->bool)),
                   SND(quotient_module (kahler_module (r,s) (h:A->B))
                       (n:((B->B)->bool)->bool)))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
    SUBGOAL_THEN `group_id(FST(quotient_module (kahler_module (r,s) (h:A->B))
                               (n:((B->B)->bool)->bool))) =
                  (n:((B->B)->bool)->bool)` ASSUME_TAC THENL
     [REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN ASM_SIMP_TAC[QUOTIENT_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                   `SND(kahler_module (r,s) (h:A->B))`;
                   `FST(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool))`;
                   `SND(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool))`;
                   `right_coset (FST(kahler_module (r,s) (h:A->B)))
                    (n:((B->B)->bool)->bool)`]
                     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                   `SND(kahler_module (r,s) (h:A->B))`;
                   `FST(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool))`;
                   `SND(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool))`;
                   `right_coset (FST(kahler_module (r,s) (h:A->B)))
                    (n:((B->B)->bool)->bool)`] MODULE_HOMOMORPHISM_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th) THEN
      ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th) THEN
      ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_OF_ID th) THEN
      ASSUME_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
        (CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] th)))) THEN
    SUBGOAL_THEN
     `!a w. a IN j /\ w IN
      group_carrier(FST(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool)))
            ==> SND(quotient_module (kahler_module (r,s) (h:A->B))
                    (n:((B->B)->bool)->bool)) a w =
              group_id(FST(quotient_module (kahler_module (r,s) (h:A->B))
                           (n:((B->B)->bool)->bool)))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(w:((B->B)->bool)->bool) IN IMAGE
                    (right_coset (FST(kahler_module (r,s) (h:A->B)))
                     (n:((B->B)->bool)->bool))
                    (group_carrier(FST(kahler_module (r,s) (h:A->B))))`
      MP_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:((B->B)->bool)` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(a:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `SND(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool)) a w =
                    (right_coset (FST(kahler_module (r,s) (h:A->B)))
                     (n:((B->B)->bool)->bool))
                    (SND(kahler_module (r,s) (h:A->B)) a z)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ_SUBGROUP o snd) THEN
      MODULE_ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `j:B->bool`;
                   `FST(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool))`;
                   `SND(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool))`]
      MODULE_COSET_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!a w. a IN ring_carrier s /\ w IN
      group_carrier(FST(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool)))
            ==> coset_action
              (SND(quotient_module (kahler_module (r,s) (h:A->B))
                   (n:((B->B)->bool)->bool))) (ring_coset s j a) w =
              SND(quotient_module (kahler_module (r,s) (h:A->B))
                  (n:((B->B)->bool)->bool)) a w`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`s:B ring`; `j:B->bool`;
                     `FST(quotient_module (kahler_module (r,s) (h:A->B))
                          (n:((B->B)->bool)->bool))`;
                     `SND(quotient_module (kahler_module (r,s) (h:A->B))
                          (n:((B->B)->bool)->bool))`; `a:B`;
                     `w:((B->B)->bool)->bool`]
        COSET_ACTION_RING_COSET) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier s
          ==> right_coset (FST(kahler_module (r,s) (h:A->B)))
            (n:((B->B)->bool)->bool)
                (kahler_d (r,s) (h:A->B) (@y. y IN ring_coset s j x)) =
              right_coset (FST(kahler_module (r,s) (h:A->B))) n
                (kahler_d (r,s) h x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`s:B ring`; `j:B->bool`; `x:B`] RING_COSET_CHOICE) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `b = @y:B. y IN ring_coset s j x` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`FST(kahler_module (r,s) (h:A->B))`;
                     `n:((B->B)->bool)->bool`; `kahler_d (r,s) (h:A->B) b`;
                     `kahler_d (r,s) (h:A->B) x`] RIGHT_COSET_EQ) THEN
      MP_TAC(SPECL [`b:B`; `x:B`] (REWRITE_RULE[FST] (MATCH_MP DERIVATION_SUB
        (ASSUME `derivation (r,s) (h:A->B) (kahler_module (r,s) (h:A->B))
                 (kahler_d (r,s) h)`)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `derivation (r,quotient_ring s j) (ring_coset s j o (h:A->B))
      (FST(quotient_module (kahler_module (r,s) (h:A->B))
           (n:((B->B)->bool)->bool)),
       coset_action(SND(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool))))
      (\y:B->bool. right_coset (FST(kahler_module (r,s) (h:A->B)))
       (n:((B->B)->bool)->bool) (kahler_d (r,s) (h:A->B) (@x. x IN y)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[derivation; FST; SND; o_THM] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC; IMP_CONJ;
                   RIGHT_FORALL_IMP_THM] THEN
      SUBGOAL_THEN `!c:A. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                    [ring_homomorphism] o
          check (fun th -> rand(concl th) = `h:A->B`)) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
        ALL_TAC] THEN
      FIRST_ASSUM((fun th ->
                   ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_ADD th);
                                          GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
                                               th)]) o
        check (fun th -> rand(concl th) = `ring_coset s (j:B->bool)`)) THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
      DERIVATION_ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_ring s (j:B->bool)`;
                   `ring_coset s j o (h:A->B)`;
                   `(FST(quotient_module (kahler_module (r,s) (h:A->B))
                         (n:((B->B)->bool)->bool)),
                     coset_action(SND(quotient_module
                                      (kahler_module (r,s) (h:A->B))
                                      (n:((B->B)->bool)->bool))))`;
                   `(\y:B->bool. right_coset (FST(kahler_module (r,s) (h:A->B)))
                     (n:((B->B)->bool)->bool)
                     (kahler_d (r,s) (h:A->B) (@x. x IN y)))`] KAHLER_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `kl = kahler_lift (r,quotient_ring s j)
                (ring_coset s j o (h:A->B))
                (FST(quotient_module (kahler_module (r,s) (h:A->B))
                     (n:((B->B)->bool)->bool)),
                 coset_action(SND(quotient_module (kahler_module (r,s) (h:A->B))
                                  (n:((B->B)->bool)->bool))))
                (\y:B->bool. right_coset (FST(kahler_module (r,s) (h:A->B)))
                 (n:((B->B)->bool)->bool)
                 (kahler_d (r,s) (h:A->B) (@x. x IN y)))` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`quotient_ring s (j:B->bool)`;
                   `FST(kahler_module (r,quotient_ring s j)
                        (ring_coset s j o (h:A->B)))`;
                   `SND(kahler_module (r,quotient_ring s j)
                        (ring_coset s j o (h:A->B)))`;
                   `FST(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool))`;
                   `coset_action(SND(quotient_module
                                     (kahler_module (r,s) (h:A->B))
                                     (n:((B->B)->bool)->bool)))`;
                   `kl:((((B->bool)->(B->bool))->bool))->
                       (((B->B)->bool)->bool)`]
                     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`quotient_ring s (j:B->bool)`;
                   `FST(kahler_module (r,quotient_ring s j)
                        (ring_coset s j o (h:A->B)))`;
                   `SND(kahler_module (r,quotient_ring s j)
                        (ring_coset s j o (h:A->B)))`;
                   `FST(quotient_module (kahler_module (r,s) (h:A->B))
                        (n:((B->B)->bool)->bool))`;
                   `coset_action(SND(quotient_module
                                     (kahler_module (r,s) (h:A->B))
                                     (n:((B->B)->bool)->bool)))`;
                   `kl:((((B->bool)->(B->bool))->bool))->
                       (((B->B)->bool)->bool)`] MODULE_HOMOMORPHISM_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      check (fun th -> rand(concl th) =
             `kl:((((B->bool)->(B->bool))->bool))->
                 (((B->B)->bool)->bool)`)) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> rand(concl th) =
             `kl:((((B->bool)->(B->bool))->bool))->
                 (((B->B)->bool)->bool)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                   `quotient_module (kahler_module (r,s) (h:A->B))
                    (n:((B->B)->bool)->bool)`;
                   `(kl:((((B->bool)->(B->bool))->bool))->
                       (((B->B)->bool)->bool)) o
                    (psi0:((B->B)->bool)->((((B->bool)->(B->bool))->bool)))`;
                    `right_coset (FST(kahler_module (r,s) (h:A->B)))
                     (n:((B->B)->bool)->bool)`]
      MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
    ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; o_THM] THEN CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `FST(kahler_module (r,quotient_ring s j)
                          (ring_coset s j o (h:A->B)))` THEN ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
        ASM_SIMP_TAC[]];
      DISCH_TAC] THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `z:((B->B)->bool)` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:((B->B)->bool)` o
      check (fun th -> can
             (find_term
              ((=)
               `kl:((((B->bool)->(B->bool))->bool))->(((B->B)->bool)->bool)`))
             (concl th) &&
                       is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ_SUBGROUP o
      lhand o snd) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                   `SND(kahler_module (r,s) (h:A->B))`;
                   `({SND(kahler_module (r,s) (h:A->B)) a z | a,z |
         a IN j /\ z IN group_carrier(FST(kahler_module (r,s) (h:A->B)))} UNION
        {kahler_d (r,s) (h:A->B) x | x | x IN j})`;
                   `group_kernel (FST(kahler_module (r,s) (h:A->B)),
                                  FST(kahler_module (r,quotient_ring s j)
                                      (ring_coset s j o (h:A->B))))
                    (psi0:((B->B)->bool)->((((B->bool)->(B->bool))->bool)))`]
      MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                     `SND(kahler_module (r,s) (h:A->B))`;
                     `FST(kahler_module (r,quotient_ring s j)
                          (ring_coset s j o (h:A->B)))`;
                     `\a. SND(kahler_module (r,quotient_ring s j)
                              (ring_coset s j o (h:A->B)))
                      (ring_coset s (j:B->bool) a)`;
                     `psi0:((B->B)->bool)->((((B->bool)->(B->bool))->bool))`]
                       SUBMODULE_GROUP_KERNEL) THEN
      ASM_REWRITE_TAC[PAIR];
      REWRITE_TAC[SUBSET; IN_INTER; IN_UNION; IN_ELIM_THM; group_kernel] THEN
      X_GEN_TAC `w:((B->B)->bool)` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `(a:B) IN ring_carrier s` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        DERIVATION_ASM_SIMP_TAC[];
        SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        DERIVATION_ASM_SIMP_TAC[]]]] THEN
  ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Change of base and transport. Derivations and Omega_{s/r} depend on the   *)
(* base only through the image of r in s, so isomorphic base rings give the  *)
(* same Omega. A ring isomorphism f: s -> s' carries Omega_{s/r} to          *)
(* Omega_{s'/r}, an s-module through f, sending dx to d(f x). Derivations    *)
(* into M that agree on a set agree on the subring it generates, and for a   *)
(* field on the subfield it generates, with the image of r.                  *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_BASE_SUBSET = prove
 (`!r r' s (h:A->B) (h':R->B) (M:C group#(B->C->C)) D.
        IMAGE h (ring_carrier r) SUBSET IMAGE h' (ring_carrier r') /\
        derivation (r',s) h' M D
        ==> derivation (r,s) h M D`,
  REWRITE_TAC[derivation; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
  MESON_TAC[]);;

let DERIVATION_BASE_IMAGE = prove
 (`!r r' s (h:A->B) (h':R->B) (M:C group#(B->C->C)) D.
        IMAGE h (ring_carrier r) = IMAGE h' (ring_carrier r')
        ==> (derivation (r,s) h M D <=> derivation (r',s) h' M D)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] DERIVATION_BASE_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

let KAHLER_MODULE_BASE_IMAGE = prove
 (`!r r' s (h:A->B) (h':R->B).
        IMAGE h (ring_carrier r) = IMAGE h' (ring_carrier r')
        ==> kahler_module (r,s) h = kahler_module (r',s) h' /\
            kahler_d (r,s) h = kahler_d (r',s) h'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `kahler_relations (r,s) (h:A->B) = kahler_relations (r',s) (h':R->B)`
   (fun th -> REWRITE_TAC[kahler_module; th] THEN
              REWRITE_TAC[FUN_EQ_THM; kahler_d; th]) THEN
  REWRITE_TAC[kahler_relations; derivation_relations] THEN
  ASM_REWRITE_TAC[SET_RULE
   `{(f:B->C)((h:A->B) a) | a IN s} = IMAGE f (IMAGE h s)`]);;

let DERIVATION_ACTION_EQ = prove
 (`!r s (h:A->B) G (e:B->C->C) e' D.
        (!a x. a IN ring_carrier s /\ x IN group_carrier G ==> e' a x = e a x)
        ==> (derivation (r,s) h (G,e') D <=> derivation (r,s) h (G,e) D)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[derivation; FST; SND] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let KAHLER_MODULE_RING_ISOMORPHISM = prove
 (`!r s s' (h:A->B) (f:B->C).
        ring_homomorphism(r,s) h /\ ring_isomorphism(s,s') f
        ==> ?g. module_isomorphism s
                 (kahler_module (r,s) h,
                  (FST(kahler_module (r,s') (f o h)),
                   \a. SND(kahler_module (r,s') (f o h)) (f a))) g /\
                !x. x IN ring_carrier s
                    ==> g(kahler_d (r,s) h x) = kahler_d (r,s') (f o h) (f x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':C->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s ==> (f:B->C) x IN ring_carrier s') /\
    (!y. y IN ring_carrier s' ==> (f':C->B) y IN ring_carrier s) /\
    (!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,s') ((f:B->C) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s':C ring`; `(f:B->C) o (h:A->B)`]
    DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module s (FST(kahler_module (r,s') ((f:B->C) o (h:A->B))),
              \a. SND(kahler_module (r,s') (f o h)) (f a)) /\
    module s' (FST(kahler_module (r,s) (h:A->B)),
               \b. SND(kahler_module (r,s) h) ((f':C->B) b))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THENL
     [EXISTS_TAC `s':C ring`; EXISTS_TAC `s:B ring`] THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `derivation (r,s) (h:A->B)
     (FST(kahler_module (r,s') ((f:B->C) o h)),
      \a. SND(kahler_module (r,s') (f o h)) (f a))
     (kahler_d (r,s') (f o h) o f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DERIVATION_RESTRICT THEN EXISTS_TAC `s':C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `derivation (r,s') ((f:B->C) o (h:A->B))
     (FST(kahler_module (r,s) h),
      \b. SND(kahler_module (r,s) h) ((f':C->B) b))
     (kahler_d (r,s) h o f')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DERIVATION_RESTRICT THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INST_TYPE [`:A`,`:R`] DERIVATION_BASE_SUBSET) THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s':C ring`; `(f:B->C) o (h:A->B)`;
    `(FST(kahler_module (r,s) (h:A->B)),
      \b. SND(kahler_module (r,s) h) ((f':C->B) b))`;
    `kahler_d (r,s) (h:A->B) o (f':C->B)`] KAHLER_LIFT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`;
    `(FST(kahler_module (r,s') ((f:B->C) o (h:A->B))),
      \a. SND(kahler_module (r,s') (f o h)) (f a))`;
    `kahler_d (r,s') ((f:B->C) o (h:A->B)) o f`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  ABBREV_TAC
   `u = kahler_lift (r,s) (h:A->B)
         (FST(kahler_module (r,s') ((f:B->C) o h)),
          \a. SND(kahler_module (r,s') (f o h)) (f a))
         (kahler_d (r,s') (f o h) o f)` THEN
  ABBREV_TAC
   `v = kahler_lift (r,s') ((f:B->C) o (h:A->B))
         (FST(kahler_module (r,s) h),
          \b. SND(kahler_module (r,s) h) ((f':C->B) b))
         (kahler_d (r,s) h o f')` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u") ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "v") ASSUME_TAC) THEN
  EXISTS_TAC `u:((B->B)->bool)->((C->C)->bool)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `module_homomorphism s
     ((FST(kahler_module (r,s') ((f:B->C) o (h:A->B))),
       \a. SND(kahler_module (r,s') (f o h)) (f a)),
      kahler_module (r,s) h) (v:((C->C)->bool)->((B->B)->bool))`
  ASSUME_TAC THENL
   [USE_THEN "v" MP_TAC THEN REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism s'
     ((FST(kahler_module (r,s) (h:A->B)),
       \b. SND(kahler_module (r,s) h) ((f':C->B) b)),
      kahler_module (r,s') ((f:B->C) o h))
     (u:((B->B)->bool)->((C->C)->bool))`
  ASSUME_TAC THENL
   [USE_THEN "u" MP_TAC THEN REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `kahler_module (r,s) (h:A->B)`;
    `(FST(kahler_module (r,s') ((f:B->C) o (h:A->B))),
      \a. SND(kahler_module (r,s') (f o h)) (f a))`;
    `u:((B->B)->bool)->((C->C)->bool)`;
    `v:((C->C)->bool)->((B->B)->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`; `kahler_module (r,s) (h:A->B)`;
      `(v:((C->C)->bool)->((B->B)->bool)) o
       (u:((B->B)->bool)->((C->C)->bool))`;
      `\z:(B->B)->bool. z`] MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
    REWRITE_TAC[o_THM; MODULE_KAHLER_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `(FST(kahler_module (r,s') ((f:B->C) o (h:A->B))),
         \a. SND(kahler_module (r,s') (f o h)) (f a))` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    MP_TAC(ISPECL
     [`r:A ring`; `s':C ring`; `(f:B->C) o (h:A->B)`;
      `kahler_module (r,s') ((f:B->C) o (h:A->B))`;
      `(u:((B->B)->bool)->((C->C)->bool)) o
       (v:((C->C)->bool)->((B->B)->bool))`;
      `\z:(C->C)->bool. z`] MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
    REWRITE_TAC[o_THM; MODULE_KAHLER_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `(FST(kahler_module (r,s) (h:A->B)),
         \b. SND(kahler_module (r,s) h) ((f':C->B) b))` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

let SUBRING_OF_DERIVATION_EQUALITIES = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D D'.
        module s M /\ derivation (r,s) h M D /\ derivation (r,s) h M D'
        ==> {x | x IN ring_carrier s /\ D x = D' x} subring_of s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D:B->C`] DERIVATION_1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D':B->C`] DERIVATION_1) THEN
  ASM_REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
  SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
  DERIVATION_ASM_SIMP_TAC[]);;

let SUBFIELD_OF_DERIVATION_EQUALITIES = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D D'.
        field s /\ module s M /\
        derivation (r,s) h M D /\ derivation (r,s) h M D'
        ==> {x | x IN ring_carrier s /\ D x = D' x} subfield_of s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_DERIVATION_EQUALITIES THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`; `M:C group#(B->C->C)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_INV] THEN
  ASM_CASES_TAC `x = ring_0 s:B` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[RING_INV_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit s (x:B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D:B->C`; `x:B`] DERIVATION_INV) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D':B->C`; `x:B`] DERIVATION_INV) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Purely transcendental extensions. A field l generated by the image of a   *)
(* subring r is its fraction field. So if l = k(s) with s algebraically      *)
(* independent over k, l is the fraction field of k[X_s], and Omega_{l/k}    *)
(* is free on the dx, x IN s (Matsumura, section 26).                        *)
(* ------------------------------------------------------------------------- *)

let FRACTION_RING_SUBFIELD_GENERATED = prove
 (`!r l (f:A->B).
        field l /\ ring_monomorphism(r,l) f /\
        subfield_generated l (IMAGE f (ring_carrier r)) = l
        ==> ?g. ring_isomorphism(fraction_ring r,l) g /\
                !x. x IN ring_carrier r
                    ==> g(ring_fractionate r {a | ring_regular r a} x) = f x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_MONOMORPHIC_PREIMAGE;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT_EQ]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`] FRACTION_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_UNIT];
    DISCH_THEN(X_CHOOSE_THEN `g:(A#A->bool)->B` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `g:(A#A->bool)->B` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`fraction_ring(r:A ring)`; `l:B ring`; `g:(A#A->bool)->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[FRACTION_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_fractionate r {a | ring_regular r a} (ring_1 r:A)`) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; fraction_ring;
                 RING_FRACTIONATE_IN_CARRIER; RING_MULTSYS_REGULAR];
    DISCH_TAC THEN REWRITE_TAC[ring_epimorphism] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (fun th -> rand(concl th) = `g:(A#A->bool)->B`)) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_fractionate r {a | ring_regular r a} (x:A)` THEN
      ASM_SIMP_TAC[fraction_ring; RING_FRACTIONATE_IN_CARRIER;
                   RING_MULTSYS_REGULAR];
      MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `fraction_ring(r:A ring)` THEN
      ASM_REWRITE_TAC[CARRIER_SUBFIELD_OF; FRACTION_FIELD]]]);;

let KAHLER_MODULE_PURELY_TRANSCENDENTAL = prove
 (`!k l (h:A->B) s.
        field_extension (k,l) h /\ algebraically_independent (k,l) h s /\
        subfield_generated l (IMAGE h (ring_carrier k) UNION s) = l
        ==> ?f. module_isomorphism l
                 (kahler_module (k,l) h,free_module l s) f /\
                !x. x IN s ==> f(kahler_d (k,l) h x) = free_module_basis l s x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(!x. x IN s ==> x IN ring_carrier l) /\
    (!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> rand(concl th) = `h:A->B`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `s:B->bool`; `h:A->B`]
    RING_MONOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (s:B->bool)`; `l:B ring`;
                 `poly_extend (k,l) (h:A->B) (\x. x)`]
    FRACTION_RING_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`;
                   `\x:B. x`] IMAGE_POLY_EXTEND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IMAGE_ID] THEN ONCE_REWRITE_TAC[UNION_COMM] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC SUBFIELDS_GENERATED_EQ THEN X_GEN_TAC `t:B->bool` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
    SUBGOAL_THEN
     `ring_carrier l INTER
      ring_carrier(subring_generated l
                    (IMAGE (h:A->B) (ring_carrier k) UNION s)) =
      ring_carrier(subring_generated l (IMAGE h (ring_carrier k) UNION s))`
    SUBST1_TAC THENL
     [REWRITE_TAC[SET_RULE `t INTER s = s <=> (s:B->bool) SUBSET t`;
                  RING_CARRIER_SUBRING_GENERATED_SUBSET];
      ASM_SIMP_TAC[SUBRING_GENERATED_MINIMAL_EQ]];
    ALL_TAC] THEN
  REWRITE_TAC[fraction_ring] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((((B->num)->A)#((B->num)->A))->bool)->B`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':B->((((B->num)->A)#((B->num)->A))->bool)`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k
         ==> (g':B->((((B->num)->A)#((B->num)->A))->bool)) ((h:A->B) c) =
             ring_fractionate (poly_ring k s)
               {a | ring_regular (poly_ring k s) a} (poly_const k c)) /\
    (!x. x IN s
         ==> (g':B->((((B->num)->A)#((B->num)->A))->bool)) x =
             ring_fractionate (poly_ring (k:A ring) s)
               {a | ring_regular (poly_ring k s) a} (poly_var k x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [X_GEN_TAC `c:A`; X_GEN_TAC `x:B`] THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `(h:A->B) c =
        (g:((((B->num)->A)#((B->num)->A))->bool)->B)
         (ring_fractionate (poly_ring k s)
            {a | ring_regular (poly_ring k s) a} (poly_const k c))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[POLY_CONST; POLY_EXTEND_CONST]; ALL_TAC];
      SUBGOAL_THEN
       `(x:B) =
        (g:((((B->num)->A)#((B->num)->A))->bool)->B)
         (ring_fractionate (poly_ring (k:A ring) s)
            {a | ring_regular (poly_ring k s) a} (poly_var k x))`
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_SIMP_TAC[POLY_VAR; POLY_EXTEND_VAR]; ALL_TAC]] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; RING_MULTSYS_REGULAR;
                 POLY_CONST; POLY_VAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->bool`; `\x:B. x`]
    KAHLER_MODULE_FREE_BASIS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`D:B->((B->B)->bool)`; `D':B->((B->B)->bool)`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `kahler_module (k,l) (h:A->B)`; `D:B->((B->B)->bool)`;
                   `D':B->((B->B)->bool)`]
                     SUBFIELD_OF_DERIVATION_EQUALITIES) THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `{x | x IN ring_carrier l /\
                         (D:B->((B->B)->bool)) x = D' x}`;
                   `IMAGE (h:A->B) (ring_carrier k) UNION s`]
      SUBFIELD_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      DERIVATION_ASM_SIMP_TAC[];
      SET_TAC[]]] THEN
  SUBGOAL_THEN
   `module (ring_localization (poly_ring (k:A ring) (s:B->bool))
             {a | ring_regular (poly_ring k s) a})
           (FST(free_module (l:B ring) s),
            \a. SND(free_module l s)
                 ((g:((((B->num)->A)#((B->num)->A))->bool)->B) a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ring_localization (poly_ring (k:A ring) (s:B->bool))
        {a | ring_regular (poly_ring k s) a}`;
      `l:B ring`; `g:((((B->num)->A)#((B->num)->A))->bool)->B`;
      `FST(free_module (l:B ring) (s:B->bool))`;
      `SND(free_module (l:B ring) (s:B->bool))`] MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:B->bool`;
    `(FST(free_module (l:B ring) (s:B->bool)),
      \a. SND(free_module l s)
           ((g:((((B->num)->A)#((B->num)->A))->bool)->B)
            (ring_fractionate (poly_ring (k:A ring) s)
               {a | ring_regular (poly_ring k s) a} a)))`;
    `free_module_basis (l:B ring) (s:B->bool)`]
   POLY_RING_DERIVATION_EXISTS) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FST; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    MP_TAC(ISPECL
     [`poly_ring (k:A ring) (s:B->bool)`;
      `ring_localization (poly_ring (k:A ring) (s:B->bool))
        {a | ring_regular (poly_ring k s) a}`;
      `ring_fractionate (poly_ring (k:A ring) (s:B->bool))
        {a | ring_regular (poly_ring k s) a}`;
      `FST(free_module (l:B ring) (s:B->bool))`;
      `\a. SND(free_module (l:B ring) (s:B->bool))
            ((g:((((B->num)->A)#((B->num)->A))->bool)->B) a)`]
     MODULE_RESTRICT_SCALARS) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; RING_MULTSYS_REGULAR];
    DISCH_THEN(X_CHOOSE_THEN `D0:((B->num)->A)->(B->B)` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `poly_ring (k:A ring) (s:B->bool)`;
    `poly_const (k:A ring):A->(B->num)->A`;
    `{a | ring_regular (poly_ring (k:A ring) (s:B->bool)) a}`;
    `(FST(free_module (l:B ring) (s:B->bool)),
      \a. SND(free_module l s)
           ((g:((((B->num)->A)#((B->num)->A))->bool)->B) a))`;
    `D0:((B->num)->A)->(B->B)`] DERIVATION_LOCALIZATION_EXISTS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_MULTSYS_REGULAR;
                  FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D1:((((B->num)->A)#((B->num)->A))->bool)->(B->B)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `(D1:((((B->num)->A)#((B->num)->A))->bool)->(B->B)) o
    (g':B->((((B->num)->A)#((B->num)->A))->bool))` THEN
  ASM_SIMP_TAC[o_THM; POLY_VAR] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `FST(free_module (l:B ring) (s:B->bool))`;
    `SND(free_module (l:B ring) (s:B->bool))`;
    `\a. SND(free_module (l:B ring) (s:B->bool))
          ((g:((((B->num)->A)#((B->num)->A))->bool)->B)
           ((g':B->((((B->num)->A)#((B->num)->A))->bool)) a))`;
    `(D1:((((B->num)->A)#((B->num)->A))->bool)->(B->B)) o
     (g':B->((((B->num)->A)#((B->num)->A))->bool))`] DERIVATION_ACTION_EQ) THEN
  ASM_SIMP_TAC[PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `ring_localization (poly_ring (k:A ring) (s:B->bool))
      {a | ring_regular (poly_ring k s) a}`;
    `h:A->B`; `g':B->((((B->num)->A)#((B->num)->A))->bool)`;
    `(FST(free_module (l:B ring) (s:B->bool)),
      \a. SND(free_module l s)
           ((g:((((B->num)->A)#((B->num)->A))->bool)->B) a))`;
    `D1:((((B->num)->A)#((B->num)->A))->bool)->(B->B)`]
   DERIVATION_RESTRICT) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(INST_TYPE [`:A`,`:R`] DERIVATION_BASE_SUBSET) THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`;
    `ring_fractionate (poly_ring (k:A ring) (s:B->bool))
      {a | ring_regular (poly_ring k s) a} o poly_const k`] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; o_THM] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXISTS_TAC `c:A` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Localization: S^-1 Omega_{s/r} = Omega_{S^-1 s/r} as S^-1 s-modules,      *)
(* with (dx)/1 |-> d(x/1) (Matsumura, section 25; Eisenbud, Proposition      *)
(* 16.9). The map comes from the universal property of module_localization;  *)
(* its inverse from the derivation of S^-1 s extending x |-> (dx)/1.         *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_LOCALIZATION = prove
 (`!r s (h:A->B) S.
        ring_homomorphism(r,s) h /\ ring_multsys s S
        ==> ?f. module_isomorphism (ring_localization s S)
                 (module_localization s S (kahler_module (r,s) h),
                  kahler_module (r,ring_localization s S)
                                (ring_fractionate s S o h)) f /\
                !x. x IN ring_carrier s
                    ==> f(module_fractionate s S (kahler_module (r,s) h)
                                             (kahler_d (r,s) h x)) =
                        kahler_d (r,ring_localization s S)
                                 (ring_fractionate s S o h)
                                 (ring_fractionate s S x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,ring_localization s (S:B->bool))
    (ring_fractionate s (S:B->bool) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization s (S:B->bool)`;
                 `ring_fractionate s (S:B->bool) o (h:A->B)`]
    DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`s:B ring`; `S:B->bool`; `kahler_module (r,s) (h:A->B)`]
    MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`s:B ring`; `S:B->bool`; `kahler_module (r,s) (h:A->B)`]
    MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module s (FST(kahler_module (r,ring_localization s S)
                  (ring_fractionate s S o (h:A->B))),
              \a. SND(kahler_module (r,ring_localization s S)
                      (ring_fractionate s S o (h:A->B)))
                (ring_fractionate s (S:B->bool) a)) /\
    module s (FST(module_localization s S (kahler_module (r,s) (h:A->B))),
              \a. SND(module_localization s S (kahler_module (r,s) (h:A->B)))
                (ring_fractionate s (S:B->bool) a))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `ring_localization s (S:B->bool)` THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`;
    `(FST(kahler_module (r,ring_localization s S)
          (ring_fractionate s S o (h:A->B))),
      \a. SND(kahler_module (r,ring_localization s S)
              (ring_fractionate s S o (h:A->B)))
        (ring_fractionate s (S:B->bool) a))`;
    `kahler_d (r,ring_localization s S) (ring_fractionate s S o (h:A->B)) o
     ring_fractionate s (S:B->bool)`] KAHLER_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `ring_localization s (S:B->bool)`;
                   `h:A->B`; `ring_fractionate s (S:B->bool)`;
                   `kahler_module (r,ring_localization s S)
                    (ring_fractionate s S o (h:A->B))`;
                   `kahler_d (r,ring_localization s S)
                    (ring_fractionate s S o (h:A->B))`]
                     DERIVATION_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = kahler_lift (r,s) (h:A->B)
         (FST(kahler_module (r,ring_localization s S)
              (ring_fractionate s S o (h:A->B))),
          \a. SND(kahler_module (r,ring_localization s S)
                  (ring_fractionate s S o (h:A->B)))
            (ring_fractionate s (S:B->bool) a))
         (kahler_d (r,ring_localization s S) (ring_fractionate s S o (h:A->B)) o
          ring_fractionate s (S:B->bool))` THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `S:B->bool`; `kahler_module (r,s) (h:A->B)`;
    `kahler_module (r,ring_localization s S) (ring_fractionate s S o (h:A->B))`;
    `u:((B->B)->bool)->(((B#B->bool)->(B#B->bool))->bool)`]
      MODULE_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN
             `g:(((B->B)->bool)#B->bool)->(((B#B->bool)->(B#B->bool))->bool)`
             STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`; `S:B->bool`;
    `module_localization s S (kahler_module (r,s) (h:A->B))`;
    `module_fractionate s S (kahler_module (r,s) (h:A->B)) o kahler_d (r,s)
     (h:A->B)`] DERIVATION_LOCALIZATION_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DERIVATION_COMPOSE THEN
    EXISTS_TAC `kahler_module (r,s) (h:A->B)` THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE];
    REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:(B#B->bool)->(((B->B)->bool)#B->bool)`
               STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization s (S:B->bool)`;
    `ring_fractionate s (S:B->bool) o (h:A->B)`;
    `module_localization s S (kahler_module (r,s) (h:A->B))`;
    `D:(B#B->bool)->(((B->B)->bool)#B->bool)`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = kahler_lift (r,ring_localization s (S:B->bool))
    (ring_fractionate s (S:B->bool) o (h:A->B))
    (module_localization s S (kahler_module (r,s) (h:A->B)))
                    (D:(B#B->bool)->(((B->B)->bool)#B->bool))` THEN
  STRIP_TAC THEN
  EXISTS_TAC
    `g:(((B->B)->bool)#B->bool)->(((B#B->bool)->(B#B->bool))->bool)` THEN
  CONJ_TAC THENL [ALL_TAC; DERIVATION_ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`ring_localization s (S:B->bool)`;
    `module_localization s S (kahler_module (r,s) (h:A->B))`;
    `kahler_module (r,ring_localization s S) (ring_fractionate s S o (h:A->B))`;
    `g:(((B->B)->bool)#B->bool)->(((B#B->bool)->(B#B->bool))->bool)`;
    `v:(((B#B->bool)->(B#B->bool))->bool)->(((B->B)->bool)#B->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!x. x IN group_carrier(FST(kahler_module (r,s) (h:A->B)))
          ==> (v:(((B#B->bool)->(B#B->bool))->bool)->(((B->B)->bool)#B->bool))
            (u x) = module_fractionate s S (kahler_module (r,s) (h:A->B)) x`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `h:A->B`;
        `(FST(module_localization s S (kahler_module (r,s) (h:A->B))),
          \a. SND(module_localization s S (kahler_module (r,s) (h:A->B)))
            (ring_fractionate s (S:B->bool) a))`;
        `(v:(((B#B->bool)->(B#B->bool))->bool)->(((B->B)->bool)#B->bool)) o
         (u:((B->B)->bool)->(((B#B->bool)->(B#B->bool))->bool))`;
        `module_fractionate s S (kahler_module (r,s) (h:A->B))`]
       MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
      ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `(FST(kahler_module (r,ring_localization s S)
               (ring_fractionate s S o (h:A->B))),
           \a. SND(kahler_module (r,ring_localization s S)
                   (ring_fractionate s S o (h:A->B)))
             (ring_fractionate s (S:B->bool) a))` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`s:B ring`; `ring_localization s (S:B->bool)`;
          `ring_fractionate s (S:B->bool)`;
          `FST(kahler_module (r,ring_localization s S)
               (ring_fractionate s S o (h:A->B)))`;
          `SND(kahler_module (r,ring_localization s S)
               (ring_fractionate s S o (h:A->B)))`;
          `FST(module_localization s S (kahler_module (r,s) (h:A->B)))`;
          `SND(module_localization s S (kahler_module (r,s) (h:A->B)))`;
          `v:(((B#B->bool)->(B#B->bool))->bool)->(((B->B)->bool)#B->bool)`]
         MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
        ASM_REWRITE_TAC[PAIR];
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`s:B ring`; `S:B->bool`; `kahler_module (r,s) (h:A->B)`;
      `module_localization s S (kahler_module (r,s) (h:A->B))`;
      `(v:(((B#B->bool)->(B#B->bool))->bool)->(((B->B)->bool)#B->bool)) o
       (g:(((B->B)->bool)#B->bool)->(((B#B->bool)->(B#B->bool))->bool))`;
      `\z:(((B->B)->bool)#B->bool). z`]
     MODULE_LOCALIZATION_HOMOMORPHISM_EQ) THEN
    ASM_REWRITE_TAC[o_THM; MODULE_KAHLER_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `kahler_module (r,ring_localization s S)
       (ring_fractionate s S o (h:A->B))` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `!z. z IN ring_carrier(ring_localization s (S:B->bool))
          ==> (g:(((B->B)->bool)#B->bool)->(((B#B->bool)->(B#B->bool))->bool))
            (D z) = kahler_d (r,ring_localization s S)
            (ring_fractionate s S o (h:A->B)) z`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `S:B->bool`;
        `ring_fractionate s (S:B->bool) o (h:A->B)`;
        `kahler_module (r,ring_localization s S)
         (ring_fractionate s S o (h:A->B))`;
        `(g:(((B->B)->bool)#B->bool)->(((B#B->bool)->(B#B->bool))->bool)) o
         (D:(B#B->bool)->(((B->B)->bool)#B->bool))`;
        `kahler_d (r,ring_localization s S) (ring_fractionate s S o (h:A->B))`]
       DERIVATION_LOCALIZATION_EQ) THEN
      ASM_REWRITE_TAC[o_THM; MODULE_KAHLER_MODULE] THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
       [MATCH_MP_TAC DERIVATION_COMPOSE THEN EXISTS_TAC
        `module_localization s S (kahler_module (r,s) (h:A->B))` THEN
        ASM_REWRITE_TAC[];
        DERIVATION_ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ring_localization s (S:B->bool)`;
      `ring_fractionate s (S:B->bool) o (h:A->B)`;
      `kahler_module (r,ring_localization s S)
       (ring_fractionate s S o (h:A->B))`;
      `(g:(((B->B)->bool)#B->bool)->(((B#B->bool)->(B#B->bool))->bool)) o
       (v:(((B#B->bool)->(B#B->bool))->bool)->(((B->B)->bool)#B->bool))`;
      `\z:(((B#B->bool)->(B#B->bool))->bool). z`]
     MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
    REWRITE_TAC[o_THM; MODULE_KAHLER_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `module_localization s S (kahler_module (r,s) (h:A->B))` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Base change (Matsumura, section 25; Eisenbud, Proposition 16.4). For      *)
(* r-algebras s and r', and s' = s (x)_r r' as an r'-algebra,                *)
(* Omega_{s'/r'} = s' (x)_s Omega_{s/r}, with 1 (x) dx |-> d(x (x) 1). The   *)
(* inverse comes from the r'-derivation of s' into s' (x)_s Omega_{s/r}      *)
(* that the coproduct property of s' gives through the trivial extension. A  *)
(* derivation D of s into an s'-module M through f: s -> s' gives the ring   *)
(* homomorphism x |-> (f x,D x) from s to s' * M.                            *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION = prove
 (`!r s s' (h:A->B) (f:B->D) (M:C group#(D->C->C)) D.
        ring_homomorphism(s,s') f /\ module s' M /\
        derivation (r,s) h (FST M,\a. SND M (f a)) D
        ==> ring_homomorphism(s,trivial_extension_ring s' M) (\x. f x,D x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRIVIAL_EXTENSION_RING) THEN
  SUBGOAL_THEN `module s (FST(M:C group#(D->C->C)),\a. SND M ((f:B->D) a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `s':D ring`; `f:B->D`;
                   `FST(M:C group#(D->C->C))`; `SND(M:C group#(D->C->C))`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `(FST(M:C group#(D->C->C)),\a. SND M ((f:B->D) a))`;
                 `D:B->C`] DERIVATION_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> rand(concl th) = `f:B->D`)) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; IN_CROSS;
                  PAIR_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DERIVATION_ASM_SIMP_TAC[]);;

let KAHLER_MODULE_BASE_CHANGE = prove
 (`!r s r' (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,r') k
        ==> ?f. module_isomorphism (tensor_ring (r,s,r') (h,k))
                 (base_change_module (s,tensor_ring (r,s,r') (h,k))
                    (tensor_ring_inl (r,s,r') (h,k)) (kahler_module (r,s) h),
                  kahler_module (r',tensor_ring (r,s,r') (h,k))
                    (tensor_ring_inr (r,s,r') (h,k))) f /\
                !x. x IN ring_carrier s
                    ==> f(module_tensor s
                           (algebra_module (s,tensor_ring (r,s,r') (h,k))
                              (tensor_ring_inl (r,s,r') (h,k)),
                            kahler_module (r,s) h)
                           (ring_1(tensor_ring (r,s,r') (h,k)))
                           (kahler_d (r,s) h x)) =
                        kahler_d (r',tensor_ring (r,s,r') (h,k))
                          (tensor_ring_inr (r,s,r') (h,k))
                          (tensor_ring_inl (r,s,r') (h,k) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r':C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r':C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r':C ring`; `h:A->B`; `k:A->C`]
    TENSOR_RING_INL_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s) /\
    (!c. c IN ring_carrier r ==> (k:A->C) c IN ring_carrier r') /\
    (!x. x IN ring_carrier s ==> tensor_ring_inl (r,s,r') (h:A->B,k:A->C) x IN
     ring_carrier(tensor_ring (r,s,r') (h:A->B,k:A->C))) /\
    (!y. y IN ring_carrier r' ==> tensor_ring_inr (r,s,r') (h:A->B,k:A->C) y IN
     ring_carrier(tensor_ring (r,s,r') (h:A->B,k:A->C)))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`r':C ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
                 `tensor_ring_inr (r,s,r') (h:A->B,k:A->C)`]
         DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
                 `tensor_ring_inl (r,s,r') (h:A->B,k:A->C)`;
                 `kahler_module (r,s) (h:A->B)`]
    MODULE_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
                 `tensor_ring_inl (r,s,r') (h:A->B,k:A->C)`;
                 `kahler_module (r,s) (h:A->B)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module s (FST(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                  (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))),
              \a. SND(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                      (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))
              (tensor_ring_inl (r,s,r') (h:A->B,k:A->C) a)) /\
    module s (FST(base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
                  (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
                  (kahler_module (r,s) (h:A->B))),
              \a. SND(base_change_module
                      (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
                      (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
                      (kahler_module (r,s) (h:A->B)))
              (tensor_ring_inl (r,s,r') (h:A->B,k:A->C) a))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `tensor_ring (r,s,r') (h:A->B,k:A->C)` THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `derivation (r,tensor_ring (r,s,r') (h:A->B,k:A->C))
                (tensor_ring_inl (r,s,r') (h:A->B,k:A->C) o (h:A->B))
                (kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                 (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))
                (kahler_d (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                 (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `r':C ring`;
                   `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
                   `tensor_ring_inl (r,s,r') (h:A->B,k:A->C) o (h:A->B)`;
                   `tensor_ring_inr (r,s,r') (h:A->B,k:A->C)`;
                   `kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                    (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))`;
                   `kahler_d (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                    (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))`]
                     DERIVATION_BASE_SUBSET) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`;
    `(FST(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
          (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))),
      \a. SND(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
              (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))
      (tensor_ring_inl (r,s,r') (h:A->B,k:A->C) a))`;
    `kahler_d (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
     (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)) o tensor_ring_inl (r,s,r')
     (h:A->B,k:A->C)`] KAHLER_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`;
                   `tensor_ring (r,s,r') (h:A->B,k:A->C)`; `h:A->B`;
                   `tensor_ring_inl (r,s,r') (h:A->B,k:A->C)`;
                   `kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                    (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))`;
                   `kahler_d (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                    (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))`]
                     DERIVATION_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = kahler_lift (r,s) (h:A->B)
         (FST(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
              (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))),
          \a. SND(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                  (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))
          (tensor_ring_inl (r,s,r') (h:A->B,k:A->C) a))
           (kahler_d (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
            (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)) o tensor_ring_inl
            (r,s,r') (h:A->B,k:A->C))` THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
    `tensor_ring_inl (r,s,r') (h:A->B,k:A->C)`;
    `FST(kahler_module (r,s) (h:A->B))`; `SND(kahler_module (r,s) (h:A->B))`;
    `FST(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
         (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))`;
    `SND(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
         (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))`;
    `u:((B->B)->bool)->((((B#C->A)->bool)->((B#C->A)->bool))->bool)`]
   BASE_CHANGE_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g:((((B#C->A)->bool)#((B->B)->bool)->B)->bool)->
      ((((B#C->A)->bool)->((B#C->A)->bool))->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `derivation (r,s) (h:A->B)
    (FST(base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
         (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
         (kahler_module (r,s) (h:A->B))),
     \a. SND(base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
             (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
             (kahler_module (r,s) (h:A->B)))
     (tensor_ring_inl (r,s,r') (h:A->B,k:A->C) a))
               (module_tensor s
                (algebra_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
                 (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)),kahler_module (r,s)
                 (h:A->B)) (ring_1(tensor_ring (r,s,r') (h:A->B,k:A->C))) o
                kahler_d (r,s) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DERIVATION_COMPOSE THEN EXISTS_TAC
    `kahler_module (r,s) (h:A->B)` THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`; `h:A->B`;
    `tensor_ring_inl (r,s,r') (h:A->B,k:A->C)`;
    `base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
     (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)) (kahler_module (r,s) (h:A->B))`;
    `module_tensor s
     (algebra_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
      (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)),kahler_module (r,s) (h:A->B))
     (ring_1(tensor_ring (r,s,r') (h:A->B,k:A->C))) o kahler_d (r,s) (h:A->B)`]
   RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r',trivial_extension_ring
                      (tensor_ring (r,s,r') (h:A->B,k:A->C))
                      (base_change_module
                       (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
                       (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
                       (kahler_module (r,s) (h:A->B))))
    ((\x. x,group_id(FST(base_change_module
                         (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
                         (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
                         (kahler_module (r,s) (h:A->B))))) o tensor_ring_inr
     (r,s,r') (h:A->B,k:A->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
    `tensor_ring (r,s,r') (h:A->B,k:A->C)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `r':C ring`;
    `trivial_extension_ring (tensor_ring (r,s,r') (h:A->B,k:A->C))
     (base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
      (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
      (kahler_module (r,s) (h:A->B)))`; `h:A->B`; `k:A->C`;
    `\c. tensor_ring_inl (r,s,r') (h:A->B,k:A->C) ((h:A->B) c),
     group_id(FST(base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
                  (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
                  (kahler_module (r,s) (h:A->B))))`;
    `\x. tensor_ring_inl (r,s,r') (h:A->B,k:A->C) x,
     (module_tensor s
      (algebra_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
       (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)),kahler_module (r,s) (h:A->B))
      (ring_1(tensor_ring (r,s,r') (h:A->B,k:A->C))) o kahler_d (r,s)
      (h:A->B)) x`;
    `(\x. x,group_id(FST(base_change_module
                         (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
                         (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
                         (kahler_module (r,s) (h:A->B))))) o tensor_ring_inr
     (r,s,r') (h:A->B,k:A->C)`] TENSOR_RING_UNIVERSAL) THEN
  REWRITE_TAC[algebra_homomorphism] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [DERIVATION_ASM_SIMP_TAC[];
      REWRITE_TAC[o_THM; PAIR_EQ] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `q:((B#C->A)->bool)->
      (((B#C->A)->bool)#((((B#C->A)->bool)#((B->B)->bool)->B)->bool))`
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))
     (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,s,r') (h:A->B,k:A->C))
        ==> FST((q:((B#C->A)->bool)->
                   (((B#C->A)->bool)#
                    ((((B#C->A)->bool)#((B->B)->bool)->B)->bool))) z) = z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `r':C ring`;
      `tensor_ring (r,s,r') (h:A->B,k:A->C)`; `h:A->B`; `k:A->C`;
      `FST o (q:((B#C->A)->bool)->
                 (((B#C->A)->bool)#
                  ((((B#C->A)->bool)#((B->B)->bool)->B)->bool)))`;
      `I:((B#C->A)->bool)->((B#C->A)->bool)`]
     RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
    ASM_SIMP_TAC[o_THM; I_THM; RING_HOMOMORPHISM_I] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `trivial_extension_ring (tensor_ring (r,s,r') (h:A->B,k:A->C))
       (base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
        (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
        (kahler_module (r,s) (h:A->B)))` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `derivation (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
    (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))
    (base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
     (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)) (kahler_module (r,s) (h:A->B)))
               (SND o (q:((B#C->A)->bool)->
                         (((B#C->A)->bool)#
                          ((((B#C->A)->bool)#((B->B)->bool)->B)->bool))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_DERIVATION THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r':C ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
    `tensor_ring_inr (r,s,r') (h:A->B,k:A->C)`;
    `base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
     (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)) (kahler_module (r,s) (h:A->B))`;
    `SND o (q:((B#C->A)->bool)->
               (((B#C->A)->bool)#
                ((((B#C->A)->bool)#((B->B)->bool)->B)->bool)))`]
   KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = kahler_lift (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
    (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))
    (base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
     (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)) (kahler_module (r,s) (h:A->B)))
      (SND o (q:((B#C->A)->bool)->
                 (((B#C->A)->bool)#
                  ((((B#C->A)->bool)#((B->B)->bool)->B)->bool))))` THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  EXISTS_TAC
   `g:((((B#C->A)->bool)#((B->B)->bool)->B)->bool)->
      ((((B#C->A)->bool)->((B#C->A)->bool))->bool)` THEN
  CONJ_TAC THENL [ALL_TAC; DERIVATION_ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`tensor_ring (r,s,r') (h:A->B,k:A->C)`;
    `base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
     (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)) (kahler_module (r,s) (h:A->B))`;
    `kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
     (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))`;
    `g:((((B#C->A)->bool)#((B->B)->bool)->B)->bool)->
       ((((B#C->A)->bool)->((B#C->A)->bool))->bool)`;
    `v:((((B#C->A)->bool)->((B#C->A)->bool))->bool)->
       ((((B#C->A)->bool)#((B->B)->bool)->B)->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!w. w IN group_carrier(FST(kahler_module (r,s) (h:A->B)))
          ==> (v:((((B#C->A)->bool)->((B#C->A)->bool))->bool)->
                   ((((B#C->A)->bool)#((B->B)->bool)->B)->bool)) (u w) =
              module_tensor s (algebra_module
                               (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
                               (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)),
                               kahler_module (r,s) (h:A->B))
                (ring_1(tensor_ring (r,s,r') (h:A->B,k:A->C))) w`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `h:A->B`;
        `(FST(base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
              (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
              (kahler_module (r,s) (h:A->B))),
          \a. SND(base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
                  (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
                  (kahler_module (r,s) (h:A->B)))
          (tensor_ring_inl (r,s,r') (h:A->B,k:A->C) a))`;
        `(v:((((B#C->A)->bool)->((B#C->A)->bool))->bool)->
             ((((B#C->A)->bool)#((B->B)->bool)->B)->bool)) o
         (u:((B->B)->bool)->((((B#C->A)->bool)->((B#C->A)->bool))->bool))`;
        `module_tensor s
         (algebra_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
          (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)),kahler_module (r,s)
          (h:A->B)) (ring_1(tensor_ring (r,s,r') (h:A->B,k:A->C)))`]
       MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
      ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(FST(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                         (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))),
                     \a. SND(kahler_module
                             (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                             (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))
                     (tensor_ring_inl (r,s,r') (h:A->B,k:A->C) a))` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`s:B ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
          `tensor_ring_inl (r,s,r') (h:A->B,k:A->C)`;
          `FST(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
               (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))`;
          `SND(kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
               (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))`;
          `FST(base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
               (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
               (kahler_module (r,s) (h:A->B)))`;
          `SND(base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
               (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
               (kahler_module (r,s) (h:A->B)))`;
          `v:((((B#C->A)->bool)->((B#C->A)->bool))->bool)->
             ((((B#C->A)->bool)#((B->B)->bool)->B)->bool)`]
         MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
        ASM_REWRITE_TAC[PAIR];
        ASM_SIMP_TAC[o_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`s:B ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
      `tensor_ring_inl (r,s,r') (h:A->B,k:A->C)`;
      `FST(kahler_module (r,s) (h:A->B))`; `SND(kahler_module (r,s) (h:A->B))`;
      `FST(base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
           (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
           (kahler_module (r,s) (h:A->B)))`;
      `SND(base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
           (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
           (kahler_module (r,s) (h:A->B)))`;
      `(v:((((B#C->A)->bool)->((B#C->A)->bool))->bool)->
           ((((B#C->A)->bool)#((B->B)->bool)->B)->bool)) o
       (g:((((B#C->A)->bool)#((B->B)->bool)->B)->bool)->
           ((((B#C->A)->bool)->((B#C->A)->bool))->bool))`;
      `\z:((((B#C->A)->bool)#((B->B)->bool)->B)->bool). z`]
        BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
    ASM_REWRITE_TAC[PAIR; o_THM; MODULE_KAHLER_MODULE;
                    MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
       (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `!z. z IN ring_carrier(tensor_ring (r,s,r') (h:A->B,k:A->C))
          ==> (g:((((B#C->A)->bool)#((B->B)->bool)->B)->bool)->
                   ((((B#C->A)->bool)->((B#C->A)->bool))->bool))
              (SND((q:((B#C->A)->bool)->
                      (((B#C->A)->bool)#
                       ((((B#C->A)->bool)#((B->B)->bool)->B)->bool))) z)) =
              kahler_d (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)) z`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `derivation (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
        (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))
        (kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
         (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)))
                   ((g:((((B#C->A)->bool)#((B->B)->bool)->B)->bool)->
                        ((((B#C->A)->bool)->((B#C->A)->bool))->bool)) o SND o
                    (q:((B#C->A)->bool)->
                        (((B#C->A)->bool)#
                         ((((B#C->A)->bool)#((B->B)->bool)->B)->bool))))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC DERIVATION_COMPOSE THEN EXISTS_TAC
        `base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
         (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
         (kahler_module (r,s) (h:A->B))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`r':C ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
        `tensor_ring_inr (r,s,r') (h:A->B,k:A->C)`;
        `kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
         (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))`;
        `(g:((((B#C->A)->bool)#((B->B)->bool)->B)->bool)->
             ((((B#C->A)->bool)->((B#C->A)->bool))->bool)) o SND o
         (q:((B#C->A)->bool)->
             (((B#C->A)->bool)#((((B#C->A)->bool)#((B->B)->bool)->B)->bool)))`;
        `kahler_d (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
         (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))`]
       SUBRING_OF_DERIVATION_EQUALITIES) THEN
      ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`tensor_ring (r,s,r') (h:A->B,k:A->C)`;
        `{x | x IN ring_carrier(tensor_ring (r,s,r') (h:A->B,k:A->C)) /\
              ((g:((((B#C->A)->bool)#((B->B)->bool)->B)->bool)->
                   ((((B#C->A)->bool)->((B#C->A)->bool))->bool)) o SND o
               (q:((B#C->A)->bool)->
                   (((B#C->A)->bool)#
                    ((((B#C->A)->bool)#((B->B)->bool)->B)->bool)))) x =
              kahler_d (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)) x}`;
        `IMAGE (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)) (ring_carrier s) UNION
         IMAGE (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)) (ring_carrier r')`]
       SUBRING_GENERATED_MINIMAL) THEN
      ASM_SIMP_TAC[TENSOR_RING_SUBRING_GENERATED] THEN ANTS_TAC THENL
       [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [DERIVATION_ASM_SIMP_TAC[o_THM]; DERIVATION_ASM_SIMP_TAC[]];
        SIMP_TAC[SUBSET; IN_ELIM_THM; o_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r':C ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
      `tensor_ring_inr (r,s,r') (h:A->B,k:A->C)`;
      `kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
       (tensor_ring_inr (r,s,r') (h:A->B,k:A->C))`;
      `(g:((((B#C->A)->bool)#((B->B)->bool)->B)->bool)->
           ((((B#C->A)->bool)->((B#C->A)->bool))->bool)) o
       (v:((((B#C->A)->bool)->((B#C->A)->bool))->bool)->
           ((((B#C->A)->bool)#((B->B)->bool)->B)->bool))`;
      `\z:((((B#C->A)->bool)->((B#C->A)->bool))->bool). z`]
     MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
    REWRITE_TAC[o_THM; MODULE_KAHLER_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
       (tensor_ring_inl (r,s,r') (h:A->B,k:A->C))
       (kahler_module (r,s) (h:A->B))` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental exact sequences in tensor form (Matsumura 25.1, 25.2;     *)
(* Eisenbud 16.2, 16.3). For r -> s -> t, the t-linear map                   *)
(* t (x)_s Omega_{s/r} -> Omega_{t/r}, 1 (x) dy |-> d(g y), has image the    *)
(* kernel of Omega_{t/r} -> Omega_{t/s}. For t = s/j, the map                *)
(* t (x)_s Omega_{s/r} -> Omega_{t/r} is onto, with kernel spanned by the    *)
(* 1 (x) dx, x IN j, the image of j/j^2. Both come from                      *)
(* BASE_CHANGE_MODULE_UNIVERSAL and the span forms; when s -> t is onto,     *)
(* every element of t (x)_s M is 1 (x) x                                     *)
(* (BASE_CHANGE_MODULE_RING_EPIMORPHISM, tensor.ml).                         *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_FIRST_FUNDAMENTAL_TENSOR = prove
 (`!r s t (h:A->B) (g:B->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,t) g
        ==> ?f. module_homomorphism t
                 (base_change_module (s,t) g (kahler_module (r,s) h),
                  kahler_module (r,t) (g o h)) f /\
                (!y. y IN ring_carrier s
                     ==> f(module_tensor s
                            (algebra_module (s,t) g,kahler_module (r,s) h)
                            (ring_1 t) (kahler_d (r,s) h y)) =
                         kahler_d (r,t) (g o h) (g y)) /\
                group_image
                 (FST(base_change_module (s,t) g (kahler_module (r,s) h)),
                  FST(kahler_module (r,t) (g o h))) f =
                group_kernel
                 (FST(kahler_module (r,t) (g o h)),FST(kahler_module (s,t) g))
                 (kahler_lift (r,t) (g o h) (kahler_module (s,t) g)
                              (kahler_d (s,t) g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,t) ((g:B->C) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `g:B->C`]
    KAHLER_MODULE_FIRST_FUNDAMENTAL) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))
    (LABEL_TAC "ker")) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier s ==> (g:B->C) x IN ring_carrier t`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (h:A->B)`]
    DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`] DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`;
                 `kahler_module (r,s) (h:A->B)`]
    MODULE_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`;
                 `kahler_module (r,s) (h:A->B)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(kahler_module (r,s) (h:A->B))) ==> module_tensor
    s (algebra_module (s,t) (g:B->C),kahler_module (r,s) (h:A->B)) (ring_1 t)
    w IN group_carrier(FST(base_change_module (s,t) (g:B->C)
                           (kahler_module (r,s) (h:A->B))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [MODULE_HOMOMORPHISM_GEN] o check
        (fun th -> rand(concl th) =
         `module_tensor s
          (algebra_module (s,t) (g:B->C),kahler_module (r,s) (h:A->B))
          (ring_1 t)`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module s (FST(kahler_module (r,t) ((g:B->C) o (h:A->B))),
              \a. SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))
              ((g:B->C) a)) /\
    module s (FST(kahler_module (s,t) (g:B->C)),
              \a. SND(kahler_module (s,t) (g:B->C)) ((g:B->C) a))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `t:C ring` THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`;
    `(FST(kahler_module (r,t) ((g:B->C) o (h:A->B))),
      \a. SND(kahler_module (r,t) ((g:B->C) o (h:A->B))) ((g:B->C) a))`;
    `kahler_d (r,t) ((g:B->C) o (h:A->B)) o (g:B->C)`]
   KAHLER_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `g:B->C`;
                   `kahler_module (r,t) ((g:B->C) o (h:A->B))`;
                   `kahler_d (r,t) ((g:B->C) o (h:A->B))`]
                     DERIVATION_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = kahler_lift (r,s) (h:A->B)
         (FST(kahler_module (r,t) ((g:B->C) o (h:A->B))),
          \a. SND(kahler_module (r,t) ((g:B->C) o (h:A->B))) ((g:B->C) a))
           (kahler_d (r,t) ((g:B->C) o (h:A->B)) o g)` THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `t:C ring`; `(g:B->C) o (h:A->B)`;
    `kahler_module (s,t) (g:B->C)`;
    `kahler_d (s,t) (g:B->C)`] KAHLER_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`;
                   `(g:B->C) o (h:A->B)`; `g:B->C`;
                   `kahler_module (s,t) (g:B->C)`;
                   `kahler_d (s,t) (g:B->C)`] DERIVATION_BASE_SUBSET) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `t:C ring`; `g:B->C`; `FST(kahler_module (r,s) (h:A->B))`;
    `SND(kahler_module (r,s) (h:A->B))`;
    `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
    `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
    `u:((B->B)->bool)->((C->C)->bool)`] BASE_CHANGE_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((C#((B->B)->bool)->B)->bool)->((C->C)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  EXISTS_TAC `f:((C#((B->B)->bool)->B)->bool)->((C->C)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [DERIVATION_ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REMOVE_THEN "ker" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier(FST(kahler_module (r,s) (h:A->B)))
          ==> kahler_lift (r,t) ((g:B->C) o (h:A->B)) (kahler_module (s,t) g)
            (kahler_d (s,t) g) ((u:((B->B)->bool)->((C->C)->bool)) w) =
            group_id(FST(kahler_module (s,t) (g:B->C)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `h:A->B`;
        `(FST(kahler_module (s,t) (g:B->C)),
          \a. SND(kahler_module (s,t) (g:B->C)) ((g:B->C) a))`;
        `kahler_lift (r,t) ((g:B->C) o (h:A->B)) (kahler_module (s,t) g)
         (kahler_d (s,t) g) o (u:((B->B)->bool)->((C->C)->bool))`;
        `\z:((B->B)->bool). group_id(FST(kahler_module (s,t) (g:B->C)))`]
       MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
      ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(FST(kahler_module (r,t) ((g:B->C) o (h:A->B))),
                     \a. SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))
                     ((g:B->C) a))` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`s:B ring`; `t:C ring`; `g:B->C`;
          `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
          `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
          `FST(kahler_module (s,t) (g:B->C))`;
          `SND(kahler_module (s,t) (g:B->C))`;
          `kahler_lift (r,t) ((g:B->C) o (h:A->B)) (kahler_module (s,t) g)
           (kahler_d (s,t) g)`]
         MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
        ASM_REWRITE_TAC[PAIR];
        MP_TAC(ISPECL
         [`s:B ring`; `kahler_module (r,s) (h:A->B)`;
          `(FST(kahler_module (s,t) (g:B->C)),
            \a. SND(kahler_module (s,t) (g:B->C)) ((g:B->C) a))`]
         MODULE_HOMOMORPHISM_ZERO) THEN
        ASM_REWRITE_TAC[FST];
        DERIVATION_ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`s:B ring`; `t:C ring`; `g:B->C`; `FST(kahler_module (r,s) (h:A->B))`;
      `SND(kahler_module (r,s) (h:A->B))`;
      `FST(kahler_module (s,t) (g:B->C))`; `SND(kahler_module (s,t) (g:B->C))`;
      `kahler_lift (r,t) ((g:B->C) o (h:A->B)) (kahler_module (s,t) g)
       (kahler_d (s,t) g) o (f:((C#((B->B)->bool)->B)->bool)->((C->C)->bool))`;
      `\z:((C#((B->B)->bool)->B)->bool). group_id(FST(kahler_module (s,t)
                                                      (g:B->C)))`]
        BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
    ASM_REWRITE_TAC[PAIR; o_THM; MODULE_KAHLER_MODULE] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
        `kahler_module (r,t) ((g:B->C) o (h:A->B))` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_ZERO THEN
        REWRITE_TAC[MODULE_KAHLER_MODULE];
        ASM_SIMP_TAC[]];
      DISCH_TAC] THEN
    REWRITE_TAC[SUBSET; group_image; group_kernel; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [MODULE_HOMOMORPHISM_GEN] o
     check (fun th -> rand(concl th) =
            `f:((C#((B->B)->bool)->B)->bool)->((C->C)->bool)`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`t:C ring`; `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
    `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`] MODULE_SPAN_MINIMAL)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`t:C ring`; `FST(base_change_module (s,t) (g:B->C)
                       (kahler_module (r,s) (h:A->B)))`;
      `SND(base_change_module (s,t) (g:B->C) (kahler_module (r,s) (h:A->B)))`;
      `FST(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `SND(kahler_module (r,t) ((g:B->C) o (h:A->B)))`;
      `f:((C#((B->B)->bool)->B)->bool)->((C->C)->bool)`]
        SUBMODULE_GROUP_IMAGE) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; group_image; IN_IMAGE] THEN
    X_GEN_TAC `z:((C->C)->bool)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `module_tensor s
                (algebra_module (s,t) (g:B->C),kahler_module (r,s) (h:A->B))
                (ring_1 t) (kahler_d (r,s) (h:A->B) y)` THEN
    DERIVATION_ASM_SIMP_TAC[]]);;

let KAHLER_MODULE_SECOND_FUNDAMENTAL_TENSOR = prove
 (`!r s (h:A->B) j.
        ring_homomorphism(r,s) h /\ ring_ideal s j
        ==> ?f. module_epimorphism (quotient_ring s j)
                 (base_change_module (s,quotient_ring s j) (ring_coset s j)
                                     (kahler_module (r,s) h),
                  kahler_module (r,quotient_ring s j) (ring_coset s j o h)) f /\
                (!x. x IN ring_carrier s
                     ==> f(module_tensor s
                            (algebra_module (s,quotient_ring s j)
                                            (ring_coset s j),
                             kahler_module (r,s) h)
                            (ring_1(quotient_ring s j)) (kahler_d (r,s) h x)) =
                         kahler_d (r,quotient_ring s j) (ring_coset s j o h)
                                  (ring_coset s j x)) /\
                group_kernel
                 (FST(base_change_module (s,quotient_ring s j) (ring_coset s j)
                                         (kahler_module (r,s) h)),
                  FST(kahler_module (r,quotient_ring s j)
                                    (ring_coset s j o h))) f =
                module_span (quotient_ring s j)
                 (base_change_module (s,quotient_ring s j) (ring_coset s j)
                                     (kahler_module (r,s) h))
                 {module_tensor s
                   (algebra_module (s,quotient_ring s j) (ring_coset s j),
                    kahler_module (r,s) h)
                   (ring_1(quotient_ring s j)) (kahler_d (r,s) h x) |
                  x | x IN j}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!x. x IN j ==> ring_coset s j x = ring_0(quotient_ring s (j:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_0] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `j:B->bool`; `x:B`] RING_COSET_EQ_IDEAL) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,quotient_ring s (j:B->bool))
    (ring_coset s (j:B->bool) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[MODULE_EPIMORPHISM_GEN; FST]
   (ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `j:B->bool`]
     KAHLER_MODULE_SECOND_FUNDAMENTAL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring s (j:B->bool)`;
                 `ring_coset s (j:B->bool) o (h:A->B)`]
         DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (j:B->bool)`;
                 `ring_coset s (j:B->bool)`; `kahler_module (r,s) (h:A->B)`]
    MODULE_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (j:B->bool)`;
                 `ring_coset s (j:B->bool)`; `kahler_module (r,s) (h:A->B)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(kahler_module (r,s) (h:A->B))) ==> module_tensor
    s (algebra_module (s,quotient_ring s j) (ring_coset s (j:B->bool)),
       kahler_module (r,s) (h:A->B)) (ring_1(quotient_ring s j)) w IN
    group_carrier(FST(base_change_module (s,quotient_ring s j)
                      (ring_coset s (j:B->bool))
                      (kahler_module (r,s) (h:A->B))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [MODULE_HOMOMORPHISM_GEN] o check
        (fun th -> rand(concl th) =
         `module_tensor s
          (algebra_module (s,quotient_ring s j) (ring_coset s (j:B->bool)),
           kahler_module (r,s) (h:A->B)) (ring_1(quotient_ring s j))`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module s (FST(kahler_module (r,quotient_ring s j)
                  (ring_coset s j o (h:A->B))),
              \a. SND(kahler_module (r,quotient_ring s j)
                      (ring_coset s j o (h:A->B)))
              (ring_coset s (j:B->bool) a)) /\
    module s (FST(base_change_module (s,quotient_ring s j)
                  (ring_coset s (j:B->bool)) (kahler_module (r,s) (h:A->B))),
              \a. SND(base_change_module (s,quotient_ring s j)
                      (ring_coset s (j:B->bool)) (kahler_module (r,s) (h:A->B)))
              (ring_coset s (j:B->bool) a))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `quotient_ring s (j:B->bool)` THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`;
    `(FST(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B))),
      \a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))
      (ring_coset s (j:B->bool) a))`;
    `kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B)) o ring_coset s
     (j:B->bool)`] KAHLER_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `quotient_ring s (j:B->bool)`;
                   `h:A->B`; `ring_coset s (j:B->bool)`;
                   `kahler_module (r,quotient_ring s j)
                    (ring_coset s j o (h:A->B))`;
                   `kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B))`]
                     DERIVATION_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[o_THM] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `quotient_ring s (j:B->bool)`; `ring_coset s (j:B->bool)`;
    `FST(kahler_module (r,s) (h:A->B))`; `SND(kahler_module (r,s) (h:A->B))`;
    `FST(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
    `SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
    `kahler_lift (r,s) (h:A->B)
     (FST(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B))),
      \a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))
      (ring_coset s j a))
     (kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B)) o ring_coset s
      j)`] BASE_CHANGE_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f:((((B->bool)#((B->B)->bool))->B)->bool)->
      (((B->bool)->(B->bool))->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  EXISTS_TAC
   `f:((((B->bool)#((B->B)->bool))->B)->bool)->
      (((B->bool)->(B->bool))->bool)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [MODULE_HOMOMORPHISM_GEN] o
       check (fun th -> rand(concl th) =
                        `f:((((B->bool)#((B->B)->bool))->B)->bool)->
                           (((B->bool)->(B->bool))->bool)`)) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM] THEN SIMP_TAC[];
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) &&
                         rand(concl th) =
                           `group_carrier(FST(kahler_module
                                              (r,quotient_ring s j)
                                              (ring_coset s j o
                                               (h:A->B))))`)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
      X_GEN_TAC `w:((B->B)->bool)` THEN DISCH_TAC THEN EXISTS_TAC
        `module_tensor s
         (algebra_module (s,quotient_ring s j) (ring_coset s (j:B->bool)),
          kahler_module (r,s) (h:A->B)) (ring_1(quotient_ring s j)) w` THEN
      ASM_SIMP_TAC[]];
    DERIVATION_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `z:((((B->bool)#((B->B)->bool))->B)->bool)` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (j:B->bool)`;
                   `ring_coset s (j:B->bool)`;
                   `FST(kahler_module (r,s) (h:A->B))`;
                   `SND(kahler_module (r,s) (h:A->B))`;
                   `z:((((B->bool)#((B->B)->bool))->B)->bool)`]
                     BASE_CHANGE_MODULE_RING_EPIMORPHISM) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:((B->B)->bool)` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `(w:((B->B)->bool)) IN group_kernel
      (FST(kahler_module (r,s) (h:A->B)),
       FST(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B))))
      (kahler_lift (r,s) (h:A->B)
       (FST(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B))),
        \a. SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))
        (ring_coset s j a))
       (kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B)) o
        ring_coset s j))`
    MP_TAC THENL
     [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                     rand(concl th) =
                       `group_id(FST(kahler_module (r,quotient_ring s j)
                                     (ring_coset s j o (h:A->B))))`)) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `module_span s (kahler_module (r,s) (h:A->B))
      ({SND(kahler_module (r,s) (h:A->B)) a z | a,z | a IN j /\ z IN
        group_carrier(FST(kahler_module (r,s) (h:A->B)))} UNION
       {kahler_d (r,s) (h:A->B) x | x | x IN j}) SUBSET
      {w | w IN group_carrier(FST(kahler_module (r,s) (h:A->B))) /\
       module_tensor s (algebra_module (s,quotient_ring s j)
                        (ring_coset s (j:B->bool)),kahler_module (r,s) (h:A->B))
       (ring_1(quotient_ring s j)) w IN module_span
       (quotient_ring s (j:B->bool))
       (base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
        (kahler_module (r,s) (h:A->B)))
       {module_tensor s
        (algebra_module (s,quotient_ring s j) (ring_coset s (j:B->bool)),
         kahler_module (r,s) (h:A->B)) (ring_1(quotient_ring s j))
        (kahler_d (r,s) h x) | x | x IN j}}`
    MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SMT_TAC[]] THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
      `SND(kahler_module (r,s) (h:A->B))`] MODULE_SPAN_MINIMAL)) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
        `SND(kahler_module (r,s) (h:A->B))`;
        `FST(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
             (kahler_module (r,s) (h:A->B)))`;
        `\a. SND(base_change_module (s,quotient_ring s j)
                 (ring_coset s (j:B->bool)) (kahler_module (r,s) (h:A->B)))
         (ring_coset s (j:B->bool) a)`;
        `module_tensor s
         (algebra_module (s,quotient_ring s j) (ring_coset s (j:B->bool)),
          kahler_module (r,s) (h:A->B)) (ring_1(quotient_ring s j))`;
        `module_span (quotient_ring s (j:B->bool))
         (base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
          (kahler_module (r,s) (h:A->B)))
         {module_tensor s
          (algebra_module (s,quotient_ring s j) (ring_coset s (j:B->bool)),
           kahler_module (r,s) (h:A->B)) (ring_1(quotient_ring s j))
          (kahler_d (r,s) h x) | x | x IN j}`]
       SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
      ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
      MP_TAC(ISPECL
       [`s:B ring`; `quotient_ring s (j:B->bool)`; `ring_coset s (j:B->bool)`;
        `FST(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
             (kahler_module (r,s) (h:A->B)))`;
        `SND(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
             (kahler_module (r,s) (h:A->B)))`;
        `module_span (quotient_ring s (j:B->bool))
         (base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
          (kahler_module (r,s) (h:A->B)))
         {module_tensor s
          (algebra_module (s,quotient_ring s j) (ring_coset s (j:B->bool)),
           kahler_module (r,s) (h:A->B)) (ring_1(quotient_ring s j))
          (kahler_d (r,s) h x) | x | x IN j}`]
       SUBMODULE_RESTRICT_SCALARS) THEN
      ASM_SIMP_TAC[PAIR; SUBMODULE_MODULE_SPAN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`quotient_ring s (j:B->bool)`;
      `FST(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
           (kahler_module (r,s) (h:A->B)))`;
      `SND(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
           (kahler_module (r,s) (h:A->B)))`;
      `module_span (quotient_ring s (j:B->bool))
       (base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
        (kahler_module (r,s) (h:A->B)))
       {module_tensor s
        (algebra_module (s,quotient_ring s j) (ring_coset s (j:B->bool)),
         kahler_module (r,s) (h:A->B)) (ring_1(quotient_ring s j))
        (kahler_d (r,s) h x) | x | x IN j}`]
     SUBMODULE_CLOSED) THEN
    ASM_SIMP_TAC[PAIR; SUBMODULE_MODULE_SPAN] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring s (j:B->bool)`;
      `FST(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
           (kahler_module (r,s) (h:A->B)))`;
      `SND(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
           (kahler_module (r,s) (h:A->B)))`;
      `{module_tensor s
        (algebra_module (s,quotient_ring s j) (ring_coset s (j:B->bool)),
         kahler_module (r,s) (h:A->B)) (ring_1(quotient_ring s j))
        (kahler_d (r,s) h x) | x | x IN j}`] MODULE_SPAN_SUPERSET) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN DERIVATION_ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `v:((B->B)->bool)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
       [MODULE_HOMOMORPHISM_GEN] o
       check (fun th -> rand(concl th) =
              `module_tensor s
               (algebra_module (s,quotient_ring s j) (ring_coset s (j:B->bool)),
                kahler_module (r,s) (h:A->B))
               (ring_1(quotient_ring s j))`)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
      ASM_SIMP_TAC[FST; SND] THEN DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(ISPECL [`quotient_ring s (j:B->bool)`;
                     `FST(base_change_module (s,quotient_ring s j)
                          (ring_coset s (j:B->bool))
                          (kahler_module (r,s) (h:A->B)))`;
                     `SND(base_change_module (s,quotient_ring s j)
                          (ring_coset s (j:B->bool))
                          (kahler_module (r,s) (h:A->B)))`] MODULE_0_SMUL) THEN
      ASM_SIMP_TAC[PAIR];
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`quotient_ring s (j:B->bool)`;
      `FST(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
           (kahler_module (r,s) (h:A->B)))`;
      `SND(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
           (kahler_module (r,s) (h:A->B)))`] MODULE_SPAN_MINIMAL)) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`quotient_ring s (j:B->bool)`;
        `FST(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
             (kahler_module (r,s) (h:A->B)))`;
        `SND(base_change_module (s,quotient_ring s j) (ring_coset s (j:B->bool))
             (kahler_module (r,s) (h:A->B)))`;
        `FST(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
        `SND(kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
        `f:((((B->bool)#((B->B)->bool))->B)->bool)->
           (((B->bool)->(B->bool))->bool)`]
       SUBMODULE_GROUP_KERNEL) THEN
      ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; group_kernel] THEN
      X_GEN_TAC `y:((((B->bool)#((B->B)->bool))->B)->bool)` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN DERIVATION_ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Finite generation. If s is generated as a ring by the image of r and a    *)
(* set b, then Omega_{s/r} is spanned by the dx, x IN b, since the y with dy *)
(* in that span form a subring of s. So Omega_{s/r} is a finitely generated  *)
(* s-module when s is a finite-type r-algebra.                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_KAHLER_D_GENERATORS = prove
 (`!r s (h:A->B) b.
        ring_homomorphism(r,s) h /\ b SUBSET ring_carrier s /\
        subring_generated s (IMAGE h (ring_carrier r) UNION b) = s
        ==> module_span s (kahler_module (r,s) h)
             {kahler_d (r,s) h x | x | x IN b} =
            group_carrier(FST(kahler_module (r,s) h))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                 `SND(kahler_module (r,s) (h:A->B))`;
                 `module_span s (kahler_module (r,s) (h:A->B))
                  {kahler_d (r,s) h x | x | x IN b}`]
    SUBMODULE_CLOSED) THEN
  ASM_SIMP_TAC[PAIR; MODULE_KAHLER_MODULE; SUBMODULE_MODULE_SPAN] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                 `SND(kahler_module (r,s) (h:A->B))`;
                 `{kahler_d (r,s) (h:A->B) x | x | x IN b}`]
    MODULE_SPAN_SUPERSET) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN DERIVATION_ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier s /\ kahler_d (r,s) (h:A->B) y IN module_span s
     (kahler_module (r,s) (h:A->B)) {kahler_d (r,s) h x | x | x IN b}}
    subring_of s`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                   `kahler_module (r,s) (h:A->B)`;
                   `kahler_d (r,s) (h:A->B)`] DERIVATION_1) THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN DISCH_TAC THEN
    REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
    DERIVATION_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `{y | y IN ring_carrier s /\ kahler_d (r,s) (h:A->B) y IN
                  module_span s (kahler_module (r,s) (h:A->B))
                  {kahler_d (r,s) h x | x | x IN b}}`;
    `IMAGE (h:A->B) (ring_carrier r) UNION b`] SUBRING_GENERATED_MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DERIVATION_ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                   `SND(kahler_module (r,s) (h:A->B))`;
                   `{kahler_d (r,s) (h:A->B) x | x | x IN b}`]
      MODULE_SPAN_SUBSET) THEN
    REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
    GEN_REWRITE_TAC LAND_CONV [GSYM MODULE_SPAN_KAHLER_D] THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
      `SND(kahler_module (r,s) (h:A->B))`] MODULE_SPAN_MINIMAL)) THEN
    ASM_SIMP_TAC[MODULE_KAHLER_MODULE; SUBMODULE_MODULE_SPAN] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let FINITELY_GENERATED_KAHLER_MODULE = prove
 (`!r s (h:A->B).
        finite_type_algebra (r,s) h
        ==> finitely_generated_module s (kahler_module (r,s) h)`,
  REWRITE_TAC[finite_type_algebra] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN
  REWRITE_TAC[finitely_generated_module] THEN REWRITE_TAC[PAIR] THEN
  EXISTS_TAC `{kahler_d (r,s) (h:A->B) x | x | x IN b}` THEN REPEAT
    CONJ_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE];
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN DERIVATION_ASM_SIMP_TAC[];
    MATCH_MP_TAC MODULE_SPAN_KAHLER_D_GENERATORS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Partial derivatives of polynomials. poly_partial r s v is the             *)
(* r-derivation of r[X_s] into itself with X_v |-> 1 and X_w |-> 0 for       *)
(* w <> v, chosen through POLY_RING_DERIVATION_EXISTS (it is unique, by      *)
(* POLY_RING_DERIVATION_EQ). It vanishes on the polynomials that do not      *)
(* involve X_v, so p |-> (f(partial p/partial X_v))_v is a derivation into a *)
(* free module for any ring homomorphism f, and the coordinates of dp in the *)
(* basis dX_v of Omega_{r[X_s]/r} are the partials of p: dp is the sum of    *)
(* the (partial p/partial X_v) dX_v.                                         *)
(* ------------------------------------------------------------------------- *)

let poly_partial = new_definition
 `poly_partial (r:A ring) (s:V->bool) (v:V) =
        @D. derivation (r,poly_ring r s) (poly_const r)
                       (ring_module(poly_ring r s)) D /\
            !w. w IN s
                ==> D(poly_var r w) =
                    if w = v then ring_1(poly_ring r s)
                    else ring_0(poly_ring r s)`;;

let POLY_PARTIAL = prove
 (`!(r:A ring) (s:V->bool) v.
        derivation (r,poly_ring r s) (poly_const r)
                   (ring_module(poly_ring r s)) (poly_partial r s v) /\
        !w. w IN s
            ==> poly_partial r s v (poly_var r w) =
                if w = v then ring_1(poly_ring r s) else ring_0(poly_ring r s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly_partial] THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC POLY_RING_DERIVATION_EXISTS THEN
  REWRITE_TAC[MODULE_RING_MODULE] THEN
  REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let POLY_PARTIAL_CLAUSES = prove
 (`(!r s (v:V) p.
        p IN ring_carrier(poly_ring r s)
        ==> poly_partial r s v p IN ring_carrier(poly_ring (r:A ring) s)) /\
   (!r s (v:V) p q.
        p IN ring_carrier(poly_ring r s) /\ q IN ring_carrier(poly_ring r s)
        ==> poly_partial r s v (ring_add (poly_ring (r:A ring) s) p q) =
            ring_add (poly_ring r s) (poly_partial r s v p)
                                     (poly_partial r s v q)) /\
   (!r s (v:V) p q.
        p IN ring_carrier(poly_ring r s) /\ q IN ring_carrier(poly_ring r s)
        ==> poly_partial r s v (ring_mul (poly_ring (r:A ring) s) p q) =
            ring_add (poly_ring r s)
             (ring_mul (poly_ring r s) p (poly_partial r s v q))
             (ring_mul (poly_ring r s) q (poly_partial r s v p))) /\
   (!r s (v:V) c.
        c IN ring_carrier r
        ==> poly_partial r s v (poly_const (r:A ring) c) =
            ring_0(poly_ring r s)) /\
   (!r s (v:V) w.
        w IN s
        ==> poly_partial r s v (poly_var (r:A ring) w) =
            if w = v then ring_1(poly_ring r s) else ring_0(poly_ring r s))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `v:V`] POLY_PARTIAL) THEN
  REWRITE_TAC[derivation; ring_module; RING_ADDITIVE_GROUP; FST; SND] THEN
  SIMP_TAC[]);;

let POLY_PARTIAL_NEG = prove
 (`!(r:A ring) (s:V->bool) v p.
        p IN ring_carrier(poly_ring r s)
        ==> poly_partial r s v (ring_neg (poly_ring r s) p) =
            ring_neg (poly_ring r s) (poly_partial r s v p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `v:V`] POLY_PARTIAL) THEN
  DISCH_THEN(MP_TAC o MATCH_MP DERIVATION_NEG o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPEC `p:(V->num)->A`) THEN
  ASM_REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST]);;

let POLY_PARTIAL_1 = prove
 (`!(r:A ring) (s:V->bool) v.
        poly_partial r s v (ring_1(poly_ring r s)) = ring_0(poly_ring r s)`,
  REWRITE_TAC[POLY_RING_CLAUSES; GSYM POLY_CONST_1] THEN
  SIMP_TAC[POLY_PARTIAL_CLAUSES; RING_1; GSYM POLY_RING_CLAUSES]);;

(* A conversion moving poly_partial r s v inwards through ring_add, ring_mul *)
(* and ring_neg in poly_ring r s and evaluating it on constants              *)
(* poly_const r c (POLY_PARTIAL_CLAUSES, POLY_PARTIAL_NEG). As with          *)
(* RING_HOMOMORPHISM_PUSH_CONV of ringtheory.ml, it works at the top level   *)
(* and the carrier side conditions are proved by RING_CARRIER_RULE.          *)

let POLY_PARTIAL_PUSH_CONV =
  let cl = CONJUNCTS POLY_PARTIAL_CLAUSES in
  let ths = [el 1 cl; el 2 cl; el 3 cl; POLY_PARTIAL_NEG] in
  let conv1 th tm =
    let th' = PART_MATCH (lhs o rand) th tm in
    MP th' (end_itlist CONJ
             (map (RING_CARRIER_RULE []) (conjuncts(lhand(concl th'))))) in
  fun tm -> tryfind (fun th -> conv1 th tm) ths;;

let POLY_PARTIAL_EQ_0 = prove
 (`!r s (v:V) p.
        p IN ring_carrier(poly_ring r s) /\ ~(v IN poly_vars r p)
        ==> poly_partial r s v p = ring_0(poly_ring (r:A ring) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:(V->num)->A) IN ring_carrier(poly_ring r (s DELETE v))`
  MP_TAC THENL
   [UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
    REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring r ((s:V->bool) DELETE v))
        ==> q IN ring_carrier(poly_ring r s) /\
            poly_partial r s v q = ring_0(poly_ring (r:A ring) s)`
  (fun th -> SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `ring_add(poly_ring r ((s:V->bool) DELETE v)) =
    ring_add(poly_ring (r:A ring) s) /\
    ring_mul(poly_ring r (s DELETE v)) = ring_mul(poly_ring (r:A ring) s)`
  ASSUME_TAC THENL [REWRITE_TAC[POLY_RING]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_RING_INDUCT THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[POLY_CONST; POLY_VAR; IN_DELETE; RING_ADD; RING_MUL; RING_0;
           POLY_PARTIAL_CLAUSES; RING_ADD_LZERO; RING_MUL_RZERO]);;

let DERIVATION_POLY_PARTIALS = prove
 (`!r (s:V->bool) t (f:((V->num)->A)->B).
        ring_homomorphism(poly_ring r s,t) f
        ==> derivation (r,poly_ring r s) (poly_const r)
             (FST(free_module t s),\a. SND(free_module t s) (f a))
             (\p. RESTRICTION s (\v. f(poly_partial r s v p))) /\
            !v. v IN s
                ==> RESTRICTION s (\w. f(poly_partial r s w (poly_var r v))) =
                    free_module_basis t s v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[free_module_basis; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN X_GEN_TAC `w:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_PARTIAL_CLAUSES] THEN
    ASM_CASES_TAC `w:V = v` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(v:V = w)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[]] THEN
  REWRITE_TAC[derivation; FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
              FST; SND] THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT;
              RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:(V->num)->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_PARTIAL_CLAUSES] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
      `poly_vars r (p:(V->num)->A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_POLY_VARS THEN EXISTS_TAC `s:V->bool` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; RESTRICTION]] THEN
    X_GEN_TAC `v:V` THEN ASM_CASES_TAC `(v:V) IN s` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    ASM_SIMP_TAC[POLY_PARTIAL_EQ_0];
    SIMP_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[POLY_PARTIAL_CLAUSES];
    SIMP_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[POLY_PARTIAL_CLAUSES; RING_MUL];
    SIMP_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[POLY_PARTIAL_CLAUSES]]);;

let KAHLER_MODULE_POLY_RING_PARTIAL = prove
 (`!(r:A ring) (s:V->bool).
        ?f. module_isomorphism (poly_ring r s)
             (kahler_module (r,poly_ring r s) (poly_const r),
              free_module (poly_ring r s) s) f /\
            !p. p IN ring_carrier(poly_ring r s)
                ==> f(kahler_d (r,poly_ring r s) (poly_const r) p) =
                    RESTRICTION s (\v. poly_partial r s v p)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`] KAHLER_MODULE_POLY_RING) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:V->bool`; `free_module (poly_ring (r:A ring) (s:V->bool)) s`;
    `(f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A)) o
     kahler_d (r,poly_ring r s) (poly_const r)`;
    `\p. RESTRICTION s (\v. poly_partial (r:A ring) (s:V->bool) v p)`]
   POLY_RING_DERIVATION_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `poly_ring (r:A ring) (s:V->bool)`;
                 `I:((V->num)->A)->((V->num)->A)`]
                   DERIVATION_POLY_PARTIALS) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM; ETA_AX; PAIR] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC DERIVATION_MODULE_HOMOMORPHISM_KAHLER_D THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST;
               MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The Jacobian presentation. For a ring homomorphism q: r[X_s] -> t, the    *)
(* base change t (x) Omega_{r[X_s]/r} is free on the 1 (x) dX_v, with        *)
(* 1 (x) dp |-> (q(partial p/partial X_v))_v. With the tensor form of 25.2   *)
(* this presents Omega_{t/r} for t = r[X_s]/j: the quotient of the free      *)
(* t-module on the dX_v by the span of the reduced gradients of the p IN j   *)
(* (Matsumura, section 25; Eisenbud, Corollary 16.13).                       *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_KAHLER_MODULE_POLY_RING = prove
 (`!r (s:V->bool) t (q:((V->num)->A)->T).
        ring_homomorphism(poly_ring r s,t) q
        ==> ?c. module_isomorphism t
                 (base_change_module (poly_ring r s,t) q
                   (kahler_module (r,poly_ring r s) (poly_const r)),
                  free_module t s) c /\
                !p. p IN ring_carrier(poly_ring r s)
                    ==> c(module_tensor (poly_ring r s)
                           (algebra_module (poly_ring r s,t) q,
                            kahler_module (r,poly_ring r s) (poly_const r))
                           (ring_1 t)
                           (kahler_d (r,poly_ring r s) (poly_const r) p)) =
                        RESTRICTION s (\v. q(poly_partial r s v p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
                 `poly_const (r:A ring):A->(V->num)->A`]
    DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`; `t:T ring`;
                 `q:((V->num)->A)->T`;
                 `kahler_module (r,poly_ring r (s:V->bool))
                  (poly_const (r:A ring))`]
    MODULE_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`; `t:T ring`;
                 `q:((V->num)->A)->T`;
                 `kahler_module (r,poly_ring r (s:V->bool))
                  (poly_const (r:A ring))`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE; RING_HOMOMORPHISM_POLY_CONST] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(kahler_module (r,poly_ring r (s:V->bool))
                               (poly_const (r:A ring)))) ==> module_tensor
    (poly_ring (r:A ring) (s:V->bool))
    (algebra_module (poly_ring r s,t) (q:((V->num)->A)->T),kahler_module
     (r,poly_ring r (s:V->bool)) (poly_const (r:A ring))) (ring_1 (t:T ring))
    w IN group_carrier(FST(base_change_module
                           (poly_ring (r:A ring) (s:V->bool),t)
                           (q:((V->num)->A)->T)
                           (kahler_module (r,poly_ring r (s:V->bool))
                            (poly_const (r:A ring)))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [MODULE_HOMOMORPHISM_GEN] o check
        (fun th -> rand(concl th) =
         `module_tensor (poly_ring (r:A ring) (s:V->bool))
          (algebra_module (poly_ring r s,t) (q:((V->num)->A)->T),kahler_module
           (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))
          (ring_1 (t:T ring))`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (poly_ring (r:A ring) (s:V->bool))
    (FST(free_module (t:T ring) (s:V->bool)),
     \a. SND(free_module (t:T ring) (s:V->bool)) ((q:((V->num)->A)->T) a)) /\
    module (poly_ring (r:A ring) (s:V->bool))
      (FST(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
           (q:((V->num)->A)->T)
           (kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))),
       \a. SND(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
               (q:((V->num)->A)->T)
               (kahler_module (r,poly_ring r (s:V->bool))
                (poly_const (r:A ring)))) ((q:((V->num)->A)->T) a))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `t:T ring` THEN
    ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:T ring`; `q:((V->num)->A)->T`]
    DERIVATION_POLY_PARTIALS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
    `poly_const (r:A ring):A->(V->num)->A`;
    `(FST(free_module (t:T ring) (s:V->bool)),
      \a. SND(free_module (t:T ring) (s:V->bool)) ((q:((V->num)->A)->T) a))`;
    `\p. RESTRICTION (s:V->bool)
     (\v. (q:((V->num)->A)->T) (poly_partial (r:A ring) s v p))`]
   KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  ABBREV_TAC
   `l = kahler_lift (r,poly_ring (r:A ring) (s:V->bool)) (poly_const r)
         (FST(free_module (t:T ring) (s:V->bool)),
          \a. SND(free_module (t:T ring) (s:V->bool)) ((q:((V->num)->A)->T) a))
           (\p. RESTRICTION (s:V->bool)
            (\v. (q:((V->num)->A)->T) (poly_partial (r:A ring) s v p)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (s:V->bool)`; `t:T ring`; `q:((V->num)->A)->T`;
    `FST(kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))`;
    `SND(kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))`;
    `FST(free_module (t:T ring) (s:V->bool))`;
    `SND(free_module (t:T ring) (s:V->bool))`;
    `l:((((V->num)->A)->((V->num)->A))->bool)->(V->T)`]
      BASE_CHANGE_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE; MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `c:(((T#((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
      (V->T)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`t:T ring`; `s:V->bool`;
    `FST(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
         (q:((V->num)->A)->T)
         (kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring))))`;
    `SND(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
         (q:((V->num)->A)->T)
         (kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring))))`;
    `\v:V. module_tensor (poly_ring (r:A ring) (s:V->bool))
     (algebra_module (poly_ring r s,t) (q:((V->num)->A)->T),kahler_module
      (r,poly_ring r (s:V->bool)) (poly_const (r:A ring))) (ring_1 (t:T ring))
     (kahler_d (r,poly_ring r (s:V->bool)) (poly_const (r:A ring))
      (poly_var r v))`] FREE_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [DERIVATION_ASM_SIMP_TAC[POLY_VAR];
    DISCH_THEN(X_CHOOSE_THEN
     `b:(V->T)->
        (((T#((((V->num)->A)->((V->num)->A))->bool))->
         ((V->num)->A))->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))] THEN
  SUBGOAL_THEN
   `module_homomorphism (poly_ring (r:A ring) (s:V->bool))
     ((FST(free_module (t:T ring) (s:V->bool)),
       \a. SND(free_module (t:T ring) (s:V->bool)) ((q:((V->num)->A)->T) a)),
      (FST(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
           (q:((V->num)->A)->T)
           (kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))),
       \a. SND(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
               (q:((V->num)->A)->T)
               (kahler_module (r,poly_ring r (s:V->bool))
                (poly_const (r:A ring)))) (q a)))
     (b:(V->T)->
        (((T#((((V->num)->A)->((V->num)->A))->bool))->
         ((V->num)->A))->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (r:A ring) (s:V->bool)`; `t:T ring`; `q:((V->num)->A)->T`;
      `FST(free_module (t:T ring) (s:V->bool))`;
      `SND(free_module (t:T ring) (s:V->bool))`;
      `FST(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
           (q:((V->num)->A)->T)
           (kahler_module (r,poly_ring r (s:V->bool))
            (poly_const (r:A ring))))`;
      `SND(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
           (q:((V->num)->A)->T)
           (kahler_module (r,poly_ring r (s:V->bool))
            (poly_const (r:A ring))))`;
      `b:(V->T)->
         (((T#((((V->num)->A)->((V->num)->A))->bool))->
          ((V->num)->A))->bool)`]
     MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (r:A ring) (s:V->bool))
        ==> (b:(V->T)->
               (((T#((((V->num)->A)->((V->num)->A))->bool))->
                ((V->num)->A))->bool))
            (RESTRICTION s (\v. q(poly_partial r s v p))) =
            module_tensor (poly_ring (r:A ring) (s:V->bool))
              (algebra_module (poly_ring r s,t) (q:((V->num)->A)->T),
               kahler_module (r,poly_ring r (s:V->bool))
               (poly_const (r:A ring))) (ring_1 (t:T ring))
              (kahler_d (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)) p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:V->bool`;
      `(FST(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
            (q:((V->num)->A)->T)
            (kahler_module (r,poly_ring r (s:V->bool))
             (poly_const (r:A ring)))),
        \a. SND(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
                (q:((V->num)->A)->T)
                (kahler_module (r,poly_ring r (s:V->bool))
                 (poly_const (r:A ring)))) ((q:((V->num)->A)->T) a))`;
      `(b:(V->T)->
          (((T#((((V->num)->A)->((V->num)->A))->bool))->
           ((V->num)->A))->bool)) o
       (\p. RESTRICTION (s:V->bool)
        (\v. (q:((V->num)->A)->T) (poly_partial (r:A ring) s v p)))`;
      `module_tensor (poly_ring (r:A ring) (s:V->bool))
       (algebra_module (poly_ring r s,t) (q:((V->num)->A)->T),kahler_module
        (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))
       (ring_1 (t:T ring)) o kahler_d (r,poly_ring r (s:V->bool))
       (poly_const (r:A ring))`] POLY_RING_DERIVATION_EQ) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DERIVATION_COMPOSE THEN
      EXISTS_TAC `(FST(free_module (t:T ring) (s:V->bool)),
                   \a. SND(free_module (t:T ring) (s:V->bool))
                   ((q:((V->num)->A)->T) a))` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC DERIVATION_COMPOSE THEN EXISTS_TAC
        `kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring))` THEN
      ASM_REWRITE_TAC[MODULE_KAHLER_MODULE];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `c:(((T#((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
      (V->T)` THEN
  CONJ_TAC THENL
   [ALL_TAC; DERIVATION_ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`t:T ring`; `base_change_module (poly_ring (r:A ring) (s:V->bool),t)
                 (q:((V->num)->A)->T)
                 (kahler_module (r,poly_ring r (s:V->bool))
                  (poly_const (r:A ring)))`;
    `free_module (t:T ring) (s:V->bool)`;
    `c:(((T#((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
       (V->T)`;
    `b:(V->T)->
       (((T#((((V->num)->A)->((V->num)->A))->bool))->
        ((V->num)->A))->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!w. w IN group_carrier(FST(kahler_module (r,poly_ring r (s:V->bool))
                                 (poly_const (r:A ring))))
          ==> (b:(V->T)->
                 (((T#((((V->num)->A)->((V->num)->A))->bool))->
                  ((V->num)->A))->bool)) (l w) =
              module_tensor (poly_ring (r:A ring) (s:V->bool))
                (algebra_module (poly_ring r s,t) (q:((V->num)->A)->T),
                 kahler_module (r,poly_ring r (s:V->bool))
                 (poly_const (r:A ring))) (ring_1 (t:T ring)) w`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
        `poly_const (r:A ring):A->(V->num)->A`;
        `(FST(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
              (q:((V->num)->A)->T)
              (kahler_module (r,poly_ring r (s:V->bool))
               (poly_const (r:A ring)))),
          \a. SND(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
                  (q:((V->num)->A)->T)
                  (kahler_module (r,poly_ring r (s:V->bool))
                   (poly_const (r:A ring)))) ((q:((V->num)->A)->T) a))`;
        `(b:(V->T)->
            (((T#((((V->num)->A)->((V->num)->A))->bool))->
             ((V->num)->A))->bool)) o
         (l:((((V->num)->A)->((V->num)->A))->bool)->(V->T))`;
        `module_tensor (poly_ring (r:A ring) (s:V->bool))
         (algebra_module (poly_ring r s,t) (q:((V->num)->A)->T),kahler_module
          (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))
         (ring_1 (t:T ring))`]
       MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
      ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(FST(free_module (t:T ring) (s:V->bool)),
                     \a. SND(free_module (t:T ring) (s:V->bool))
                     ((q:((V->num)->A)->T) a))` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`poly_ring (r:A ring) (s:V->bool)`; `t:T ring`; `q:((V->num)->A)->T`;
      `FST(kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))`;
      `SND(kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))`;
      `FST(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
           (q:((V->num)->A)->T)
           (kahler_module (r,poly_ring r (s:V->bool))
            (poly_const (r:A ring))))`;
      `SND(base_change_module (poly_ring (r:A ring) (s:V->bool),t)
           (q:((V->num)->A)->T)
           (kahler_module (r,poly_ring r (s:V->bool))
            (poly_const (r:A ring))))`;
      `(b:(V->T)->
          (((T#((((V->num)->A)->((V->num)->A))->bool))->
           ((V->num)->A))->bool)) o
       (c:(((T#((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
          (V->T))`;
      `\z:(((T#((((V->num)->A)->((V->num)->A))->bool))->
          ((V->num)->A))->bool). z`] BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
    ASM_REWRITE_TAC[PAIR; o_THM; MODULE_KAHLER_MODULE;
                    MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `free_module (t:T ring) (s:V->bool)` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    MP_TAC(ISPECL
     [`t:T ring`; `s:V->bool`; `free_module (t:T ring) (s:V->bool)`;
      `(c:(((T#((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
          (V->T)) o
       (b:(V->T)->
          (((T#((((V->num)->A)->((V->num)->A))->bool))->
           ((V->num)->A))->bool))`;
      `\z:(V->T). z`] MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    REWRITE_TAC[o_THM; MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `base_change_module (poly_ring (r:A ring) (s:V->bool),t)
       (q:((V->num)->A)->T)
       (kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))` THEN
      ASM_REWRITE_TAC[];
      DERIVATION_ASM_SIMP_TAC[POLY_VAR]]]);;

let KAHLER_MODULE_JACOBIAN = prove
 (`!(r:A ring) (s:V->bool) j.
        ring_ideal (poly_ring r s) j
        ==> ?f. module_epimorphism (quotient_ring (poly_ring r s) j)
                 (free_module (quotient_ring (poly_ring r s) j) s,
                  kahler_module (r,quotient_ring (poly_ring r s) j)
                                (ring_coset (poly_ring r s) j o poly_const r))
                 f /\
                (!v. v IN s
                     ==> f(free_module_basis (quotient_ring (poly_ring r s) j)
                                             s v) =
                         kahler_d (r,quotient_ring (poly_ring r s) j)
                                  (ring_coset (poly_ring r s) j o poly_const r)
                                  (ring_coset (poly_ring r s) j
                                              (poly_var r v))) /\
                group_kernel
                 (FST(free_module (quotient_ring (poly_ring r s) j) s),
                  FST(kahler_module (r,quotient_ring (poly_ring r s) j)
                        (ring_coset (poly_ring r s) j o poly_const r))) f =
                module_span (quotient_ring (poly_ring r s) j)
                 (free_module (quotient_ring (poly_ring r s) j) s)
                 {RESTRICTION s (\v. ring_coset (poly_ring r s) j
                                                (poly_partial r s v p)) |
                  p | p IN j}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier(poly_ring (r:A ring) (s:V->bool)) ==>
                ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool) x IN
                ring_carrier(quotient_ring (poly_ring (r:A ring) (s:V->bool))
                             (j:((V->num)->A)->bool))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> rand(concl th) =
             `ring_coset (poly_ring (r:A ring) (s:V->bool))
              (j:((V->num)->A)->bool)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,quotient_ring
                                  (poly_ring (r:A ring) (s:V->bool))
                                  (j:((V->num)->A)->bool))
                (ring_coset (poly_ring (r:A ring) (s:V->bool))
                 (j:((V->num)->A)->bool) o poly_const r)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
    `poly_ring (r:A ring) (s:V->bool)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
                 `poly_const (r:A ring):A->(V->num)->A`;
                 `(j:((V->num)->A)->bool)`]
                   KAHLER_MODULE_SECOND_FUNDAMENTAL_TENSOR) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g:((((((V->num)->A)->bool)#
       ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
      ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))`
   (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_EPIMORPHISM_GEN])
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`;
                 `quotient_ring (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool)`;
                 `ring_coset (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool)`]
    BASE_CHANGE_KAHLER_MODULE_POLY_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `c:((((((V->num)->A)->bool)#
       ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
      (V->(((V->num)->A)->bool))`
   (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_EPIMORPHISM_GEN] o
                     MATCH_MP MODULE_ISOMORPHISM_IMP_EPIMORPHISM)
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`;
                 `quotient_ring (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool)`;
                 `ring_coset (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool)`;
                 `kahler_module (r,poly_ring r (s:V->bool))
                  (poly_const (r:A ring))`] MODULE_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`;
                 `quotient_ring (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool)`;
                 `ring_coset (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool)`;
                 `kahler_module (r,poly_ring r (s:V->bool))
                  (poly_const (r:A ring))`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
                 `poly_const (r:A ring):A->(V->num)->A`]
    DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `quotient_ring (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool)`;
                 `ring_coset (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool) o poly_const (r:A ring)`]
    DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE; RING_HOMOMORPHISM_POLY_CONST] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!w. w IN group_carrier(FST(kahler_module (r,poly_ring r (s:V->bool))
                                (poly_const (r:A ring))))
         ==> module_tensor (poly_ring (r:A ring) (s:V->bool))
           (algebra_module (poly_ring (r:A ring) (s:V->bool),quotient_ring
                            (poly_ring (r:A ring) (s:V->bool))
                            (j:((V->num)->A)->bool))
            (ring_coset (poly_ring (r:A ring) (s:V->bool))
             (j:((V->num)->A)->bool)),kahler_module (r,poly_ring r (s:V->bool))
            (poly_const (r:A ring)))
           (ring_1(quotient_ring (poly_ring (r:A ring) (s:V->bool))
                   (j:((V->num)->A)->bool))) w IN
           group_carrier(FST(base_change_module
                             (poly_ring (r:A ring) (s:V->bool),quotient_ring
                              (poly_ring (r:A ring) (s:V->bool))
                              (j:((V->num)->A)->bool))
                             (ring_coset (poly_ring (r:A ring) (s:V->bool))
                              (j:((V->num)->A)->bool))
                             (kahler_module (r,poly_ring r (s:V->bool))
                              (poly_const (r:A ring)))))) /\
    (!z. z IN group_carrier(FST(base_change_module
                                (poly_ring (r:A ring) (s:V->bool),quotient_ring
                                 (poly_ring (r:A ring) (s:V->bool))
                                 (j:((V->num)->A)->bool))
                                (ring_coset (poly_ring (r:A ring) (s:V->bool))
                                 (j:((V->num)->A)->bool))
                                (kahler_module (r,poly_ring r (s:V->bool))
                                 (poly_const (r:A ring)))))
         ==> c z IN group_carrier(FST(free_module
                                      (quotient_ring (poly_ring (r:A ring)
                                                      (s:V->bool))
                                       (j:((V->num)->A)->bool))
                                      (s:V->bool)))) /\
    (!z. z IN group_carrier(FST(base_change_module
                                (poly_ring (r:A ring) (s:V->bool),quotient_ring
                                 (poly_ring (r:A ring) (s:V->bool))
                                 (j:((V->num)->A)->bool))
                                (ring_coset (poly_ring (r:A ring) (s:V->bool))
                                 (j:((V->num)->A)->bool))
                                (kahler_module (r,poly_ring r (s:V->bool))
                                 (poly_const (r:A ring)))))
         ==> g z IN group_carrier(FST(kahler_module
                                      (r,quotient_ring
                                       (poly_ring (r:A ring) (s:V->bool))
                                       (j:((V->num)->A)->bool))
                                      (ring_coset (poly_ring (r:A ring)
                                                   (s:V->bool))
                                       (j:((V->num)->A)->bool) o
                                       poly_const r))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [MODULE_HOMOMORPHISM_GEN] o
       check (fun th -> rand(concl th) =
              `module_tensor (poly_ring (r:A ring) (s:V->bool))
               (algebra_module (poly_ring (r:A ring) (s:V->bool),quotient_ring
                                (poly_ring (r:A ring) (s:V->bool))
                                (j:((V->num)->A)->bool))
                (ring_coset (poly_ring (r:A ring) (s:V->bool))
                 (j:((V->num)->A)->bool)),kahler_module
                (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))
               (ring_1(quotient_ring (poly_ring (r:A ring) (s:V->bool))
                       (j:((V->num)->A)->bool)))`));
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [MODULE_HOMOMORPHISM_GEN] o
       check (fun th -> let t = rand(concl th) in
                        is_var t && fst(dest_var t) = "c"));
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [MODULE_HOMOMORPHISM_GEN] o
       check (fun th -> let t = rand(concl th) in
                        is_var t && fst(dest_var t) = "g"))] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (poly_ring (r:A ring) (s:V->bool))
    (FST(free_module
         (quotient_ring (poly_ring (r:A ring) (s:V->bool))
          (j:((V->num)->A)->bool)) (s:V->bool)),
     \a. SND(free_module
             (quotient_ring (poly_ring (r:A ring) (s:V->bool))
              (j:((V->num)->A)->bool)) (s:V->bool))
     (ring_coset (poly_ring (r:A ring) (s:V->bool))
      (j:((V->num)->A)->bool) a)) /\
    module (poly_ring (r:A ring) (s:V->bool))
      (FST(kahler_module
           (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
            (j:((V->num)->A)->bool))
           (ring_coset (poly_ring (r:A ring) (s:V->bool))
            (j:((V->num)->A)->bool) o poly_const r)),
       \a. SND(kahler_module
               (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool) o poly_const r))
       (ring_coset (poly_ring (r:A ring) (s:V->bool))
        (j:((V->num)->A)->bool) a)) /\
    module (poly_ring (r:A ring) (s:V->bool))
      (FST(base_change_module
           (poly_ring (r:A ring) (s:V->bool),quotient_ring
            (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
           (ring_coset (poly_ring (r:A ring) (s:V->bool))
            (j:((V->num)->A)->bool))
           (kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))),
       \a. SND(base_change_module
               (poly_ring (r:A ring) (s:V->bool),quotient_ring
                (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool))
               (kahler_module (r,poly_ring r (s:V->bool))
                (poly_const (r:A ring))))
       (ring_coset (poly_ring (r:A ring) (s:V->bool))
        (j:((V->num)->A)->bool) a))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `quotient_ring (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool)` THEN
    ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE; MODULE_KAHLER_MODULE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`;
                 `quotient_ring (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool)`;
                 `ring_coset (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool)`]
    DERIVATION_POLY_PARTIALS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`quotient_ring (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool)`;
    `s:V->bool`; `FST(kahler_module
                      (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                       (j:((V->num)->A)->bool))
                      (ring_coset (poly_ring (r:A ring) (s:V->bool))
                       (j:((V->num)->A)->bool) o poly_const r))`;
    `SND(kahler_module
         (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
          (j:((V->num)->A)->bool))
         (ring_coset (poly_ring (r:A ring) (s:V->bool))
          (j:((V->num)->A)->bool) o poly_const r))`;
    `\v:V. kahler_d (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                     (j:((V->num)->A)->bool))
     (ring_coset (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool) o
      poly_const r) (ring_coset (poly_ring (r:A ring) (s:V->bool))
                     (j:((V->num)->A)->bool) (poly_var r v))`]
      FREE_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN ANTS_TAC THENL
   [DERIVATION_ASM_SIMP_TAC[POLY_VAR];
    DISCH_THEN(X_CHOOSE_THEN
     `f:(V->(((V->num)->A)->bool))->
        ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))`
     (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (r:A ring) (s:V->bool))
        ==> (f:(V->(((V->num)->A)->bool))->
               ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool)))
            (RESTRICTION s (\v. ring_coset (poly_ring (r:A ring) (s:V->bool))
                            (j:((V->num)->A)->bool) (poly_partial r s v p))) =
            kahler_d (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                      (j:((V->num)->A)->bool))
              (ring_coset (poly_ring (r:A ring) (s:V->bool))
               (j:((V->num)->A)->bool) o poly_const r)
              (ring_coset (poly_ring (r:A ring) (s:V->bool))
               (j:((V->num)->A)->bool) p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:V->bool`;
      `(FST(kahler_module
            (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
             (j:((V->num)->A)->bool))
            (ring_coset (poly_ring (r:A ring) (s:V->bool))
             (j:((V->num)->A)->bool) o poly_const r)),
        \a. SND(kahler_module
                (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                 (j:((V->num)->A)->bool))
                (ring_coset (poly_ring (r:A ring) (s:V->bool))
                 (j:((V->num)->A)->bool) o poly_const r))
        (ring_coset (poly_ring (r:A ring) (s:V->bool))
         (j:((V->num)->A)->bool) a))`;
      `(f:(V->(((V->num)->A)->bool))->
          ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))) o
       (\p. RESTRICTION (s:V->bool)
        (\v. ring_coset (poly_ring (r:A ring) (s:V->bool))
         (j:((V->num)->A)->bool) (poly_partial (r:A ring) s v p)))`;
      `kahler_d (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                 (j:((V->num)->A)->bool))
       (ring_coset (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool) o
        poly_const r) o ring_coset (poly_ring (r:A ring) (s:V->bool))
       (j:((V->num)->A)->bool)`] POLY_RING_DERIVATION_EQ) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DERIVATION_COMPOSE THEN
      EXISTS_TAC `(FST(free_module
                       (quotient_ring (poly_ring (r:A ring) (s:V->bool))
                        (j:((V->num)->A)->bool)) (s:V->bool)),
                   \a. SND(free_module
                           (quotient_ring (poly_ring (r:A ring) (s:V->bool))
                            (j:((V->num)->A)->bool)) (s:V->bool))
                   (ring_coset (poly_ring (r:A ring) (s:V->bool))
                    (j:((V->num)->A)->bool) a))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`poly_ring (r:A ring) (s:V->bool)`;
        `quotient_ring (poly_ring (r:A ring) (s:V->bool))
         (j:((V->num)->A)->bool)`;
        `ring_coset (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool)`;
        `FST(free_module
             (quotient_ring (poly_ring (r:A ring) (s:V->bool))
              (j:((V->num)->A)->bool)) (s:V->bool))`;
        `SND(free_module
             (quotient_ring (poly_ring (r:A ring) (s:V->bool))
              (j:((V->num)->A)->bool)) (s:V->bool))`;
        `FST(kahler_module
             (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
              (j:((V->num)->A)->bool))
             (ring_coset (poly_ring (r:A ring) (s:V->bool))
              (j:((V->num)->A)->bool) o poly_const r))`;
        `SND(kahler_module
             (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
              (j:((V->num)->A)->bool))
             (ring_coset (poly_ring (r:A ring) (s:V->bool))
              (j:((V->num)->A)->bool) o poly_const r))`;
        `f:(V->(((V->num)->A)->bool))->
           ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))`]
       MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[PAIR];
      MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
                     `quotient_ring (poly_ring (r:A ring) (s:V->bool))
                      (j:((V->num)->A)->bool)`;
                     `poly_const (r:A ring):A->(V->num)->A`;
                     `ring_coset (poly_ring (r:A ring) (s:V->bool))
                      (j:((V->num)->A)->bool)`;
                     `kahler_module (r,quotient_ring
                                     (poly_ring (r:A ring) (s:V->bool))
                                     (j:((V->num)->A)->bool))
                      (ring_coset (poly_ring (r:A ring) (s:V->bool))
                       (j:((V->num)->A)->bool) o poly_const r)`;
                     `kahler_d (r,quotient_ring
                                (poly_ring (r:A ring) (s:V->bool))
                                (j:((V->num)->A)->bool))
                      (ring_coset (poly_ring (r:A ring) (s:V->bool))
                       (j:((V->num)->A)->bool) o poly_const r)`]
                       DERIVATION_RESTRICT) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(base_change_module
                               (poly_ring (r:A ring) (s:V->bool),quotient_ring
                                (poly_ring (r:A ring) (s:V->bool))
                                (j:((V->num)->A)->bool))
                               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                                (j:((V->num)->A)->bool))
                               (kahler_module (r,poly_ring r (s:V->bool))
                                (poly_const (r:A ring)))))
        ==> (f:(V->(((V->num)->A)->bool))->
               ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool)))
                 (c z) = g z`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!w. w IN group_carrier(FST(kahler_module (r,poly_ring r (s:V->bool))
                                 (poly_const (r:A ring))))
          ==> (f:(V->(((V->num)->A)->bool))->
                 ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool)))
                   (c(module_tensor (poly_ring (r:A ring) (s:V->bool))
                      (algebra_module (poly_ring (r:A ring) (s:V->bool),
                                       quotient_ring (poly_ring (r:A ring)
                                                      (s:V->bool))
                                       (j:((V->num)->A)->bool))
                       (ring_coset (poly_ring (r:A ring) (s:V->bool))
                        (j:((V->num)->A)->bool)),kahler_module
                       (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))
                      (ring_1(quotient_ring (poly_ring (r:A ring) (s:V->bool))
                              (j:((V->num)->A)->bool))) w)) =
              g(module_tensor (poly_ring (r:A ring) (s:V->bool))
                (algebra_module (poly_ring (r:A ring) (s:V->bool),quotient_ring
                                 (poly_ring (r:A ring) (s:V->bool))
                                 (j:((V->num)->A)->bool))
                 (ring_coset (poly_ring (r:A ring) (s:V->bool))
                  (j:((V->num)->A)->bool)),kahler_module
                 (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))
                (ring_1(quotient_ring (poly_ring (r:A ring) (s:V->bool))
                        (j:((V->num)->A)->bool))) w)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
        `poly_const (r:A ring):A->(V->num)->A`;
        `(FST(kahler_module
              (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
               (j:((V->num)->A)->bool))
              (ring_coset (poly_ring (r:A ring) (s:V->bool))
               (j:((V->num)->A)->bool) o poly_const r)),
          \a. SND(kahler_module
                  (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                   (j:((V->num)->A)->bool))
                  (ring_coset (poly_ring (r:A ring) (s:V->bool))
                   (j:((V->num)->A)->bool) o poly_const r))
          (ring_coset (poly_ring (r:A ring) (s:V->bool))
           (j:((V->num)->A)->bool) a))`;
        `((f:(V->(((V->num)->A)->bool))->
             ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))) o
          (c:((((((V->num)->A)->bool)#
              ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
             (V->(((V->num)->A)->bool)))) o module_tensor
               (poly_ring (r:A ring) (s:V->bool))
               (algebra_module (poly_ring (r:A ring) (s:V->bool),quotient_ring
                                (poly_ring (r:A ring) (s:V->bool))
                                (j:((V->num)->A)->bool))
                (ring_coset (poly_ring (r:A ring) (s:V->bool))
                 (j:((V->num)->A)->bool)),kahler_module
                (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))
               (ring_1(quotient_ring (poly_ring (r:A ring) (s:V->bool))
                       (j:((V->num)->A)->bool)))`;
        `(g:((((((V->num)->A)->bool)#
             ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
            ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))) o
              module_tensor (poly_ring (r:A ring) (s:V->bool))
              (algebra_module (poly_ring (r:A ring) (s:V->bool),quotient_ring
                               (poly_ring (r:A ring) (s:V->bool))
                               (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool)),kahler_module
               (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))
              (ring_1(quotient_ring (poly_ring (r:A ring) (s:V->bool))
                      (j:((V->num)->A)->bool)))`]
       MODULE_HOMOMORPHISM_KAHLER_MODULE_EQ) THEN
      ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(FST(base_change_module
                         (poly_ring (r:A ring) (s:V->bool),quotient_ring
                          (poly_ring (r:A ring) (s:V->bool))
                          (j:((V->num)->A)->bool))
                         (ring_coset (poly_ring (r:A ring) (s:V->bool))
                          (j:((V->num)->A)->bool))
                         (kahler_module (r,poly_ring r (s:V->bool))
                          (poly_const (r:A ring)))),
                     \a. SND(base_change_module
                             (poly_ring (r:A ring) (s:V->bool),quotient_ring
                              (poly_ring (r:A ring) (s:V->bool))
                              (j:((V->num)->A)->bool))
                             (ring_coset (poly_ring (r:A ring) (s:V->bool))
                              (j:((V->num)->A)->bool))
                             (kahler_module (r,poly_ring r (s:V->bool))
                              (poly_const (r:A ring))))
                     (ring_coset (poly_ring (r:A ring) (s:V->bool))
                      (j:((V->num)->A)->bool) a))` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`poly_ring (r:A ring) (s:V->bool)`;
          `quotient_ring (poly_ring (r:A ring) (s:V->bool))
           (j:((V->num)->A)->bool)`;
          `ring_coset (poly_ring (r:A ring) (s:V->bool))
           (j:((V->num)->A)->bool)`;
          `FST(base_change_module
               (poly_ring (r:A ring) (s:V->bool),quotient_ring
                (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool))
               (kahler_module (r,poly_ring r (s:V->bool))
                (poly_const (r:A ring))))`;
          `SND(base_change_module
               (poly_ring (r:A ring) (s:V->bool),quotient_ring
                (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool))
               (kahler_module (r,poly_ring r (s:V->bool))
                (poly_const (r:A ring))))`;
          `FST(kahler_module
               (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool) o poly_const r))`;
          `SND(kahler_module
               (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool) o poly_const r))`;
          `(f:(V->(((V->num)->A)->bool))->
              ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))) o
           (c:((((((V->num)->A)->bool)#
               ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
              (V->(((V->num)->A)->bool)))`]
         MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
        ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
          `free_module (quotient_ring (poly_ring (r:A ring) (s:V->bool))
                        (j:((V->num)->A)->bool)) (s:V->bool)` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(FST(base_change_module
                         (poly_ring (r:A ring) (s:V->bool),quotient_ring
                          (poly_ring (r:A ring) (s:V->bool))
                          (j:((V->num)->A)->bool))
                         (ring_coset (poly_ring (r:A ring) (s:V->bool))
                          (j:((V->num)->A)->bool))
                         (kahler_module (r,poly_ring r (s:V->bool))
                          (poly_const (r:A ring)))),
                     \a. SND(base_change_module
                             (poly_ring (r:A ring) (s:V->bool),quotient_ring
                              (poly_ring (r:A ring) (s:V->bool))
                              (j:((V->num)->A)->bool))
                             (ring_coset (poly_ring (r:A ring) (s:V->bool))
                              (j:((V->num)->A)->bool))
                             (kahler_module (r,poly_ring r (s:V->bool))
                              (poly_const (r:A ring))))
                     (ring_coset (poly_ring (r:A ring) (s:V->bool))
                      (j:((V->num)->A)->bool) a))` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`poly_ring (r:A ring) (s:V->bool)`;
          `quotient_ring (poly_ring (r:A ring) (s:V->bool))
           (j:((V->num)->A)->bool)`;
          `ring_coset (poly_ring (r:A ring) (s:V->bool))
           (j:((V->num)->A)->bool)`;
          `FST(base_change_module
               (poly_ring (r:A ring) (s:V->bool),quotient_ring
                (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool))
               (kahler_module (r,poly_ring r (s:V->bool))
                (poly_const (r:A ring))))`;
          `SND(base_change_module
               (poly_ring (r:A ring) (s:V->bool),quotient_ring
                (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool))
               (kahler_module (r,poly_ring r (s:V->bool))
                (poly_const (r:A ring))))`;
          `FST(kahler_module
               (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool) o poly_const r))`;
          `SND(kahler_module
               (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool))
               (ring_coset (poly_ring (r:A ring) (s:V->bool))
                (j:((V->num)->A)->bool) o poly_const r))`;
          `g:((((((V->num)->A)->bool)#
              ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
             ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))`]
         MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
        ASM_REWRITE_TAC[PAIR];
        DERIVATION_ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`poly_ring (r:A ring) (s:V->bool)`;
      `quotient_ring (poly_ring (r:A ring) (s:V->bool))
       (j:((V->num)->A)->bool)`;
      `ring_coset (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool)`;
      `FST(kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))`;
      `SND(kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))`;
      `FST(kahler_module
           (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
            (j:((V->num)->A)->bool))
           (ring_coset (poly_ring (r:A ring) (s:V->bool))
            (j:((V->num)->A)->bool) o poly_const r))`;
      `SND(kahler_module
           (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
            (j:((V->num)->A)->bool))
           (ring_coset (poly_ring (r:A ring) (s:V->bool))
            (j:((V->num)->A)->bool) o poly_const r))`;
      `(f:(V->(((V->num)->A)->bool))->
          ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))) o
       (c:((((((V->num)->A)->bool)#
           ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
          (V->(((V->num)->A)->bool)))`;
      `g:((((((V->num)->A)->bool)#
          ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
         ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))`]
     BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
    ASM_REWRITE_TAC[PAIR; o_THM; MODULE_KAHLER_MODULE] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `free_module (quotient_ring (poly_ring (r:A ring) (s:V->bool))
                    (j:((V->num)->A)->bool)) (s:V->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `f:(V->(((V->num)->A)->bool))->
      ((((((V->num)->A)->bool)->(((V->num)->A)->bool))->bool))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [MODULE_HOMOMORPHISM_GEN] o
       check (fun th -> let t = rand(concl th) in
                        is_var t && fst(dest_var t) = "f")) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM] THEN SIMP_TAC[];
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) &&
                         rand(concl th) =
                           `group_carrier(FST(kahler_module
                                              (r,quotient_ring
                                               (poly_ring (r:A ring)
                                                (s:V->bool))
                                               (j:((V->num)->A)->bool))
                                              (ring_coset (poly_ring (r:A ring)
                                                           (s:V->bool))
                                               (j:((V->num)->A)->bool) o
                                               poly_const r)))`)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
      X_GEN_TAC
       `z:((((((V->num)->A)->bool)#
           ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)` THEN
      DISCH_TAC THEN EXISTS_TAC
       `(c:((((((V->num)->A)->bool)#
            ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
           (V->(((V->num)->A)->bool))) z` THEN
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (FST(free_module
                      (quotient_ring (poly_ring (r:A ring) (s:V->bool))
                       (j:((V->num)->A)->bool)) (s:V->bool)),
                  FST(kahler_module
                      (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                       (j:((V->num)->A)->bool))
                      (ring_coset (poly_ring (r:A ring) (s:V->bool))
                       (j:((V->num)->A)->bool) o poly_const r))) f =
    IMAGE c (group_kernel
             (FST(base_change_module
                  (poly_ring (r:A ring) (s:V->bool),quotient_ring
                   (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
                  (ring_coset (poly_ring (r:A ring) (s:V->bool))
                   (j:((V->num)->A)->bool))
                  (kahler_module (r,poly_ring r (s:V->bool))
                   (poly_const (r:A ring)))),
              FST(kahler_module
                  (r,quotient_ring (poly_ring (r:A ring) (s:V->bool))
                   (j:((V->num)->A)->bool))
                  (ring_coset (poly_ring (r:A ring) (s:V->bool))
                   (j:((V->num)->A)->bool) o poly_const r))) g)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; group_kernel; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:(V->(((V->num)->A)->bool))` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN
       `(x:(V->(((V->num)->A)->bool))) IN IMAGE c
        (group_carrier(FST(base_change_module
                           (poly_ring (r:A ring) (s:V->bool),quotient_ring
                            (poly_ring (r:A ring) (s:V->bool))
                            (j:((V->num)->A)->bool))
                           (ring_coset (poly_ring (r:A ring) (s:V->bool))
                            (j:((V->num)->A)->bool))
                           (kahler_module (r,poly_ring r (s:V->bool))
                            (poly_const (r:A ring))))))`
      MP_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
       `z:((((((V->num)->A)->bool)#
           ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)` THEN
      STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "ker" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`quotient_ring (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool)`;
    `FST(base_change_module
         (poly_ring (r:A ring) (s:V->bool),quotient_ring
          (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
         (ring_coset (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
         (kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring))))`;
    `SND(base_change_module
         (poly_ring (r:A ring) (s:V->bool),quotient_ring
          (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
         (ring_coset (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool))
         (kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring))))`;
    `FST(free_module
         (quotient_ring (poly_ring (r:A ring) (s:V->bool))
          (j:((V->num)->A)->bool)) (s:V->bool))`;
    `SND(free_module
         (quotient_ring (poly_ring (r:A ring) (s:V->bool))
          (j:((V->num)->A)->bool)) (s:V->bool))`;
    `c:((((((V->num)->A)->bool)#
        ((((V->num)->A)->((V->num)->A))->bool))->((V->num)->A))->bool)->
       (V->(((V->num)->A)->bool))`;
    `{module_tensor (poly_ring (r:A ring) (s:V->bool))
      (algebra_module (poly_ring (r:A ring) (s:V->bool),quotient_ring
                       (poly_ring (r:A ring) (s:V->bool))
                       (j:((V->num)->A)->bool))
       (ring_coset (poly_ring (r:A ring) (s:V->bool)) (j:((V->num)->A)->bool)),
       kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)))
      (ring_1(quotient_ring (poly_ring (r:A ring) (s:V->bool))
              (j:((V->num)->A)->bool)))
      (kahler_d (r,poly_ring r (s:V->bool)) (poly_const (r:A ring)) p) | p |
      p IN (j:((V->num)->A)->bool)}`] MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN DERIVATION_ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN s ==> (f:B->C)((g:A->B) x) = h x)
    ==> IMAGE f {g x | x IN s} = {h x | x IN s}`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[]);;
