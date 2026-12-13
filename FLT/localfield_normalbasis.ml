(* ========================================================================= *)
(* Local fields: normal bases. Let l be a finite Galois extension of a field *)
(* k along h, with k infinite. Some a in l has its conjugates f(a), f in the *)
(* Galois group, a basis of l over k: they are independent over k, and every *)
(* x in l is a k-combination of them (GALOIS_NORMAL_BASIS, the normal basis  *)
(* theorem). Section 1 has the theorem. Section 2 makes the basis integral.  *)
(* For l finite Galois over the fraction field of a DVR r, some w integral   *)
(* over r has conjugates independent over the fraction field, and a nonzero  *)
(* d in r, with h(d) the square of det(f(g(w))), maps the integral closure   *)
(* O_l into the r-span of the conjugates                                     *)
(* (DVR_INTEGRAL_CLOSURE_NORMAL_BASIS); with a uniformizer t this gives the  *)
(* G-stable lattice (DVR_INTEGRAL_CLOSURE_NORMAL_BASIS_LATTICE).             *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

needs "FLT/localfield_qbarp.ml";;
needs "Library/galois.ml";;
needs "Library/ring_det.ml";;

(* ------------------------------------------------------------------------- *)
(* The normal basis theorem, by Artin's determinant argument. Let t be a     *)
(* primitive element of l over k (PRIMITIVE_ELEMENT_THEOREM of               *)
(* Library/fieldtheory.ml), so that the f(t), f in G = Gal(l/k), are         *)
(* distinct. For s in G, the Lagrange polynomial L_s(X) = c_s prod_(u <> s)  *)
(* (X - u(t)), with c_s the inverse of prod_(u <> s) (s(t) - u(t)), takes    *)
(* the value 1 at s(t) and 0 at the other u(t)                               *)
(* (POLY_EVAL_CONST_MUL_PRODUCT_VAR_SUB evaluates such products), and        *)
(* f(L_1(y)) = L_f(y) for y in the image of k. The determinant D(X) =        *)
(* det(L_(f g)(X)) of polynomials, evaluated at t, is that of the matrix     *)
(* with 1 where g is the inverse of f, which is nonzero                      *)
(* (RING_DET_EQ_0_COLUMNS of Library/ring_det.ml); so D is a nonzero         *)
(* polynomial and has finitely many roots (POLY_ROOT_BOUND), and since k is  *)
(* infinite some c in k has D(h(c)) nonzero. For a = L_1(h(c)), det(f(g(a))) *)
(* = D(h(c)) is nonzero (GALOIS_NORMAL_BASIS_DET). For any a in l with       *)
(* det(f(g(a))) nonzero, applying the f in G to a relation over k between    *)
(* the g(a) gives a vector in the kernel of that matrix, hence zero, so the  *)
(* g(a) are independent; they are |G| = [l:k] distinct elements              *)
(* (GALOIS_EXTENSION_EQ_CARD of Library/galois.ml), so they span             *)
(* (MATROID_BASIS_LARGE_INDEPENDENT of Library/matroids.ml,                  *)
(* RING_SPAN_FINITE). That holds for finite k too                            *)
(* (GALOIS_NORMAL_BASIS_FROM_DET).                                           *)
(* ------------------------------------------------------------------------- *)

let POLY_EVAL_CONST_MUL_PRODUCT_VAR_SUB = prove
 (`!(l:B ring) (s:K->bool) (z:K->B) c y.
        FINITE s /\ c IN ring_carrier l /\
        (!u. u IN s ==> z u IN ring_carrier l) /\ y IN ring_carrier l
        ==> ring_mul (poly_ring l (:1)) (poly_const l c)
             (ring_product (poly_ring l (:1)) s
               (\u. ring_sub (poly_ring l (:1)) (poly_var l one)
                             (poly_const l (z u))))
            IN ring_carrier (poly_ring l (:1)) /\
            poly_eval l
             (ring_mul (poly_ring l (:1)) (poly_const l c)
               (ring_product (poly_ring l (:1)) s
                 (\u. ring_sub (poly_ring l (:1)) (poly_var l one)
                               (poly_const l (z u))))) y =
            ring_mul l c (ring_product l s (\u. ring_sub l y (z u)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; POLY_CONST] THEN
  MP_TAC(ISPECL [`l:B ring`; `(:1)`; `y:B`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o
    SPECL [`poly_const l (c:B):(1->num)->B`;
           `ring_product (poly_ring l (:1)) (s:K->bool)
             (\u. ring_sub (poly_ring l (:1)) (poly_var l one)
                           (poly_const l ((z:K->B) u)))`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[RING_PRODUCT; POLY_CONST] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POLY_EVAL_CONST] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `s:K->bool`;
    `\u. ring_sub (poly_ring l (:1)) (poly_var l one)
                  (poly_const l ((z:K->B) u))`; `y:B`]
    POLY_EVAL_RING_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `u:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o
    SPECL [`poly_var l one:(1->num)->B`;
           `poly_const l ((z:K->B) u):(1->num)->B`] o
    MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_SIMP_TAC[POLY_VAR; POLY_CONST; IN_UNIV; POLY_EVAL_VAR; POLY_EVAL_CONST]);;

let GALOIS_NORMAL_BASIS_DET = prove
 (`!(h:A->B) k l.
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        INFINITE(ring_carrier k)
        ==> ?a. a IN ring_carrier l /\
                ~(ring_det l (group_carrier(galois_group(k,l) h))
                    (\f g. f(g a)) = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_monomorphism(k,l) (h:A->B) /\
    ring_homomorphism(k,l) h /\ separable_extension(k,l) h /\
    integral_domain l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension; galois_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    PRIMITIVE_ELEMENT_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) /\
    I IN group_carrier(galois_group(k,l) h) /\
    (!f g. f IN group_carrier(galois_group(k,l) h) /\
           g IN group_carrier(galois_group(k,l) h)
           ==> f o g IN group_carrier(galois_group(k,l) h)) /\
    (!f. f IN group_carrier(galois_group(k,l) h)
         ==> inverse f IN group_carrier(galois_group(k,l) h)) /\
    (!f g. f IN group_carrier(galois_group(k,l) h) /\
           g IN group_carrier(galois_group(k,l) h)
           ==> (f o g = I <=> g = inverse f)) /\
    (!f. f IN group_carrier(galois_group(k,l) h)
         ==> ring_homomorphism(l,l) f /\ f permutes ring_carrier l /\
             (!x. x IN ring_carrier k ==> f(h x) = h x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GALOIS_GROUP_I; GALOIS_GROUP_COMPOSE;
                 GALOIS_GROUP_INVERSE] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) (h:A->B)`;
                     `f:B->B`; `g:B->B`] GROUP_LINV_EQ) THEN
      ASM_REWRITE_TAC[GALOIS_GROUP] THEN MESON_TAC[];
      SIMP_TAC[IN_GALOIS_GROUP; ring_automorphism; RING_ISOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->B. f IN group_carrier(galois_group(k,l) (h:A->B))
             ==> !x. x IN ring_carrier l ==> f x IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g:B->B. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
               g IN group_carrier(galois_group(k,l) h)
               ==> (f t = g t <=> f = g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
     [MP_TAC(ISPECL [`f:B->B`; `g:B->B`; `l:B ring`; `l:B ring`;
                     `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
        RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED) THEN
      ASM_SIMP_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN ASM_SMT_TAC[];
        ASM_SMT_TAC[]];
      ASM_SMT_TAC[permutes]];
    ALL_TAC] THEN
  ABBREV_TAC
   `lag = \(s:B->B) (y:B).
      ring_mul l
       (ring_inv l
         (ring_product l
           (group_carrier(galois_group(k:A ring,l) (h:A->B)) DELETE s)
           (\u. ring_sub l (s t) (u t))))
       (ring_product l (group_carrier(galois_group(k,l) h) DELETE s)
         (\u. ring_sub l y (u t)))` THEN
  ABBREV_TAC
   `lagp = \s:B->B.
      ring_mul (poly_ring l (:1))
       (poly_const l
         (ring_inv l
           (ring_product l
             (group_carrier(galois_group(k:A ring,l) (h:A->B)) DELETE s)
             (\u. ring_sub l (s t) (u t)))))
       (ring_product (poly_ring l (:1))
         (group_carrier(galois_group(k,l) h) DELETE s)
         (\u. ring_sub (poly_ring l (:1)) (poly_var l one)
                       (poly_const l (u t))))` THEN
  SUBGOAL_THEN
   `!s:B->B. s IN group_carrier(galois_group(k,l) (h:A->B))
             ==> lagp s IN ring_carrier(poly_ring l (:1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN EXPAND_TAC "lagp" THEN
    SIMP_TAC[RING_MUL; POLY_CONST; RING_PRODUCT; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(s:B->B) y. s IN group_carrier(galois_group(k,l) (h:A->B)) /\
                 y IN ring_carrier l
                 ==> poly_eval l (lagp s) y = lag s y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["lagp"; "lag"] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`;
      `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) DELETE
       (s:B->B)`;
      `\u:B->B. u t`;
      `ring_inv l
        (ring_product l
          (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) DELETE
           (s:B->B))
          (\u. ring_sub l (s t) (u t)))`;
      `y:B`] POLY_EVAL_CONST_MUL_PRODUCT_VAR_SUB)) THEN
    ASM_SIMP_TAC[FINITE_DELETE; RING_INV; RING_PRODUCT; IN_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s r:B->B. s IN group_carrier(galois_group(k,l) (h:A->B)) /\
               r IN group_carrier(galois_group(k,l) h)
               ==> lag s (r t) = if r = s then ring_1 l else ring_0 l`
  (LABEL_TAC "node") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "lag" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[RING_PRODUCT] THEN
      MP_TAC(ISPECL
       [`l:B ring`;
        `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) DELETE
         (s:B->B)`;
        `\u:B->B. ring_sub l (s t) (u t)`] INTEGRAL_DOMAIN_PRODUCT_EQ_0) THEN
      ASM_SIMP_TAC[FINITE_DELETE] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[NOT_EXISTS_THM; IN_DELETE] THEN X_GEN_TAC `u:B->B` THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `(s:B->B) t`; `(u:B->B) t`] RING_SUB_EQ_0) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN UNDISCH_TAC `~(u:B->B = s)` THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `ring_product l
         (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) DELETE
          (s:B->B))
         (\u. ring_sub l ((r:B->B) t) (u t)) = ring_0 l`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `r:B->B` THEN
        ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_SUB_REFL];
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV; RING_PRODUCT]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(sg:B->B) x. sg IN group_carrier(galois_group(k,l) (h:A->B)) /\
                  x IN ring_carrier k
                  ==> sg(lag I (h x)) = lag sg (h x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(l:B ring,l) (sg:B->B) /\
      (sg:B->B) t IN ring_carrier l /\
      (h:A->B) x IN ring_carrier l /\ sg(h x) = h x /\
      !u:B->B. u IN group_carrier(galois_group(k,l) h)
               ==> u t IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u v:B->B. u IN group_carrier(galois_group(k,l) (h:A->B)) DELETE I /\
                 v IN group_carrier(galois_group(k,l) h) DELETE I /\
                 (sg:B->B) o u = sg o v ==> u = v`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `\w:B->B. inverse(sg:B->B) o w`) THEN
      REWRITE_TAC[o_ASSOC] THEN
      SUBGOAL_THEN `inverse(sg:B->B) o sg = I` SUBST1_TAC THENL
       [ASM_SMT_TAC[PERMUTES_INVERSES_o]; REWRITE_TAC[I_O_ID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) DELETE sg =
      IMAGE (\u. (sg:B->B) o u) (group_carrier(galois_group(k,l) h) DELETE I)`
    (LABEL_TAC "img") THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_DELETE] THEN X_GEN_TAC `v:B->B` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `inverse(sg:B->B) o (v:B->B)` THEN
        SUBGOAL_THEN `(sg:B->B) o inverse sg = I /\ inverse sg o sg = I`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[PERMUTES_INVERSES_o]; ALL_TAC] THEN
        ASM_SIMP_TAC[o_ASSOC; I_O_ID] THEN
        SUBGOAL_THEN `inverse(inverse(sg:B->B)) = sg` SUBST1_TAC THENL
         [ASM_SMT_TAC[PERMUTES_INVERSE_INVERSE]; ASM_REWRITE_TAC[]];
        DISCH_THEN(X_CHOOSE_THEN `u:B->B` STRIP_ASSUME_TAC) THEN
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC `~(u:B->B = I)` THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM `\w:B->B. inverse(sg:B->B) o w`) THEN
        REWRITE_TAC[o_ASSOC; I_O_ID] THEN
        SUBGOAL_THEN `inverse(sg:B->B) o sg = I` SUBST1_TAC THENL
         [ASM_SMT_TAC[PERMUTES_INVERSES_o]; REWRITE_TAC[I_O_ID]] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:B. c IN ring_carrier l
            ==> (sg:B->B)
                 (ring_product l
                   (group_carrier(galois_group(k:A ring,l) (h:A->B)) DELETE I)
                   (\u. ring_sub l c (u t))) =
                ring_product l (group_carrier(galois_group(k,l) h) DELETE I)
                  (\u. ring_sub l (sg c) (sg(u t)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o BETA_RULE o
        ISPECL [`\u:B->B. ring_sub l (c:B) (u t)`;
               `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))
                DELETE I`] o
        MATCH_MP RING_HOMOMORPHISM_PRODUCT o
        check (fun th -> concl th = `ring_homomorphism(l:B ring,l) (sg:B->B)`))
      THEN ASM_SIMP_TAC[FINITE_DELETE; RING_SUB; IN_DELETE] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
      X_GEN_TAC `u:B->B` THEN REWRITE_TAC[IN_DELETE; o_THM] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`c:B`; `(u:B->B) t`] o
        MATCH_MP RING_HOMOMORPHISM_SUB o
        check (fun th -> concl th = `ring_homomorphism(l:B ring,l) (sg:B->B)`))
      THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "lag" THEN REWRITE_TAC[I_THM] THEN
    REMOVE_THEN "img" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `\u:B->B. (sg:B->B) o u`;
      `\v:B->B. ring_sub l ((sg:B->B) t) (v t)`;
      `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) DELETE I`]
      RING_PRODUCT_IMAGE) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `\u:B->B. (sg:B->B) o u`;
      `\v:B->B. ring_sub l ((h:A->B) x) (v t)`;
      `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) DELETE I`]
      RING_PRODUCT_IMAGE) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[o_DEF; o_THM] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_INV; RING_PRODUCT];
    ALL_TAC] THEN
  ABBREV_TAC
   `dt = ring_det (poly_ring l (:1))
          (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))
          (\f g. lagp ((f:B->B) o (g:B->B)))` THEN
  SUBGOAL_THEN
   `dt IN ring_carrier(poly_ring (l:B ring) (:1)) /\
    !y:B. y IN ring_carrier l
          ==> poly_eval l dt y =
              ring_det l (group_carrier(galois_group(k,l) (h:A->B)))
                (\f g. lag (f o g) y)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dt" THEN REWRITE_TAC[RING_DET] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`poly_ring (l:B ring) (:1)`; `l:B ring`; `\p. poly_eval l p (y:B)`;
      `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`;
      `\f g. lagp ((f:B->B) o (g:B->B)):(1->num)->B`]
      RING_DET_HOMOMORPHISM)) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVAL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_DET_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:B->B. s IN group_carrier(galois_group(k,l) (h:A->B))
             ==> lag s (t:B) = if s = I then ring_1 l else ring_0 l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "node" (MP_TAC o SPECL [`s:B->B`; `I:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(poly_eval l dt (t:B) = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_det l (group_carrier(galois_group(k,l) (h:A->B)))
        (\f g. lag (f o g) (t:B)) =
      ring_det l (group_carrier(galois_group(k,l) h))
        (\f g. if g = inverse f then ring_1 l else ring_0 l)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_DET_EQ THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`;
      `\f g:B->B. if g = inverse f then ring_1 (l:B ring) else ring_0 l`]
      RING_DET_EQ_0_COLUMNS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `vc:(B->B)->B` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!f:B->B. f IN group_carrier(galois_group(k,l) (h:A->B))
               ==> vc(inverse f) = ring_0 l`
    MP_TAC THENL
     [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B` o
        check (fun th ->
          is_forall(concl th) &&
          can (find_term
           ((=) `ring_sum:B ring->((B->B)->bool)->((B->B)->B)->B`))
           (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(MESON[] `a:B = b ==> a = z ==> b = z`) THEN
      TRANS_TAC EQ_TRANS
       `ring_sum l (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))
          (\jj. if jj = inverse (f:B->B) then (vc:(B->B)->B)(inverse f)
                else ring_0 l)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `jj:B->B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
        ASM_SIMP_TAC[RING_SUM_DELTA]];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `inverse(j:B->B)`) THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `inverse(inverse(j:B->B)) = j` SUBST1_TAC THENL
     [ASM_SMT_TAC[PERMUTES_INVERSE_INVERSE]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c:A. c IN ring_carrier k /\ ~(poly_eval l dt ((h:A->B) c) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `dt:(1->num)->B`] POLY_ROOT_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(poly_eval l dt (t:B) = ring_0 l)` THEN
      ASM_REWRITE_TAC[POLY_RING; POLY_EVAL_0];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN `INFINITE(IMAGE (h:A->B) (ring_carrier k))` ASSUME_TAC THENL
     [MATCH_MP_TAC INFINITE_IMAGE THEN ASM_SMT_TAC[ring_monomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(IMAGE (h:A->B) (ring_carrier k) SUBSET
        {x | x IN ring_carrier l /\ poly_eval l dt x = ring_0 l})`
    MP_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `INFINITE(IMAGE (h:A->B) (ring_carrier k))` THEN
      REWRITE_TAC[INFINITE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{x | x IN ring_carrier l /\
                       poly_eval l dt x = ring_0 (l:B ring)}` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; NOT_FORALL_THM;
                NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `~((h:A->B) c IN ring_carrier l /\
          poly_eval l dt (h c) = ring_0 l)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `(lag:(B->B)->B->B) I ((h:A->B) c)` THEN CONJ_TAC THENL
   [EXPAND_TAC "lag" THEN REWRITE_TAC[] THEN
    SIMP_TAC[RING_MUL; RING_INV; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det l (group_carrier(galois_group(k,l) (h:A->B)))
      (\f g. f (g ((lag:(B->B)->B->B) I (h c)))) =
    ring_det l (group_carrier(galois_group(k,l) h))
      (\f g. lag (f o g) (h c))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(i:B->B) o (j:B->B)`; `c:A`] o
      check (fun th -> can (find_term ((=) `lag:(B->B)->B->B`)) (concl th) &&
                       can (find_term ((=) `I:B->B`)) (concl th) &&
                       is_forall(concl th))) THEN
    ASM_SIMP_TAC[o_THM];
    UNDISCH_TAC `~(poly_eval l dt ((h:A->B) c) = ring_0 l)` THEN
    ASM_SIMP_TAC[]]);;

let GALOIS_NORMAL_BASIS_FROM_DET = prove
 (`!(h:A->B) k l a.
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        a IN ring_carrier l /\
        ~(ring_det l (group_carrier(galois_group(k,l) h)) (\f g. f(g a)) =
          ring_0 l)
        ==> (!c. (!f. f IN group_carrier(galois_group(k,l) h)
                      ==> c f IN ring_carrier k) /\
                 ring_sum l (group_carrier(galois_group(k,l) h))
                   (\f. ring_mul l (h(c f)) (f a)) = ring_0 l
                 ==> !f. f IN group_carrier(galois_group(k,l) h)
                         ==> c f = ring_0 k) /\
            (!x. x IN ring_carrier l
                 ==> ?c. (!f. f IN group_carrier(galois_group(k,l) h)
                              ==> c f IN ring_carrier k) /\
                         x = ring_sum l (group_carrier(galois_group(k,l) h))
                               (\f. ring_mul l (h(c f)) (f a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_monomorphism(k,l) (h:A->B) /\
    ring_homomorphism(k,l) h /\ field_extension(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) /\
    (!f. f IN group_carrier(galois_group(k,l) h)
         ==> ring_homomorphism(l,l) f /\
             (!x. x IN ring_carrier k ==> f(h x) = h x) /\
             (!x. x IN ring_carrier l ==> f x IN ring_carrier l))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    SIMP_TAC[IN_GALOIS_GROUP; ring_automorphism; RING_ISOMORPHISM] THEN
    MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!f. f IN group_carrier(galois_group(k,l) (h:A->B))
             ==> c f IN ring_carrier k) /\
        ring_sum l (group_carrier(galois_group(k,l) h))
          (\f. ring_mul l (h(c f)) (f (a:B))) = ring_0 l
        ==> !f. f IN group_carrier(galois_group(k,l) h) ==> c f = ring_0 k`
  (LABEL_TAC "indep") THENL
   [X_GEN_TAC `c:(B->B)->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i:B->B. i IN group_carrier(galois_group(k,l) (h:A->B))
               ==> ring_sum l (group_carrier(galois_group(k,l) h))
                    (\j. ring_mul l (i (j (a:B))) (h(c j))) = ring_0 l`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:B->B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `i:B->B` o
        check (fun th -> is_eq(concl th) &&
                         rhs(concl th) = `ring_0 (l:B ring)`)) THEN
      SUBGOAL_THEN `ring_homomorphism(l:B ring,l) (i:B->B)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      FIRST_ASSUM(MP_TAC o ISPECL
        [`\f:B->B. ring_mul l ((h:A->B)(c f)) (f (a:B))`;
         `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`] o
        MATCH_MP RING_HOMOMORPHISM_SUM) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC(MESON[] `a:B = b ==> a = z ==> b = z`) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:B->B` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN
       `(h:A->B)(c(j:B->B)) IN ring_carrier l /\ j (a:B) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`(h:A->B)(c(j:B->B))`; `(j:B->B) a`] o
        MATCH_MP RING_HOMOMORPHISM_MUL o
        check (fun th -> concl th = `ring_homomorphism(l:B ring,l) (i:B->B)`))
      THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`;
      `\(f:B->B) (g:B->B). f(g(a:B))`] RING_DET_EQ_0_COLUMNS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `\g:B->B. (h:A->B)(c g)`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!j:B->B. j IN group_carrier(galois_group(k,l) (h:A->B))
               ==> (h:A->B)(c j) IN ring_carrier l`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM; DE_MORGAN_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(c:(B->B)->A) f`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f g:B->B. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
               g IN group_carrier(galois_group(k,l) h)
               ==> (f (a:B) = g a <=> f = g)`
  (LABEL_TAC "inja") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_det l (group_carrier(galois_group(k,l) (h:A->B)))
          (\f g. f (g (a:B))) = ring_0 l)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_DET_IDENTICAL_COLUMNS THEN
    MAP_EVERY EXISTS_TAC [`f:B->B`; `g:B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (\g:B->B. g a) (group_carrier(galois_group(k,l) (h:A->B)))) /\
    IMAGE (\g:B->B. g a) (group_carrier(galois_group(k,l) h)) SUBSET
    ring_carrier l /\
    CARD(IMAGE (\g:B->B. g a) (group_carrier(galois_group(k,l) h))) =
    extension_degree(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`u1:B->B`; `u2:B->B`] THEN
      STRIP_TAC THEN
      USE_THEN "inja" (MP_TAC o SPECL [`u1:B->B`; `u2:B->B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_independent (k:A ring,l:B ring) (h:A->B)
      (IMAGE (\g:B->B. g a) (group_carrier(galois_group(k,l) h)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INDEPENDENT_FINITE] THEN X_GEN_TAC `d:B->A` THEN
    MP_TAC(ISPECL
     [`l:B ring`; `\g:B->B. g (a:B)`; `\y:B. ring_mul l ((h:A->B)(d y)) y`;
      `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`]
      RING_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`u1:B->B`; `u2:B->B`] THEN
      STRIP_TAC THEN
      USE_THEN "inja" (MP_TAC o SPECL [`u1:B->B`; `u2:B->B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    USE_THEN "indep" (MP_TAC o SPEC `\g:B->B. (d:B->A)(g a)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `matroid_dimension(ring_matroid (k,l) (h:A->B)) = extension_degree(k,l) h`
  ASSUME_TAC THENL
   [REWRITE_TAC[extension_degree] THEN
    ASM_SIMP_TAC[RING_MATROID_FINITE_DIMENSIONAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_span (k:A ring,l:B ring) (h:A->B)
      (IMAGE (\g:B->B. g a) (group_carrier(galois_group(k,l) h))) =
    ring_carrier l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ring_matroid (k:A ring,l:B ring) (h:A->B)`;
      `IMAGE (\g:B->B. g (a:B))
        (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))`]
      MATROID_BASIS_LARGE_INDEPENDENT) THEN
    ASM_SIMP_TAC[RING_MATROID_FINITE_DIMENSIONAL; RING_MATROID_INDEPENDENT;
                 matroid_basis; RING_MATROID_SPANNING; LE_REFL] THEN
    SIMP_TAC[ring_spanning];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`;
    `IMAGE (\g:B->B. g (a:B))
      (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))`]
    RING_SPAN_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\s:B->bool. (x:B) IN s`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\g:B->B. (d:B->A)(g a)` THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `!y. y IN IMAGE (\g:B->B. g a)
                   (group_carrier(galois_group(k,l) (h:A->B)))
                   ==> (d:B->A) y IN ring_carrier k` THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `x:B`)) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `\g:B->B. g (a:B)`; `\y:B. ring_mul l ((h:A->B)(d y)) y`;
    `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`]
    RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`u1:B->B`; `u2:B->B`] THEN
    STRIP_TAC THEN
    USE_THEN "inja" (MP_TAC o SPECL [`u1:B->B`; `u2:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Integral normal bases. Let s be a subring of l stable under G = Gal(l/k), *)
(* such that every y in l has a nonzero c in k with h(c) y in s. Scaling the *)
(* element of GALOIS_NORMAL_BASIS_DET into s gives w in s whose determinant  *)
(* D, that of the matrix f(g(w)), is nonzero (RING_DET_ROWS_MUL), so the     *)
(* f(w) are a basis (GALOIS_NORMAL_BASIS_FROM_DET). The rows of the matrix   *)
(* are permuted by G, so D changes sign under G (RING_DET_PERMUTE_ROWS) and  *)
(* D^2 = h(d) for a nonzero d in k (FIXED_FIELD_GALOIS_GROUP of              *)
(* Library/galois.ml). Writing x in s as a k-combination of the g(w) and     *)
(* applying the f in G, Cramer's rule (RING_DET_ADJUGATE_COLUMNS of          *)
(* Library/ring_det.ml) puts D times each coefficient in s, so h(d) x is a   *)
(* combination of the g(w) with coefficients c having h(c) in s              *)
(* (GALOIS_INTEGRAL_NORMAL_BASIS). For a DVR r, with l finite Galois over    *)
(* the field K = fraction_ring r and s the integral closure O_l of r, the    *)
(* coefficients and d lie in r, which is integrally closed                   *)
(* (DVR_INTEGRAL_CLOSURE_NORMAL_BASIS, in the abstract form; completeness is *)
(* not needed). With a uniformizer t, (d) = (t)^n (DVR_IDEAL_MAXIMAL_POW),   *)
(* so t^n O_l lies in the lattice A = sum_f r f(w), which is finitely        *)
(* generated, G-stable and the direct sum of the f(A0) for A0 = r w          *)
(* (DVR_INTEGRAL_CLOSURE_NORMAL_BASIS_LATTICE, in the abstract DVR form).    *)
(* ------------------------------------------------------------------------- *)

let GALOIS_INTEGRAL_NORMAL_BASIS = prove
 (`!(h:A->B) k l s.
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        INFINITE(ring_carrier k) /\ s subring_of l /\
        (!f x. f IN group_carrier(galois_group(k,l) h) /\ x IN s
               ==> f x IN s) /\
        (!y. y IN ring_carrier l
             ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                     ring_mul l (h c) y IN s)
        ==> ?w d. w IN s /\
                  (!c. (!f. f IN group_carrier(galois_group(k,l) h)
                            ==> c f IN ring_carrier k) /\
                       ring_sum l (group_carrier(galois_group(k,l) h))
                         (\f. ring_mul l (h(c f)) (f w)) = ring_0 l
                       ==> !f. f IN group_carrier(galois_group(k,l) h)
                               ==> c f = ring_0 k) /\
                  d IN ring_carrier k /\ ~(d = ring_0 k) /\ h d IN s /\
                  h d = ring_pow l
                         (ring_det l (group_carrier(galois_group(k,l) h))
                            (\f g. f(g w))) 2 /\
                  !x. x IN s
                      ==> ?c. (!f. f IN group_carrier(galois_group(k,l) h)
                                   ==> c f IN ring_carrier k /\
                                       h(c f) IN s) /\
                              ring_mul l (h d) x =
                              ring_sum l (group_carrier(galois_group(k,l) h))
                                (\f. ring_mul l (h(c f)) (f w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM(LABEL_TAC "scale") THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_monomorphism(k,l) (h:A->B) /\
    ring_homomorphism(k,l) h /\ integral_domain l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) /\
    (!f. f IN group_carrier(galois_group(k,l) h)
         ==> ring_homomorphism(l,l) f /\ f permutes ring_carrier l /\
             (!x. x IN ring_carrier k ==> f(h x) = h x) /\
             (!x. x IN ring_carrier l ==> f x IN ring_carrier l))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    SIMP_TAC[IN_GALOIS_GROUP; ring_automorphism; RING_ISOMORPHISM] THEN
    MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET] o
    GEN_REWRITE_RULE I [subring_of]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_NORMAL_BASIS_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:B` STRIP_ASSUME_TAC) THEN
  USE_THEN "scale" (MP_TAC o SPEC `a0:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(h:A->B) c0 IN ring_carrier l /\ ~(h c0 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c0:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `w = ring_mul l ((h:A->B) c0) a0` THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g:B->B. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
               g IN group_carrier(galois_group(k,l) h)
               ==> f(g w) IN s`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g:B->B. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
               g IN group_carrier(galois_group(k,l) h)
               ==> f(g w) = ring_mul l (h(c0:A)) (f(g(a0:B)))`
  (LABEL_TAC "fgw") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "w" THEN
    SUBGOAL_THEN
     `ring_homomorphism(l:B ring,l) (f:B->B) /\
      ring_homomorphism(l,l) (g:B->B) /\
      (g:B->B) a0 IN ring_carrier l /\
      f((h:A->B) c0) = h c0 /\ g(h c0) = h c0`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(h:A->B) c0`; `a0:B`] o
      MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th -> concl th = `ring_homomorphism(l:B ring,l) (g:B->B)`))
    THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(h:A->B) c0`; `(g:B->B) a0`] o
      MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th -> concl th = `ring_homomorphism(l:B ring,l) (f:B->B)`))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det l (group_carrier(galois_group(k,l) (h:A->B)))
      (\f g. f(g(w:B))) =
    ring_mul l
     (ring_product l (group_carrier(galois_group(k,l) h)) (\f:B->B. h(c0:A)))
     (ring_det l (group_carrier(galois_group(k,l) h)) (\f g. f(g(a0:B))))`
  (LABEL_TAC "dmul") THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`;
      `\f:B->B. (h:A->B) c0`; `\f g:B->B. (f:B->B)(g(a0:B))`]
     RING_DET_ROWS_MUL)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_DET_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_det l (group_carrier(galois_group(k,l) (h:A->B)))
        (\f g. f(g(w:B))) = ring_0 l)`
  ASSUME_TAC THENL
   [USE_THEN "dmul" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`;
      `ring_product l (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))
         (\f:B->B. h(c0:A))`;
      `ring_det l (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))
         (\f g:B->B. (f:B->B)(g(a0:B)))`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[RING_PRODUCT; RING_DET] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0];
    ALL_TAC] THEN
  REMOVE_THEN "dmul" (K ALL_TAC) THEN REMOVE_THEN "fgw" (K ALL_TAC) THEN
  ABBREV_TAC
   `dw = ring_det l (group_carrier(galois_group(k,l) (h:A->B)))
           (\f g. f(g(w:B)))` THEN
  SUBGOAL_THEN `(dw:B) IN s` ASSUME_TAC THENL
   [EXPAND_TAC "dw" THEN MATCH_MP_TAC RING_DET_SUBRING THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(dw:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg:B->B. sg IN group_carrier(galois_group(k,l) (h:A->B))
              ==> sg(ring_pow l dw 2) = ring_pow l dw 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(l:B ring,l) (sg:B->B) /\ sg permutes ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:B->B) dw =
      ring_mul l
       (ring_sign l
         (\f:B->B. if f IN group_carrier(galois_group(k,l) (h:A->B))
                   then sg o f else f))
       dw`
    ASSUME_TAC THENL
     [EXPAND_TAC "dw" THEN
      MP_TAC(BETA_RULE(ISPECL
       [`l:B ring`; `l:B ring`; `sg:B->B`;
        `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`;
        `\f g:B->B. (f:B->B)(g(w:B))`] RING_DET_HOMOMORPHISM)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`l:B ring`; `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`;
        `\f g:B->B. (f:B->B)(g(w:B))`;
        `\f:B->B. if f IN group_carrier(galois_group(k,l) (h:A->B))
                  then (sg:B->B) o f else f`] RING_DET_PERMUTE_ROWS)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PERMUTES_INJECTIVE_RESTRICT THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE];
          REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
          ASM_SMT_TAC[PERMUTES_INJECTIVE]];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_DET_EQ THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_2] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`dw:B`; `dw:B`] o
      MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th -> concl th = `ring_homomorphism(l:B ring,l) (sg:B->B)`))
    THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r e x:B. e IN ring_carrier r /\ x IN ring_carrier r /\
                ring_mul r e e = ring_1 r
                ==> ring_mul r (ring_mul r e x) (ring_mul r e x) =
                    ring_mul r x x`) THEN
    ASM_REWRITE_TAC[RING_SIGN; RING_SIGN_IDEMPOTENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `?d:A. d IN ring_carrier k /\ (h:A->B) d = ring_pow l dw 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\t:B->bool. ring_pow l (dw:B) 2 IN t`) THEN
    REWRITE_TAC[IN_FIXED_FIELD; IN_IMAGE] THEN
    ASM_SIMP_TAC[RING_POW] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:(B->B)->A.
        (!f. f IN group_carrier(galois_group(k,l) (h:A->B))
             ==> c f IN ring_carrier k) /\
        ring_sum l (group_carrier(galois_group(k,l) h))
          (\f. ring_mul l (h(c f)) (f(w:B))) IN s
        ==> !i. i IN group_carrier(galois_group(k,l) h)
                ==> ring_mul l dw (h(c i)) IN s`
  (LABEL_TAC "cramer") THENL
   [X_GEN_TAC `c:(B->B)->A` THEN STRIP_TAC THEN
    X_GEN_TAC `i:B->B` THEN DISCH_TAC THEN
    ABBREV_TAC
     `x = ring_sum l (group_carrier(galois_group(k,l) (h:A->B)))
            (\f. ring_mul l (h((c:(B->B)->A) f)) (f(w:B)))` THEN
    SUBGOAL_THEN
     `!f:B->B. f IN group_carrier(galois_group(k,l) (h:A->B))
               ==> f(x:B) =
                   ring_sum l (group_carrier(galois_group(k,l) h))
                     (\g. ring_mul l (f(g(w:B))) (h((c:(B->B)->A) g)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN EXPAND_TAC "x" THEN
      SUBGOAL_THEN `ring_homomorphism(l:B ring,l) (f:B->B)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o BETA_RULE o ISPECL
        [`\g:B->B. ring_mul l ((h:A->B)((c:(B->B)->A) g)) (g(w:B))`;
         `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`] o
        MATCH_MP RING_HOMOMORPHISM_SUM o
        check (fun th -> concl th = `ring_homomorphism(l:B ring,l) (f:B->B)`))
      THEN ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN
       `(h:A->B)((c:(B->B)->A) g) IN ring_carrier l /\
        (g:B->B) w IN ring_carrier l /\ (f:B->B)(h(c g)) = h(c g) /\
        f(g w) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`(h:A->B)((c:(B->B)->A) g)`; `(g:B->B) w`] o
        MATCH_MP RING_HOMOMORPHISM_MUL o
        check (fun th -> concl th = `ring_homomorphism(l:B ring,l) (f:B->B)`))
      THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f j:B->B. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
                 j IN group_carrier(galois_group(k,l) h)
                 ==> ring_cofactor l (group_carrier(galois_group(k,l) h))
                       (\f g. f(g(w:B))) f j IN s`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_cofactor] THEN
      MATCH_MP_TAC RING_DET_SUBRING THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l dw ((h:A->B)((c:(B->B)->A) i)) =
      ring_sum l (group_carrier(galois_group(k,l) h))
       (\f. ring_mul l
             (ring_cofactor l (group_carrier(galois_group(k,l) h))
               (\f g. f(g(w:B))) f i)
             (f(x:B)))`
    SUBST1_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL
       [`l:B ring`; `\y:B. y IN s`;
        `\f:B->B. ring_mul l
           (ring_cofactor l
             (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))
             (\f g:B->B. (f:B->B)(g(w:B))) f i) (f(x:B))`;
        `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`]
       RING_SUM_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l (group_carrier(galois_group(k,l) (h:A->B)))
       (\g:B->B. if g = i then ring_mul l dw (h((c:(B->B)->A) i))
                 else ring_0 l)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l (group_carrier(galois_group(k,l) (h:A->B)))
       (\g:B->B. ring_sum l (group_carrier(galois_group(k,l) h))
          (\f. ring_mul l
                (ring_mul l
                  (ring_cofactor l (group_carrier(galois_group(k,l) h))
                    (\f g. f(g(w:B))) f i)
                  (f(g w)))
                (h((c:(B->B)->A) g))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`l:B ring`;
        `\f:B->B. ring_mul l
           (ring_cofactor l
             (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))
             (\f g:B->B. (f:B->B)(g(w:B))) f i) (f((g:B->B) w))`;
        `(h:A->B)((c:(B->B)->A) g)`;
        `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`]
       RING_SUM_RMUL)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_COFACTOR]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(BETA_RULE(ISPECL
       [`l:B ring`; `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`;
        `\f g:B->B. (f:B->B)(g(w:B))`; `i:B->B`; `g:B->B`]
       RING_DET_ADJUGATE_COLUMNS)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_CASES_TAC `(g:B->B) = i` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `~((i:B->B) = g)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LZERO THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l (group_carrier(galois_group(k,l) (h:A->B)))
       (\f:B->B. ring_sum l (group_carrier(galois_group(k,l) h))
          (\g. ring_mul l
                (ring_mul l
                  (ring_cofactor l (group_carrier(galois_group(k,l) h))
                    (\f g. f(g(w:B))) f i)
                  (f(g w)))
                (h((c:(B->B)->A) g))))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(BETA_RULE(ISPECL
       [`l:B ring`;
        `\f g:B->B. ring_mul l
           (ring_mul l
             (ring_cofactor l
               (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))
               (\f g:B->B. (f:B->B)(g(w:B))) f i)
             (f(g w)))
           ((h:A->B)((c:(B->B)->A) g))`;
        `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`;
        `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`]
       RING_SUM_SWAP)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[RING_COFACTOR];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(f:B->B) x =
      ring_sum l (group_carrier(galois_group(k,l) (h:A->B)))
        (\g. ring_mul l (f(g(w:B))) (h((c:(B->B)->A) g)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`;
      `\g:B->B. ring_mul l ((f:B->B)(g(w:B))) ((h:A->B)((c:(B->B)->A) g))`;
      `ring_cofactor l
        (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))
        (\f g:B->B. (f:B->B)(g(w:B))) f i`;
      `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`]
     RING_SUM_LMUL)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_COFACTOR]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_COFACTOR];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`w:B`; `d:A`] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:B`]
      GALOIS_NORMAL_BASIS_FROM_DET) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `dw:B`; `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ASM_SIMP_TAC[RING_POW_2];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:B`]
    GALOIS_NORMAL_BASIS_FROM_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(B->B)->A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  USE_THEN "cramer" (MP_TAC o SPEC `c:(B->B)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `\f:B->B. ring_mul k (d:A) ((c:(B->B)->A) f)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:(B->B)->A) f IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`d:A`; `(c:(B->B)->A) f`] o
      MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th ->
      concl th = `ring_homomorphism(k:A ring,l:B ring) (h:A->B)`))
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_POW_2] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_mul l dw dw) ((h:A->B)((c:(B->B)->A) f)) =
      ring_mul l dw (ring_mul l dw (h(c f)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`;
    `\f:B->B. ring_mul l ((h:A->B)((c:(B->B)->A) f)) (f(w:B))`;
    `ring_pow l (dw:B) 2`;
    `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`]
   RING_SUM_LMUL)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(c:(B->B)->A) f IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`d:A`; `(c:(B->B)->A) f`] o
    MATCH_MP RING_HOMOMORPHISM_MUL o
    check (fun th ->
      concl th = `ring_homomorphism(k:A ring,l:B ring) (h:A->B)`))
  THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
  ASM_SIMP_TAC[RING_POW]);;

let DVR_INTEGRAL_CLOSURE_NORMAL_BASIS = prove
 (`!r (l:B ring) h.
        DVR r /\ finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h
        ==> ?w d.
              integral_element (r,l)
                (h o ring_fractionate r {a:A | ring_regular r a}) w /\
              (!c. (!f. f IN group_carrier(galois_group(fraction_ring r,l) h)
                        ==> c f IN ring_carrier(fraction_ring r)) /\
                   ring_sum l
                     (group_carrier(galois_group(fraction_ring r,l) h))
                     (\f. ring_mul l (h(c f)) (f w)) = ring_0 l
                   ==> !f. f IN group_carrier
                                 (galois_group(fraction_ring r,l) h)
                           ==> c f = ring_0(fraction_ring r)) /\
              d IN ring_carrier r /\ ~(d = ring_0 r) /\
              h(ring_fractionate r {a | ring_regular r a} d) =
              ring_pow l
               (ring_det l
                 (group_carrier(galois_group(fraction_ring r,l) h))
                 (\f g. f(g w))) 2 /\
              !x. integral_element (r,l)
                    (h o ring_fractionate r {a | ring_regular r a}) x
                  ==> ?c. (!f. f IN group_carrier
                                     (galois_group(fraction_ring r,l) h)
                               ==> c f IN ring_carrier r) /\
                          ring_mul l
                           (h(ring_fractionate r {a | ring_regular r a} d))
                           x =
                          ring_sum l
                           (group_carrier(galois_group(fraction_ring r,l) h))
                           (\f. ring_mul l
                                 (h(ring_fractionate r {a | ring_regular r a}
                                     (c f)))
                                 (f w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `j = ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN
   `PID(r:A ring) /\ integral_domain r /\ ~(field r) /\ integrally_closed r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN; PID_IMP_INTEGRALLY_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(r,fraction_ring r) (j:A->A#A->bool) /\
    ring_homomorphism(r,fraction_ring r) j /\
    field(fraction_ring r) /\ field(l:B ring) /\
    ring_monomorphism(fraction_ring r,l) (h:(A#A->bool)->B) /\
    ring_homomorphism(fraction_ring r,l) h /\
    ring_homomorphism(r,l) (h o j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_FRACTIONATE; FRACTION_FIELD;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM; finite_extension;
                  field_extension; RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN `INFINITE(ring_carrier(fraction_ring(r:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INFINITE_SUPERSET THEN
    EXISTS_TAC `IMAGE (j:A->A#A->bool) (ring_carrier r)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INFINITE_IMAGE THEN CONJ_TAC THENL
       [REWRITE_TAC[INFINITE] THEN
        ASM_MESON_TAC[FINITE_INTEGRAL_DOMAIN_IMP_FIELD];
        ASM_SMT_TAC[ring_monomorphism]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(fraction_ring r) /\
        integral_element (r,l) ((h:(A#A->bool)->B) o (j:A->A#A->bool)) (h z)
        ==> ?a. a IN ring_carrier r /\ z = j a`
  (LABEL_TAC "pre") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `fraction_ring(r:A ring)`; `l:B ring`;
      `j:A->A#A->bool`; `h:(A#A->bool)->B`; `z:A#A->bool`]
     INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integrally_closed] o
      check (fun th -> concl th = `integrally_closed(r:A ring)`)) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`; `l:B ring`;
    `{x | integral_element (r,l)
           ((h:(A#A->bool)->B) o (j:A->A#A->bool)) x}`]
   GALOIS_INTEGRAL_NORMAL_BASIS) THEN
  ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f:B->B`; `x:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `l:B ring`; `(h:(A#A->bool)->B) o (j:A->A#A->bool)`;
        `f:B->B`; `x:B`] INTEGRAL_ELEMENT_AUTOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_GALOIS_GROUP];
        REWRITE_TAC[o_THM] THEN
        ASM_SMT_TAC[IN_GALOIS_GROUP; RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `y:B`]
        FRACTION_RING_INTEGRAL_MULTIPLE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
        MP_TAC(ISPECL
         [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`; `l:B ring`]
         FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
        ASM_SIMP_TAC[algebraic_extension];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(j:A->A#A->bool) e` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `e:A`] INTEGRAL_DOMAIN_REGULAR) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`;
                       `j:A->A#A->bool`; `e:A`] RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` (X_CHOOSE_THEN `d0:A#A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "main"))))))))) THEN
  USE_THEN "pre" (MP_TAC o SPEC `d0:A#A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`w:B`; `d:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `j:A->A#A->bool`]
      RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "main" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(B->B)->A#A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(fraction_ring r,l)
                                        (h:(A#A->bool)->B))
        ==> ?a:A. a IN ring_carrier r /\ (c:(B->B)->A#A->bool) f = j a`
  MP_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    USE_THEN "pre" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `e:(B->B)->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC `e:(B->B)->A` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    lhs(concl th) =
    `ring_mul l ((h:(A#A->bool)->B)((j:A->A#A->bool) d)) (x:B)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let DVR_INTEGRAL_CLOSURE_NORMAL_BASIS_LATTICE = prove
 (`!r (l:B ring) h m t.
        DVR r /\ maximal_ideal r m /\ t IN ring_carrier r /\
        ideal_generated r {t} = m /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h
        ==> ?w lat0 lat n.
              integral_element (r,l)
                (h o ring_fractionate r {a:A | ring_regular r a}) w /\
              lat0 = ring_span (r,l)
                      (h o ring_fractionate r {a | ring_regular r a}) {w} /\
              lat = ring_span (r,l)
                     (h o ring_fractionate r {a | ring_regular r a})
                     (IMAGE (\f. f w)
                       (group_carrier(galois_group(fraction_ring r,l) h))) /\
              (!x. x IN lat
                   ==> integral_element (r,l)
                         (h o ring_fractionate r {a | ring_regular r a}) x) /\
              (!f x. f IN group_carrier(galois_group(fraction_ring r,l) h) /\
                     x IN lat
                     ==> f x IN lat) /\
              (!y. (!f. f IN group_carrier(galois_group(fraction_ring r,l) h)
                        ==> y f IN lat0)
                   ==> ring_sum l
                        (group_carrier(galois_group(fraction_ring r,l) h))
                        (\f. f(y f)) IN lat) /\
              (!x. x IN lat
                   ==> ?y. (!f. f IN group_carrier
                                      (galois_group(fraction_ring r,l) h)
                                ==> y f IN lat0) /\
                           ring_sum l
                            (group_carrier(galois_group(fraction_ring r,l) h))
                            (\f. f(y f)) = x) /\
              (!y y'. (!f. f IN group_carrier(galois_group(fraction_ring r,l) h)
                           ==> y f IN lat0 /\ y' f IN lat0) /\
                      ring_sum l
                       (group_carrier(galois_group(fraction_ring r,l) h))
                       (\f. f(y f)) =
                      ring_sum l
                       (group_carrier(galois_group(fraction_ring r,l) h))
                       (\f. f(y' f))
                      ==> !f. f IN group_carrier
                                    (galois_group(fraction_ring r,l) h)
                              ==> y f = y' f) /\
              (!x. integral_element (r,l)
                     (h o ring_fractionate r {a | ring_regular r a}) x
                   ==> ring_mul l
                        (h(ring_fractionate r {a | ring_regular r a}
                            (ring_pow r t n))) x IN lat)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `j = ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN `PID(r:A ring) /\ integral_domain r /\ ~(field r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(r,fraction_ring r) (j:A->A#A->bool) /\
    ring_homomorphism(r,fraction_ring r) j /\
    field(fraction_ring r) /\ field(l:B ring) /\
    ring_monomorphism(fraction_ring r,l) (h:(A#A->bool)->B) /\
    ring_homomorphism(fraction_ring r,l) h /\
    ring_homomorphism(r,l) (h o j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_FRACTIONATE; FRACTION_FIELD;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM; finite_extension;
                  field_extension; RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> ((h:(A#A->bool)->B) o (j:A->A#A->bool)) a IN ring_carrier l /\
              j a IN ring_carrier(fraction_ring r)`
  ASSUME_TAC THENL
   [REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(fraction_ring r,l)
                                    (h:(A#A->bool)->B))) /\
    (!f. f IN group_carrier(galois_group(fraction_ring r,l) h)
         ==> ring_homomorphism(l,l) f /\ ring_automorphism l f /\
             (!x. x IN ring_carrier(fraction_ring r) ==> f(h x) = h x) /\
             (!x. x IN ring_carrier l ==> f x IN ring_carrier l)) /\
    (!f g. f IN group_carrier(galois_group(fraction_ring r,l) h) /\
           g IN group_carrier(galois_group(fraction_ring r,l) h)
           ==> f o g IN group_carrier(galois_group(fraction_ring r,l) h))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GALOIS_GROUP_COMPOSE] THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN
    SMT_TAC[ring_automorphism; RING_ISOMORPHISM;
              RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`]
    DVR_INTEGRAL_CLOSURE_NORMAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` (X_CHOOSE_THEN `d:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "indep")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dspan")))))))) THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f a x. f IN group_carrier(galois_group(fraction_ring r,l)
                                           (h:(A#A->bool)->B)) /\
            a IN ring_carrier r /\ x IN ring_carrier l
            ==> f(ring_mul l ((h o (j:A->A#A->bool)) a) x) =
                ring_mul l ((h o j) a) (f x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(l:B ring,l) (f:B->B) /\
      ((h:(A#A->bool)->B) o (j:A->A#A->bool)) a IN ring_carrier l /\
      f((h o j) a) = (h o j) a`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`((h:(A#A->bool)->B) o (j:A->A#A->bool)) a`; `x:B`] o
      MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th -> concl th = `ring_homomorphism(l:B ring,l) (f:B->B)`))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(fraction_ring r,l)
                                       (h:(A#A->bool)->B))
        ==> integral_element (r,l) (h o (j:A->A#A->bool)) (f w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `l:B ring`; `(h:(A#A->bool)->B) o (j:A->A#A->bool)`;
      `f:B->B`; `w:B`] INTEGRAL_ELEMENT_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:(A#A->bool)->B)((j:A->A#A->bool) d) = ring_0 l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`fraction_ring(r:A ring)`; `l:B ring`;
                   `h:(A#A->bool)->B`; `(j:A->A#A->bool) d`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`;
                   `j:A->A#A->bool`; `d:A`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_det l (group_carrier(galois_group(fraction_ring r,l)
                                  (h:(A#A->bool)->B)))
        (\f g. f(g(w:B))) = ring_0 l)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((h:(A#A->bool)->B)((j:A->A#A->bool) d) = ring_0 l)` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_POW_2; RING_0; RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g:B->B. f IN group_carrier(galois_group(fraction_ring r,l)
                                              (h:(A#A->bool)->B)) /\
               g IN group_carrier(galois_group(fraction_ring r,l) h)
               ==> (f w = g w <=> f = g)`
  (LABEL_TAC "inja") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_det l (group_carrier(galois_group(fraction_ring r,l)
                                    (h:(A#A->bool)->B)))
          (\f g. f(g(w:B))) = ring_0 l)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_DET_IDENTICAL_COLUMNS THEN
    MAP_EVERY EXISTS_TAC [`f:B->B`; `g:B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!f. f IN group_carrier(galois_group(fraction_ring r,l)
                                           (h:(A#A->bool)->B))
             ==> c f IN ring_carrier r)
        ==> ring_sum l (group_carrier(galois_group(fraction_ring r,l) h))
              (\f. ring_mul l ((h o (j:A->A#A->bool))(c f)) (f(w:B))) IN
            ring_span (r,l) (h o j)
             (IMAGE (\f:B->B. f w)
               (group_carrier(galois_group(fraction_ring r,l) h)))`
  (LABEL_TAC "inspan") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_SUM THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SPAN_MUL THEN
    SUBGOAL_THEN `(c:(B->B)->A) f IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC RING_SPAN_INC THEN REWRITE_TAC[IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_span (r,l) ((h:(A#A->bool)->B) o (j:A->A#A->bool))
              (IMAGE (\f:B->B. f w)
                (group_carrier(galois_group(fraction_ring r,l) h)))
        ==> ?c. (!f. f IN group_carrier(galois_group(fraction_ring r,l) h)
                     ==> c f IN ring_carrier r) /\
                x = ring_sum l
                     (group_carrier(galois_group(fraction_ring r,l) h))
                     (\f. ring_mul l ((h o j)(c f)) (f w))`
  (LABEL_TAC "char") THENL
   [MP_TAC(ISPECL
     [`(h:(A#A->bool)->B) o (j:A->A#A->bool)`; `r:A ring`; `l:B ring`;
      `IMAGE (\f:B->B. f w)
        (group_carrier(galois_group(fraction_ring(r:A ring),l:B ring)
                                   (h:(A#A->bool)->B)))`]
     RING_SPAN_FINITE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\f:B->B. (c:B->A)(f w)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC
     `!y. y IN IMAGE (\f:B->B. f w)
                (group_carrier(galois_group(fraction_ring r,l)
                                           (h:(A#A->bool)->B)))
          ==> (c:B->A) y IN ring_carrier r` THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o
      check (fun th -> is_eq(concl th) && lhs(concl th) = `x:B`)) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `\f:B->B. f (w:B)`;
      `\y:B. ring_mul l (((h:(A#A->bool)->B) o (j:A->A#A->bool))
                          ((c:B->A) y)) y`;
      `group_carrier(galois_group(fraction_ring(r:A ring),l:B ring)
                                 (h:(A#A->bool)->B))`]
      RING_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`u1:B->B`; `u2:B->B`] THEN
      STRIP_TAC THEN
      USE_THEN "inja" (MP_TAC o SPECL [`u1:B->B`; `u2:B->B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg x. sg IN group_carrier(galois_group(fraction_ring r,l)
                                           (h:(A#A->bool)->B)) /\
           x IN ring_span (r,l) (h o (j:A->A#A->bool))
                 (IMAGE (\f:B->B. f w)
                   (group_carrier(galois_group(fraction_ring r,l) h)))
           ==> sg x IN ring_span (r,l) (h o j)
                        (IMAGE (\f:B->B. f w)
                          (group_carrier(galois_group(fraction_ring r,l) h)))`
  (LABEL_TAC "stab") THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(l:B ring,l) (sg:B->B) /\ sg(ring_0 l) = ring_0 l`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; MESON_TAC[RING_HOMOMORPHISM_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_span (r,l) ((h:(A#A->bool)->B) o (j:A->A#A->bool))
                (IMAGE (\f:B->B. f w)
                  (group_carrier(galois_group(fraction_ring r,l) h)))
          ==> x IN ring_carrier l /\
              (sg:B->B) x IN
              ring_span (r,l) (h o j)
               (IMAGE (\f:B->B. f w)
                 (group_carrier(galois_group(fraction_ring r,l) h)))`
    (fun th -> MESON_TAC[th]) THEN
    MATCH_MP_TAC ring_span_INDUCT THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[RING_0; RING_SPAN_0]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN X_GEN_TAC `f:B->B` THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SPAN_INC THEN REWRITE_TAC[IN_IMAGE] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `(sg:B->B) o (f:B->B)` THEN ASM_SIMP_TAC[o_THM];
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o
        MATCH_MP RING_HOMOMORPHISM_ADD o
        check (fun th ->
          concl th = `ring_homomorphism(l:B ring,l) (sg:B->B)`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SPAN_ADD THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL] THEN MATCH_MP_TAC RING_SPAN_MUL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n e. e IN ring_carrier r /\ ring_pow r t n = ring_mul r (d:A) e`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ideal_generated r {d:A}`]
      DVR_IDEAL_MAXIMAL_POW) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. (d:A) IN s`) THEN
      ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF; IN_SING];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o AP_TERM
      `\s:A->bool. ring_pow r (t:A) n IN s`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> concl th = `ideal_generated r {t:A} = m`)) THEN
    ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SELF; RING_POW] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w:B`; `ring_span (r,l) ((h:(A#A->bool)->B) o (j:A->A#A->bool)) {w}`;
    `ring_span (r,l) ((h:(A#A->bool)->B) o (j:A->A#A->bool))
      (IMAGE (\f:B->B. f w)
        (group_carrier(galois_group(fraction_ring r,l) h)))`;
    `n:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(h:(A#A->bool)->B) o (j:A->A#A->bool)`; `r:A ring`; `l:B ring`;
    `w:B`] RING_SPAN_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN
    DISCH_THEN(fun th -> USE_THEN "char" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(B->B)->A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_SUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_SIMP_TAC[];
    X_GEN_TAC `y:(B->B)->B` THEN
    DISCH_THEN(X_CHOOSE_TAC `c:(B->B)->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    SUBGOAL_THEN
     `ring_sum l (group_carrier(galois_group(fraction_ring r,l)
                                            (h:(A#A->bool)->B)))
        (\f. f((y:(B->B)->B) f)) =
      ring_sum l (group_carrier(galois_group(fraction_ring r,l) h))
        (\f. ring_mul l ((h o (j:A->A#A->bool))((c:(B->B)->A) f)) (f w))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      USE_THEN "inspan" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(fun th -> USE_THEN "char" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(B->B)->A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC
     `\f:B->B. ring_mul l (((h:(A#A->bool)->B) o (j:A->A#A->bool))
                            ((c:(B->B)->A) f)) w` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      EXISTS_TAC `(c:(B->B)->A) f` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`y:(B->B)->B`; `y':(B->B)->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:(B->B)->A` (X_CHOOSE_TAC `c':(B->B)->A`) o
      REWRITE_RULE[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
                   RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
     (LABEL_TAC "sumeq")) THEN
    SUBGOAL_THEN
     `!f. f IN group_carrier(galois_group(fraction_ring r,l)
                                         (h:(A#A->bool)->B))
          ==> (j:A->A#A->bool)((c:(B->B)->A) f) = j((c':(B->B)->A) f)`
    ASSUME_TAC THENL
     [USE_THEN "indep"
       (MP_TAC o SPEC
         `\f:B->B. ring_sub (fraction_ring r)
                    ((j:A->A#A->bool)((c:(B->B)->A) f))
                    (j((c':(B->B)->A) f))`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `ring_sub l
           (ring_sum l (group_carrier(galois_group(fraction_ring r,l)
                                                  (h:(A#A->bool)->B)))
             (\f. f((y:(B->B)->B) f)))
           (ring_sum l (group_carrier(galois_group(fraction_ring r,l) h))
             (\f. f((y':(B->B)->B) f)))` THEN
        CONJ_TAC THENL
         [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN
          MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN
          FIRST_ASSUM(MP_TAC o SPECL
           [`(j:A->A#A->bool)((c:(B->B)->A) f)`;
            `(j:A->A#A->bool)((c':(B->B)->A) f)`] o
            MATCH_MP RING_HOMOMORPHISM_SUB o
            check (fun th ->
              concl th = `ring_homomorphism(fraction_ring r,l:B ring)
                                           (h:(A#A->bool)->B)`)) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          ASM_SIMP_TAC[] THEN REWRITE_TAC[o_THM] THEN
          MATCH_MP_TAC RING_SUB_RDISTRIB THEN
          ASM_SMT_TAC[o_THM];
          USE_THEN "sumeq" SUBST1_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
          REWRITE_TAC[RING_SUM]];
        MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `f:B->B` THEN
        ASM_CASES_TAC
         `(f:B->B) IN group_carrier(galois_group(fraction_ring r,l)
                                               (h:(A#A->bool)->B))` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
        MATCH_MP_TAC RING_SUB_EQ_0 THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "dspan" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(B->B)->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_mul l ((h:(A#A->bool)->B)((j:A->A#A->bool)(ring_mul r d e))) x =
      ring_mul l ((h o j) e) (ring_mul l (h(j d)) x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[o_THM] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`d:A`; `e:A`] o
        MATCH_MP RING_HOMOMORPHISM_MUL o
        check (fun th ->
          concl th = `ring_homomorphism(r:A ring,l:B ring)
                       ((h:(A#A->bool)->B) o (j:A->A#A->bool))`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b x:B. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN ring_carrier r
                    ==> ring_mul r (ring_mul r a b) x =
                        ring_mul r b (ring_mul r a x)`) THEN
      ASM_SMT_TAC[o_THM; INTEGRAL_ELEMENT_IN_CARRIER];
      MATCH_MP_TAC RING_SPAN_MUL THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) &&
        lhs(concl th) =
        `ring_mul l ((h:(A#A->bool)->B)((j:A->A#A->bool) d)) (x:B)`)) THEN
      USE_THEN "inspan" (MP_TAC o SPEC `c:(B->B)->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[o_THM]]]]);;
