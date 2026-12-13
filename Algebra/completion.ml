(* ========================================================================= *)
(* Adic filtrations, the Artin-Rees lemma, the Krull intersection theorem    *)
(* and adic completions of modules over a commutative ring.                  *)
(*                                                                           *)
(* The j-adic filtration of an r-module M is module_ideal_pow r M j n, the   *)
(* submodule j^n M. The Rees algebra rees_ring r j is the subring of r[t]    *)
(* of polynomials whose t^n coefficient lies in j^n; it is Noetherian when   *)
(* r is, as it is generated over r by the a t for generators a of j.         *)
(* With it come the Artin-Rees lemma (ARTIN_REES) and the Krull intersection *)
(* theorem (KRULL_INTERSECTION and its corollaries). Completions are inverse *)
(* limits of the M/j^n M, as compatible sequences of cosets; for rings,      *)
(* adically_complete r j says the canonical map r -> r^ is an isomorphism.   *)
(* Hensel's lemma (HENSEL_LEMMA_COMPLETE) holds for m-adically complete      *)
(* rings, so complete local rings are Henselian (henselian_local_ring), with *)
(* unique roots in a residue class over a domain                             *)
(* (HENSEL_LEMMA_COMPLETE_UNIQUE); it gives Teichmuller lifts                *)
(* (ADICALLY_COMPLETE_TEICHMULLER) and lifts of residue maps                 *)
(* (ADICALLY_COMPLETE_RESIDUE_LIFT). Idempotents lift in j-adically complete *)
(* rings.                                                                    *)
(* ========================================================================= *)

needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;

(* ------------------------------------------------------------------------- *)
(* Ideal products acting on modules: (j k) s = j (k s), and the j-adic       *)
(* filtration j^n M of a module.                                             *)
(* ------------------------------------------------------------------------- *)

let MODULE_IDEAL_PRODUCT_IDEAL_PROD = prove
 (`!r (M:B group#(A->B->B)) j k s.
        module r M /\ ring_ideal r j /\ ring_ideal r k /\
        s SUBSET group_carrier(FST M)
        ==> module_ideal_product r M (ideal_prod r j k) s =
            module_ideal_product r M j (module_ideal_product r M k s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`; `k:A->bool`;
    `s:B->bool`] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `module r (G:B group,e:A->B->B)`)))
   [MODULE_SMUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL; MODULE_0_SMUL;
    MODULE_NEG_SMUL] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THENL
   [ABBREV_TAC
     `t = module_ideal_product r (G:B group,e:A->B->B) j
            (module_ideal_product r (G,e) k s)` THEN
    SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) t` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ideal_prod r j k SUBSET {c | c IN ring_carrier r /\
                                   (e:A->B->B) c x IN t}`
    MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    REWRITE_TAC[ideal_prod] THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; ring_setmul; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:A`] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `b':A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier r /\ (b':A) IN ring_carrier r`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL] THEN EXPAND_TAC "t" THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_INC] THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBMODULE_IMP_SUBSET) THEN
      EXISTS_TAC `r:A ring` THEN EXISTS_TAC `e:A->B->B` THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT; MODULE_IDEAL_PRODUCT_INC];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ABBREV_TAC
     `t = module_ideal_product r (G:B group,e:A->B->B)
            (ideal_prod r j k) s` THEN
    SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) t` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product r (G,e) k s SUBSET
      {y | y IN group_carrier G /\ (e:A->B->B) a y IN t}`
    MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
      MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`] THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; ETA_AX];
      MAP_EVERY X_GEN_TAC [`b:A`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier r /\ (y:B) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_ELIM_THM] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (CONJ (ASSUME `(a:A) IN ring_carrier r`)
          (CONJ (ASSUME `(b:A) IN ring_carrier r`)
                (ASSUME `(y:B) IN group_carrier G`))))]) o
        check (fun th -> can (find_term ((=) `ring_mul (r:A ring)`))
                             (concl th))) THEN
      EXPAND_TAC "t" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_PROD; RING_MUL_IN_IDEAL_PROD]]]);;

let module_ideal_pow = new_definition
 `module_ideal_pow r (M:B group#(A->B->B)) j n =
        module_ideal_product r M (ideal_pow r j n) (group_carrier(FST M))`;;

let SUBMODULE_MODULE_IDEAL_POW = prove
 (`!r (M:B group#(A->B->B)) j n.
        module r M ==> submodule r M (module_ideal_pow r M j n)`,
  SIMP_TAC[module_ideal_pow; SUBMODULE_MODULE_IDEAL_PRODUCT]);;

let MODULE_IDEAL_POW_SUBSET = prove
 (`!r (M:B group#(A->B->B)) j n.
        module r M ==> module_ideal_pow r M j n SUBSET group_carrier(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MESON_TAC[SUBMODULE_MODULE_IDEAL_POW; SUBMODULE_IMP_SUBSET]);;

let MODULE_IDEAL_POW_INC = prove
 (`!r (M:B group#(A->B->B)) j n a x.
        module r M /\ a IN ideal_pow r j n /\ x IN group_carrier(FST M)
        ==> SND M a x IN module_ideal_pow r M j n`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_ideal_pow] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]);;

let MODULE_IDEAL_POW_0 = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M ==> module_ideal_pow r M j 0 = group_carrier(FST M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[MODULE_IDEAL_POW_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `x = SND (M:B group#(A->B->B)) (ring_1 r) x` SUBST1_TAC THENL
   [ASM_MESON_TAC[MODULE_1_SMUL_GEN];
    MATCH_MP_TAC MODULE_IDEAL_POW_INC THEN
    ASM_REWRITE_TAC[IDEAL_POW_0; RING_1]]);;

let MODULE_IDEAL_POW_SUC = prove
 (`!r (M:B group#(A->B->B)) j n.
        module r M /\ ring_ideal r j
        ==> module_ideal_pow r M j (SUC n) =
            module_ideal_product r M j (module_ideal_pow r M j n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_pow; IDEAL_POW_SUC] THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_IDEAL_PROD THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; SUBSET_REFL]);;

let MODULE_IDEAL_POW_ADD = prove
 (`!r (M:B group#(A->B->B)) j m n.
        module r M /\ ring_ideal r j
        ==> module_ideal_pow r M j (m + n) =
            module_ideal_product r M (ideal_pow r j m)
                                     (module_ideal_pow r M j n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_pow] THEN
  ASM_SIMP_TAC[IDEAL_POW_ADD; RING_IDEAL_IMP_SUBSET] THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_IDEAL_PROD THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; SUBSET_REFL]);;

let MODULE_IDEAL_PRODUCT_MONO = prove
 (`!r (M:B group#(A->B->B)) j k s t.
        module r M /\ ring_ideal r k /\ j SUBSET k /\ s SUBSET t /\
        t SUBSET group_carrier(FST M)
        ==> module_ideal_product r M j s SUBSET module_ideal_product r M k t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM SET_TAC[]);;

let MODULE_IDEAL_POW_ANTIMONO = prove
 (`!r (M:B group#(A->B->B)) j m n.
        module r M /\ ring_ideal r j /\ m <= n
        ==> module_ideal_pow r M j n SUBSET module_ideal_pow r M j m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_pow] THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; SUBSET_REFL; IDEAL_POW_ANTIMONO;
               RING_IDEAL_IMP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The Rees algebra of j: the subring of r[t] of polynomials whose t^n       *)
(* coefficient lies in j^n. It is Noetherian when r is, since it is          *)
(* generated over r by the a t for generators a of j.                        *)
(* ------------------------------------------------------------------------- *)

let rees_ring = new_definition
 `rees_ring r (j:A->bool) =
        subring_generated (poly_ring r (:1))
         {p | p IN ring_carrier(poly_ring r (:1)) /\
              !n. coeff n p IN ideal_pow r j n}`;;

let REES_RING_SUBRING = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> {p | p IN ring_carrier(poly_ring r (:1)) /\
                 !n. coeff n p IN ideal_pow r j n} subring_of
            poly_ring r (:1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
  REWRITE_TAC[POLY_RING; COEFF_POLY_0; COEFF_POLY_1; COEFF_POLY_NEG;
              COEFF_POLY_ADD] THEN
  SIMP_TAC[IN_RING_IDEAL_0; IN_RING_IDEAL_NEG; IN_RING_IDEAL_ADD;
           RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW; IDEAL_POW_0; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:(1->num)->A`; `q:(1->num)->A`] THEN STRIP_TAC THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[COEFF_POLY_MUL] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  SUBGOAL_THEN `n = a + (n - a):num` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_POW_ADD; RING_IDEAL_IMP_SUBSET; ARITH_RULE
    `a <= n ==> (a + (n - a)) - a = n - a:num`] THEN
  MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET]);;

let REES_RING = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> ring_carrier(rees_ring r j) =
            {p | p IN ring_carrier(poly_ring r (:1)) /\
                 !n. coeff n p IN ideal_pow r j n} /\
            ring_0(rees_ring r j) = ring_0(poly_ring r (:1)) /\
            ring_1(rees_ring r j) = ring_1(poly_ring r (:1)) /\
            ring_neg(rees_ring r j) = ring_neg(poly_ring r (:1)) /\
            ring_add(rees_ring r j) = ring_add(poly_ring r (:1)) /\
            ring_mul(rees_ring r j) = ring_mul(poly_ring r (:1)) /\
            ring_pow(rees_ring r j) = ring_pow(poly_ring r (:1))`,
  SIMP_TAC[rees_ring; CARRIER_SUBRING_GENERATED_SUBRING; REES_RING_SUBRING;
           CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED]);;

let RING_HOMOMORPHISM_REES_RING_CONST = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> ring_homomorphism (r,rees_ring r j) (poly_const r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rees_ring] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ; REES_RING_SUBRING] THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; POLY_CONST; COEFF_POLY_CONST] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[IDEAL_POW_0; IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW]);;

let REES_RING_MONOMIAL = prove
 (`!r j c n.
        ring_ideal r j /\ c IN ideal_pow r j n
        ==> ring_mul (poly_ring r (:1)) (poly_const r c)
             (ring_pow (poly_ring r (:1)) (poly_var r one) n) IN
            ring_carrier(rees_ring r (j:A->bool))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REES_RING; IN_ELIM_THM; COEFF_POLY_CONST_MUL_VAR_POW] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_POW; POLY_CONST; POLY_VAR; IN_UNIV];
    GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW]]);;

let NOETHERIAN_FINITE_TYPE_ALGEBRA = prove
 (`!r s (h:A->B).
        noetherian_ring r /\ finite_type_algebra (r,s) h
        ==> noetherian_ring s`,
  REWRITE_TAC[FINITE_TYPE_ALGEBRA_POLY_EPIMORPHISM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`poly_ring (r:A ring) (1..n)`; `s:B ring`;
                       `f:((num->num)->A)->B`]
                      NOETHERIAN_RING_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[NOETHERIAN_POLY_RING; FINITE_NUMSEG]);;

let REES_RING_GENERATED = prove
 (`!r j g:A->bool.
        g SUBSET ring_carrier r /\ ideal_generated r g = j
        ==> subring_generated (rees_ring r j)
             (IMAGE (poly_const r) (ring_carrier r) UNION
              IMAGE (\a. ring_mul (poly_ring r (:1)) (poly_const r a)
                          (poly_var r one)) g) =
            rees_ring r j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. ring_mul (poly_ring r (:1)) (poly_const r a) (poly_var r one) =
        ring_mul (poly_ring r (:1)) (poly_const r a)
         (ring_pow (poly_ring (r:A ring) (:1)) (poly_var r one) 1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [SIMP_TAC[RING_POW_1; POLY_VAR; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c n. c IN ring_carrier r
           ==> ring_mul (poly_ring r (:1)) (poly_const r c)
                (ring_pow (poly_ring r (:1)) (poly_var r one) n) IN
               ring_carrier(poly_ring r (:1))) /\
    (!n. ring_mul (poly_ring r (:1)) (poly_const r (ring_0 r))
          (ring_pow (poly_ring r (:1)) (poly_var r one) n) =
         ring_0(poly_ring (r:A ring) (:1))) /\
    (!c n. c IN ring_carrier r
           ==> ring_mul (poly_ring r (:1)) (poly_const r (ring_neg r c))
                (ring_pow (poly_ring r (:1)) (poly_var r one) n) =
               ring_neg (poly_ring r (:1))
                (ring_mul (poly_ring r (:1)) (poly_const r c)
                  (ring_pow (poly_ring r (:1)) (poly_var r one) n))) /\
    (!c d n. c IN ring_carrier r /\ d IN ring_carrier r
             ==> ring_mul (poly_ring r (:1)) (poly_const r (ring_add r c d))
                  (ring_pow (poly_ring r (:1)) (poly_var r one) n) =
                 ring_add (poly_ring r (:1))
                  (ring_mul (poly_ring r (:1)) (poly_const r c)
                    (ring_pow (poly_ring r (:1)) (poly_var r one) n))
                  (ring_mul (poly_ring r (:1)) (poly_const r d)
                    (ring_pow (poly_ring r (:1)) (poly_var r one) n))) /\
    (!e c n. e IN ring_carrier r /\ c IN ring_carrier r
             ==> ring_mul (poly_ring r (:1)) (poly_const r (ring_mul r e c))
                  (ring_pow (poly_ring r (:1)) (poly_var r one) n) =
                 ring_mul (poly_ring r (:1)) (poly_const r e)
                  (ring_mul (poly_ring r (:1)) (poly_const r c)
                    (ring_pow (poly_ring r (:1)) (poly_var r one) n))) /\
    (!a d n. a IN ring_carrier r /\ d IN ring_carrier r
             ==> ring_mul (poly_ring r (:1)) (poly_const r (ring_mul r a d))
                  (ring_pow (poly_ring r (:1)) (poly_var r one) (SUC n)) =
                 ring_mul (poly_ring r (:1))
                  (ring_mul (poly_ring r (:1)) (poly_const r a)
                    (ring_pow (poly_ring r (:1)) (poly_var r one) 1))
                  (ring_mul (poly_ring r (:1)) (poly_const r d)
                    (ring_pow (poly_ring r (:1)) (poly_var r one) n))) /\
    (!c. c IN ring_carrier r
         ==> ring_mul (poly_ring r (:1)) (poly_const r c)
              (ring_pow (poly_ring r (:1)) (poly_var r one) 0) =
             poly_const (r:A ring) c)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_var (r:A ring) one IN ring_carrier(poly_ring r (:1))`
    ASSUME_TAC THENL [REWRITE_TAC[POLY_VAR; IN_UNIV]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_ADD_RDISTRIB; RING_MUL_LNEG;
                 RING_MUL_ASSOC; RING_MUL_LZERO; RING_POW_0;
                 RING_MUL_RID; RING_POW_1] THEN
    REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (R:((1->num)->A)ring) (ring_mul R x y) (ring_mul R t z) =
      ring_mul R (ring_mul R (ring_mul R x t) y) z`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->bool) SUBSET j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[SUBSET] THEN
    ASM_MESON_TAC[IDEAL_GENERATED_INC];
    ALL_TAC] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  ABBREV_TAC
   `sg = ring_carrier(subring_generated (rees_ring r j)
         (IMAGE (poly_const r) (ring_carrier r) UNION
          IMAGE (\a. ring_mul (poly_ring r (:1)) (poly_const r a)
                      (ring_pow (poly_ring r (:1)) (poly_var r one) 1))
                (g:A->bool)))` THEN
  SUBGOAL_THEN `(sg:((1->num)->A)->bool) subring_of rees_ring r j` ASSUME_TAC
  THENL [EXPAND_TAC "sg" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED];
         ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN sg /\ y IN sg ==> ring_add (poly_ring r (:1)) x y IN sg) /\
    (!x y. x IN sg /\ y IN sg ==> ring_mul (poly_ring r (:1)) x y IN sg) /\
    (!x. x IN sg ==> ring_neg (poly_ring r (:1)) x IN sg) /\
    ring_0 (poly_ring (r:A ring) (:1)) IN (sg:((1->num)->A)->bool)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP REES_RING (ASSUME `ring_ideal r (j:A->bool)`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SMT_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_NEG;
                  IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r ==> poly_const r c IN sg) /\
    (!a. a IN g
         ==> ring_mul (poly_ring r (:1)) (poly_const r a)
              (ring_pow (poly_ring r (:1)) (poly_var r one) 1) IN
             (sg:((1->num)->A)->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN EXPAND_TAC "sg" THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    (CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]]) THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_REES_RING_CONST;
                    RING_HOMOMORPHISM_IN_CARRIER];
      MATCH_MP_TAC REES_RING_MONOMIAL THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
      ASM SET_TAC[];
      ASM_SMT_TAC[RING_HOMOMORPHISM_REES_RING_CONST;
                    RING_HOMOMORPHISM_IN_CARRIER];
      MATCH_MP_TAC REES_RING_MONOMIAL THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_ideal r
         {c | c IN ring_carrier r /\
              ring_mul (poly_ring r (:1)) (poly_const r c)
               (ring_pow (poly_ring r (:1)) (poly_var r one) n) IN
              (sg:((1->num)->A)->bool)}`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN j
        ==> ring_mul (poly_ring r (:1)) (poly_const r a)
             (ring_pow (poly_ring r (:1)) (poly_var r one) 1) IN
            (sg:((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!d. s SUBSET d /\ d SUBSET {x:A | P x} ==> !x. x IN s ==> P x`) THEN
    EXISTS_TAC
     `{c | c IN ring_carrier r /\
           ring_mul (poly_ring r (:1)) (poly_const r c)
            (ring_pow (poly_ring r (:1)) (poly_var r one) 1) IN
           (sg:((1->num)->A)->bool)}` THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    EXPAND_TAC "j" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n c. c IN ideal_pow r j n
          ==> ring_mul (poly_ring r (:1)) (poly_const r c)
               (ring_pow (poly_ring r (:1)) (poly_var r one) n) IN
              (sg:((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[IDEAL_POW_0]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `!d. s SUBSET d /\ d SUBSET {x:A | P x} ==> !x. x IN s ==> P x`) THEN
    EXISTS_TAC
     `{c | c IN ring_carrier r /\
           ring_mul (poly_ring r (:1)) (poly_const r c)
            (ring_pow (poly_ring r (:1)) (poly_var r one) (SUC n)) IN
           (sg:((1->num)->A)->bool)}` THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    REWRITE_TAC[IDEAL_POW_SUC; ideal_prod] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; ring_setmul; IN_ELIM_THM] THEN
    X_GEN_TAC `c:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (d:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:(1->num)->A` THEN
  ASM_SIMP_TAC[REES_RING; IN_ELIM_THM] THEN
  STRIP_TAC THEN FIRST_ASSUM(SUBST1_TAC o MATCH_MP POLY_EXPAND) THEN
  SUBGOAL_THEN
   `ring_sum (poly_ring r (:1)) (0..poly_deg r (p:(1->num)->A))
     (\i. ring_mul (poly_ring r (:1)) (poly_const r (coeff i p))
           (ring_pow (poly_ring r (:1)) (poly_var r one) i)) =
    ring_sum (rees_ring r j) (0..poly_deg r p)
     (\i. ring_mul (poly_ring r (:1)) (poly_const r (coeff i p))
           (ring_pow (poly_ring r (:1)) (poly_var r one) i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[rees_ring] THEN
    ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED; REES_RING_SUBRING] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[SET_RULE
     `{x:num | x IN s /\ P x} = s <=> !x. x IN s ==> P x`] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `j:A->bool`; `coeff i (p:(1->num)->A)`; `i:num`]
                 REES_RING_MONOMIAL) THEN
    ASM_SIMP_TAC[REES_RING; IN_ELIM_THM];
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_SIMP_TAC[]]);;

let NOETHERIAN_REES_RING = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j
        ==> noetherian_ring (rees_ring r j)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `rees_ring r (j:A->bool)`;
                       `poly_const (r:A ring):A->(1->num)->A`]
                      NOETHERIAN_FINITE_TYPE_ALGEBRA) THEN
  ASM_SIMP_TAC[finite_type_algebra; RING_HOMOMORPHISM_REES_RING_CONST] THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:A->bool` o GEN_REWRITE_RULE I
    [noetherian_ring]) THEN
  ASM_REWRITE_TAC[finitely_generated_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `IMAGE (\a. ring_mul (poly_ring r (:1)) (poly_const r a) (poly_var r one))
          (g:A->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; REES_RING_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `j:A->bool`; `a:A`; `1`] REES_RING_MONOMIAL) THEN
  ASM_SIMP_TAC[IDEAL_POW_1; RING_POW_1; POLY_VAR; IN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "j" THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_INC]);;

(* ------------------------------------------------------------------------- *)
(* The Artin-Rees lemma: for r Noetherian, M finitely generated and s a      *)
(* submodule, j^n M INTER s = j^(n-k) (j^k M INTER s) for all n >= k. The    *)
(* proof works in X = R* (x) M over the Rees algebra R*, with components     *)
(* pi_n(p (x) x) = coeff n p x. The z in X with all pi_n z in s form an      *)
(* R*-submodule (REES_RING_SUBMODULE: closure under r and the a t is         *)
(* enough), which is finitely generated, by elements of degree <= k.         *)
(* ------------------------------------------------------------------------- *)

let REES_RING_SUBMODULE = prove
 (`!r j (M:C group#(((1->num)->A)->C->C)) s.
        ring_ideal r j /\ module (rees_ring r j) M /\ s subgroup_of FST M /\
        (!c x. c IN ring_carrier r /\ x IN s
               ==> SND M (poly_const r c) x IN s) /\
        (!a x. a IN j /\ x IN s
               ==> SND M (ring_mul (poly_ring r (:1)) (poly_const r a)
                           (poly_var r one)) x IN s)
        ==> submodule (rees_ring r j) M s`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `j:A->bool`; `H:C group`; `f:((1->num)->A)->C->C`;
    `s:C->bool`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[submodule] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `ring_carrier(rees_ring r j) SUBSET
    {q | q IN ring_carrier(rees_ring r j) /\
         !x. x IN s ==> (f:((1->num)->A)->C->C) q x IN s}`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `j:A->bool`]
         REES_RING_GENERATED) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_RING_IDEAL; RING_IDEAL_IMP_SUBSET] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `a:A` THEN DISCH_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_REES_RING_CONST;
                    RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(SPECL [`r:A ring`; `j:A->bool`; `a:A`; `1`]
                   REES_RING_MONOMIAL) THEN
      ASM_SIMP_TAC[IDEAL_POW_1; RING_POW_1; POLY_VAR; IN_UNIV]];
    REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    MAP_EVERY (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `module (rees_ring r j) (H:C group,f:((1->num)->A)->C->C)`)))
     [MODULE_ADD_SMUL; MODULE_MUL_SMUL; MODULE_0_SMUL; MODULE_1_SMUL;
      MODULE_NEG_SMUL] THEN
    REPEAT DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
    ASM SET_TAC[]]);;

let MODULE_IDEAL_PRODUCT_CARRIER = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M /\ submodule r M s
        ==> module_ideal_product r M (ring_carrier r) s = s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_SUBSET; RING_IDEAL_CARRIER] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `x = (e:A->B->B) (ring_1 r) x` SUBST1_TAC THENL
   [ASM_MESON_TAC[MODULE_1_SMUL];
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
    ASM_REWRITE_TAC[RING_IDEAL_CARRIER; RING_1]]);;

let MODULE_TENSOR_INDUCT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) t.
        submodule r (tensor_module r (M,N)) t /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> module_tensor r (M,N) x y IN t)
        ==> group_carrier(FST(tensor_module r (M,N))) SUBSET t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `t:((B#C->A)->bool)->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM MODULE_SPAN_MODULE_TENSOR] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `{module_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) x y |
      x,y | x IN group_carrier G /\ y IN group_carrier H}`;
    `t:((B#C->A)->bool)->bool`] MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let ARTIN_REES = prove
 (`!r (M:B group#(A->B->B)) j s.
        noetherian_ring r /\ ring_ideal r j /\ module r M /\
        finitely_generated_module r M /\ submodule r M s
        ==> ?k. !n. k <= n
                    ==> module_ideal_pow r M j n INTER s =
                        module_ideal_product r M (ideal_pow r j (n - k))
                         (module_ideal_pow r M j k INTER s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`; `s:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,rees_ring r j) (poly_const (r:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_REES_RING_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `rees_ring r (j:A->bool)`;
                 `poly_const (r:A ring):A->(1->num)->A`;
                 `(G:B group,e:A->B->B)`]
                MODULE_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `rees_ring r (j:A->bool)`;
                 `poly_const (r:A ring):A->(1->num)->A`;
                 `(G:B group,e:A->B->B)`]
                FINITELY_GENERATED_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] NOETHERIAN_REES_RING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!p. p IN ring_carrier(rees_ring r j)
         ==> ring_polynomial r p /\ ring_powerseries r p /\
             !n. coeff n p IN ideal_pow r j n /\
                 coeff n p IN ring_carrier (r:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REES_RING; IN_ELIM_THM; POLY_RING] THEN
    MESON_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; COEFF_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. module_homomorphism r
         (tensor_module r
           (algebra_module (r,rees_ring r j) (poly_const r),(G,e)),(G,e))
         (tensor_lift r (algebra_module (r,rees_ring r j) (poly_const r),(G,e))
                      (G,e) (\p x. e (coeff n p) x)) /\
        (!p x. p IN ring_carrier(rees_ring r j) /\ x IN group_carrier G
               ==> tensor_lift r
                    (algebra_module (r,rees_ring r j) (poly_const r),(G,e))
                    (G,e) (\p x. e (coeff n p) x)
                    (module_tensor r
                      (algebra_module (r,rees_ring r j) (poly_const r),(G,e))
                      p x) =
                   (e:A->B->B) (coeff n p) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `FST(algebra_module (r:A ring,rees_ring r j) (poly_const r))`;
      `SND(algebra_module (r:A ring,rees_ring r j) (poly_const r))`;
      `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
      `\p x. (e:A->B->B) (coeff n p) x`] TENSOR_LIFT) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
      REWRITE_TAC[algebra_module; MODULE_BILINEAR; RING_ADDITIVE_GROUP] THEN
      MAP_EVERY (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `module r (G:B group,e:A->B->B)`)))
       [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
        MODULE_SMUL_SMUL_SYM] THEN
      REPEAT DISCH_TAC THEN
      MP_TAC(MATCH_MP REES_RING (ASSUME `ring_ideal r (j:A->bool)`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM; POLY_RING; COEFF_POLY_ADD] THEN
      ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[COEFF_POLY_LMUL; RING_POLYNOMIAL_IMP_POWERSERIES;
                    COEFF_IN_CARRIER];
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (algebra_module (r,rees_ring r j) (poly_const (r:A ring))) /\
    module r (tensor_module r
               (algebra_module (r,rees_ring r j) (poly_const r),
                (G:B group,e:A->B->B)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `algebra_module (r,rees_ring r j) (poly_const (r:A ring))`;
                 `(G:B group,e:A->B->B)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `algebra_module (r,rees_ring r j) (poly_const (r:A ring))`;
                 `(G:B group,e:A->B->B)`] MODULE_TENSOR_INDUCT) THEN
  MP_TAC(ISPECL [`r:A ring`; `rees_ring r (j:A->bool)`;
                 `poly_const (r:A ring):A->(1->num)->A`;
                 `G:B group`; `e:A->B->B`] BASE_CHANGE_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `rees_ring r (j:A->bool)`;
                 `poly_const (r:A ring):A->(1->num)->A`;
                 `(G:B group,e:A->B->B)`] BASE_CHANGE_MODULE_RESTRICT) THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; FST;
                  BASE_CHANGE_MODULE] THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `GQ = FST(tensor_module r
             (algebra_module (r,rees_ring r j) (poly_const r),
              (G:B group,e:A->B->B)))` THEN
  ABBREV_TAC
   `eQ = SND(tensor_module r
             (algebra_module (r,rees_ring r j) (poly_const r),
              (G:B group,e:A->B->B)))` THEN
  ABBREV_TAC
   `eX = SND(base_change_module (r,rees_ring r j) (poly_const r)
              (G:B group,e:A->B->B))` THEN
  SUBGOAL_THEN
   `base_change_module (r,rees_ring r j) (poly_const r) (G:B group,e:A->B->B) =
    GQ,eX`
  SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
    MAP_EVERY EXPAND_TAC ["GQ"; "eX"] THEN REWRITE_TAC[BASE_CHANGE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tensor_module r
     (algebra_module (r,rees_ring r j) (poly_const r),(G:B group,e:A->B->B)) =
    GQ,eQ`
  (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THENL
   [MAP_EVERY EXPAND_TAC ["GQ"; "eQ"] THEN REWRITE_TAC[PAIR]; ALL_TAC] THEN
  ABBREV_TAC
   `q n = tensor_lift r
            (algebra_module (r,rees_ring r j) (poly_const r),(G,e))
            (G,e) (\p x. (e:A->B->B) (coeff n p) x)` THEN
  ABBREV_TAC
   `tens = module_tensor r
            (algebra_module (r,rees_ring r j) (poly_const r),
             (G:B group,e:A->B->B))` THEN
  SUBGOAL_THEN
   `!n. (!z. z IN group_carrier GQ ==> q n z IN group_carrier G) /\
        q n (group_id GQ) = group_id G /\
        (!z. z IN group_carrier GQ
             ==> q n (group_inv GQ z) = group_inv G (q n z)) /\
        (!z w. z IN group_carrier GQ /\ w IN group_carrier GQ
               ==> q n (group_mul GQ z w) = group_mul G (q n z) (q n w)) /\
        (!a z. a IN ring_carrier r /\ z IN group_carrier GQ
               ==> (q:num->((((1->num)->A)#B->A)->bool)->B) n (eQ a z) =
                   (e:A->B->B) a (q n z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o SPEC `n:num`) THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_carrier GQ SUBSET
        {z | z IN group_carrier GQ /\
             (q:num->((((1->num)->A)#B->A)->bool)->B) n z IN
             module_ideal_pow r (G:B group,e:A->B->B) j n}`
  (ASSUME_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM]) THENL
   [X_GEN_TAC `n:num` THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
      MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`] THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_POW];
      ASM_SIMP_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
        MODULE_IDEAL_POW_INC) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier GQ SUBSET
    {z | z IN group_carrier GQ /\
         ?d. !n. d < n
                 ==> (q:num->((((1->num)->A)#B->A)->bool)->B) n z =
                     group_id (G:B group)}`
  (ASSUME_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM]) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
      MP_TAC(MATCH_MP MODULE_SMUL
       (ASSUME `module r (GQ:((((1->num)->A)#B->A)->bool)group,
                          eQ:A->((((1->num)->A)#B->A)->bool)->
                             ((((1->num)->A)#B->A)->bool))`)) THEN
      MP_TAC(MATCH_MP MODULE_SMUL_ID
       (ASSUME `module r (G:B group,e:A->B->B)`)) THEN
      REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_INV_ID;
                   GROUP_MUL_LID] THEN
      REPEAT STRIP_TAC THENL
       [EXISTS_TAC `d:num` THEN ASM_SIMP_TAC[GROUP_INV_ID];
        EXISTS_TAC `d + d':num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `d < m /\ d' < m:num` STRIP_ASSUME_TAC THENL
         [ASM_ARITH_TAC; ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID]];
        EXISTS_TAC `d:num` THEN ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`p:(1->num)->A`; `x:B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `poly_deg r (p:(1->num)->A)` THEN
      ASM_SIMP_TAC[COEFF_ABOVE_DEG] THEN
      ASM_MESON_TAC[MODULE_0_SMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN j
        ==> (!z. z IN group_carrier GQ
                 ==> (q:num->((((1->num)->A)#B->A)->bool)->B) 0
                      (eX (ring_mul (poly_ring r (:1)) (poly_const r a)
                            (poly_var r one)) z) = group_id G) /\
            (!n z. z IN group_carrier GQ
                   ==> q (SUC n)
                        (eX (ring_mul (poly_ring r (:1)) (poly_const r a)
                              (poly_var r one)) z) =
                       (e:A->B->B) a (q n z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ABBREV_TAC
     `u = ring_mul (poly_ring r (:1)) (poly_const r a)
                   (poly_var (r:A ring) one)` THEN
    SUBGOAL_THEN `(u:(1->num)->A) IN ring_carrier(rees_ring r j)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`r:A ring`; `j:A->bool`; `a:A`; `1`]
                   REES_RING_MONOMIAL) THEN
      ASM_SIMP_TAC[IDEAL_POW_1; RING_POW_1; POLY_VAR; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(rees_ring r j)
          ==> ring_mul (rees_ring r j) u p IN ring_carrier(rees_ring r j) /\
              coeff 0 (ring_mul (rees_ring r j) u p) = ring_0 r /\
              !n. coeff (SUC n) (ring_mul (rees_ring r j) u p) =
                  ring_mul r a (coeff n (p:(1->num)->A))`
    ASSUME_TAC THENL
     [X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MP_TAC(MATCH_MP REES_RING (ASSUME `ring_ideal r (j:A->bool)`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN EXPAND_TAC "u" THEN
      SUBGOAL_THEN `(p:(1->num)->A) IN ring_carrier(poly_ring r (:1))`
      ASSUME_TAC THENL
       [UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(rees_ring r j)` THEN
        SIMP_TAC[MATCH_MP REES_RING (ASSUME `ring_ideal r (j:A->bool)`);
                 IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[COEFF_POLY_CONST_MUL_VAR_MUL; NOT_SUC; SUC_SUB1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism r
       ((GQ:((((1->num)->A)#B->A)->bool)group,
         eQ:A->((((1->num)->A)#B->A)->bool)->((((1->num)->A)#B->A)->bool)),
        (GQ,eQ)) (eX(u:(1->num)->A))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; X_GEN_TAC `n:num`] THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `algebra_module (r,rees_ring r j) (poly_const (r:A ring))`;
        `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
        `\z:((((1->num)->A)#B->A)->bool).
           (q:num->((((1->num)->A)#B->A)->bool)->B) 0 (eX (u:(1->num)->A) z)`;
        `\z:((((1->num)->A)#B->A)->bool). group_id(G:B group)`]
       MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
      ASM_REWRITE_TAC[FST; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [ONCE_REWRITE_TAC[GSYM o_DEF] THEN REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(GQ:((((1->num)->A)#B->A)->bool)group,
                     eQ:A->((((1->num)->A)#B->A)->bool)->
                        ((((1->num)->A)#B->A)->bool))` THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`r:A ring`;
                       `(GQ:((((1->num)->A)#B->A)->bool)group,
                         eQ:A->((((1->num)->A)#B->A)->bool)->
                            ((((1->num)->A)#B->A)->bool))`;
                       `(G:B group,e:A->B->B)`] MODULE_HOMOMORPHISM_ZERO) THEN
        ASM_REWRITE_TAC[FST];
        ASM_SIMP_TAC[] THEN
        ASM_MESON_TAC[MODULE_0_SMUL]];
      MP_TAC(ISPECL
       [`r:A ring`;
        `algebra_module (r,rees_ring r j) (poly_const (r:A ring))`;
        `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
        `\z:((((1->num)->A)#B->A)->bool).
           (q:num->((((1->num)->A)#B->A)->bool)->B) (SUC n)
            (eX (u:(1->num)->A) z)`;
        `\z:((((1->num)->A)#B->A)->bool).
           (e:A->B->B) a ((q:num->((((1->num)->A)#B->A)->bool)->B) n z)`]
       MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
      ASM_REWRITE_TAC[FST; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [ONCE_REWRITE_TAC[GSYM o_DEF] THEN REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(GQ:((((1->num)->A)#B->A)->bool)group,
                     eQ:A->((((1->num)->A)#B->A)->bool)->
                        ((((1->num)->A)#B->A)->bool))` THEN
        ASM_SIMP_TAC[];
        ONCE_REWRITE_TAC[GSYM o_DEF] THEN REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(G:B group,e:A->B->B)` THEN
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
        ASM_SIMP_TAC[] THEN
        ASM_MESON_TAC[MODULE_MUL_SMUL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN j
        ==> ring_mul (poly_ring r (:1)) (poly_const r a) (poly_var r one) IN
            ring_carrier(rees_ring r (j:A->bool))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `j:A->bool`; `a:A`; `1`] REES_RING_MONOMIAL) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; RING_POW_1; POLY_VAR; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP SUBMODULE_CLOSED (CONJ
   (ASSUME `module r (G:B group,e:A->B->B)`)
   (ASSUME `submodule r (G:B group,e:A->B->B) s`))) THEN
  MP_TAC(MATCH_MP MODULE_SMUL
   (ASSUME `module r (GQ:((((1->num)->A)#B->A)->bool)group,
                      eQ:A->((((1->num)->A)#B->A)->bool)->
                         ((((1->num)->A)#B->A)->bool))`)) THEN
  MP_TAC(MATCH_MP MODULE_SMUL
   (ASSUME `module (rees_ring r j)
             (GQ:((((1->num)->A)#B->A)->bool)group,
              eX:((1->num)->A)->((((1->num)->A)#B->A)->bool)->
                 ((((1->num)->A)#B->A)->bool))`)) THEN
  MAP_EVERY (fun th -> MP_TAC(MATCH_MP th
     (ASSUME `module r (G:B group,e:A->B->B)`)))
   [MODULE_SMUL; MODULE_SMUL_ID; MODULE_0_SMUL] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!n y. y IN module_ideal_pow r (G:B group,e:A->B->B) j n
          ==> ?z. z IN group_carrier GQ /\
                  (q:num->((((1->num)->A)#B->A)->bool)->B) n z = y /\
                  !m. ~(m = n) ==> q m z = group_id G`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `module_ideal_pow r (G:B group,e:A->B->B) j n SUBSET
      {y | y IN group_carrier G /\
           ?z. z IN group_carrier GQ /\
               (q:num->((((1->num)->A)#B->A)->bool)->B) n z = y /\
               !m. ~(m = n) ==> q m z = group_id G}`
    MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    REWRITE_TAC[module_ideal_pow; FST] THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THENL
       [SIMP_TAC[];
        REWRITE_TAC[GROUP_ID];
        EXISTS_TAC `group_id GQ:((((1->num)->A)#B->A)->bool)` THEN
        ASM_SIMP_TAC[GROUP_ID];
        X_GEN_TAC `y:B` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `z:((((1->num)->A)#B->A)->bool)`
           STRIP_ASSUME_TAC)) THEN
        ASM_SIMP_TAC[GROUP_INV] THEN
        EXISTS_TAC `group_inv GQ z:((((1->num)->A)#B->A)->bool)` THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_INV_ID];
        MAP_EVERY X_GEN_TAC [`y:B`; `y':B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `z:((((1->num)->A)#B->A)->bool)`
             STRIP_ASSUME_TAC))
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `z':((((1->num)->A)#B->A)->bool)`
             STRIP_ASSUME_TAC))) THEN
        ASM_SIMP_TAC[GROUP_MUL] THEN
        EXISTS_TAC `group_mul GQ z z':((((1->num)->A)#B->A)->bool)` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID; GROUP_ID];
        MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `z:((((1->num)->A)#B->A)->bool)`
           STRIP_ASSUME_TAC))) THEN
        ASM_SIMP_TAC[] THEN
        EXISTS_TAC `(eQ:A->((((1->num)->A)#B->A)->bool)->
                        ((((1->num)->A)#B->A)->bool)) a z` THEN
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      EXISTS_TAC
       `(tens:((1->num)->A)->B->((((1->num)->A)#B->A)->bool))
        (ring_mul (poly_ring r (:1)) (poly_const r c)
          (ring_pow (poly_ring r (:1)) (poly_var r one) n)) x` THEN
      MP_TAC(SPECL [`r:A ring`; `j:A->bool`; `c:A`; `n:num`]
                   REES_RING_MONOMIAL) THEN
      ASM_SIMP_TAC[COEFF_POLY_CONST_MUL_VAR_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (rees_ring r j)
     (GQ,eX:((1->num)->A)->((((1->num)->A)#B->A)->bool)->
            ((((1->num)->A)#B->A)->bool))
     {z | z IN group_carrier GQ /\
          !n. (q:num->((((1->num)->A)#B->A)->bool)->B) n z IN s}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REES_RING_SUBMODULE THEN ASM_REWRITE_TAC[FST; SND] THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:((((1->num)->A)#B->A)->bool)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rees_ring r (j:A->bool)`;
    `(GQ:((((1->num)->A)#B->A)->bool)group,
      eX:((1->num)->A)->((((1->num)->A)#B->A)->bool)->
         ((((1->num)->A)#B->A)->bool))`;
    `{z | z IN group_carrier GQ /\
          !n. (q:num->((((1->num)->A)#B->A)->bool)->B) n z IN s}`]
   FINITELY_GENERATED_MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:((((1->num)->A)#B->A)->bool)->bool`
    (STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM])) THEN
  SUBGOAL_THEN
   `?k. !z n. z IN b /\ k < n
              ==> (q:num->((((1->num)->A)#B->A)->bool)->B) n z = group_id G`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!z. ?d. z IN b
              ==> !n. d < n
                      ==> (q:num->((((1->num)->A)#B->A)->bool)->B) n z =
                          group_id G`
    MP_TAC THENL
     [GEN_TAC THEN ASM_CASES_TAC `(z:((((1->num)->A)#B->A)->bool)) IN b` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `d:((((1->num)->A)#B->A)->bool)->num`) THEN
      MP_TAC(ISPEC `IMAGE (d:((((1->num)->A)#B->A)->bool)->num) b`
        num_FINITE) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC[LET_TRANS]];
    ALL_TAC] THEN
  EXISTS_TAC `k:num` THEN
  SUBGOAL_THEN
   `submodule r (G:B group,e:A->B->B)
     (module_ideal_pow r (G,e) j k INTER s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_INTER; SUBMODULE_MODULE_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m. submodule r (G:B group,e:A->B->B)
          (module_ideal_product r (G,e) (ideal_pow r j m)
            (module_ideal_pow r (G,e) j k INTER s))) /\
    module_ideal_product r (G,e) (ideal_pow r j 0)
     (module_ideal_pow r (G,e) j k INTER s) =
    module_ideal_pow r (G,e) j k INTER s /\
    (!a m y. a IN j /\
             y IN module_ideal_product r (G,e) (ideal_pow r j m)
                   (module_ideal_pow r (G,e) j k INTER s)
             ==> e a y IN
                 module_ideal_product r (G,e) (ideal_pow r j (SUC m))
                  (module_ideal_pow r (G,e) j k INTER s)) /\
    (!n. k <= n
         ==> module_ideal_product r (G,e) (ideal_pow r j (n - k))
              (module_ideal_pow r (G,e) j k INTER s) SUBSET
             module_ideal_pow r (G,e) j n INTER s)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
      REWRITE_TAC[IDEAL_POW_0] THEN
      ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_CARRIER];
      REPEAT STRIP_TAC THEN REWRITE_TAC[IDEAL_POW_SUC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) MODULE_IDEAL_PRODUCT_IDEAL_PROD o
        rand o snd) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN ANTS_TAC THENL
       [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; FST]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET;
                    SUBMODULE_MODULE_IDEAL_PRODUCT];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[SUBSET_INTER] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC
         `module_ideal_product r (G:B group,e:A->B->B)
           (ideal_pow r j (n - k)) (module_ideal_pow r (G,e) j k)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO THEN
          ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; SUBSET_REFL; INTER_SUBSET;
                       MODULE_IDEAL_POW_SUBSET];
          ASM_SIMP_TAC[GSYM MODULE_IDEAL_POW_ADD; SUB_ADD; SUBSET_REFL]];
        MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
        ASM_REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
         [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
          ASM_SIMP_TAC[]]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `L m = module_ideal_product r (G:B group,e:A->B->B) (ideal_pow r j m)
           (module_ideal_pow r (G,e) j k INTER s)` THEN
  SUBGOAL_THEN
   `!m. group_id G IN (L:num->B->bool) m /\
        (!x. x IN L m ==> x IN group_carrier G) /\
        (!x. x IN L m ==> group_inv G x IN L m) /\
        (!x y. x IN L m /\ y IN L m ==> group_mul G x y IN L m) /\
        (!a x. a IN ring_carrier r /\ x IN L m ==> (e:A->B->B) a x IN L m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SUBMODULE_CLOSED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span (rees_ring r j)
     (GQ,eX:((1->num)->A)->((((1->num)->A)#B->A)->bool)->
            ((((1->num)->A)#B->A)->bool)) b SUBSET
    {z | z IN group_carrier GQ /\
         (!n. (q:num->((((1->num)->A)#B->A)->bool)->B) n z IN s) /\
         !n. k <= n ==> q n z IN (L:num->B->bool)(n - k)}`
  (ASSUME_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM]) THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REES_RING_SUBMODULE THEN ASM_REWRITE_TAC[FST; SND] THEN
      REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `x:((((1->num)->A)#B->A)->bool)`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[] THEN
      DISCH_TAC THEN ASM_CASES_TAC `k:num <= n` THENL
       [SUBGOAL_THEN `SUC n - k = SUC(n - k)` SUBST1_TAC THENL
         [UNDISCH_TAC `k:num <= n` THEN ARITH_TAC; ASM_SIMP_TAC[]];
        SUBGOAL_THEN `SUC n - k = 0 /\ k = SUC n`
         (CONJUNCTS_THEN2 SUBST1_TAC SUBST_ALL_TAC) THENL
         [MAP_EVERY UNDISCH_TAC [`k <= SUC n`; `~(k:num <= n)`] THEN
          ARITH_TAC;
          ASM_REWRITE_TAC[IN_INTER]] THEN
        ASM_SIMP_TAC[MODULE_IDEAL_POW_SUC] THEN
        MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `z:((((1->num)->A)#B->A)->bool)` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `n:num = k` THENL
       [ASM_REWRITE_TAC[SUB_REFL; IN_INTER] THEN ASM_SIMP_TAC[];
        SUBGOAL_THEN `k < n:num` ASSUME_TAC THENL
         [MAP_EVERY UNDISCH_TAC [`k <= n:num`; `~(n:num = k)`] THEN ARITH_TAC;
          ASM_SIMP_TAC[]]]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_INTER] THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `y:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:((((1->num)->A)#B->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!m. (q:num->((((1->num)->A)#B->A)->bool)->B) m z IN s`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN ASM_CASES_TAC `m:num = n` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:((((1->num)->A)#B->A)->bool)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let ARTIN_REES_SUBSET = prove
 (`!r (M:B group#(A->B->B)) j s.
        noetherian_ring r /\ ring_ideal r j /\ module r M /\
        finitely_generated_module r M /\ submodule r M s
        ==> ?k. !n. module_ideal_pow r M j (n + k) INTER s SUBSET
                    module_ideal_product r M (ideal_pow r j n) s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ARTIN_REES) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n + k:num`) THEN
  REWRITE_TAC[LE_ADD_LCANCEL; ARITH_RULE `k <= n + k:num`; ADD_SUB] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; SUBSET_REFL; INTER_SUBSET; FST] THEN
  ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The Krull intersection theorem: the intersection of the j^n M is killed   *)
(* by some 1 + a with a IN j. So it is zero when j is in the Jacobson        *)
(* radical, e.g. for a proper ideal of a local ring, and for a ring it is    *)
(* zero in a Noetherian domain for any proper ideal. In a local Noetherian   *)
(* ring every ideal i is closed for a proper ideal j: if x is in i + j^n for *)
(* all n, then x is in i (KRULL_INTERSECTION_RING_LOCAL_IDEAL).              *)
(* ------------------------------------------------------------------------- *)

let KRULL_INTERSECTION = prove
 (`!r (M:B group#(A->B->B)) j.
        noetherian_ring r /\ ring_ideal r j /\ module r M /\
        finitely_generated_module r M
        ==> ?a. a IN j /\
                !x. (!n. x IN module_ideal_pow r M j n)
                    ==> SND M (ring_add r (ring_1 r) a) x = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `t = INTERS {module_ideal_pow r (G:B group,e:A->B->B) j n |
                n IN (:num)}` THEN
  SUBGOAL_THEN
   `!x. x IN t <=> !n. x IN module_ideal_pow r (G:B group,e:A->B->B) j n`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[INTERS_GSPEC; IN_ELIM_THM; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC SUBMODULE_INTERS THEN
    ASM_SIMP_TAC[FORALL_IN_GSPEC; IN_UNIV; SUBMODULE_MODULE_IDEAL_POW] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. module_ideal_pow r (G:B group,e:A->B->B) j n INTER t = t`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`; `t:B->bool`]
         ARTIN_REES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (MP_TAC o SPEC `SUC k`)) THEN
  ASM_SIMP_TAC[ARITH_RULE `k <= SUC k`; ARITH_RULE `SUC k - k = 1`;
               IDEAL_POW_1] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `t:B->bool`]
         FINITELY_GENERATED_MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                 `b:B->bool`; `{group_id G:B}`]
         MODULE_DETERMINANT_TRICK_RELATIVE) THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; IN_SING] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `(t:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_SETMUL_LID; SUBSET_REFL] THEN ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_sub r a (ring_1 r):A` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_add r (ring_1 r) (ring_sub r a (ring_1 r)) = a:A`]]);;

let KRULL_INTERSECTION_JACOBSON = prove
 (`!r (M:B group#(A->B->B)) j x.
        noetherian_ring r /\ ring_ideal r j /\ j SUBSET jacobson_radical r /\
        module r M /\ finitely_generated_module r M /\
        (!n. x IN module_ideal_pow r M j n)
        ==> x = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         KRULL_INTERSECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `x:B`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    ASM_SIMP_TAC[MODULE_IDEAL_POW_0; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\
                ring_unit r (ring_add r (ring_1 r) a)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(a:A) IN jacobson_radical r` MP_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[IN_JACOBSON_RADICAL]] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `ring_neg r (ring_1 r):A`)) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1; RING_RULE
     `ring_sub (r:A ring) (ring_1 r) (ring_mul r a (ring_neg r (ring_1 r))) =
      ring_add r (ring_1 r) a`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x = (e:A->B->B) (ring_inv r (ring_add r (ring_1 r) a))
                    (e (ring_add r (ring_1 r) a) x)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(e:A->B->B) (ring_mul r (ring_inv r (ring_add r (ring_1 r) a))
                               (ring_add r (ring_1 r) a)) x` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LINV] THEN MODULE_ASM_SIMP_TAC[];
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
      ASM_SIMP_TAC[RING_INV; RING_ADD; RING_1]];
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_INV; RING_ADD; RING_1]]);;

let MODULE_IDEAL_PRODUCT_RING_MODULE = prove
 (`!r j s:A->bool.
        module_ideal_product r (ring_module r) j s = ideal_prod r j s`,
  REWRITE_TAC[ring_module; module_ideal_product] THEN
  REWRITE_TAC[GSYM ring_module; MODULE_SPAN_RING_MODULE; ideal_prod;
              ring_setmul]);;

let MODULE_IDEAL_POW_RING_MODULE = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> !n. module_ideal_pow r (ring_module r) j n = ideal_pow r j n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[MODULE_IDEAL_POW_0; MODULE_IDEAL_POW_SUC; MODULE_RING_MODULE;
               IDEAL_POW_0; IDEAL_POW_SUC;
               MODULE_IDEAL_PRODUCT_RING_MODULE] THEN
  REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP]);;

let KRULL_INTERSECTION_LOCAL = prove
 (`!r (M:B group#(A->B->B)) j x.
        local_ring r /\ noetherian_ring r /\ proper_ideal r j /\
        module r M /\ finitely_generated_module r M /\
        (!n. x IN module_ideal_pow r M j n)
        ==> x = group_id(FST M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KRULL_INTERSECTION_JACOBSON THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `j:A->bool`] THEN
  ASM_SIMP_TAC[JACOBSON_RADICAL_LOCAL_RING; PROPER_IDEAL_SUBSET_NONUNITS] THEN
  ASM_MESON_TAC[proper_ideal]);;

let KRULL_INTERSECTION_RING = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j /\ j SUBSET jacobson_radical r
        ==> INTERS {ideal_pow r j n | n IN (:num)} = {ring_0 r}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_SING; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                   `j:A->bool`; `x:A`] KRULL_INTERSECTION_JACOBSON) THEN
    ASM_SIMP_TAC[MODULE_IDEAL_POW_RING_MODULE; MODULE_RING_MODULE;
                 FINITELY_GENERATED_RING_MODULE] THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW]]);;

let KRULL_INTERSECTION_RING_LOCAL = prove
 (`!r j:A->bool.
        local_ring r /\ noetherian_ring r /\ proper_ideal r j
        ==> INTERS {ideal_pow r j n | n IN (:num)} = {ring_0 r}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KRULL_INTERSECTION_RING THEN
  ASM_SIMP_TAC[JACOBSON_RADICAL_LOCAL_RING; PROPER_IDEAL_SUBSET_NONUNITS] THEN
  ASM_MESON_TAC[proper_ideal]);;

let KRULL_INTERSECTION_DOMAIN = prove
 (`!r j:A->bool.
        integral_domain r /\ noetherian_ring r /\ proper_ideal r j
        ==> INTERS {ideal_pow r j n | n IN (:num)} = {ring_0 r}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [PROPER_IDEAL]) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                 `j:A->bool`] KRULL_INTERSECTION) THEN
  ASM_SIMP_TAC[MODULE_IDEAL_POW_RING_MODULE; MODULE_RING_MODULE;
               FINITELY_GENERATED_RING_MODULE] THEN
  REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_add r (ring_1 r) a = ring_0 (r:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD_EQ_0; RING_1] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    UNDISCH_TAC `~(ring_1 r IN (j:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 r = ring_neg r (a:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_NEG_NEG; RING_1]; ASM_SIMP_TAC[IN_RING_IDEAL_NEG]];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_SING; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[IDEAL_POW_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_ADD; RING_1];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW]]);;

let KRULL_INTERSECTION_RING_LOCAL_IDEAL = prove
 (`!r (i:A->bool) j x.
        local_ring r /\ noetherian_ring r /\ proper_ideal r j /\
        ring_ideal r i /\ x IN ring_carrier r /\
        (!n. ?y. y IN ideal_pow r j n /\ ring_sub r x y IN i)
        ==> x IN i`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `ring_1 r IN (i:A->bool)` THENL
   [ASM_MESON_TAC[RING_IDEAL_EQ_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `proper_ideal r (i:A->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PROPER_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool) /\ j SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[proper_ideal; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring r (i:A->bool)`;
                 `ideal_generated (quotient_ring r i)
                    (IMAGE (ring_coset r (i:A->bool)) j)`]
    KRULL_INTERSECTION_RING_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LOCAL_QUOTIENT_RING; NOETHERIAN_QUOTIENT_RING] THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (i:A->bool)`;
                   `ring_coset r (i:A->bool)`;
                   `ring_setadd r (i:A->bool) j`;
                   `ideal_generated (quotient_ring r i)
                      (IMAGE (ring_coset r (i:A->bool)) j)`]
      PROPER_IDEAL_CORRESPONDENCE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED;
                 QUOTIENT_RING_PREIMAGE_IDEAL_GENERATED;
                 IDEAL_GENERATED_RING_IDEAL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[PROPER_IDEAL; RING_IDEAL_SETADD] THEN
    REWRITE_TAC[ring_setadd; IN_ELIM_THM; NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `w:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add r u w IN {x:A | x IN ring_carrier r /\ ~ring_unit r x}`
    MP_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
      ASM_MESON_TAC[PROPER_IDEAL_SUBSET_NONUNITS; SUBSET];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> is_eq(concl th) &&
                         lhs(concl th) = `ring_1 r:A`)) THEN
      REWRITE_TAC[IN_ELIM_THM; RING_UNIT_1]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_coset r (i:A->bool) x` o MATCH_MP (SET_RULE
   `!s (a:B). INTERS s = {a} ==> !x. (!t. t IN s ==> x IN t) ==> x = a`)) THEN
  REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coset r (i:A->bool) x = ring_coset r i y`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_COSET_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM IDEAL_POW_HOMOMORPHIC_IMAGE;
               RING_HOMOMORPHISM_RING_COSET] THEN
  MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_RING_COSET; RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Completion with respect to a filtration. For a decreasing chain N of      *)
(* submodules, filtered_completion r M N is the inverse limit of the M/N n:  *)
(* the sequences x of cosets, x n IN M/N n, that are compatible,             *)
(* x (SUC n) SUBSET x n, as a submodule of the product of the M/N n. The     *)
(* operations are coset-wise (group_setmul, group_setinv), so compatibility  *)
(* is kept by monotonicity. filtered_completion_map M N sends x to its       *)
(* sequence of cosets. adic_completion r M j is the case N n = j^n M; by     *)
(* Krull its map is injective for M finitely generated over a Noetherian     *)
(* ring and j in the Jacobson radical.                                       *)
(* ------------------------------------------------------------------------- *)

let filtered_completion = new_definition
 `filtered_completion r (M:B group#(A->B->B)) (N:num->B->bool) =
        submodule_generated r
         (product_module (:num) (\n. quotient_module M (N n)))
         {x | !n. x n IN group_carrier(quotient_group (FST M) (N n)) /\
                  x (SUC n) SUBSET x n}`;;

let filtered_completion_map = new_definition
 `filtered_completion_map (M:B group#(A->B->B)) (N:num->B->bool) x =
        \n. right_coset (FST M) (N n) x`;;

let FILTERED_COMPLETION = prove
 (`!r (M:B group#(A->B->B)) N.
        module r M /\ (!n. submodule r M (N n)) /\ (!n. N(SUC n) SUBSET N n)
        ==> module r (filtered_completion r M N) /\
            group_carrier(FST(filtered_completion r M N)) =
            {x | !n. x n IN group_carrier(quotient_group (FST M) (N n)) /\
                     x (SUC n) SUBSET x n} /\
            group_id(FST(filtered_completion r M N)) = N /\
            group_inv(FST(filtered_completion r M N)) =
              (\x n. group_setinv (FST M) (x n)) /\
            group_mul(FST(filtered_completion r M N)) =
              (\x y n. group_setmul (FST M) (x n) (y n)) /\
            SND(filtered_completion r M N) =
              (\a x n. group_setmul (FST M) (N n) (IMAGE (SND M a) (x n)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `N:num->B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!n. (N:num->B->bool) n normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (product_module (:num)
               (\n. quotient_module (G:B group,e:A->B->B) (N n)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n a c. a IN ring_carrier r /\
            c IN group_carrier(quotient_group G ((N:num->B->bool) n))
            ==> group_setmul G (N n) (IMAGE ((e:A->B->B) a) c) IN
                group_carrier(quotient_group G (N n))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `(N:num->B->bool) n`] MODULE_QUOTIENT_MODULE) THEN
    ASM_REWRITE_TAC[quotient_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (product_module (:num)
                  (\n. quotient_module (G:B group,e:A->B->B) (N n)))
     {x | !n. x n IN group_carrier(quotient_group G (N n)) /\
              x (SUC n) SUBSET x n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[product_module; submodule; subgroup_of; PRODUCT_GROUP;
                RESTRICTION_UNIV; quotient_module] THEN
    REWRITE_TAC[cartesian_product; EXTENSIONAL_UNIV; IN_UNIV; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SET_TAC[];
      REWRITE_TAC[GROUP_ID] THEN ASM_SIMP_TAC[QUOTIENT_GROUP_ID];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
      ASM_SIMP_TAC[CONJUNCT2 QUOTIENT_GROUP; GROUP_SETINV_MONO];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
      ASM_SIMP_TAC[CONJUNCT2 QUOTIENT_GROUP; GROUP_SETMUL_MONO];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC GROUP_SETMUL_MONO THEN ASM_SIMP_TAC[IMAGE_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (product_module (:num)
                    (\n. quotient_module (G:B group,e:A->B->B) (N n)))
     {x | !n. x n IN group_carrier(quotient_group G (N n)) /\
              x (SUC n) SUBSET x n} =
    {x | !n. x n IN group_carrier(quotient_group G (N n)) /\
             x (SUC n) SUBSET x n}`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
  ASM_SIMP_TAC[filtered_completion; MODULE_SUBMODULE_GENERATED;
               CARRIER_SUBMODULE_GENERATED; SUBMODULE_GENERATED] THEN
  REWRITE_TAC[product_module; quotient_module; PRODUCT_GROUP;
              RESTRICTION_UNIV] THEN
  ASM_SIMP_TAC[CONJUNCT2 QUOTIENT_GROUP; ETA_AX]);;

let MODULE_HOMOMORPHISM_FILTERED_COMPLETION_MAP = prove
 (`!r (M:B group#(A->B->B)) N.
        module r M /\ (!n. submodule r M (N n)) /\ (!n. N(SUC n) SUBSET N n)
        ==> module_homomorphism r (M,filtered_completion r M N)
                                  (filtered_completion_map M N)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `N:num->B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!n. (N:num->B->bool) n normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (N:num->B->bool) n SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n a x. a IN ring_carrier r /\ x IN group_carrier G
            ==> right_coset G ((N:num->B->bool) n) ((e:A->B->B) a x) =
                group_setmul G (N n) (IMAGE (e a) (right_coset G (N n) x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `(N:num->B->bool) n`] QUOTIENT_MODULE_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `N:num->B->bool`]
         FILTERED_COMPLETION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; FST; SND] THEN
  REWRITE_TAC[SET_RULE
   `IMAGE (f:A->B) s SUBSET t <=> !x. x IN s ==> f x IN t`] THEN
  REWRITE_TAC[filtered_completion_map; IN_ELIM_THM; FUN_EQ_THM; FST] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[right_coset] THEN MATCH_MP_TAC GROUP_SETMUL_MONO THEN
      ASM_REWRITE_TAC[SUBSET_REFL]];
    ASM_SIMP_TAC[RIGHT_COSET_ID];
    ASM_SIMP_TAC[GROUP_SETINV_RIGHT_COSET];
    ASM_SIMP_TAC[GROUP_SETMUL_RIGHT_COSET];
    ASM_SIMP_TAC[]]);;

let FILTERED_COMPLETION_MAP_EQ = prove
 (`!(M:B group#(A->B->B)) N x y.
        (!n. N n subgroup_of FST M) /\
        x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
        ==> (filtered_completion_map M N x = filtered_completion_map M N y <=>
             !n. group_div (FST M) x y IN N n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[filtered_completion_map] THEN
  GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN ASM_SIMP_TAC[RIGHT_COSET_EQ]);;

let adic_completion = new_definition
 `adic_completion r (M:B group#(A->B->B)) j =
        filtered_completion r M (module_ideal_pow r M j)`;;

let adic_completion_map = new_definition
 `adic_completion_map r (M:B group#(A->B->B)) j =
        filtered_completion_map M (module_ideal_pow r M j)`;;

let MODULE_IDEAL_POW_FILTRATION = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ ring_ideal r j
        ==> (!n. submodule r M (module_ideal_pow r M j n)) /\
            (!n. module_ideal_pow r M j (SUC n) SUBSET
                 module_ideal_pow r M j n)`,
  SIMP_TAC[SUBMODULE_MODULE_IDEAL_POW; MODULE_IDEAL_POW_ANTIMONO;
           ARITH_RULE `n <= SUC n`]);;

let MODULE_HOMOMORPHISM_ADIC_COMPLETION_MAP = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ ring_ideal r j
        ==> module r (adic_completion r M j) /\
            module_homomorphism r (M,adic_completion r M j)
                                  (adic_completion_map r M j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_IDEAL_POW_FILTRATION) THEN
  REWRITE_TAC[adic_completion; adic_completion_map] THEN
  ASM_SIMP_TAC[FILTERED_COMPLETION;
               MODULE_HOMOMORPHISM_FILTERED_COMPLETION_MAP]);;

let MODULE_MONOMORPHISM_ADIC_COMPLETION_MAP = prove
 (`!r (M:B group#(A->B->B)) j.
        noetherian_ring r /\ ring_ideal r j /\ j SUBSET jacobson_radical r /\
        module r M /\ finitely_generated_module r M
        ==> module_monomorphism r (M,adic_completion r M j)
                                  (adic_completion_map r M j)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_GEN;
               MODULE_HOMOMORPHISM_ADIC_COMPLETION_MAP] THEN
  SUBGOAL_THEN
   `!n. module_ideal_pow r M j n subgroup_of FST(M:B group#(A->B->B))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `j:A->bool`; `n:num`]
           SUBMODULE_MODULE_IDEAL_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`module_ideal_pow (r:A ring) (M:B group#(A->B->B)) j n`,
             `s:B->bool`) THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[adic_completion_map] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[FILTERED_COMPLETION_MAP_EQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `j:A->bool`;
                 `group_div (FST(M:B group#(A->B->B))) x y`]
         KRULL_INTERSECTION_JACOBSON) THEN
  ASM_SIMP_TAC[GROUP_DIV_EQ_ID]);;

(* ------------------------------------------------------------------------- *)
(* The j-adic completion of a ring, adic_completion_ring r j, is the         *)
(* subring of compatible coset sequences in the product of the r/j^n, with   *)
(* the canonical homomorphism adic_completion_ring_map r j. The ring is      *)
(* adically complete when this map is an isomorphism; equivalently, the j^n  *)
(* meet in 0 and every u with u (SUC n) - u n IN j^n has a limit a, that is  *)
(* a - u n IN j^n for all n (ADICALLY_COMPLETE).                             *)
(* ------------------------------------------------------------------------- *)

let adic_completion_ring = new_definition
 `adic_completion_ring r (j:A->bool) =
        subring_generated
         (product_ring (:num) (\n. quotient_ring r (ideal_pow r j n)))
         {x | !n. x n IN ring_carrier(quotient_ring r (ideal_pow r j n)) /\
                  x (SUC n) SUBSET x n}`;;

let adic_completion_ring_map = new_definition
 `adic_completion_ring_map r (j:A->bool) a =
        \n. ring_coset r (ideal_pow r j n) a`;;

let ADIC_COMPLETION_RING = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> ring_carrier(adic_completion_ring r j) =
            {x | !n. x n IN ring_carrier(quotient_ring r (ideal_pow r j n)) /\
                     x (SUC n) SUBSET x n} /\
            ring_0(adic_completion_ring r j) =
              (\n. ring_coset r (ideal_pow r j n) (ring_0 r)) /\
            ring_1(adic_completion_ring r j) =
              (\n. ring_coset r (ideal_pow r j n) (ring_1 r)) /\
            ring_neg(adic_completion_ring r j) =
              (\x n. ring_setneg r (x n)) /\
            ring_add(adic_completion_ring r j) =
              (\x y n. ring_setadd r (x n) (y n)) /\
            ring_mul(adic_completion_ring r j) =
              (\x y n. ring_setadd r (ring_setmul r (x n) (y n))
                                   (ideal_pow r j n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IDEAL_POW_SUC_SUBSET) THEN
  SUBGOAL_THEN
   `{x | !n. x n IN ring_carrier(quotient_ring r (ideal_pow r j n)) /\
             x (SUC n) SUBSET x n} subring_of
    product_ring (:num) (\n. quotient_ring r (ideal_pow r (j:A->bool) n))`
  ASSUME_TAC THENL
   [REWRITE_TAC[subring_of; PRODUCT_RING; RESTRICTION_UNIV] THEN
    REWRITE_TAC[cartesian_product; EXTENSIONAL_UNIV; IN_UNIV; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SET_TAC[];
      REWRITE_TAC[RING_0] THEN
      ASM_SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_POW; RING_COSET_MONO];
      REWRITE_TAC[RING_1] THEN
      ASM_SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_POW; RING_COSET_MONO];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
      ASM_SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_POW; RING_SETNEG_MONO];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
      ASM_SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_POW; RING_SETADD_MONO];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
      ASM_SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_POW; RING_SETADD_MONO;
                   RING_SETMUL_MONO]];
    ASM_SIMP_TAC[adic_completion_ring; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; PRODUCT_RING;
                RESTRICTION_UNIV] THEN
    ASM_SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_POW]]);;

let RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> ring_homomorphism(r,adic_completion_ring r j)
                             (adic_completion_ring_map r j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IDEAL_POW_SUC_SUBSET) THEN
  SUBGOAL_THEN
   `(!n x:A.
        x IN ring_carrier r
        ==> ring_coset r (ideal_pow r j n) x IN
            ring_carrier(quotient_ring r (ideal_pow r j n)) /\
            ring_coset r (ideal_pow r j n) (ring_neg r x) =
            ring_setneg r (ring_coset r (ideal_pow r j n) x)) /\
    (!n x y:A.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_coset r (ideal_pow r j n) (ring_add r x y) =
            ring_setadd r (ring_coset r (ideal_pow r j n) x)
                          (ring_coset r (ideal_pow r j n) y) /\
            ring_coset r (ideal_pow r j n) (ring_mul r x y) =
            ring_setadd r (ring_setmul r (ring_coset r (ideal_pow r j n) x)
                                         (ring_coset r (ideal_pow r j n) y))
                          (ideal_pow r j n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) n`]
                  RING_HOMOMORPHISM_RING_COSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN DISCH_TAC THEN
    TRY(CONJ_TAC THENL
         [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC]) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_POW] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_homomorphism; ADIC_COMPLETION_RING] THEN
  REWRITE_TAC[SET_RULE
   `IMAGE (f:A->B) s SUBSET t <=> !x. x IN s ==> f x IN t`] THEN
  REWRITE_TAC[adic_completion_ring_map; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_COSET_MONO]);;

let ADIC_COMPLETION_RING_MAP_EQ = prove
 (`!r j a b:A.
        ring_ideal r j /\ a IN ring_carrier r /\ b IN ring_carrier r
        ==> (adic_completion_ring_map r j a =
             adic_completion_ring_map r j b <=>
             !n. ring_sub r a b IN ideal_pow r j n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adic_completion_ring_map] THEN
  GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW]);;

let RING_MONOMORPHISM_ADIC_COMPLETION_RING_MAP = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j /\ j SUBSET jacobson_radical r
        ==> ring_monomorphism(r,adic_completion_ring r j)
                             (adic_completion_ring_map r j)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_ALT;
               RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] KRULL_INTERSECTION_RING) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_SING; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `a:A`; `ring_0 r:A`]
         ADIC_COMPLETION_RING_MAP_EQ) THEN
  ASM_SIMP_TAC[RING_0; RING_SUB_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0;
                RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP]);;

let adically_complete = new_definition
 `adically_complete r (j:A->bool) <=>
        ring_isomorphism(r,adic_completion_ring r j)
                        (adic_completion_ring_map r j)`;;

let ADICALLY_COMPLETE = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> (adically_complete r j <=>
             (!a. a IN ring_carrier r /\ (!n. a IN ideal_pow r j n)
                  ==> a = ring_0 r) /\
             (!u. (!n. u n IN ring_carrier r) /\
                  (!n. ring_sub r (u(SUC n)) (u n) IN ideal_pow r j n)
                  ==> ?a. a IN ring_carrier r /\
                          !n. ring_sub r a (u n) IN ideal_pow r j n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IDEAL_POW_SUC_SUBSET) THEN
  SUBGOAL_THEN
   `IMAGE (adic_completion_ring_map r j) (ring_carrier r) SUBSET
    ring_carrier(adic_completion_ring r (j:A->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism;
                  RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[adically_complete; RING_ISOMORPHISM;
               RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
               ADIC_COMPLETION_RING_MAP_EQ] THEN
  MATCH_MP_TAC(TAUT `(p <=> q') /\ (q <=> p') ==> (p /\ q <=> p' /\ q')`) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN
    REWRITE_TAC[SET_RULE
     `{x | P x} SUBSET IMAGE (f:A->B) s <=>
      !x. P x ==> ?a. a IN s /\ f a = x`] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `u:num->A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `\n. ring_coset r (ideal_pow r j n) ((u:num->A) n)`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `n:num` THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
          REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
          ASM_SIMP_TAC[RING_COSET_SUBSET_RING_COSET; RING_IDEAL_IDEAL_POW]];
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
        FIRST_X_ASSUM(MP_TAC o C AP_THM `n:num`) THEN
        ASM_SIMP_TAC[adic_completion_ring_map; RING_COSET_EQ;
                     RING_IDEAL_IDEAL_POW]];
      DISCH_TAC THEN X_GEN_TAC `x:num->A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `?u. !n. u n IN ring_carrier r /\
                (x:num->A->bool) n = ring_coset r (ideal_pow r j n) (u n)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
        FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o SPEC `n:num`) THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u:num->A`) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
        FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o SPEC `n:num` o check
         (can (find_term ((=) `(SUBSET):(A->bool)->(A->bool)->bool`)) o
          concl)) THEN
        ASM_SIMP_TAC[RING_COSET_SUBSET_RING_COSET; RING_IDEAL_IDEAL_POW];
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[adic_completion_ring_map] THEN
        GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW]]];
    EQ_TAC THEN DISCH_TAC THENL
     [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `ring_0 r:A`]) THEN
      ASM_SIMP_TAC[RING_0; ADIC_COMPLETION_RING_MAP_EQ; RING_SUB_RZERO];
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_RING_MAP_EQ] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`] RING_SUB_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB]]]);;

let ADICALLY_COMPLETE_NILPOTENT = prove
 (`!r (j:A->bool) N.
        ring_ideal r j /\ ideal_pow r j N = {ring_0 r}
        ==> adically_complete r j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADICALLY_COMPLETE] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_THEN(MP_TAC o SPEC `N:num` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  X_GEN_TAC `u:num->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m p. ring_sub r (u(m + p)) (u m:A) IN ideal_pow r j m`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THENL
     [ASM_SIMP_TAC[ADD_CLAUSES; RING_SUB_REFL] THEN
      MESON_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (u(m + SUC p)) (u m:A) =
      ring_add r (ring_sub r (u(SUC(m + p))) (u(m + p)))
                 (ring_sub r (u(m + p)) (u m))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN ASM_SIMP_TAC[RING_RULE
       `ring_add r (ring_sub r a b) (ring_sub r b c):A = ring_sub r a c`];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
      MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `m:num`; `m + p:num`]
        IDEAL_POW_ANTIMONO) THEN
      ASM_REWRITE_TAC[LE_ADD; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `(u:num->A) N` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:num` THEN ASM_CASES_TAC `m:num <= N` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `N - m:num`]) THEN
    ASM_SIMP_TAC[ARITH_RULE `m:num <= N ==> m + (N - m) = N`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `m - N:num`]) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(m:num <= N) ==> N + (m - N) = m`; IN_SING] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUB_REFL] THEN
  MESON_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW]);;

(* ------------------------------------------------------------------------- *)
(* Hensel's lemma. For f in r[x], f(a + h) = f(a) + f'(a) h + h^2 g for some *)
(* g (POLY_EVALUATE_TAYLOR in Library/ringtheory.ml), so                     *)
(* f keeps congruences mod an ideal. If r is m-adically complete for a       *)
(* maximal ideal m, f(a) IN m and f'(a) NOTIN m, the iteration               *)
(* a_(n+1) = a_n - u f(a_n), with u f'(a) = 1 mod m, converges to a root b   *)
(* of f with b = a mod m. Neither monic f nor locality is needed.            *)
(* ------------------------------------------------------------------------- *)

let HENSEL_LEMMA_COMPLETE = prove
 (`!r m f a:A.
        maximal_ideal r m /\ adically_complete r m /\
        f IN ring_carrier(poly_ring r (:1)) /\ a IN ring_carrier r /\
        poly_evaluate r f (\v. a) IN m /\
        ~(poly_evaluate r (poly_deriv r f) (\v. a) IN m)
        ==> ?b. b IN ring_carrier r /\ ring_sub r b a IN m /\
                poly_evaluate r f (\v. b) = ring_0 r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `poly_deriv (r:A ring) f IN ring_carrier(poly_ring r (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `d = poly_evaluate r (poly_deriv (r:A ring) f) (\v:1. a)` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[POLY_EVALUATE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?u:A. u IN ring_carrier r /\ ring_sub r (ring_mul r u d) (ring_1 r) IN m`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] FIELD_QUOTIENT_RING) THEN
    ASM_REWRITE_TAC[field] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_coset r m (d:A)` o CONJUNCT2) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SIMP_TAC[QUOTIENT_RING; RING_COSET_EQ; RING_0; RING_SUB_RZERO]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_coset r m (ring_mul r d y) = ring_coset r m (ring_1 r:A)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (m:A->bool)`;
                     `ring_coset r (m:A->bool)`] RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (m:A->bool)`;
                     `ring_coset r (m:A->bool)`] RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_COSET_EQ; RING_MUL; RING_1] THEN
      ASM_MESON_TAC[RING_MUL_SYM]];
    ALL_TAC] THEN
  MP_TAC(prove_recursive_functions_exist num_RECURSION
   `(s:num->A) 0 = a /\
    (!n. s (SUC n) =
         ring_sub r (s n)
                    (ring_mul r u (poly_evaluate r f (\v:1. s n))))`) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. (s:num->A) n IN ring_carrier r /\ ring_sub r (s n) a IN m /\
        poly_evaluate r f (\v:1. s n) IN ideal_pow r m (SUC n)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_REFL; IN_RING_IDEAL_0; GSYM ONE; IDEAL_POW_1];
      ALL_TAC] THEN
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
    ABBREV_TAC `b = (s:num->A) n` THEN
    ABBREV_TAC `y = poly_evaluate (r:A ring) f (\v:1. b)` THEN
    ABBREV_TAC `D = poly_evaluate r (poly_deriv (r:A ring) f) (\v:1. b)` THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier r /\ (D:A) IN ring_carrier r /\ y IN m`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["y"; "D"] THEN REWRITE_TAC[POLY_EVALUATE] THEN
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `SUC n`]
             IDEAL_POW_ANTIMONO) THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1; SUBSET] THEN
      ANTS_TAC THENL [ARITH_TAC; DISCH_THEN MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub r D (d:A) IN m` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["D"; "d"] THEN
      MATCH_MP_TAC POLY_EVALUATE_SUB_IN_IDEAL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub r (ring_1 r) (ring_mul r D u) IN (m:A->bool)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub r (ring_1 r) (ring_mul r D u) =
        ring_sub r (ring_neg r (ring_sub r (ring_mul r u d) (ring_1 r)))
                   (ring_mul r u (ring_sub r D d:A))`
      SUBST1_TAC THENL
       [W(fun (asl,w) -> let th = RING_RULE w in
          MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[]));
        ASM_SIMP_TAC[IN_RING_IDEAL_SUB; IN_RING_IDEAL_NEG;
                     IN_RING_IDEAL_LMUL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `b:A`;
                   `ring_neg r (ring_mul r u y):A`] POLY_EVALUATE_TAYLOR) THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL; GSYM ring_sub] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL];
      SUBGOAL_THEN
       `ring_sub r (ring_sub r b (ring_mul r u y)) a =
        ring_sub r (ring_sub r b a) (ring_mul r u y:A)`
      SUBST1_TAC THENL
       [W(fun (asl,w) -> let th = RING_RULE w in
          MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[]));
        ASM_SIMP_TAC[IN_RING_IDEAL_SUB; IN_RING_IDEAL_LMUL]];
      SUBGOAL_THEN
       `ring_add r
         (ring_add r y (ring_mul r D (ring_neg r (ring_mul r u y))))
         (ring_mul r (ring_mul r (ring_neg r (ring_mul r u y))
                                 (ring_neg r (ring_mul r u y))) g) =
        ring_add r (ring_mul r (ring_sub r (ring_1 r) (ring_mul r D u)) y)
                   (ring_mul r (ring_mul r y y)
                               (ring_mul r (ring_mul r u u) (g:A)))`
      SUBST1_TAC THENL
       [W(fun (asl,w) -> let th = RING_RULE w in
          MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[]));
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
       [REWRITE_TAC[IDEAL_POW_SUC] THEN
        MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
        ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1] THEN
        ASM_REWRITE_TAC[GSYM IDEAL_POW_SUC];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL] THEN
        SUBGOAL_THEN
         `ideal_pow r m (SUC n + SUC n) SUBSET
          ideal_pow r (m:A->bool) (SUC(SUC n))`
        MP_TAC THENL
         [MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
          ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ARITH_TAC;
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `SUC n`; `SUC n`]
                 IDEAL_POW_ADD) THEN
          ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_sub r ((s:num->A) (SUC n)) (s n) IN ideal_pow r m n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `(s:num->A) n IN ring_carrier r /\
      poly_evaluate r f (\v:1. s n) IN ideal_pow r m (SUC n)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_sub r (s n)
                   (ring_mul r u (poly_evaluate r f (\v:1. s n)))) (s n) =
      ring_neg r (ring_mul r u (poly_evaluate r f (\v:1. (s:num->A) n)))`
    SUBST1_TAC THENL
     [W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE
        (MATCH_MP_TAC th THEN ASM_SIMP_TAC[POLY_EVALUATE]));
      ALL_TAC] THEN
    MP_TAC(SPEC `n:num` (MATCH_MP IDEAL_POW_SUC_SUBSET
      (ASSUME `ring_ideal r (m:A->bool)`))) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_NEG; IN_RING_IDEAL_LMUL; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `s:num->A`)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub r b a =
      ring_add r (ring_sub r b ((s:num->A) 1)) (ring_sub r (s 1) a)`
    SUBST1_TAC THENL
     [W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[]));
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[IDEAL_POW_1]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[POLY_EVALUATE] THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `(s:num->A) n IN ring_carrier r /\
      poly_evaluate r f (\v:1. s n) IN ideal_pow r m (SUC n)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_evaluate r f (\v:1. b) =
      ring_add r (ring_sub r (poly_evaluate r f (\v:1. b))
                             (poly_evaluate r f (\v:1. s n)))
                 (poly_evaluate r f (\v:1. (s:num->A) n))`
    SUBST1_TAC THENL
     [W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE
        (MATCH_MP_TAC th THEN ASM_SIMP_TAC[POLY_EVALUATE]));
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLY_EVALUATE_SUB_IN_IDEAL THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      MP_TAC(SPEC `n:num` (MATCH_MP IDEAL_POW_SUC_SUBSET
        (ASSUME `ring_ideal r (m:A->bool)`))) THEN
      ASM SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Henselian local rings and uniqueness in Hensel's lemma. A local ring r is *)
(* Henselian (henselian_local_ring) if for its maximal ideal m, every monic  *)
(* f and every a with f(a) IN m and f'(a) a unit there is a root b of f with *)
(* b - a IN m. An m-adically complete local ring is Henselian by             *)
(* HENSEL_LEMMA_COMPLETE, since a unit is not in m                           *)
(* (ADICALLY_COMPLETE_HENSELIAN). By the Taylor expansion f(a + h) = f(a) +  *)
(* f'(a) h + h^2 g (POLY_EVALUATE_TAYLOR), two roots a and b = a + h with h  *)
(* IN m give h (f'(a) + h g) = 0, and f'(a) + h g is not in m, so h = 0 in   *)
(* an integral domain. With HENSEL_LEMMA_COMPLETE this gives a unique root   *)
(* in the residue class of a; f'(b) is not in m either, by                   *)
(* POLY_EVALUATE_SUB_IN_IDEAL.                                               *)
(* ------------------------------------------------------------------------- *)

let henselian_local_ring = new_definition
 `henselian_local_ring (r:A ring) <=>
        local_ring r /\
        !m f a. maximal_ideal r m /\
                f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
                a IN ring_carrier r /\
                poly_evaluate r f (\v. a) IN m /\
                ring_unit r (poly_evaluate r (poly_deriv r f) (\v. a))
                ==> ?b. b IN ring_carrier r /\
                        poly_evaluate r f (\v. b) = ring_0 r /\
                        ring_sub r b a IN m`;;

let ADICALLY_COMPLETE_HENSELIAN = prove
 (`!(r:A ring) m.
        local_ring r /\ maximal_ideal r m /\ adically_complete r m
        ==> henselian_local_ring r`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[henselian_local_ring] THEN
  MAP_EVERY X_GEN_TAC [`n:A->bool`; `f:(1->num)->A`; `a:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `n:A->bool = m` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `f:(1->num)->A`; `a:A`]
    HENSEL_LEMMA_COMPLETE) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_UNIT_NOT_IN_PRIME_IDEAL; MAXIMAL_IMP_PRIME_IDEAL]);;

let HENSEL_ROOT_UNIQUE_DOMAIN = prove
 (`!r m f a b:A.
        integral_domain r /\ ring_ideal r m /\
        f IN ring_carrier(poly_ring r (:1)) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        poly_evaluate r f (\v. a) = ring_0 r /\
        poly_evaluate r f (\v. b) = ring_0 r /\
        ring_sub r b a IN m /\
        ~(poly_evaluate r (poly_deriv r f) (\v. a) IN m)
        ==> b = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `a:A`; `ring_sub r b a:A`]
    POLY_EVALUATE_TAYLOR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add r a (ring_sub r b a):A = b` SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE `ring_add r a (ring_sub r b a):A = b`) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `d = poly_evaluate r (poly_deriv r f) (\v:1. a):A` THEN
  ABBREV_TAC `h = ring_sub r b a:A` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r /\ (h:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "h"] THEN
    ASM_SIMP_TAC[POLY_EVALUATE; RING_SUB];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_mul r h (ring_add r d (ring_mul r h g)) = ring_0 r:A`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_0 r = ring_add r (ring_add r (ring_0 r) (ring_mul r d h))
                            (ring_mul r (ring_mul r h h) g)
      ==> ring_mul r h (ring_add r d (ring_mul r h g)):A = ring_0 r`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_ADD; RING_MUL]] THEN
  STRIP_TAC THENL
   [UNDISCH_TAC `ring_sub r b a:A = h` THEN ASM_SIMP_TAC[RING_SUB_EQ_0];
    UNDISCH_TAC `~((d:A) IN m)` THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    SUBGOAL_THEN `d:A = ring_neg r (ring_mul r h g)` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_add r d (ring_mul r h g):A = ring_0 r` THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add r d (ring_mul r h g):A = ring_0 r
        ==> d = ring_neg r (ring_mul r h g)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]]);;

let HENSEL_LEMMA_COMPLETE_UNIQUE = prove
 (`!r m f a:A.
        integral_domain r /\ maximal_ideal r m /\ adically_complete r m /\
        f IN ring_carrier(poly_ring r (:1)) /\ a IN ring_carrier r /\
        poly_evaluate r f (\v. a) IN m /\
        ~(poly_evaluate r (poly_deriv r f) (\v. a) IN m)
        ==> ?!b. b IN ring_carrier r /\ ring_sub r b a IN m /\
                 poly_evaluate r f (\v. b) = ring_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HENSEL_LEMMA_COMPLETE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `c:A`] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HENSEL_ROOT_UNIQUE_DOMAIN THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `m:A->bool`; `f:(1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub r c b:A = ring_sub r (ring_sub r c a) (ring_sub r b a)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r c b:A = ring_sub r (ring_sub r c a) (ring_sub r b a)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `poly_deriv r (f:(1->num)->A)`;
                   `a:A`; `b:A`] POLY_EVALUATE_SUB_IN_IDEAL) THEN
    ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(poly_evaluate r (poly_deriv r f) (\v. a) IN (m:A->bool))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    SUBGOAL_THEN
     `poly_evaluate r (poly_deriv r f) (\v. a) =
      ring_sub r (poly_evaluate r (poly_deriv r f) (\v. b))
       (ring_sub r (poly_evaluate r (poly_deriv r f) (\v. b))
         (poly_evaluate r (poly_deriv r (f:(1->num)->A)) (\v. a)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `x = ring_sub r y (ring_sub r y x):A`) THEN
      REWRITE_TAC[POLY_EVALUATE];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Teichmuller lifts. Let r be an m-adically complete integral domain with m *)
(* maximal, and h a ring epimorphism onto a finite field k with kernel m,    *)
(* and n = |k| - 1. Every y IN k^x has y^n = 1 (GROUP_POW_GROUP_ORDER in the *)
(* unit group), and n is nonzero in k since the characteristic divides |k|.  *)
(* So Hensel's lemma for x^n - 1 lifts y to a root, unique in its residue    *)
(* class, and the roots of unity of order dividing n form a subgroup of the  *)
(* units of r mapped isomorphically onto k^x by h.                           *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_TEICHMULLER = prove
 (`!(r:A ring) m (k:B ring) (h:A->B).
        integral_domain r /\ maximal_ideal r m /\ adically_complete r m /\
        field k /\ FINITE(ring_carrier k) /\ ring_epimorphism(r,k) h /\
        (!x. x IN ring_carrier r ==> (h x = ring_0 k <=> x IN m))
        ==> group_isomorphism
             (subgroup_generated (unit_group r)
               {x | x IN ring_carrier r /\
                    ring_pow r x (CARD(ring_carrier k) - 1) = ring_1 r},
              unit_group k)
             h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `m = {x:A | x IN ring_carrier r /\ (h:A->B) x = ring_0 k}`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl))] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(ring_0 k:B = ring_1 k) /\ ~(ring_1 k:B = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  ABBREV_TAC `n = CARD(ring_carrier(k:B ring)) - 1` THEN
  SUBGOAL_THEN `CARD(ring_carrier(k:B ring)) = n + 1 /\ ~(n = 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`{ring_0 k:B,ring_1 k}`; `ring_carrier(k:B ring)`]
      CARD_SUBSET) THEN
    ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1; CARD_CLAUSES;
                 FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. ring_mul r x (ring_pow r x (n - 1)) = ring_pow r x n`
  ASSUME_TAC THENL
   [GEN_TAC THEN SUBGOAL_THEN `n = SUC(n - 1)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
    [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier k /\ ~(y = ring_0 k) ==> ring_pow k y n = ring_1 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:B ring)`; `y:B`] GROUP_POW_GROUP_ORDER) THEN
    REWRITE_TAC[UNIT_GROUP; UNIT_GROUP_POW; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    SUBGOAL_THEN
     `{x:B | x IN ring_carrier k /\ ~(x = ring_0 k)} =
      ring_carrier k DELETE ring_0 k`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; RING_0] THEN
    ASM_REWRITE_TAC[ADD_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k n = ring_0(k:B ring))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:B ring` RING_CHAR_DIVIDES_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_char(k:B ring) = 1` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM DIVIDES_ONE] THEN
      ASM_SMT_TAC[NUMBER_RULE
       `!p n. p divides n /\ p divides n + 1 ==> p divides 1`];
      MP_TAC(ISPECL [`k:B ring`; `1`] RING_OF_NUM_EQ_0) THEN
      ASM_REWRITE_TAC[DIVIDES_REFL; RING_OF_NUM_1]];
    ALL_TAC] THEN
  ABBREV_TAC
   `q = poly_sub r (poly_pow r (poly_var r one) n)
                   (poly_const r (ring_1 r)):(1->num)->A` THEN
  SUBGOAL_THEN
   `q IN ring_carrier(poly_ring (r:A ring) (:1)) /\
    (!x. x IN ring_carrier r
         ==> poly_evaluate r q (\v. x) =
             ring_sub r (ring_pow r x n) (ring_1 r)) /\
    (!x. x IN ring_carrier r
         ==> poly_evaluate r (poly_deriv r q) (\v. x) =
             ring_mul r (ring_of_num r n) (ring_pow r x (n - 1)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    SIMP_TAC[POLY_EVALUATE_SUB; POLY_EVALUATE_POW; POLY_EVALUATE_VAR;
      POLY_EVALUATE_CONST; POLY_EVALUATE_MUL; POLY_EVALUATE_0;
      RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
      RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_0;
      POLY_DERIV_SUB; POLY_DERIV_VAR_POW; POLY_DERIV_CONST;
      RING_POWERSERIES_POW; RING_POWERSERIES_VAR; RING_POWERSERIES_CONST;
      RING_1; RING_POW; RING_MUL; RING_OF_NUM; RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier r /\ ring_pow r x n = ring_1 r} subgroup_of
    unit_group(r:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[RING_1; RING_POW_ONE; RING_UNIT_1; RING_INV; RING_MUL] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[ring_unit] THEN
      EXISTS_TAC `ring_pow r (x:A) (n - 1)` THEN ASM_SIMP_TAC[RING_POW];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM RING_INV_POW; RING_INV_1];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_LID; RING_1]];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM_ALT] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[ring_unit] THEN
      EXISTS_TAC `ring_pow r (x:A) (n - 1)` THEN ASM_SIMP_TAC[RING_POW];
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?a:A. a IN ring_carrier r /\ h a = (y:B)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `ring_epimorphism(r:A ring,k:B ring) h` THEN
        REWRITE_TAC[RING_EPIMORPHISM; ring_image; EXTENSION; IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `{x:A | x IN ring_carrier r /\ (h:A->B) x = ring_0 k}`;
        `q:(1->num)->A`; `a:A`] HENSEL_LEMMA_COMPLETE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB; RING_POW; RING_MUL; RING_OF_NUM;
         RING_1; RING_SUB_REFL; INTEGRAL_DOMAIN_MUL_EQ_0;
         INTEGRAL_DOMAIN_POW_EQ_0;
         MATCH_MP RING_HOMOMORPHISM_SUB
          (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`);
         MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`);
         MATCH_MP RING_HOMOMORPHISM_POW
          (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`);
         MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
          (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`);
         MATCH_MP RING_HOMOMORPHISM_1
          (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`);
         MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
          (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`)];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A`
        (STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM])) THEN
      EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(h:A->B)(ring_sub r b a) = ring_0 k` THEN
        ASM_SIMP_TAC[RING_SUB_EQ_0;
         MATCH_MP RING_HOMOMORPHISM_SUB
          (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`);
         MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
          (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`)] THEN
        MESON_TAC[];
        UNDISCH_TAC
         `poly_evaluate r (q:(1->num)->A) (\v. b) = ring_0 r` THEN
        ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW; RING_1]]];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`)];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC HENSEL_ROOT_UNIQUE_DOMAIN THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `{x:A | x IN ring_carrier r /\ (h:A->B) x = ring_0 k}`;
      `q:(1->num)->A`] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_1; RING_POW_ONE; RING_SUB_REFL; RING_SUB;
      RING_MUL_RID; RING_OF_NUM; RING_POW;
      MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`);
      MATCH_MP RING_HOMOMORPHISM_1
       (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`)]]);;

(* ------------------------------------------------------------------------- *)
(* Lifting residue maps. Let t be an m-adically complete integral domain     *)
(* with m maximal and h: t -> k a ring epimorphism with kernel m; k need not *)
(* be a field. For any ring r with i: r -> t, let e = poly_quotient r (:1)   *)
(* {f}, with coset map c, and g: e -> k an r-algebra map over h o i, i.e. a  *)
(* ring map with g(c(a)) = h(i(a)) for a IN r, and g(c(f')) nonzero. Maps    *)
(* out of r[x] are determined by the constants and x (POLY_EXTEND_UNIQUE),   *)
(* so g(c(p)) = (h o i)(p)(y0) for y0 = g(c(x)), and y0 is a simple root of  *)
(* i(f) mod m. Its Hensel lift a gives s(c(p)) = i(p)(a)                     *)
(* (QUOTIENT_RING_UNIVERSAL), with h o s = g, and any other lift sends c(x)  *)
(* to a root in the same residue class, hence to a                           *)
(* (ADICALLY_COMPLETE_RESIDUE_LIFT). For t = r and i = I these are the       *)
(* residue sections of standard etale pairs                                  *)
(* (ADICALLY_COMPLETE_RESIDUE_SECTION).                                      *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_RESIDUE_LIFT = prove
 (`!(r:A ring) (t:C ring) m (k:B ring) i h f
    (g:(((1->num)->A)->bool)->B).
        ring_homomorphism(r,t) i /\
        integral_domain t /\ maximal_ideal t m /\ adically_complete t m /\
        ring_epimorphism(t,k) h /\
        (!x. x IN ring_carrier t ==> (h x = ring_0 k <=> x IN m)) /\
        f IN ring_carrier(poly_ring r (:1)) /\
        algebra_homomorphism (r,poly_quotient r (:1) {f},k)
                             (poly_quotient_const r (:1) {f},h o i) g /\
        ~(g(ring_coset (poly_ring r (:1))
              (ideal_generated (poly_ring r (:1)) {f}) (poly_deriv r f)) =
          ring_0 k)
        ==> ?s. algebra_homomorphism (r,poly_quotient r (:1) {f},t)
                                     (poly_quotient_const r (:1) {f},i) s /\
                (!z. z IN ring_carrier(poly_quotient r (:1) {f})
                     ==> h(s z) = g z) /\
                (!s'. algebra_homomorphism (r,poly_quotient r (:1) {f},t)
                                       (poly_quotient_const r (:1) {f},i) s' /\
                      (!z. z IN ring_carrier(poly_quotient r (:1) {f})
                           ==> h(s' z) = g z)
                      ==> !z. z IN ring_carrier(poly_quotient r (:1) {f})
                              ==> s' z = s z)`,
  REWRITE_TAC[algebra_homomorphism; poly_quotient; poly_quotient_const;
              o_THM; GSYM CONJ_ASSOC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `J = ideal_generated (poly_ring r (:1)) {f:(1->num)->A}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `m = {x:C | x IN ring_carrier t /\ (h:C->B) x = ring_0 k}`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    UNDISCH_TAC
     `!x. x IN ring_carrier t
          ==> ((h:C->B) x = ring_0 k <=>
               x IN {x | x IN ring_carrier t /\ h x = ring_0 k})` THEN
    DISCH_THEN(K ALL_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism(r,k) ((h:C->B) o (i:A->C))` ASSUME_TAC
  THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (poly_ring r (:1)) (J:((1->num)->A)->bool) /\
    (f:(1->num)->A) IN J`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (:1),k)
     ((g:(((1->num)->A)->bool)->B) o ring_coset (poly_ring r (:1)) J)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring (poly_ring r (:1)) (J:((1->num)->A)->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(poly_ring r (:1))
        ==> ring_coset (poly_ring r (:1)) J x IN
            ring_carrier(quotient_ring (poly_ring r (:1))
                          (J:((1->num)->A)->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_COSET;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `y0 = (g:(((1->num)->A)->bool)->B)
          (ring_coset (poly_ring r (:1)) J (poly_var r one))` THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:1))
        ==> (g:(((1->num)->A)->bool)->B)
              (ring_coset (poly_ring r (:1)) J p) =
            poly_extend (r,k) ((h:C->B) o (i:A->C)) (\v:1. y0) p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `(:1)`;
      `(h:C->B) o (i:A->C)`; `\v:1. (y0:B)`;
      `(g:(((1->num)->A)->bool)->B) o ring_coset (poly_ring r (:1)) J`;
      `p:(1->num)->A`] POLY_EXTEND_UNIQUE) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    GEN_TAC THEN ONCE_REWRITE_TAC[one] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b p. b IN ring_carrier t /\ p IN ring_carrier(poly_ring r (:1))
          ==> (h:C->B)(poly_extend (r,t) (i:A->C) (\v:1. b) p) =
              poly_extend (r,k) (h o i) (\v:1. h b) p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `k:B ring`; `i:A->C`; `(:1)`;
                   `\v:1. (b:C)`; `h:C->B`; `p:(1->num)->A`]
      POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (r,k) ((h:C->B) o (i:A->C)) (\v:1. y0) f = ring_0 k /\
    ~(poly_extend (r,k) ((h:C->B) o (i:A->C)) (\v:1. y0) (poly_deriv r f) =
      ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[GSYM(ASSUME
     `!p. p IN ring_carrier(poly_ring r (:1))
          ==> (g:(((1->num)->A)->bool)->B)
                (ring_coset (poly_ring r (:1)) J p) =
              poly_extend (r,k) ((h:C->B) o (i:A->C)) (\v:1. y0) p`);
      ASSUME `(f:(1->num)->A) IN ring_carrier(poly_ring r (:1))`;
      POLY_DERIV_IN_CARRIER] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_coset (poly_ring r (:1)) J (f:(1->num)->A) =
      ring_0(quotient_ring (poly_ring r (:1)) J)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y0:B) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "y0" THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_SMT_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `?a0:C. a0 IN ring_carrier t /\ h a0 = (y0:B)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_epimorphism(t:C ring,k:B ring) h` THEN
    REWRITE_TAC[RING_EPIMORPHISM; ring_image; EXTENSION; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(i:A->C) o (f:(1->num)->A) IN ring_carrier(poly_ring t (:1)) /\
    poly_deriv t (i o f) = i o poly_deriv r f`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
      MATCH_MP_TAC RING_POLYNOMIAL_COMPOSE THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL];
      MATCH_MP_TAC POLY_DERIV_HOMOMORPHIC_IMAGE THEN
      ASM_SMT_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`t:C ring`; `{x:C | x IN ring_carrier t /\ (h:C->B) x = ring_0 k}`;
    `(i:A->C) o (f:(1->num)->A)`; `a0:C`] HENSEL_LEMMA_COMPLETE_UNIQUE) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; POLY_EVALUATE; POLY_DERIV_IN_CARRIER;
    GSYM(MATCH_MP POLY_EXTEND_EVALUATE
     (ASSUME `ring_homomorphism(r:A ring,t:C ring) i`))] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC)
    (LABEL_TAC "uniq")) THEN
  SUBGOAL_THEN `(h:C->B) a = y0` ASSUME_TAC THENL
   [UNDISCH_TAC `(h:C->B)(ring_sub t a a0) = ring_0 k` THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0;
      MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism(t:C ring,k:B ring) h`);
      MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
       (ASSUME `ring_homomorphism(t:C ring,k:B ring) h`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (:1),t)
     (poly_extend (r,t) (i:A->C) (\v:1. a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `t:C ring`;
                 `J:((1->num)->A)->bool`;
                 `poly_extend (r,t) (i:A->C) (\v:1. a)`]
    QUOTIENT_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "J" THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; SING_SUBSET; ring_kernel;
                 IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `s:(((1->num)->A)->bool)->C`
      STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `s:(((1->num)->A)->bool)->C` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; GSYM RING_POLYNOMIAL;
                 RING_POLYNOMIAL_CONST];
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC];
    X_GEN_TAC `s':(((1->num)->A)->bool)->C` THEN STRIP_TAC THEN
    ABBREV_TAC
     `b = (s':(((1->num)->A)->bool)->C)
           (ring_coset (poly_ring r (:1)) J (poly_var r one))` THEN
    SUBGOAL_THEN `(b:C) IN ring_carrier t` ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
      ASM_SMT_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(poly_ring r (:1))
          ==> (s':(((1->num)->A)->bool)->C)
                (ring_coset (poly_ring r (:1)) J p) =
              poly_extend (r,t) (i:A->C) (\v:1. b) p`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(:1)`; `i:A->C`;
        `\v:1. (b:C)`;
        `(s':(((1->num)->A)->bool)->C) o ring_coset (poly_ring r (:1)) J`;
        `p:(1->num)->A`] POLY_EXTEND_UNIQUE) THEN
      ASM_REWRITE_TAC[o_THM] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC
           `quotient_ring (poly_ring r (:1)) (J:((1->num)->A)->bool)` THEN
          ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
          GEN_TAC THEN ONCE_REWRITE_TAC[one] THEN ASM_REWRITE_TAC[]];
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:C->B) b = y0` ASSUME_TAC THENL
     [MP_TAC(SPEC
       `ring_coset (poly_ring (r:A ring) (:1)) (J:((1->num)->A)->bool)
          (poly_var r one)`
       (ASSUME `!z. z IN ring_carrier
                      (quotient_ring (poly_ring r (:1))
                        (J:((1->num)->A)->bool))
                    ==> (h:C->B) ((s':(((1->num)->A)->bool)->C) z) =
                        (g:(((1->num)->A)->bool)->B) z`)) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (r,t) (i:A->C) (\v:1. b) f = ring_0 t` ASSUME_TAC THENL
     [MP_TAC(SPEC `f:(1->num)->A`
       (ASSUME `!p. p IN ring_carrier(poly_ring r (:1))
                    ==> (s':(((1->num)->A)->bool)->C)
                          (ring_coset (poly_ring r (:1)) J p) =
                        poly_extend (r,t) (i:A->C) (\v:1. b) p`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN
       `ring_coset (poly_ring r (:1)) J (f:(1->num)->A) =
        ring_0(quotient_ring (poly_ring r (:1)) J)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
        ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN `b:C = a` ASSUME_TAC THENL
     [REMOVE_THEN "uniq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_REFL;
        MATCH_MP RING_HOMOMORPHISM_SUB
         (ASSUME `ring_homomorphism(t:C ring,k:B ring) h`)];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC]]);;

let ADICALLY_COMPLETE_RESIDUE_SECTION = prove
 (`!(r:A ring) m (k:B ring) h f (g:(((1->num)->A)->bool)->B).
        integral_domain r /\ maximal_ideal r m /\ adically_complete r m /\
        ring_epimorphism(r,k) h /\
        (!x. x IN ring_carrier r ==> (h x = ring_0 k <=> x IN m)) /\
        f IN ring_carrier(poly_ring r (:1)) /\
        algebra_homomorphism (r,poly_quotient r (:1) {f},k)
                             (poly_quotient_const r (:1) {f},h) g /\
        ~(g(ring_coset (poly_ring r (:1))
              (ideal_generated (poly_ring r (:1)) {f}) (poly_deriv r f)) =
          ring_0 k)
        ==> ?s. algebra_homomorphism (r,poly_quotient r (:1) {f},r)
                                     (poly_quotient_const r (:1) {f},I) s /\
                (!z. z IN ring_carrier(poly_quotient r (:1) {f})
                     ==> h(s z) = g z) /\
                (!s'. algebra_homomorphism (r,poly_quotient r (:1) {f},r)
                                       (poly_quotient_const r (:1) {f},I) s' /\
                      (!z. z IN ring_carrier(poly_quotient r (:1) {f})
                           ==> h(s' z) = g z)
                      ==> !z. z IN ring_carrier(poly_quotient r (:1) {f})
                              ==> s' z = s z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[I_O_ID; RING_HOMOMORPHISM_I] (ISPECL
   [`r:A ring`; `r:A ring`; `m:A->bool`; `k:B ring`; `I:A->A`;
    `h:A->B`; `f:(1->num)->A`; `g:(((1->num)->A)->bool)->B`]
   ADICALLY_COMPLETE_RESIDUE_LIFT)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Idempotents lift modulo j in a j-adically complete ring                   *)
(* (ADICALLY_COMPLETE_IDEMPOTENT_LIFT; the iteration e -> 3 e^2 - 2 e^3      *)
(* converges j-adically), and completeness for a power j^e with e nonzero    *)
(* gives completeness for j (ADICALLY_COMPLETE_FROM_IDEAL_POW).              *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_IDEMPOTENT_LIFT = prove
 (`!r j (e:A).
        ring_ideal r j /\ adically_complete r j /\ e IN ring_carrier r /\
        ring_sub r (ring_mul r e e) e IN j
        ==> ?a. a IN ring_carrier r /\ ring_mul r a a = a /\
                ring_sub r a e IN j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[ADICALLY_COMPLETE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") (LABEL_TAC "lim")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  ABBREV_TAC
   `g = \x:A. ring_sub r (ring_mul r (ring_of_num r 3) (ring_mul r x x))
                         (ring_mul r (ring_of_num r 2)
                                     (ring_mul r x (ring_mul r x x)))` THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier r
          ==> g x IN ring_carrier r /\
              ring_sub r (ring_mul r (g x) (g x)) (g x) =
              ring_mul r (ring_mul r (ring_sub r (ring_mul r x x) x)
                                     (ring_sub r (ring_mul r x x) x))
                         (ring_sub r (ring_mul r (ring_of_num r 4)
                                        (ring_sub r (ring_mul r x x) x))
                                     (ring_of_num r 3)) /\
              ring_sub r (g x) x =
              ring_mul r (ring_sub r (ring_1 r)
                                     (ring_mul r (ring_of_num r 2) x))
                         (ring_sub r (ring_mul r x x) x)`
  (LABEL_TAC "g") THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring)
         (ring_mul r
           (ring_sub r (ring_mul r (ring_of_num r 3) (ring_mul r x x))
                       (ring_mul r (ring_of_num r 2)
                                   (ring_mul r x (ring_mul r x x))))
           (ring_sub r (ring_mul r (ring_of_num r 3) (ring_mul r x x))
                       (ring_mul r (ring_of_num r 2)
                                   (ring_mul r x (ring_mul r x x)))))
         (ring_sub r (ring_mul r (ring_of_num r 3) (ring_mul r x x))
                     (ring_mul r (ring_of_num r 2)
                                 (ring_mul r x (ring_mul r x x)))) =
        ring_mul r (ring_mul r (ring_sub r (ring_mul r x x) x)
                               (ring_sub r (ring_mul r x x) x))
                   (ring_sub r (ring_mul r (ring_of_num r 4)
                                  (ring_sub r (ring_mul r x x) x))
                               (ring_of_num r 3))`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring)
         (ring_sub r (ring_mul r (ring_of_num r 3) (ring_mul r x x))
                     (ring_mul r (ring_of_num r 2)
                                 (ring_mul r x (ring_mul r x x)))) x =
        ring_mul r (ring_sub r (ring_1 r) (ring_mul r (ring_of_num r 2) x))
                   (ring_sub r (ring_mul r x x) x)`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`e:A`; `\(x:A) (n:num). (g:A->A) x`] num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. (u:num->A) n IN ring_carrier r` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_sub r (ring_mul r ((u:num->A) n) (u n)) (u n) IN
        ideal_pow r j (SUC n)`
  (LABEL_TAC "d") THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[GSYM ONE] THEN ASM_SIMP_TAC[IDEAL_POW_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    ABBREV_TAC `D = ring_sub r (ring_mul r ((u:num->A) n) (u n)) (u n)` THEN
    SUBGOAL_THEN `(D:A) IN ring_carrier r` ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_SUB; RING_MUL; RING_OF_NUM] THEN
    SUBGOAL_THEN `ring_mul r D D IN ideal_pow r (j:A->bool) (SUC n + SUC n)`
    MP_TAC THENL
     [ASM_SIMP_TAC[IDEAL_POW_ADD; RING_MUL_IN_IDEAL_PROD]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:A) IN s ==> x IN t`) THEN
    MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_sub r ((u:num->A) (SUC n)) (u n) IN ideal_pow r j (SUC n)`
  (LABEL_TAC "c") THENL
   [GEN_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_SUB; RING_1; RING_MUL;
                 RING_OF_NUM];
    ALL_TAC] THEN
  USE_THEN "lim" (MP_TAC o SPEC `u:num->A`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; X_GEN_TAC `n:num`] THEN
    MP_TAC(MATCH_MP IDEAL_POW_ANTIMONO (CONJ
     (ASSUME `(j:A->bool) SUBSET ring_carrier r`)
     (ARITH_RULE `n <= SUC n`))) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "c" MATCH_ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "a")))] THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_mul r a a:A`; `a:A`] RING_SUB_EQ_0) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "sep" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r a a) a =
      ring_add r (ring_sub r (ring_mul r ((u:num->A) n) (u n)) (u n))
                 (ring_mul r (ring_sub r a (u n))
                             (ring_sub r (ring_add r a (u n)) (ring_1 r)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring) (ring_mul r a a) a =
        ring_add r (ring_sub r (ring_mul r x x) x)
                   (ring_mul r (ring_sub r a x)
                               (ring_sub r (ring_add r a x) (ring_1 r)))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    CONJ_TAC THENL
     [MP_TAC(MATCH_MP IDEAL_POW_ANTIMONO (CONJ
       (ASSUME `(j:A->bool) SUBSET ring_carrier r`)
       (ARITH_RULE `n <= SUC n`))) THEN
      REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "d" MATCH_ACCEPT_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_SUB; RING_ADD; RING_1]];
    SUBGOAL_THEN
     `ring_sub r a e =
      ring_add r (ring_sub r a ((u:num->A) 1)) (ring_sub r (u 1) e)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring) a e =
        ring_add r (ring_sub r a y) (ring_sub r y e)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "a" (ACCEPT_TAC o REWRITE_RULE[MATCH_MP IDEAL_POW_1
        (ASSUME `ring_ideal r (j:A->bool)`)] o SPEC `1:num`);
      USE_THEN "c" (MP_TAC o REWRITE_RULE[GSYM ONE; MATCH_MP IDEAL_POW_1
        (ASSUME `ring_ideal r (j:A->bool)`)] o SPEC `0:num`) THEN
      ASM_REWRITE_TAC[]]]);;

let RING_IDEMPOTENT_COMAXIMAL_NILPOTENT = prove
 (`!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_add r a b = ring_1 r /\ ring_nilpotent r (ring_mul r a b)
        ==> ?e. e IN ring_carrier r /\ ring_mul r e e = e /\
                e IN ideal_generated r {a} /\
                ring_sub r (ring_1 r) e IN ideal_generated r {b}`,
  REWRITE_TAC[ring_nilpotent] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {ring_mul r a b:A}`; `a:A`]
    ADICALLY_COMPLETE_IDEMPOTENT_LIFT) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ADICALLY_COMPLETE_NILPOTENT THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_PRINCIPAL; RING_MUL;
                   IDEAL_GENERATED_0];
      SUBGOAL_THEN
       `ring_sub r (ring_mul r a a) a = ring_neg r (ring_mul r a b):A`
      SUBST1_TAC THENL
       [UNDISCH_TAC `ring_add r a b = ring_1 r:A` THEN RING_TAC; ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_SIMP_TAC[IN_SING; SING_SUBSET; RING_MUL]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ideal_generated r {ring_mul r a b} SUBSET ideal_generated r {a:A} /\
    ideal_generated r {ring_mul r a b} SUBSET ideal_generated r {b:A}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; SING_SUBSET;
                 IDEAL_GENERATED_SING_ALT; IN_ELIM_THM] THENL
     [EXISTS_TAC `b:A`; EXISTS_TAC `a:A`] THEN
    ASM_MESON_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `e:A = ring_add r a (ring_sub r e a)` SUBST1_TAC THENL
     [RING_TAC; MATCH_MP_TAC IN_RING_IDEAL_ADD];
    SUBGOAL_THEN
     `ring_sub r (ring_1 r) e:A = ring_sub r b (ring_sub r e a)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_add r a b = ring_1 r:A` THEN RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_SUB]] THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_INC; IN_SING;
               SING_SUBSET] THEN
  ASM SET_TAC[]);;

let ADICALLY_COMPLETE_FROM_IDEAL_POW = prove
 (`!r j:A->bool e.
        ring_ideal r j /\ ~(e = 0) /\ adically_complete r (ideal_pow r j e)
        ==> adically_complete r j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!k. ideal_pow r (ideal_pow r j e) k = ideal_pow r (j:A->bool) (e * k)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[IDEAL_POW_0; MULT_CLAUSES; IDEAL_POW_SUC] THEN
    ASM_SIMP_TAC[GSYM IDEAL_POW_ADD];
    ALL_TAC] THEN
  MP_TAC(SPEC `e:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num` SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[ADICALLY_COMPLETE; RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") (LABEL_TAC "lim")) THEN
  TRY(CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "sep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  X_GEN_TAC `u:num->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k d. ring_sub r ((u:num->A)(k + d)) (u k) IN ideal_pow r j k`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THENL
     [ASM_SIMP_TAC[ADD_CLAUSES; RING_SUB_REFL; IN_RING_IDEAL_0;
                   RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r ((u:num->A)(k + SUC d)) (u k) =
      ring_add r (ring_sub r (u(SUC(k + d))) (u(k + d)))
                 (ring_sub r (u(k + d)) (u k))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring) x z =
        ring_add r (ring_sub r x y) (ring_sub r y z)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MP_TAC(MATCH_MP IDEAL_POW_ANTIMONO (CONJ
     (ASSUME `(j:A->bool) SUBSET ring_carrier r`)
     (SPECL [`k:num`; `d:num`] LE_ADD))) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "lim" (MP_TAC o SPEC `\k. (u:num->A)(SUC f * k)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN `SUC f * SUC k = SUC f * k + SUC f` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN
   `ring_sub r x ((u:num->A) k) =
    ring_add r (ring_sub r x (u(SUC f * k)))
               (ring_sub r (u(k + f * k)) (u k))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `k + f * k = SUC f * k` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (r:A ring) x z =
      ring_add r (ring_sub r x y) (ring_sub r y z)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  SUBGOAL_THEN `k <= SUC f * k` ASSUME_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(MATCH_MP IDEAL_POW_ANTIMONO (CONJ
   (ASSUME `(j:A->bool) SUBSET ring_carrier r`)
   (ASSUME `k <= SUC f * k`))) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality. A compatible coset sequence is the same as a sequence u of *)
(* representatives with u (SUC n) / u n IN N n (COMPATIBLE_RIGHT_COSETS, in  *)
(* grouptheory.ml). A module homomorphism h with h(N n) SUBSET N' n induces  *)
(* filtered_completion_hom P N' h, which takes the cosets of u n to those of *)
(* h(u n) and commutes with the canonical maps; for the j-adic filtrations   *)
(* h(j^n M) SUBSET j^n P always holds (adic_completion_hom). The Krull       *)
(* intersection theorem for a submodule: over a Noetherian local ring with a *)
(* proper ideal j, an element x of a finitely generated module outside a     *)
(* submodule c is outside c + j^n M for some n                               *)
(* (KRULL_INTERSECTION_LOCAL_SUBMODULE).                                     *)
(* ------------------------------------------------------------------------- *)

let filtered_completion_hom = new_definition
 `filtered_completion_hom (P:C group#(A->C->C)) (N':num->C->bool) (h:B->C) x =
        \n. group_setmul (FST P) (N' n) (IMAGE h (x n))`;;

let FILTERED_COMPLETION_HOM_RIGHT_COSETS = prove
 (`!(M:B group#(A->B->B)) (P:C group#(A->C->C)) N N' h u.
        group_homomorphism(FST M,FST P) h /\
        (!n. N n subgroup_of FST M) /\ (!n. N' n subgroup_of FST P) /\
        (!n. IMAGE h (N n) SUBSET N' n) /\ (!n. u n IN group_carrier(FST M))
        ==> filtered_completion_hom P N' h
             (\n. right_coset (FST M) (N n) (u n)) =
            (\n. right_coset (FST P) (N' n) (h(u n)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[filtered_completion_hom] THEN
  ASM_SIMP_TAC[GROUP_SETMUL_IMAGE_RIGHT_COSET]);;

let MODULE_HOMOMORPHISM_FILTERED_COMPLETION_HOM = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) N N' h.
        module r M /\ module r P /\
        (!n. submodule r M (N n)) /\ (!n. N(SUC n) SUBSET N n) /\
        (!n. submodule r P (N' n)) /\ (!n. N'(SUC n) SUBSET N' n) /\
        module_homomorphism r (M,P) h /\ (!n. IMAGE h (N n) SUBSET N' n)
        ==> module_homomorphism r
             (filtered_completion r M N,filtered_completion r P N')
             (filtered_completion_hom P N' h) /\
            !x. x IN group_carrier(FST M)
                ==> filtered_completion_hom P N' h
                     (filtered_completion_map M N x) =
                    filtered_completion_map P N' (h x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `N:num->B->bool`; `N':num->C->bool`; `h:B->C`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!n. (N:num->B->bool) n subgroup_of G /\ N n normal_subgroup_of G) /\
    (!n. (N':num->C->bool) n subgroup_of H /\ N' n normal_subgroup_of H)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; ABELIAN_GROUP_NORMAL_SUBGROUP;
                  MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism(G,H) (h:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[filtered_completion_map; filtered_completion_hom; FST] THEN
    ASM_SIMP_TAC[GROUP_SETMUL_IMAGE_RIGHT_COSET]] THEN
  SUBGOAL_THEN
   `!u. (!n. u n IN group_carrier G)
        ==> filtered_completion_hom (H:C group,f:A->C->C) N' h
             (\n. right_coset G ((N:num->B->bool) n) (u n)) =
            (\n. right_coset H (N' n) ((h:B->C)(u n)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`;
                   `N:num->B->bool`; `N':num->C->bool`; `h:B->C`;
                   `u:num->B`] FILTERED_COMPLETION_HOM_RIGHT_COSETS) THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  MP_TAC(MATCH_MP MODULE_SMUL
   (ASSUME `module r (G:B group,e:A->B->B)`)) THEN
  MP_TAC(MATCH_MP MODULE_SMUL
   (ASSUME `module r (H:C group,f:A->C->C)`)) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!n a x. a IN ring_carrier r /\ x IN group_carrier G
             ==> group_setmul G ((N:num->B->bool) n)
                  (IMAGE ((e:A->B->B) a) (right_coset G (N n) x)) =
                 right_coset G (N n) (e a x)) /\
    (!n a x. a IN ring_carrier r /\ x IN group_carrier H
             ==> group_setmul H ((N':num->C->bool) n)
                  (IMAGE ((f:A->C->C) a) (right_coset H (N' n) x)) =
                 right_coset H (N' n) (f a x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                     `(N:num->B->bool) n`] QUOTIENT_MODULE_SMUL);
      MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`;
                     `(N':num->C->bool) n`] QUOTIENT_MODULE_SMUL)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `N:num->B->bool`]
         FILTERED_COMPLETION) THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:C group,f:A->C->C)`; `N':num->C->bool`]
         FILTERED_COMPLETION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; FST; SND] THEN
  REWRITE_TAC[SET_RULE
   `IMAGE (f:A->B) s SUBSET t <=> !x. x IN s ==> f x IN t`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[COMPATIBLE_RIGHT_COSETS] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num->B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `\n. (h:B->C)((u:num->B) n)` THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `group_div H ((h:B->C)(u(SUC n))) (h(u n)) =
      h(group_div G ((u:num->B)(SUC n)) (u n))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (h:B->C) ((N:num->B->bool) n) SUBSET N' n` MP_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[filtered_completion_hom; FST] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SETMUL_RSUBSET THEN
    ASM_REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
    ASM_SMT_TAC[SUBGROUP_OF_IMP_NONEMPTY];
    X_GEN_TAC `x:num->B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num->B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[GROUP_SETINV_RIGHT_COSET; GROUP_INV];
    MAP_EVERY X_GEN_TAC [`x:num->B->bool`; `y:num->B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:num->B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     (X_CHOOSE_THEN `v:num->B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    ASM_SIMP_TAC[GROUP_SETMUL_RIGHT_COSET; GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:num->B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:num->B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_IMAGE_MODULE_IDEAL_POW = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) j h n.
        module r M /\ module r P /\ ring_ideal r j /\
        module_homomorphism r (M,P) h
        ==> IMAGE h (module_ideal_pow r M j n) =
            module_ideal_product r P (ideal_pow r j n)
             (IMAGE h (group_carrier(FST M)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `j:A->bool`; `h:B->C`; `n:num`] THEN
  STRIP_TAC THEN REWRITE_TAC[module_ideal_pow; module_ideal_product; FST] THEN
  SUBGOAL_THEN `!a:A. a IN ideal_pow r j n ==> a IN ring_carrier r`
  ASSUME_TAC THENL
   [MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  MP_TAC(MATCH_MP MODULE_SMUL
   (ASSUME `module r (G:B group,e:A->B->B)`)) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `f:A->C->C`; `h:B->C`] MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{(e:A->B->B) a x | a,x | a IN ideal_pow r j n /\
                             x IN group_carrier G}`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `z:C` THEN EQ_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:A`; `(h:B->C) x'`] THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[];
    EXISTS_TAC `(e:A->B->B) a x` THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]);;

let MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) j h n.
        module r M /\ module r P /\ ring_ideal r j /\
        module_homomorphism r (M,P) h
        ==> IMAGE h (module_ideal_pow r M j n) SUBSET module_ideal_pow r P j n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_IMAGE_MODULE_IDEAL_POW] THEN
  REWRITE_TAC[module_ideal_pow] THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; SUBSET_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  SIMP_TAC[group_homomorphism]);;

let KRULL_INTERSECTION_LOCAL_SUBMODULE = prove
 (`!r G (e:A->B->B) j c x.
        local_ring r /\ noetherian_ring r /\ proper_ideal r j /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) c /\ x IN group_carrier G /\ ~(x IN c)
        ==> ?n. ~(x IN group_setmul G c (module_ideal_pow r (G,e) j n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(c:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[proper_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `group_id(FST(quotient_module (G,(e:A->B->B)) c)) = c`
  ASSUME_TAC THENL
   [REWRITE_TAC[quotient_module] THEN ASM_SIMP_TAC[QUOTIENT_GROUP_ID];
    ALL_TAC] THEN
  UNDISCH_TAC `~((x:B) IN c)` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:B group`; `c:B->bool`; `x:B`]
    RIGHT_COSET_EQ_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G,(e:A->B->B)) c`; `j:A->bool`;
                 `right_coset G c (x:B)`] KRULL_INTERSECTION_LOCAL) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; FINITELY_GENERATED_QUOTIENT_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`]
    MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                 `quotient_module (G,(e:A->B->B)) c`; `j:A->bool`;
                 `right_coset G (c:B->bool)`; `n:num`]
    MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `z:B`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G /\ (z:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET; MODULE_IDEAL_POW_SUBSET; FST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
  ASM_SIMP_TAC[GROUP_RULE
   `!G y z:A. y IN group_carrier G /\ z IN group_carrier G
              ==> group_div G (group_mul G y z) z = y`]);;

let MODULE_EPIMORPHISM_MODULE_IDEAL_POW = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) j h n.
        module r M /\ module r P /\ ring_ideal r j /\
        module_epimorphism r (M,P) h
        ==> IMAGE h (module_ideal_pow r M j n) = module_ideal_pow r P j n`,
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_IMAGE_MODULE_IDEAL_POW] THEN
  REWRITE_TAC[module_ideal_pow]);;

let adic_completion_hom = new_definition
 `adic_completion_hom r (P:C group#(A->C->C)) j (h:B->C) =
        filtered_completion_hom P (module_ideal_pow r P j) h`;;

let MODULE_HOMOMORPHISM_ADIC_COMPLETION_HOM = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) j h.
        module r M /\ module r P /\ ring_ideal r j /\
        module_homomorphism r (M,P) h
        ==> module_homomorphism r (adic_completion r M j,adic_completion r P j)
                                  (adic_completion_hom r P j h) /\
            !x. x IN group_carrier(FST M)
                ==> adic_completion_hom r P j h (adic_completion_map r M j x) =
                    adic_completion_map r P j (h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[adic_completion; adic_completion_map; adic_completion_hom] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_FILTERED_COMPLETION_HOM THEN
  ASM_SIMP_TAC[MODULE_IDEAL_POW_FILTRATION;
               MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Exactness of completion (A-M 10.12): for r Noetherian and a short exact   *)
(* sequence 0 -> M' -> M -> M'' -> 0 with M finitely generated, the j-adic   *)
(* completions form a short exact sequence. Surjectivity lifts compatible    *)
(* representatives step by step; injectivity and exactness in the middle use *)
(* ARTIN_REES_MONOMORPHISM, f x IN j^(n+k) M ==> x IN j^n M', which comes    *)
(* from ARTIN_REES_SUBSET applied to the image of M'.                        *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_ALT = prove
 (`!r (M:B group#(A->B->B)) j x.
        module r M /\ ring_ideal r j
        ==> (x IN group_carrier(FST(adic_completion r M j)) <=>
             ?u. (!n. u n IN group_carrier(FST M) /\
                      group_div (FST M) (u(SUC n)) (u n) IN
                      module_ideal_pow r M j n) /\
                 x = (\n. right_coset (FST M) (module_ideal_pow r M j n)
                                      (u n)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`; `x:num->B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         MODULE_IDEAL_POW_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `module_ideal_pow r (G:B group,e:A->B->B) j`]
         FILTERED_COMPLETION) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[adic_completion; CONJUNCT1(CONJUNCT2 th)]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC COMPATIBLE_RIGHT_COSETS THEN
  ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                SUBMODULE_IMP_SUBGROUP]);;

let ADIC_COMPLETION_HOM_RIGHT_COSETS = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) j h u.
        module r M /\ module r P /\ ring_ideal r j /\
        module_homomorphism r (M,P) h /\ (!n. u n IN group_carrier(FST M))
        ==> adic_completion_hom r P j h
             (\n. right_coset (FST M) (module_ideal_pow r M j n) (u n)) =
            (\n. right_coset (FST P) (module_ideal_pow r P j n) (h(u n)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[adic_completion_hom] THEN
  MP_TAC(ISPECL [`(p1:B group,p2:A->B->B)`; `(p1':C group,p2':A->C->C)`;
                 `module_ideal_pow r (p1:B group,p2:A->B->B) j`;
                 `module_ideal_pow r (p1':C group,p2':A->C->C) j`;
                 `h:B->C`; `u:num->B`]
         FILTERED_COMPLETION_HOM_RIGHT_COSETS) THEN
  REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET] THEN
  ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM;
                SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_IDEAL_POW]);;

let ADIC_COMPLETION_HOM_EPIMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) j h.
        module r M /\ module r P /\ ring_ideal r j /\
        module_epimorphism r (M,P) h
        ==> module_epimorphism r (adic_completion r M j,adic_completion r P j)
                                 (adic_completion_hom r P j h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  ASM_SIMP_TAC[MODULE_EPIMORPHISM_GEN;
               MODULE_HOMOMORPHISM_ADIC_COMPLETION_HOM] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `P:C group#(A->C->C)`;
                   `j:A->bool`; `h:B->C`]
          MODULE_HOMOMORPHISM_ADIC_COMPLETION_HOM) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:num->C->bool` THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->C`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `?d. !n. d n IN module_ideal_pow r (M:B group#(A->B->B)) j n /\
            (h:B->C) (d n) =
            group_div (FST(P:C group#(A->C->C))) (w(SUC n)) (w n)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `P:C group#(A->C->C)`;
                   `j:A->bool`; `h:B->C`; `n:num`]
           MODULE_EPIMORPHISM_MODULE_IDEAL_POW) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
     `group_div (FST(P:C group#(A->C->C))) ((w:num->C)(SUC n)) (w n)`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?v0. v0 IN group_carrier(FST(M:B group#(A->B->B))) /\ (h:B->C) v0 = w 0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (h:B->C) (group_carrier(FST(M:B group#(A->B->B)))) =
      group_carrier(FST(P:C group#(A->C->C)))` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(prove_recursive_functions_exist num_RECURSION
   `(v:num->B) 0 = v0 /\
    (!n. v (SUC n) = group_mul (FST(M:B group#(A->B->B))) (d n) (v n))`) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!n. (d:num->B) n IN group_carrier(FST(M:B group#(A->B->B)))) /\
    (!n. (w:num->C) n IN group_carrier(FST(P:C group#(A->C->C))))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IDEAL_POW_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  SUBGOAL_THEN
   `!n. (v:num->B) n IN group_carrier(FST(M:B group#(A->B->B))) /\
        (h:B->C)(v n) = w n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    ASM_SIMP_TAC[GROUP_RULE
     `group_mul G (group_div G x y) y = (x:A)`];
    ALL_TAC] THEN
  EXISTS_TAC
   `\n. right_coset (FST(M:B group#(A->B->B))) (module_ideal_pow r M j n)
                    ((v:num->B) n)` THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_HOM_RIGHT_COSETS; ADIC_COMPLETION_ALT] THEN
  EXISTS_TAC `v:num->B` THEN ASM_SIMP_TAC[GROUP_RULE
   `group_div G (group_mul G x y) y = (x:A)`]);;

let ARTIN_REES_MONOMORPHISM = prove
 (`!r j (M':B group#(A->B->B)) (M:C group#(A->C->C)) f.
        noetherian_ring r /\ ring_ideal r j /\ module r M' /\ module r M /\
        finitely_generated_module r M /\ module_monomorphism r (M',M) f
        ==> ?k. !n x. x IN group_carrier(FST M') /\
                      f x IN module_ideal_pow r M j (n + k)
                      ==> x IN module_ideal_pow r M' j n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN]) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:C group#(A->C->C)`; `j:A->bool`;
                 `IMAGE (f:B->C) (group_carrier(FST(M':B group#(A->B->B))))`]
         ARTIN_REES_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `M':B group#(A->B->B)` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `module r (M':B group#(A->B->B))` THEN
    SPEC_TAC(`M':B group#(A->B->B)`,`M':B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN SIMP_TAC[SUBMODULE_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:B`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[GSYM MODULE_HOMOMORPHISM_IMAGE_MODULE_IDEAL_POW] THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN
  DISCH_THEN(MP_TAC o SPEC `(f:B->C) x`) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:B) IN group_carrier(FST(M':B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IDEAL_POW_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

let ADIC_COMPLETION_HOM_MONOMORPHISM = prove
 (`!r j (M':B group#(A->B->B)) (M:C group#(A->C->C)) f.
        noetherian_ring r /\ ring_ideal r j /\ module r M' /\ module r M /\
        finitely_generated_module r M /\ module_monomorphism r (M',M) f
        ==> module_monomorphism r
             (adic_completion r M' j,adic_completion r M j)
             (adic_completion_hom r M j f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `M':B group#(A->B->B)`;
                 `M:C group#(A->C->C)`; `f:B->C`] ARTIN_REES_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN]) THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_GEN;
               MODULE_HOMOMORPHISM_ADIC_COMPLETION_HOM] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  SPEC_TAC(`M:C group#(A->C->C)`,`M:C group#(A->C->C)`) THEN
  SPEC_TAC(`M':B group#(A->B->B)`,`M':B group#(A->B->B)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`G1:B group`; `e1:A->B->B`; `G:C group`; `e:A->C->C`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!n. module_ideal_pow r (G1:B group,e1:A->B->B) j n subgroup_of G1) /\
    (!n. module_ideal_pow r (G:C group,e:A->C->C) j n subgroup_of G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_IDEAL_POW; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G1:B group,e1:A->B->B)`; `j:A->bool`]
         MODULE_IDEAL_POW_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  MAP_EVERY X_GEN_TAC [`x:num->B->bool`; `y:num->B->bool`] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ALT; FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t:num->B` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:num->B` STRIP_ASSUME_TAC) MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!n. (t:num->B) n IN group_carrier G1) /\
    (!n. (s:num->B) n IN group_carrier G1)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G1:B group,e1:A->B->B)`;
                 `(G:C group,e:A->C->C)`; `j:A->bool`; `f:B->C`]
         ADIC_COMPLETION_HOM_RIGHT_COSETS) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[RIGHT_COSET_SEQUENCES_EQ] THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `group_div G1 ((t:num->B) (n + k)) (t n) IN
    module_ideal_pow r (G1:B group,e1:A->B->B) j n /\
    group_div G1 ((s:num->B) (n + k)) (s n) IN
    module_ideal_pow r (G1,e1) j n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`G1:B group`;
                     `module_ideal_pow r (G1:B group,e1:A->B->B) j`;
                     `t:num->B`] COMPATIBLE_SEQUENCE_DIV);
      MP_TAC(ISPECL [`G1:B group`;
                     `module_ideal_pow r (G1:B group,e1:A->B->B) j`;
                     `s:num->B`] COMPATIBLE_SEQUENCE_DIV)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `n + k:num`]) THEN SIMP_TAC[LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div G1 ((t:num->B) (n + k)) (s (n + k)) IN
    module_ideal_pow r (G1:B group,e1:A->B->B) j n`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div G1 ((t:num->B) n) (s n) =
    group_mul G1 (group_inv G1 (group_div G1 (t(n + k)) (t n)))
     (group_mul G1 (group_div G1 (t(n + k)) (s(n + k)))
                   (group_div G1 (s(n + k)) (s n)))`
  SUBST1_TAC THENL
   [W(fun (asl,w) -> let th = GROUP_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[]));
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]]);;

let ADIC_COMPLETION_SHORT_EXACT_SEQUENCE = prove
 (`!r j (M':B group#(A->B->B)) (M:C group#(A->C->C)) (M'':D group#(A->D->D))
     f g.
        noetherian_ring r /\ ring_ideal r j /\
        module r M' /\ module r M /\ module r M'' /\
        finitely_generated_module r M /\
        short_exact_module_sequence r (M',M,M'') (f,g)
        ==> short_exact_module_sequence r
             (adic_completion r M' j,adic_completion r M j,
              adic_completion r M'' j)
             (adic_completion_hom r M j f,adic_completion_hom r M'' j g)`,
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_HOM_MONOMORPHISM;
               ADIC_COMPLETION_HOM_EPIMORPHISM] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `M':B group#(A->B->B)`;
                 `M:C group#(A->C->C)`; `f:B->C`] ARTIN_REES_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  SPEC_TAC(`M'':D group#(A->D->D)`,`M'':D group#(A->D->D)`) THEN
  SPEC_TAC(`M:C group#(A->C->C)`,`M:C group#(A->C->C)`) THEN
  SPEC_TAC(`M':B group#(A->B->B)`,`M':B group#(A->B->B)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`G1:B group`; `e1:A->B->B`; `G:C group`; `e:A->C->C`;
    `G2:D group`; `e2:A->D->D`] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_EXACTNESS_GEN; MODULE_MONOMORPHISM_GEN;
                              MODULE_EPIMORPHISM_GEN; FST]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC o
    check (is_conj o concl))) THEN
  SUBGOAL_THEN
   `(!n. module_ideal_pow r (G1:B group,e1:A->B->B) j n subgroup_of G1) /\
    (!n. module_ideal_pow r (G:C group,e:A->C->C) j n subgroup_of G) /\
    (!n. module_ideal_pow r (G2:D group,e2:A->D->D) j n subgroup_of G2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_MODULE_IDEAL_POW; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:C group,e:A->C->C)`; `j:A->bool`]
         MODULE_IDEAL_POW_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP o
    check (fun th -> concl th = `module r (G:C group,e:A->C->C)`)) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP t o
     MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
     check (fun th -> can (find_term ((=) `f:B->C`)) (concl th) &&
                      fst(dest_const(fst(strip_comb(concl th)))) =
                      "module_homomorphism")))
   [GROUP_HOMOMORPHISM_DIV; GROUP_HOMOMORPHISM_MUL] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP t o
     MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
     check (fun th -> can (find_term ((=) `g:C->D`)) (concl th) &&
                      fst(dest_const(fst(strip_comb(concl th)))) =
                      "module_homomorphism")))
   [GROUP_HOMOMORPHISM_DIV; GROUP_HOMOMORPHISM_MUL] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G1 ==> (f:B->C) x IN group_carrier G) /\
    (!x. x IN group_carrier G ==> (g:C->D) x IN group_carrier G2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM;
                  group_homomorphism; SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_EXACTNESS_GEN; MODULE_HOMOMORPHISM_ADIC_COMPLETION_HOM;
               FST] THEN
  REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `group_id(FST(adic_completion r (G2:D group,e2:A->D->D) j)) =
    (\n. right_coset G2 (module_ideal_pow r (G2,e2) j n) (group_id G2))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G2:D group,e2:A->D->D)`; `j:A->bool`]
           MODULE_IDEAL_POW_FILTRATION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G2:D group,e2:A->D->D)`;
                   `module_ideal_pow r (G2:D group,e2:A->D->D) j`]
           FILTERED_COMPLETION) THEN
    ASM_REWRITE_TAC[adic_completion; FST] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RIGHT_COSET_ID THEN
    ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `y:num->C->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:num->B->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ALT; FST] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num->B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!n. (t:num->B) n IN group_carrier G1` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G1:B group,e1:A->B->B)`;
                   `(G:C group,e:A->C->C)`; `j:A->bool`; `f:B->C`]
           ADIC_COMPLETION_HOM_RIGHT_COSETS) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:C group,e:A->C->C)`;
                   `(G2:D group,e2:A->D->D)`; `j:A->bool`; `g:C->D`]
           ADIC_COMPLETION_HOM_RIGHT_COSETS) THEN
    ASM_REWRITE_TAC[FST] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      ASM_SIMP_TAC[th1; th2])) THEN
    SUBGOAL_THEN `!n. (g:C->D)((f:B->C)((t:num->B) n)) = group_id G2`
    ASSUME_TAC THENL
     [GEN_TAC THEN UNDISCH_TAC
       `group_image (G1,G) (f:B->C) = group_kernel (G,G2) (g:C->D)` THEN
      REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                  IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ALT; FST] THEN
    EXISTS_TAC `\n. (f:B->C) ((t:num->B) n)` THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `group_div G ((f:B->C) (t(SUC n))) (f (t n)) =
      f (group_div G1 ((t:num->B) (SUC n)) (t n))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G1:B group,e1:A->B->B)`;
                   `(G:C group,e:A->C->C)`; `j:A->bool`; `f:B->C`; `n:num`]
           MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ALT; FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `v:num->C` STRIP_ASSUME_TAC)
    MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. (v:num->C) n IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:C group,e:A->C->C)`;
                 `(G2:D group,e2:A->D->D)`; `j:A->bool`; `g:C->D`]
         ADIC_COMPLETION_HOM_RIGHT_COSETS) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[RIGHT_COSET_SEQUENCES_EQ; GROUP_ID] THEN
  ASM_SIMP_TAC[GROUP_RULE `group_div G x (group_id G) = x:A`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?d. !n. (d:num->C) n IN module_ideal_pow r (G:C group,e:A->C->C) j n /\
            (g:C->D) (d n) = g (v n)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:C group,e:A->C->C)`;
                   `(G2:D group,e2:A->D->D)`; `j:A->bool`; `g:C->D`; `n:num`]
           MODULE_EPIMORPHISM_MODULE_IDEAL_POW) THEN
    ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN; FST] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(g:C->D) (v(n:num))`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (d:num->C) n IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. !n. (s:num->B) n IN group_carrier G1 /\
            (f:B->C) (s n) = group_div G (v n) (d n)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
    UNDISCH_TAC
     `group_image (G1,G) (f:B->C) = group_kernel (G,G2) (g:C->D)` THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `group_div G ((v:num->C) n) (d n)`) THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:C group`; `module_ideal_pow r (G:C group,e:A->C->C) j`;
                 `v:num->C`] COMPATIBLE_SEQUENCE_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC
   `\n. right_coset G1 (module_ideal_pow r (G1:B group,e1:A->B->B) j n)
                    ((s:num->B) (n + k))` THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ALT; FST] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G1:B group,e1:A->B->B)`;
                   `(G:C group,e:A->C->C)`; `j:A->bool`; `f:B->C`]
           ADIC_COMPLETION_HOM_RIGHT_COSETS) THEN
    ASM_REWRITE_TAC[FST] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[RIGHT_COSET_SEQUENCES_EQ; GROUP_DIV] THEN
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`G:C group`; `(v:num->C)(n + k)`; `(d:num->C)(n + k)`;
                   `(v:num->C) n`; `(v:num->C) n`] ABELIAN_GROUP_DIV_DIV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `n + k:num`] o
      check (is_forall o concl)) THEN
    REWRITE_TAC[LE_ADD] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_ideal_pow r (G:C group,e:A->C->C) j (n + k) SUBSET
      module_ideal_pow r (G,e) j n` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `\n. (s:num->B) (n + k)` THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[GSYM group_div] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_DIV; ARITH_RULE `SUC n + k = SUC(n + k:num)`] THEN
    MP_TAC(ISPECL [`G:C group`; `(v:num->C)(SUC(n + k))`;
                   `(d:num->C)(SUC(n + k))`; `(v:num->C)(n + k)`;
                   `(d:num->C)(n + k)`] ABELIAN_GROUP_DIV_DIV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `module_ideal_pow r (G:C group,e:A->C->C) j (SUC(n + k)) SUBSET
      module_ideal_pow r (G,e) j (n + k)`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The completion of M is a module over the completed ring: a sequence of    *)
(* cosets of j^n in r acts on a sequence of cosets of j^n M coset-wise,      *)
(* adic_completion_scalar r M j a x n = j^n M + {c y | c IN a n, y IN x n},  *)
(* and on representatives the cosets of a n and u n give those of a n u n.   *)
(* This is the first step towards M^ = r^ (x) M (A-M 10.13).                 *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_RING_ALT = prove
 (`!r j x:num->A->bool.
        ring_ideal r j
        ==> (x IN ring_carrier(adic_completion_ring r j) <=>
             ?a. (!n. a n IN ring_carrier r /\
                      ring_sub r (a(SUC n)) (a n) IN ideal_pow r j n) /\
                 x = (\n. ring_coset r (ideal_pow r j n) (a n)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IDEAL_POW_SUC_SUBSET) THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_RING; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [REWRITE_TAC[FORALL_AND_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `a:num->A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check
       (can (find_term ((=) `(SUBSET):(A->bool)->(A->bool)->bool`)) o
        concl)) THEN
      ASM_SIMP_TAC[RING_COSET_SUBSET_RING_COSET; RING_IDEAL_IDEAL_POW];
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `a:num->A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_COSET_SUBSET_RING_COSET; RING_IDEAL_IDEAL_POW] THEN
    ASM_MESON_TAC[]]);;

let adic_completion_scalar = new_definition
 `adic_completion_scalar r (M:B group#(A->B->B)) j a x =
        \n. group_setmul (FST M) (module_ideal_pow r M j n)
             {SND M c y | c,y | c IN a n /\ y IN x n}`;;

let ADIC_COMPLETION_SCALAR_COSET = prove
 (`!r (M:B group#(A->B->B)) j n a u.
        module r M /\ ring_ideal r j /\
        a IN ring_carrier r /\ u IN group_carrier(FST M)
        ==> group_setmul (FST M) (module_ideal_pow r M j n)
             {SND M c y | c,y | c IN ring_coset r (ideal_pow r j n) a /\
                                y IN right_coset (FST M)
                                      (module_ideal_pow r M j n) u} =
            right_coset (FST M) (module_ideal_pow r M j n) (SND M a u)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`; `n:num`; `a:A`;
    `u:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`; `n:num`]
         SUBMODULE_MODULE_IDEAL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = module_ideal_pow r (G:B group,e:A->B->B) j n` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(N:B->bool) subgroup_of G /\ N SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(MATCH_MP th
     (ASSUME `module r (G:B group,e:A->B->B)`)))
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_SMUL_INV; MODULE_SUB_SMUL] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC GROUP_SETMUL_RIGHT_COSET_BETWEEN THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY EXISTS_TAC [`a:A`; `u:B`] THEN
    ASM_SIMP_TAC[IN_RIGHT_COSET_SELF] THEN REWRITE_TAC[ring_coset] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_0 r:A` THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:B` THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `y:B`
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 MP_TAC MP_TAC) SUBST1_TAC))) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[right_coset; group_setmul; IN_ELIM_THM; IN_SING]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_coset; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier r /\ (c:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
      ASM_SIMP_TAC[RING_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(N:B->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (x:B) u IN group_carrier G /\
    group_div G (group_mul G x u) u IN N`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_RULE
     `group_div G (group_mul G x u) u = (x:A)`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET] THEN
  SUBGOAL_THEN `(b:A) IN ideal_pow r j n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_add r a b) u = group_mul G (e b u) (e a u)`
  SUBST1_TAC THENL
   [MP_TAC(MATCH_MP MODULE_ADD_SMUL
     (ASSUME `module r (G:B group,e:A->B->B)`)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [ABELIAN_GROUP_MUL_AC] o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G ((e:A->B->B) (ring_add r a b) x)
                             (group_mul G (e b u) (e a u)))
                (group_inv G (e a u)) =
    group_mul G (e (ring_add r a b) x) (e b u)`
  SUBST1_TAC THENL
   [W(fun (asl,w) -> let th = GROUP_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[RING_ADD]));
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule] o
        check (fun th -> concl th = `submodule r (G:B group,e:A->B->B) N`)) THEN
      ASM_SIMP_TAC[RING_ADD];
      EXPAND_TAC "N" THEN
      MATCH_MP_TAC(REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
        MODULE_IDEAL_POW_INC) THEN
      ASM_REWRITE_TAC[]]]);;

let ADIC_COMPLETION_SCALAR_COSETS = prove
 (`!r (M:B group#(A->B->B)) j a u.
        module r M /\ ring_ideal r j /\
        (!n. a n IN ring_carrier r) /\ (!n. u n IN group_carrier(FST M))
        ==> adic_completion_scalar r M j
             (\n. ring_coset r (ideal_pow r j n) (a n))
             (\n. right_coset (FST M) (module_ideal_pow r M j n) (u n)) =
            (\n. right_coset (FST M) (module_ideal_pow r M j n)
                             (SND M (a n) (u n)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adic_completion_scalar] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_SCALAR_COSET]);;

let MODULE_ADIC_COMPLETION_SCALAR = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ ring_ideal r j
        ==> module (adic_completion_ring r j)
                   (FST(adic_completion r M j),adic_completion_scalar r M j)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         MODULE_IDEAL_POW_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. module_ideal_pow r (G:B group,e:A->B->B) j n subgroup_of G /\
        module_ideal_pow r (G,e) j n normal_subgroup_of G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; ABELIAN_GROUP_NORMAL_SUBGROUP;
                  MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `module_ideal_pow r (G:B group,e:A->B->B) j`]
         FILTERED_COMPLETION) THEN
  ASM_REWRITE_TAC[FST; SND; GSYM adic_completion] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
  MAP_EVERY (fun th -> MP_TAC(MATCH_MP th
     (ASSUME `module r (G:B group,e:A->B->B)`)))
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
    MODULE_1_SMUL; MODULE_SMUL_INV; MODULE_SUB_SMUL] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[module_def] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `FST(adic_completion r (G:B group,e:A->B->B) j)`;
                   `SND(adic_completion r (G:B group,e:A->B->B) j)`]
                  MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ASM_SIMP_TAC[ADIC_COMPLETION_RING_ALT; ADIC_COMPLETION_ALT; FST] THEN
    MAP_EVERY X_GEN_TAC [`p:num->A->bool`; `q:num->B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `u:num->B` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(!n. (a:num->A) n IN ring_carrier r) /\
                  (!n. (u:num->B) n IN group_carrier G)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
                   ADIC_COMPLETION_SCALAR_COSETS; FST; SND] THEN
    EXISTS_TAC `\n. (e:A->B->B) (a n) ((u:num->B) n)` THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `group_div G ((e:A->B->B) (a(SUC n)) (u(SUC n))) (e (a n) (u n)) =
      group_mul G (e (a(SUC n)) (group_div G (u(SUC n)) (u n)))
                  (e (ring_sub r (a(SUC n)) (a n)) (u n))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_div; GROUP_INV] THEN
      W(fun (asl,w) -> let th = GROUP_RULE w in
        MATCH_ACCEPT_TAC th ORELSE
        (MATCH_MP_TAC th THEN ASM_SIMP_TAC[GROUP_INV]));
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `n:num` (ASSUME
       `!n. submodule r (G:B group,e:A->B->B) (module_ideal_pow r (G,e) j n)`))
      THEN REWRITE_TAC[submodule] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
        MODULE_IDEAL_POW_INC) THEN
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[ADIC_COMPLETION_RING_ALT; ADIC_COMPLETION_ALT; FST] THEN
    MAP_EVERY X_GEN_TAC [`p:num->A->bool`; `q:num->B->bool`;
                         `q':num->B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:num->B` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `v:num->B` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(!n. (a:num->A) n IN ring_carrier r) /\
                  (!n. (u:num->B) n IN group_carrier G) /\
                  (!n. (v:num->B) n IN group_carrier G)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_SETMUL_RIGHT_COSET;
                 REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
                   ADIC_COMPLETION_SCALAR_COSETS;
                 GROUP_MUL; FST; SND];
    ASM_SIMP_TAC[ADIC_COMPLETION_RING_ALT; ADIC_COMPLETION_ALT; FST] THEN
    MAP_EVERY X_GEN_TAC [`p:num->A->bool`; `p':num->A->bool`;
                         `q:num->B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `u:num->B` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(!n. (a:num->A) n IN ring_carrier r) /\
                  (!n. (b:num->A) n IN ring_carrier r) /\
                  (!n. (u:num->B) n IN group_carrier G)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING; RING_COSET_SETOPS; RING_IDEAL_IDEAL_POW;
                 RING_ADD; REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
                   ADIC_COMPLETION_SCALAR_COSETS;
                 GROUP_SETMUL_RIGHT_COSET; FST; SND];
    ASM_SIMP_TAC[ADIC_COMPLETION_RING_ALT; ADIC_COMPLETION_ALT; FST] THEN
    MAP_EVERY X_GEN_TAC [`p:num->A->bool`; `p':num->A->bool`;
                         `q:num->B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `u:num->B` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(!n. (a:num->A) n IN ring_carrier r) /\
                  (!n. (b:num->A) n IN ring_carrier r) /\
                  (!n. (u:num->B) n IN group_carrier G)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING; RING_COSET_SETOPS; RING_IDEAL_IDEAL_POW;
                 RING_MUL; REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
                   ADIC_COMPLETION_SCALAR_COSETS; FST; SND];
    ASM_SIMP_TAC[ADIC_COMPLETION_ALT; FST] THEN
    X_GEN_TAC `q:num->B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num->B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!n. (u:num->B) n IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING; REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
                   ADIC_COMPLETION_SCALAR_COSETS; RING_1;
                 FST; SND]]);;

(* ------------------------------------------------------------------------- *)
(* Restricting the r^-action on M^ along r -> r^ gives back the r-module     *)
(* structure of M^, so iota: M -> M^ is r-linear into the restriction, and   *)
(* the base change lift is an r^-linear map r^ (x)_r M -> M^ with            *)
(* c (x) x |-> c . iota(x) (the canonical map of A-M 10.13).                 *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_SCALAR_RESTRICT = prove
 (`!r (M:B group#(A->B->B)) j a x.
        module r M /\ ring_ideal r j /\ a IN ring_carrier r /\
        x IN group_carrier(FST(adic_completion r M j))
        ==> adic_completion_scalar r M j (adic_completion_ring_map r j a) x =
            SND(adic_completion r M j) a x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`; `a:A`;
    `x:num->B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         MODULE_IDEAL_POW_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`;
                 `x:num->B->bool`] ADIC_COMPLETION_ALT) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `!n. (u:num->B) n IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `module_ideal_pow r (G:B group,e:A->B->B) j`]
         FILTERED_COMPLETION) THEN
  ASM_REWRITE_TAC[FST; SND; GSYM adic_completion] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[el 5 (CONJUNCTS th)]) THEN
  REWRITE_TAC[adic_completion_ring_map] THEN
  ASM_SIMP_TAC[REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
                 ADIC_COMPLETION_SCALAR_COSETS] THEN
  SUBGOAL_THEN
   `!n y. y IN group_carrier G
          ==> group_setmul G (module_ideal_pow r (G,e) j n)
               (IMAGE ((e:A->B->B) a)
                  (right_coset G (module_ideal_pow r (G,e) j n) y)) =
              right_coset G (module_ideal_pow r (G,e) j n) (e a y)`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_ideal_pow r (G:B group,e:A->B->B) j n`]
         QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[]);;

let adic_completion_tensor_map = new_definition
 `adic_completion_tensor_map r (M:B group#(A->B->B)) j =
        tensor_lift r
         (algebra_module (r,adic_completion_ring r j)
                         (adic_completion_ring_map r j),M)
         (FST(adic_completion r M j),
          \a. adic_completion_scalar r M j (adic_completion_ring_map r j a))
         (\c x. adic_completion_scalar r M j c (adic_completion_map r M j x))`;;

let ADIC_COMPLETION_TENSOR_MAP = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ ring_ideal r j
        ==> module_homomorphism (adic_completion_ring r j)
             (base_change_module (r,adic_completion_ring r j)
                                 (adic_completion_ring_map r j) M,
              (FST(adic_completion r M j),adic_completion_scalar r M j))
             (adic_completion_tensor_map r M j) /\
            (!c x. c IN ring_carrier(adic_completion_ring r j) /\
                   x IN group_carrier(FST M)
                   ==> adic_completion_tensor_map r M j
                        (module_tensor r
                          (algebra_module (r,adic_completion_ring r j)
                                          (adic_completion_ring_map r j),M)
                          c x) =
                       adic_completion_scalar r M j c
                        (adic_completion_map r M j x))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[adic_completion_tensor_map] THEN
  MATCH_MP_TAC BASE_CHANGE_LIFT THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
               MODULE_ADIC_COMPLETION_SCALAR] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         MODULE_HOMOMORPHISM_ADIC_COMPLETION_MAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[module_homomorphism] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `adic_completion_map r (G:B group,e:A->B->B) j x IN
    group_carrier(FST(adic_completion r (G,e) j))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism] o check (is_comb o concl)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_SCALAR_RESTRICT]);;

(* ------------------------------------------------------------------------- *)
(* Surjectivity of r^ (x)_r M -> M^ for finitely generated M (A-M 10.13,     *)
(* first part). If M is the span of a finite set b, each element of j^n M is *)
(* a combination of b with coefficients in j^n                               *)
(* (MODULE_IDEAL_PRODUCT_SPAN_REPRESENTATION, modules.ml), so telescoping    *)
(* the differences of representatives u(n+1) - u(n) gives coefficient        *)
(* sequences c n z with c (n+1) z - c n z IN j^n, and the point is the image *)
(* of the sum over b of the tensors (c z) (x) z. If M = span(s) + jM, every  *)
(* element of j^n M is a combination of s with coefficients in j^n plus an   *)
(* element of j^(n+1) M (MODULE_IDEAL_POW_SPAN_STEP).                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_IDEAL_POW_SPAN_REPRESENTATION = prove
 (`!r G (e:A->B->B) j b n x.
        module r (G,e) /\ ring_ideal r j /\ FINITE b /\
        b SUBSET group_carrier G /\ module_span r (G,e) b = group_carrier G /\
        x IN module_ideal_pow r (G,e) j n
        ==> ?c. (!z. c z IN ideal_pow r j n) /\
                x = group_sum G b (\z. e (c z) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_ideal_pow; FST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `ideal_pow r j n:A->bool`; `b:B->bool`; `x:B`]
    MODULE_IDEAL_PRODUCT_SPAN_REPRESENTATION) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]);;

let MODULE_IDEAL_POW_SPAN_STEP = prove
 (`!r G (e:A->B->B) j s n x.
        module r (G,e) /\ ring_ideal r j /\ FINITE s /\
        s SUBSET group_carrier G /\
        group_setmul G (module_span r (G,e) s)
                       (module_ideal_product r (G,e) j (group_carrier G)) =
        group_carrier G /\
        x IN module_ideal_pow r (G,e) j n
        ==> ?c y. (!z. c z IN ideal_pow r j n) /\
                  y IN module_ideal_pow r (G,e) j (SUC n) /\
                  group_mul G (group_sum G s (\z. e (c z) z)) y = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_ideal_pow r (G,e) j (SUC n) =
    module_ideal_product r (G,e) (ideal_pow r j n)
     (module_ideal_product r (G,e:A->B->B) j (group_carrier G))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `SUC(n:num) = n + 1`] THEN
    ASM_SIMP_TAC[MODULE_IDEAL_POW_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[num_CONV `1`] THEN
    ASM_SIMP_TAC[MODULE_IDEAL_POW_SUC; MODULE_IDEAL_POW_0; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_pow r (G,e) j n SUBSET
    group_setmul G (module_ideal_product r (G,e:A->B->B) (ideal_pow r j n)
                      (module_span r (G,e) s))
                   (module_ideal_pow r (G,e) j (SUC n))`
  MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [module_ideal_pow] THEN REWRITE_TAC[FST] THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT;
                   SUBMODULE_MODULE_IDEAL_POW];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `w:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(w:B) IN group_setmul G (module_span r (G,e) s)
                (module_ideal_product r (G,e:A->B->B) j (group_carrier G))`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_GROUP_SETMUL; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:B`; `v:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:B) IN group_carrier G /\ (v:B) IN group_carrier G /\
                  (a:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_SPAN_SUBSET; SUBSET; RING_IDEAL_IDEAL_POW;
                    RING_IDEAL_IMP_SUBSET; SUBMODULE_MODULE_IDEAL_PRODUCT;
                    SUBMODULE_IMP_SUBSET];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`(e:A->B->B) a u`; `(e:A->B->B) a v`] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL th]) THEN
    CONJ_TAC THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  ASM_REWRITE_TAC[IN_GROUP_SETMUL; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:B`; `y:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `ideal_pow r j n:A->bool`; `s:B->bool`; `u:B`]
    MODULE_IDEAL_PRODUCT_SPAN_REPRESENTATION) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B->A` THEN STRIP_TAC THEN
  EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]);;

let GROUP_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT = prove
 (`!r (M:B group#(A->B->B)) j n.
        module r M /\ ring_ideal r j
        ==> group_homomorphism
             (FST(adic_completion r M j),
              quotient_group (FST M) (module_ideal_pow r M j n))
             (\x. x n)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`; `n:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         MODULE_IDEAL_POW_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `module_ideal_pow r (G:B group,e:A->B->B) j`]
         FILTERED_COMPLETION) THEN
  ASM_REWRITE_TAC[FST; SND; GSYM adic_completion] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_ideal_pow r (G:B group,e:A->B->B) j n normal_subgroup_of G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; QUOTIENT_GROUP] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:num->B->bool` THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o SPEC `n:num`) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM]);;

let ADIC_COMPLETION_TENSOR_MAP_SURJECTIVE = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ ring_ideal r j /\ finitely_generated_module r M
        ==> IMAGE (adic_completion_tensor_map r M j)
                  (group_carrier(FST(base_change_module
                    (r,adic_completion_ring r j)
                    (adic_completion_ring_map r j) M))) =
            group_carrier(FST(adic_completion r M j))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `!z:B. z IN b ==> z IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:B->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         MODULE_IDEAL_POW_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. module_ideal_pow r (G:B group,e:A->B->B) j n normal_subgroup_of G /\
        abelian_group(quotient_group G (module_ideal_pow r (G,e) j n))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `module_ideal_pow r (G:B group,e:A->B->B) j n subgroup_of G`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_QUOTIENT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         MODULE_HOMOMORPHISM_ADIC_COMPLETION_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)) THEN
  SUBGOAL_THEN
   `abelian_group(FST(adic_completion r (G:B group,e:A->B->B) j)) /\
    abelian_group(FST(base_change_module (r,adic_completion_ring r j)
                        (adic_completion_ring_map r j) (G,e)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `adic_completion_ring r (j:A->bool)`;
                   `adic_completion_ring_map r (j:A->bool)`;
                   `(G:B group,e:A->B->B)`] MODULE_BASE_CHANGE_MODULE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP] THEN
    UNDISCH_TAC `module r (adic_completion r (G:B group,e:A->B->B) j)` THEN
    MESON_TAC[PAIR; MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         ADIC_COMPLETION_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) ASSUME_TAC) THEN
  REWRITE_TAC[FST] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]);
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:num->B->bool` THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ALT; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `!n. (u:num->B) n IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?c0. (!z. c0 z IN ring_carrier r) /\
         (u:num->B) 0 = group_sum G b (\z. (e:A->B->B) (c0 z) z)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                   `b:B->bool`; `0:num`; `(u:num->B) 0`]
      MODULE_IDEAL_POW_SPAN_REPRESENTATION) THEN
    ASM_SIMP_TAC[IDEAL_POW_0;
                 REWRITE_RULE[FORALL_PAIR_THM; FST] MODULE_IDEAL_POW_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d. !n. (!z. d n z IN ideal_pow r j n) /\
            group_div G ((u:num->B)(SUC n)) (u n) =
            group_sum G b (\z. (e:A->B->B) (d n z) z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC MODULE_IDEAL_POW_SPAN_REPRESENTATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n z. (d:num->B->A) n z IN ring_carrier r` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`] RING_IDEAL_IDEAL_POW) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c:num->B->A. (!z. c 0 z = c0 z) /\
                  (!n z. c (SUC n) z = ring_add r (d n z) (c n z))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`c0:B->A`;
      `\(c:B->A) (n:num) (z:B). ring_add r ((d:num->B->A) n z) (c z)`]
     num_RECURSION) THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n z. (c:num->B->A) n z IN ring_carrier r` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (u:num->B) n = group_sum G b (\z. (e:A->B->B) (c n z) z)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(u:num->B)(SUC n) = group_mul G (group_div G (u(SUC n)) (u n)) (u n)`
    SUBST1_TAC THENL
     [W(fun (asl,w) -> let th = GROUP_RULE w in
        MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[]));
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `b:B->bool`;
                   `\z. (e:A->B->B) ((d:num->B->A) n z) z`;
                   `\z. (e:A->B->B) ((c:num->B->A) n z) z`]
      ABELIAN_GROUP_SUM_MUL) THEN
    MODULE_ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. (\n. ring_coset r (ideal_pow r j n) ((c:num->B->A) n z)) IN
          ring_carrier(adic_completion_ring r j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[ADIC_COMPLETION_RING_ALT] THEN
    EXISTS_TAC `\n. (c:num->B->A) n z` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `ring_sub r (ring_add r ((d:num->B->A) n z) (c n z)) (c n z) = d n z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    W(fun (asl,w) -> let th = RING_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[]));
    ALL_TAC] THEN
  EXISTS_TAC
   `group_sum (FST(base_change_module (r,adic_completion_ring r j)
                    (adic_completion_ring_map r j) (G:B group,e:A->B->B))) b
     (\z. module_tensor r
           (algebra_module (r,adic_completion_ring r j)
                           (adic_completion_ring_map r j),(G,e))
           (\n. ring_coset r (ideal_pow r j n) ((c:num->B->A) n z)) z)` THEN
  REWRITE_TAC[GROUP_SUM] THEN
  SUBGOAL_THEN
   `!z:B. z IN b
          ==> module_tensor r
               (algebra_module (r,adic_completion_ring r j)
                               (adic_completion_ring_map r j),(G,e))
               (\n. ring_coset r (ideal_pow r j n) ((c:num->B->A) n z)) z IN
              group_carrier(FST(base_change_module
                (r,adic_completion_ring r j)
                (adic_completion_ring_map r j) (G,e)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[BASE_CHANGE_MODULE] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `algebra_module (r,adic_completion_ring r j)
                      (adic_completion_ring_map r (j:A->bool))`;
      `(G:B group,e:A->B->B)`] MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE;
                 RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; FST];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let t = rand(rand w) in
    MP_TAC(ISPECL [rand(rator t); rand t]
     (ISPECL [`FST(base_change_module (r,adic_completion_ring r j)
                    (adic_completion_ring_map r j) (G:B group,e:A->B->B))`;
              `FST(adic_completion r (G:B group,e:A->B->B) j)`;
              `adic_completion_tensor_map r (G:B group,e:A->B->B) j`]
       GROUP_SUM_HOMOMORPHIC_IMAGE))) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(adic_completion r (G:B group,e:A->B->B) j)) b
     (\z. adic_completion_scalar r (G,e) j
           (\n. ring_coset r (ideal_pow r j n) ((c:num->B->A) n z))
           (adic_completion_map r (G,e) j z))` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`; `n:num`]
         GROUP_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  W(fun (asl,w) ->
    let t = rator(rand w) in
    MP_TAC(ISPECL [rand(rator t); rand t]
     (ISPECL [`FST(adic_completion r (G:B group,e:A->B->B) j)`;
              `quotient_group G (module_ideal_pow r (G:B group,e:A->B->B) j n)`;
              `\x:num->B->bool. x n`]
       GROUP_SUM_HOMOMORPHIC_IMAGE))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring r (j:A->bool)`;
      `(FST(adic_completion r (G:B group,e:A->B->B) j),
        adic_completion_scalar r (G:B group,e:A->B->B) j)`]
      MODULE_SMUL_GEN) THEN
    ASM_SIMP_TAC[MODULE_ADIC_COMPLETION_SCALAR; FST; SND] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism] o check (fun th ->
       can (find_term ((=) `adic_completion_map r (G:B group,e:A->B->B) j`))
           (concl th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FST] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; adic_completion_map; filtered_completion_map; FST] THEN
  ASM_SIMP_TAC[REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
                 ADIC_COMPLETION_SCALAR_COSETS] THEN
  ONCE_ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:B group`;
                 `quotient_group G
                   (module_ideal_pow r (G:B group,e:A->B->B) j n)`;
                 `right_coset G (module_ideal_pow r (G:B group,e:A->B->B) j n)`;
                 `b:B->bool`; `\z. (e:A->B->B) ((c:num->B->A) n z) z`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN
  MODULE_ASM_SIMP_TAC[FINITE_RESTRICT; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Naturality of the canonical map. For r-linear h: M -> P the induced map   *)
(* h^ of completions is also r^-linear for the actions of r^ on M^ and P^,   *)
(* and h^ o t_M = t_P o (r^ (x) h) on r^ (x)_r M, where t_M and t_P are the  *)
(* maps adic_completion_tensor_map: both sides are r^-linear and agree on    *)
(* the tensors 1 (x) x, so BASE_CHANGE_MODULE_HOMOMORPHISM_EQ applies.       *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_HOM_SCALAR = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) j h a x.
        module r M /\ module r P /\ ring_ideal r j /\
        module_homomorphism r (M,P) h /\
        a IN ring_carrier(adic_completion_ring r j) /\
        x IN group_carrier(FST(adic_completion r M j))
        ==> adic_completion_hom r P j h (adic_completion_scalar r M j a x) =
            adic_completion_scalar r P j a (adic_completion_hom r P j h x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `j:A->bool`; `h:B->C`; `p:num->A->bool`; `x:num->B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `p:num->A->bool`]
         ADIC_COMPLETION_RING_ALT) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`;
                 `x:num->B->bool`] ADIC_COMPLETION_ALT) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `(!n. (a:num->A) n IN ring_carrier r) /\
                (!n. (u:num->B) n IN group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
  SUBGOAL_THEN `!n. (h:B->C) ((u:num->B) n) IN group_carrier H` ASSUME_TAC
  THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (e:A->B->B) ((a:num->A) n) ((u:num->B) n) IN group_carrier G`
  ASSUME_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
                 ADIC_COMPLETION_SCALAR_COSETS;
               REWRITE_RULE[FORALL_PAIR_THM; FST]
                 ADIC_COMPLETION_HOM_RIGHT_COSETS]);;

let MODULE_HOMOMORPHISM_ADIC_COMPLETION_HOM_SCALAR = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) j h.
        module r M /\ module r P /\ ring_ideal r j /\
        module_homomorphism r (M,P) h
        ==> module_homomorphism (adic_completion_ring r j)
             ((FST(adic_completion r M j),adic_completion_scalar r M j),
              (FST(adic_completion r P j),adic_completion_scalar r P j))
             (adic_completion_hom r P j h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_homomorphism] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_HOM_SCALAR] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `P:C group#(A->C->C)`;
                 `j:A->bool`; `h:B->C`]
         MODULE_HOMOMORPHISM_ADIC_COMPLETION_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1));;

let ADIC_COMPLETION_TENSOR_MAP_NATURAL = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) j h y.
        module r M /\ module r P /\ ring_ideal r j /\
        module_homomorphism r (M,P) h /\
        y IN group_carrier(FST(base_change_module
                (r,adic_completion_ring r j) (adic_completion_ring_map r j) M))
        ==> adic_completion_hom r P j h (adic_completion_tensor_map r M j y) =
            adic_completion_tensor_map r P j
             (base_change_map (r,adic_completion_ring r j)
                (adic_completion_ring_map r j) (M,P) h y)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `j:A->bool`; `h:B->C`] THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (h:B->C) x IN group_carrier H`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) h`
    THEN REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                     FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`;
                 `j:A->bool`; `h:B->C`]
         MODULE_HOMOMORPHISM_ADIC_COMPLETION_HOM) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         MODULE_HOMOMORPHISM_ADIC_COMPLETION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         ADIC_COMPLETION_TENSOR_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:C group,f:A->C->C)`; `j:A->bool`]
         ADIC_COMPLETION_TENSOR_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`;
                 `j:A->bool`; `h:B->C`]
         MODULE_HOMOMORPHISM_ADIC_COMPLETION_HOM_SCALAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `adic_completion_ring r (j:A->bool)`;
                 `adic_completion_ring_map r (j:A->bool)`;
                 `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
                 `h:B->C`] BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[FST] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o check (fun th ->
      let t = concl th in
      name_of(fst(strip_comb t)) = "module_homomorphism" &&
      can (find_term ((=) `adic_completion_map r (G:B group,e:A->B->B) j`))
          t)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; FST] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `adic_completion_ring r (j:A->bool)`;
    `adic_completion_ring_map r (j:A->bool)`; `G:B group`; `e:A->B->B`;
    `FST(adic_completion r (H:C group,f:A->C->C) j)`;
    `adic_completion_scalar r (H:C group,f:A->C->C) j`;
    `adic_completion_hom r (H:C group,f:A->C->C) j h o
     adic_completion_tensor_map r (G:B group,e:A->B->B) j`;
    `adic_completion_tensor_map r (H:C group,f:A->C->C) j o
     base_change_map (r,adic_completion_ring r j)
      (adic_completion_ring_map r j) ((G,e),(H,f)) (h:B->C)`]
   BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[MODULE_ADIC_COMPLETION_SCALAR] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(FST(adic_completion r (G:B group,e:A->B->B) j),
                 adic_completion_scalar r (G:B group,e:A->B->B) j)` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `base_change_module (r,adic_completion_ring r j)
                 (adic_completion_ring_map r j) (H:C group,f:A->C->C)` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_1; ADIC_COMPLETION_HOM_SCALAR]]);;

(* ------------------------------------------------------------------------- *)
(* For a free module F = r^(k), j^n F is coordinatewise: it is the set of x  *)
(* in F with every x i IN j^n. That set is a submodule containing each a . x *)
(* for a IN j^n, and conversely x is the sum of its coordinates times the    *)
(* standard basis (FREE_MODULE_EXPANSION). This is for the injectivity of    *)
(* t_F (A-M 10.13 for finite free F).                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_IDEAL_POW_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) j n.
        module_ideal_pow r (free_module r k) j n =
        {x:K->A | x IN group_carrier(FST(free_module r k)) /\
                  !i. i IN k ==> x i IN ideal_pow r j n}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_ideal_pow] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`] RING_IDEAL_IDEAL_POW) THEN
  SPEC_TAC(`ideal_pow r j n:A->bool`,`q:A->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [UNDISCH_TAC `module (r:A ring) (free_module r (k:K->bool))` THEN
    REWRITE_TAC[FREE_MODULE; FST] THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
    REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_RING_IDEAL_0; IN_RING_IDEAL_NEG;
                 IN_RING_IDEAL_ADD; IN_RING_IDEAL_LMUL] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:K->A` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FREE_MODULE_EXPANSION) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`]
           FREE_MODULE_BASIS_IN_FREE_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                   `q:A->bool`;
                   `group_carrier(FST(free_module (r:A ring) (k:K->bool)))`]
           SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    UNDISCH_TAC `module (r:A ring) (free_module r (k:K->bool))` THEN
    UNDISCH_TAC `(x:K->A) IN group_carrier(FST(free_module (r:A ring) k))` THEN
    REWRITE_TAC[FREE_MODULE; FST; SND] THEN
    REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
     `\y. y IN module_ideal_product r
             (sum_group k (\i. ring_additive_group r),
              (\a x. RESTRICTION k (\i. ring_mul r a (x i))))
             (q:A->bool)
             (group_carrier(sum_group (k:K->bool)
                (\i. ring_additive_group r)))`
     GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `sum_group (k:K->bool) (\i. ring_additive_group (r:A ring))`;
      `\a (x:K->A). RESTRICTION (k:K->bool) (\i. ring_mul (r:A ring) a (x i))`;
      `q:A->bool`;
      `group_carrier(sum_group (k:K->bool)
                       (\i. ring_additive_group (r:A ring)))`;
      `(x:K->A) i`; `free_module_basis (r:A ring) (k:K->bool) i`]
     MODULE_IDEAL_PRODUCT_INC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The canonical map is an isomorphism for F = r^(k) free with k finite.     *)
(* BASE_CHANGE_FREE_MODULE_BASIS (tensor.ml) makes the isomorphism of        *)
(* ISOMORPHIC_BASE_CHANGE_FREE_MODULE explicit on the basis, so every        *)
(* element of r^ (x) F is ps c for some c in the free r^-module, and its     *)
(* image is the sum of the c i . iota(e_i). If that is zero, its component   *)
(* at n is the coset of (i |-> a i n), for representatives a i of the c i,   *)
(* so every a i n lies in j^n (MODULE_IDEAL_POW_FREE_MODULE) and c = 0. Onto *)
(* is cp09.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_TENSOR_MAP_FREE_MODULE = prove
 (`!(r:A ring) j (k:K->bool).
        ring_ideal r j /\ FINITE k
        ==> module_isomorphism (adic_completion_ring r j)
             (base_change_module (r,adic_completion_ring r j)
                (adic_completion_ring_map r j) (free_module r k),
              (FST(adic_completion r (free_module r k) j),
               adic_completion_scalar r (free_module r k) j))
             (adic_completion_tensor_map r (free_module r k) j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `j:A->bool`] MODULE_ADIC_COMPLETION_SCALAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `j:A->bool`] MODULE_HOMOMORPHISM_ADIC_COMPLETION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `j:A->bool`] MODULE_IDEAL_POW_FILTRATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `j:A->bool`] ADIC_COMPLETION_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o check (fun th ->
      let t = concl th in
      name_of(fst(strip_comb t)) = "module_homomorphism" &&
      can (find_term ((=) `adic_completion_tensor_map r
                             (free_module (r:A ring) (k:K->bool)) j`)) t)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[group_epimorphism] THEN
    MATCH_MP_TAC ADIC_COMPLETION_TENSOR_MAP_SURJECTIVE THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE]] THEN
  ASM_REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `y:((num->A->bool)#(K->A)->A)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `adic_completion_ring (r:A ring) (j:A->bool)`;
                 `adic_completion_ring_map (r:A ring) (j:A->bool)`; `k:K->bool`]
         BASE_CHANGE_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
   `ps:(K->num->A->bool)->((num->A->bool)#(K->A)->A)->bool`
   STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_EPIMORPHISM_GEN] o
    MATCH_MP MODULE_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  SUBGOAL_THEN
   `?c. c IN group_carrier(FST(free_module (adic_completion_ring (r:A ring) j)
                                            (k:K->bool))) /\
        (ps:(K->num->A->bool)->((num->A->bool)#(K->A)->A)->bool) c = y`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> (c:K->num->A->bool) i IN
            ring_carrier(adic_completion_ring (r:A ring) j)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:K->num->A->bool) IN
      group_carrier(FST(free_module (adic_completion_ring (r:A ring) j)
                                    (k:K->bool)))`
    THEN REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module (r:A ring) (k:K->bool)))
        ==> adic_completion_map r (free_module r k) j x IN
            group_carrier(FST(adic_completion r (free_module r k) j))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism] o MATCH_MP
     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o check (fun th ->
      let t = concl th in
      name_of(fst(strip_comb t)) = "module_homomorphism" &&
      can (find_term ((=) `adic_completion_map r
                             (free_module (r:A ring) (k:K->bool)) j`)) t)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_tensor_map (r:A ring) (free_module r k) j y =
    group_sum (FST(adic_completion r (free_module r (k:K->bool)) j)) k
     (\i. adic_completion_scalar r (free_module r k) j
            ((c:K->num->A->bool) i)
            (adic_completion_map r (free_module r k) j
               (free_module_basis r k i)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`adic_completion_ring (r:A ring) (j:A->bool)`; `k:K->bool`;
      `FST(adic_completion r (free_module (r:A ring) (k:K->bool)) j)`;
      `adic_completion_scalar r (free_module (r:A ring) (k:K->bool)) j`;
      `adic_completion_tensor_map r (free_module (r:A ring) (k:K->bool)) j o
       (ps:(K->num->A->bool)->((num->A->bool)#(K->A)->A)->bool)`;
      `c:K->num->A->bool`] MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
    ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `base_change_module (r,adic_completion_ring r j)
                   (adic_completion_ring_map r j)
                   (free_module (r:A ring) (k:K->bool))` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_1; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) (j:A->bool)`;
      `(FST(adic_completion r (free_module (r:A ring) (k:K->bool)) j),
        adic_completion_scalar r (free_module (r:A ring) (k:K->bool)) j)`]
      MODULE_1_SMUL_GEN) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. !i. i IN k
            ==> (!n. (a:K->num->A) i n IN ring_carrier (r:A ring)) /\
                (c:K->num->A->bool) i =
                (\n. ring_coset r (ideal_pow r j n) (a i n))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `(c:K->num->A->bool) i`]
           ADIC_COMPLETION_RING_ALT) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> (\n. ring_coset r (ideal_pow r j n) ((a:K->num->A) i n)) IN
            ring_carrier(adic_completion_ring (r:A ring) j)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `module_ideal_pow r (free_module (r:A ring) (k:K->bool)) j`]
         FILTERED_COMPLETION) THEN
  ASM_REWRITE_TAC[GSYM adic_completion] THEN
  DISCH_THEN(ASSUME_TAC o find (fun th ->
    is_eq(concl th) &&
    name_of(fst(strip_comb(lhs(concl th)))) = "group_id") o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!n. RESTRICTION k (\i. (a:K->num->A) i n) IN
        module_ideal_pow (r:A ring) (free_module r (k:K->bool)) j n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `module_ideal_pow (r:A ring) (free_module r (k:K->bool)) j n subgroup_of
      FST(free_module r k)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
                     `SND(free_module (r:A ring) (k:K->bool))`;
                     `module_ideal_pow r (free_module (r:A ring) (k:K->bool))
                                       j n`] SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION k (\i. (a:K->num->A) i n) IN
      group_carrier(FST(free_module (r:A ring) (k:K->bool)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
                   FINITE_RESTRICT];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP RIGHT_COSET_EQ_SUBGROUP (CONJ
     (ASSUME `module_ideal_pow (r:A ring) (free_module r (k:K->bool)) j n
              subgroup_of FST(free_module r k)`)
     (ASSUME `RESTRICTION k (\i. (a:K->num->A) i n) IN
              group_carrier(FST(free_module (r:A ring) (k:K->bool)))`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `adic_completion_tensor_map (r:A ring) (free_module r k) j y =
      group_id(FST(adic_completion r (free_module r (k:K->bool)) j))` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN
    MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                   `j:A->bool`; `n:num`]
           GROUP_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    W(fun (asl,w) ->
      let t = rator(lhand(lhand w)) in
      MP_TAC(ISPECL [rand(rator t); rand t]
       (ISPECL [`FST(adic_completion r (free_module (r:A ring) (k:K->bool)) j)`;
                `quotient_group (FST(free_module (r:A ring) (k:K->bool)))
                  (module_ideal_pow r (free_module (r:A ring) (k:K->bool))
                                    j n)`;
                `\x:num->(K->A)->bool. x n`]
         GROUP_SUM_HOMOMORPHIC_IMAGE))) THEN
    SUBGOAL_THEN
     `abelian_group(FST(adic_completion r (free_module (r:A ring) (k:K->bool))
                                       j)) /\
      abelian_group(FST(free_module (r:A ring) (k:K->bool)))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
        `FST(adic_completion r (free_module (r:A ring) (k:K->bool)) j)`;
        `SND(adic_completion r (free_module (r:A ring) (k:K->bool)) j)`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
        `SND(free_module (r:A ring) (k:K->bool))`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_REWRITE_TAC[PAIR] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_pow (r:A ring) (free_module r (k:K->bool)) j n
      normal_subgroup_of FST(free_module r k)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; ABELIAN_QUOTIENT_GROUP] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`adic_completion_ring (r:A ring) (j:A->bool)`;
        `(FST(adic_completion r (free_module (r:A ring) (k:K->bool)) j),
          adic_completion_scalar r (free_module (r:A ring) (k:K->bool)) j)`]
        MODULE_SMUL_GEN) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum (quotient_group (FST(free_module (r:A ring) (k:K->bool)))
                  (module_ideal_pow r (free_module r k) j n)) k
       (\i. right_coset (FST(free_module r k))
              (module_ideal_pow r (free_module r k) j n)
              (SND(free_module r k) ((a:K->num->A) i n)
                  (free_module_basis r k i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[adic_completion_map; filtered_completion_map] THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_SCALAR_COSETS;
                   FREE_MODULE_BASIS_IN_FREE_MODULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(free_module (r:A ring) (k:K->bool))`;
      `quotient_group (FST(free_module (r:A ring) (k:K->bool)))
         (module_ideal_pow r (free_module (r:A ring) (k:K->bool)) j n)`;
      `right_coset (FST(free_module (r:A ring) (k:K->bool)))
         (module_ideal_pow r (free_module (r:A ring) (k:K->bool)) j n)`;
      `k:K->bool`;
      `\i. SND(free_module (r:A ring) (k:K->bool)) ((a:K->num->A) i n)
             (free_module_basis r k i)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; FINITE_RESTRICT;
                 ABELIAN_QUOTIENT_GROUP; o_DEF] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN (ASSUME
         `module (r:A ring) (free_module r (k:K->bool))`)) THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`;
                   `RESTRICTION k (\i. (a:K->num->A) i n)`]
           FREE_MODULE_EXPANSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i n. i IN k ==> (a:K->num->A) i n IN ideal_pow r j n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `!n. RESTRICTION k (\i. (a:K->num->A) i n) IN
          module_ideal_pow (r:A ring) (free_module r (k:K->bool)) j n` THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[MODULE_IDEAL_POW_FREE_MODULE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `i:K` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:K->num->A->bool) =
    group_id(FST(free_module (adic_completion_ring (r:A ring) j)
                             (k:K->bool)))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:K->bool` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(c:K->num->A->bool) IN
        group_carrier(FST(free_module (adic_completion_ring (r:A ring) j)
                                      (k:K->bool)))` THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
      REWRITE_TAC[IN] THEN SIMP_TAC[];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `ideal_pow r j n:A->bool`;
                     `(a:K->num->A) i n`; `ring_0 r:A`] RING_COSET_EQ) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_0; RING_SUB_RZERO]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(ps:(K->num->A->bool)->((num->A->bool)#(K->A)->A)->bool)
     (group_id(FST(free_module (adic_completion_ring (r:A ring) j)
                               (k:K->bool)))) = y` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "module_isomorphism")) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A-M 10.13: for r Noetherian and M finitely generated, the canonical map   *)
(* r^ (x)_r M -> M^ is an isomorphism. Take a presentation 0 -> N -> F -> M  *)
(* -> 0 with F finite free and N the kernel (finitely generated, since r is  *)
(* Noetherian). If t_M y = 0, lift y to y' in r^ (x) F (cp11). By naturality *)
(* (cp10), t_F y' lies in the kernel of F^ -> M^, which is the image of N^   *)
(* (10.12). N^ is the image of t_N (cp09) and t_F is injective (cp13), so    *)
(* y' comes from r^ (x) N, and y = 0 since the composite N -> F -> M is 0.   *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_TENSOR_MAP_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) j.
        noetherian_ring r /\ module r M /\ ring_ideal r j /\
        finitely_generated_module r M
        ==> module_isomorphism (adic_completion_ring r j)
             (base_change_module (r,adic_completion_ring r j)
                (adic_completion_ring_map r j) M,
              (FST(adic_completion r M j),adic_completion_scalar r M j))
             (adic_completion_tensor_map r M j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `j:A->bool`]
         ADIC_COMPLETION_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "module_homomorphism")) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[group_epimorphism] THEN
    MATCH_MP_TAC ADIC_COMPLETION_TENSOR_MAP_SURJECTIVE THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `y:((num->A->bool)#B->A)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
         FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool`
   (X_CHOOSE_THEN `g:(B->A)->B` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B->bool`] MODULE_FREE_MODULE) THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `N = group_kernel (FST(free_module (r:A ring) (s:B->bool)),
                      FST(M:B group#(A->B->B))) (g:(B->A)->B)` THEN
  SUBGOAL_THEN `submodule r (free_module (r:A ring) (s:B->bool)) N`
  ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
                   `SND(free_module (r:A ring) (s:B->bool))`;
                   `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
                   `g:(B->A)->B`] SUBMODULE_GROUP_KERNEL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `N subgroup_of FST(free_module (r:A ring) (s:B->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
                   `SND(free_module (r:A ring) (s:B->bool))`;
                   `N:(B->A)->bool`] SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = (subgroup_generated (FST(free_module (r:A ring) (s:B->bool))) N,
         SND(free_module r s))` THEN
  SUBGOAL_THEN
   `module r (P:(B->A)group#(A->(B->A)->(B->A))) /\
    finitely_generated_module r P /\
    group_carrier(FST P) = N /\
    module_monomorphism r (P,free_module r s) (\x. x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
                   `SND(free_module (r:A ring) (s:B->bool))`;
                   `N:(B->A)->bool`]
           FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED) THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
                   `SND(free_module (r:A ring) (s:B->bool))`;
                   `N:(B->A)->bool`] MODULE_SUBMODULE) THEN
    REWRITE_TAC[PAIR; FST;
                ASSUME `module r (free_module (r:A ring) (s:B->bool))`;
                ASSUME `submodule r (free_module (r:A ring) (s:B->bool)) N`;
                ASSUME `N subgroup_of FST(free_module (r:A ring) (s:B->bool))`;
                CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                MODULE_MONOMORPHISM_SUBMODULE_INCLUSION] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; ASSUME
      `N subgroup_of FST(free_module (r:A ring) (s:B->bool))`] THEN
    MATCH_MP_TAC FINITELY_GENERATED_MODULE_SUBMODULE THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`;
                 `P:(B->A)group#(A->(B->A)->(B->A))`;
                 `free_module (r:A ring) (s:B->bool)`; `M:B group#(A->B->B)`;
                 `\x:B->A. x`; `g:(B->A)->B`]
         ADIC_COMPLETION_SHORT_EXACT_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE;
                 SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_EXACTNESS_GEN] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_MONOMORPHISM_GEN];
      ASM_REWRITE_TAC[group_image; IMAGE_ID]];
    REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_EXACTNESS_GEN] THEN
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r (P,free_module r s) (\x:B->A. x)`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_MONOMORPHISM_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `s:B->bool`]
         ADIC_COMPLETION_TENSOR_MAP_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
   (STRIP_ASSUME_TAC o REWRITE_RULE[group_monomorphism] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM)) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:(B->A)group#(A->(B->A)->(B->A))`;
                 `j:A->bool`] ADIC_COMPLETION_TENSOR_MAP_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `adic_completion_ring r (j:A->bool)`;
                 `adic_completion_ring_map r (j:A->bool)`;
                 `free_module (r:A ring) (s:B->bool)`; `M:B group#(A->B->B)`;
                 `g:(B->A)->B`] BASE_CHANGE_MAP_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?y'. y' IN group_carrier(FST(base_change_module
                (r,adic_completion_ring r j) (adic_completion_ring_map r j)
                (free_module (r:A ring) (s:B->bool)))) /\
         base_change_map (r,adic_completion_ring r j)
           (adic_completion_ring_map r j) (free_module r s,M) g y' =
         (y:((num->A->bool)#B->A)->bool)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (s:B->bool)`;
                 `M:B group#(A->B->B)`; `j:A->bool`; `g:(B->A)->B`;
                 `y':((num->A->bool)#(B->A)->A)->bool`]
         ADIC_COMPLETION_TENSOR_MAP_NATURAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `adic_completion_tensor_map r (free_module r s) j y' IN
    group_carrier(FST(adic_completion r (free_module (r:A ring) (s:B->bool))
                                      j))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism] o check (fun th ->
        name_of(fst(strip_comb(concl th))) = "group_homomorphism" &&
        can (find_term ((=) `adic_completion_tensor_map r
                (free_module (r:A ring) (s:B->bool)) j`)) (concl th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w. w IN group_carrier(FST(adic_completion r
                (P:(B->A)group#(A->(B->A)->(B->A))) j)) /\
        adic_completion_hom r (free_module r s) j (\x:B->A. x) w =
        adic_completion_tensor_map r (free_module (r:A ring) (s:B->bool)) j
          y'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_image
       (FST(adic_completion r (P:(B->A)group#(A->(B->A)->(B->A))) j),
        FST(adic_completion r (free_module (r:A ring) (s:B->bool)) j))
       (adic_completion_hom r (free_module r s) j (\x:B->A. x)) =
      group_kernel
       (FST(adic_completion r (free_module (r:A ring) (s:B->bool)) j),
        FST(adic_completion r (M:B group#(A->B->B)) j))
       (adic_completion_hom r M j g)` THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `adic_completion_tensor_map r (free_module (r:A ring) (s:B->bool)) j
        y'`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?v. v IN group_carrier(FST(base_change_module
                (r,adic_completion_ring r j) (adic_completion_ring_map r j)
                (P:(B->A)group#(A->(B->A)->(B->A))))) /\
        adic_completion_tensor_map r P j v = w`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:(B->A)group#(A->(B->A)->(B->A))`;
                 `free_module (r:A ring) (s:B->bool)`; `j:A->bool`;
                 `\x:B->A. x`; `v:((num->A->bool)#(B->A)->A)->bool`]
         ADIC_COMPLETION_TENSOR_MAP_NATURAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `adic_completion_ring r (j:A->bool)`;
                 `adic_completion_ring_map r (j:A->bool)`;
                 `FST(P:(B->A)group#(A->(B->A)->(B->A)))`;
                 `SND(P:(B->A)group#(A->(B->A)->(B->A)))`;
                 `FST(free_module (r:A ring) (s:B->bool))`;
                 `SND(free_module (r:A ring) (s:B->bool))`;
                 `\x:B->A. x`] BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `v:((num->A->bool)#(B->A)->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `y' = base_change_map (r,adic_completion_ring r j)
           (adic_completion_ring_map r j)
           (P,free_module (r:A ring) (s:B->bool)) (\x:B->A. x)
           (v:((num->A->bool)#(B->A)->A)->bool)`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `y:((num->A->bool)#B->A)->bool`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `adic_completion_ring r (j:A->bool)`;
                 `adic_completion_ring_map r (j:A->bool)`;
                 `P:(B->A)group#(A->(B->A)->(B->A))`;
                 `free_module (r:A ring) (s:B->bool)`; `M:B group#(A->B->B)`;
                 `\x:B->A. x`; `g:(B->A)->B`]
         BASE_CHANGE_MAP_COMPOSE_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(ASSUME
     `group_kernel (FST(free_module (r:A ring) (s:B->bool)),
                    FST(M:B group#(A->B->B))) (g:(B->A)->B) = N`)] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ISOMORPHIC_ADIC_COMPLETION_BASE_CHANGE = prove
 (`!r (M:B group#(A->B->B)) j.
        noetherian_ring r /\ module r M /\ ring_ideal r j /\
        finitely_generated_module r M
        ==> isomorphic_module (adic_completion_ring r j)
             (base_change_module (r,adic_completion_ring r j)
                (adic_completion_ring_map r j) M,
              (FST(adic_completion r M j),adic_completion_scalar r M j))`,
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  MESON_TAC[ADIC_COMPLETION_TENSOR_MAP_ISOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* A-M 10.14: for r Noetherian, r^ is a flat r-algebra. For a monomorphism   *)
(* u: M -> N of finitely generated modules, r^ (x) u is injective, because   *)
(* t_N o (r^ (x) u) = u^ o t_M by naturality (cp10), u^ is injective by      *)
(* 10.12 and t_M is injective by 10.13 (cp14). FLAT_MODULE_INCLUSION reduces *)
(* flatness to the inclusions a -> r of ideals, which are finitely generated *)
(* since r is Noetherian, after swapping the tensor factors                  *)
(* (MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP).                             *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_MAP_ADIC_COMPLETION_MONOMORPHISM = prove
 (`!r j (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        noetherian_ring r /\ ring_ideal r j /\ module r M /\ module r N /\
        finitely_generated_module r M /\ finitely_generated_module r N /\
        module_monomorphism r (M,N) u
        ==> module_monomorphism (adic_completion_ring r j)
             (base_change_module (r,adic_completion_ring r j)
                (adic_completion_ring_map r j) M,
              base_change_module (r,adic_completion_ring r j)
                (adic_completion_ring_map r j) N)
             (base_change_map (r,adic_completion_ring r j)
                (adic_completion_ring_map r j) (M,N) u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `j:A->bool`; `G:B group`; `e:A->B->B`; `H:C group`;
    `f:A->C->C`; `u:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN]) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `adic_completion_ring r (j:A->bool)`;
                 `adic_completion_ring_map r (j:A->bool)`;
                 `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
                 `u:B->C`] BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  MAP_EVERY X_GEN_TAC
   [`z:((num->A->bool)#B->A)->bool`; `z':((num->A->bool)#B->A)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
         ADIC_COMPLETION_TENSOR_MAP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
   (STRIP_ASSUME_TAC o REWRITE_RULE[group_monomorphism] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `(G:B group,e:A->B->B)`;
                 `(H:C group,f:A->C->C)`; `u:B->C`]
         ADIC_COMPLETION_HOM_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [group_homomorphism] o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "group_homomorphism" &&
      can (find_term ((=) `adic_completion_tensor_map r
              (G:B group,e:A->B->B) j`)) (concl th))) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`;
                 `j:A->bool`; `u:B->C`] ADIC_COMPLETION_TENSOR_MAP_NATURAL) THEN
  ASM_SIMP_TAC[]);;

let FLAT_ADIC_COMPLETION_RING = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j
        ==> flat_algebra (r,adic_completion_ring r j)
                         (adic_completion_ring_map r j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  ASM_SIMP_TAC[flat_algebra; FLAT_MODULE_INCLUSION] THEN
  X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN]) THEN
  SUBGOAL_THEN
   `finitely_generated_module r
     (subgroup_generated (ring_additive_group r) q,ring_mul (r:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_additive_group (r:A ring)`;
                   `ring_mul (r:A ring)`; `q:A->bool`]
           FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                SUBMODULE_RING_MODULE] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FINITELY_GENERATED_MODULE_SUBMODULE THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE;
                    SUBMODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated (ring_additive_group r) q,ring_mul (r:A ring))`;
    `ring_module (r:A ring)`;
    `algebra_module (r,adic_completion_ring r j)
                    (adic_completion_ring_map r (j:A->bool))`;
    `\x:A. x`] MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `j:A->bool`;
    `(subgroup_generated (ring_additive_group r) q,ring_mul (r:A ring))`;
    `ring_module (r:A ring)`; `\x:A. x`]
   BASE_CHANGE_MAP_ADIC_COMPLETION_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN; base_change_map; BASE_CHANGE_MODULE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module (r,adic_completion_ring r j)
                    (adic_completion_ring_map r (j:A->bool))`;
    `(subgroup_generated (ring_additive_group r) q,ring_mul (r:A ring))`;
    `algebra_module (r,adic_completion_ring r j)
                    (adic_completion_ring_map r (j:A->bool))`;
    `ring_module (r:A ring)`; `\c:num->A->bool. c`; `\x:A. x`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_ID]);;

(* ------------------------------------------------------------------------- *)
(* The completion of a Noetherian ring r for an ideal j and the ideal r^ j   *)
(* generated in it by the image of j (A-M 10.15 and 10.16, Matsumura section *)
(* 8). The components x n are ring homomorphisms r^ -> r/j^n, and their      *)
(* kernels are the powers of r^ j (IDEAL_POW_ADIC_COMPLETION_RING, A-M 10.15 *)
(* (ii)); in particular the completion of j, the kernel of r^ -> r/j, is r^  *)
(* j (ADIC_COMPLETION_RING_IDEAL, 10.15 (i)). The proof writes an element of *)
(* the kernel as a convergent combination of generators of j^n. Hence r^ is  *)
(* complete for r^ j, which lies in its Jacobson radical (10.15 (iv)), and   *)
(* for a maximal ideal m, r^ is a local ring with maximal ideal r^ m,        *)
(* complete for it (10.16, there for r local). Elements are handled level by *)
(* level: their components are compatible cosets                             *)
(* (ADIC_COMPLETION_RING_COMPONENT_MONO), evaluation and products are        *)
(* computed at each level (ADIC_COMPLETION_RING_POLY_EVAL_COMPONENT,         *)
(* ADIC_COMPLETION_RING_MUL_COMPONENT), an element is zero when all its      *)
(* components are (ADIC_COMPLETION_RING_EQ_0) and a unit when they are units *)
(* (ADIC_COMPLETION_RING_UNIT), so 1 + a s is a unit for a in j and s in r^  *)
(* (ADIC_COMPLETION_RING_UNIT_ADD_IDEAL). For a nonzero t in a domain, an    *)
(* element vanishing at level n is t^n times an element                      *)
(* (ADIC_COMPLETION_RING_PRINCIPAL_KERNEL), and the image of a nonunit t is  *)
(* a nonzero nonunit (ADIC_COMPLETION_RING_MAP_GENERATOR_NONZERO_NONUNIT).   *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_RING_COMPONENTS = prove
 (`!r (j:A->bool) x.
        ring_ideal r j /\ x IN ring_carrier(adic_completion_ring r j)
        ==> (!n. ?a. a IN ring_carrier r /\
                     x n = ring_coset r (ideal_pow r j n) a) /\
            (!m n. m <= n ==> x n SUBSET x m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `x IN ring_carrier(adic_completion_ring r (j:A->bool))` THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_RING; IN_ELIM_THM; QUOTIENT_RING_CARRIER;
               RING_IDEAL_IDEAL_POW] THEN
  DISCH_TAC THEN MATCH_MP_TAC(REWRITE_RULE[]
   (ISPEC `\m n. (x:num->A->bool) n SUBSET x m` TRANSITIVE_STEPWISE_LE)) THEN
  ASM_SIMP_TAC[SUBSET_REFL] THEN SET_TAC[]);;

let RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT = prove
 (`!r (j:A->bool) n.
        ring_homomorphism(adic_completion_ring r j,
                          quotient_ring r (ideal_pow r j n)) (\x. x n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adic_completion_ring] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
  MP_TAC(ISPECL [`\n. quotient_ring r (ideal_pow r (j:A->bool) n)`;
                 `(:num)`; `n:num`] RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  REWRITE_TAC[IN_UNIV]);;

let ADIC_COMPLETION_RING_COMPONENT_MONO = prove
 (`!r (j:A->bool) x m n a.
        ring_ideal r j /\ x IN ring_carrier(adic_completion_ring r j) /\
        m <= n /\ a IN ring_carrier r /\
        x n = ring_coset r (ideal_pow r j n) a
        ==> x m = ring_coset r (ideal_pow r j m) a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:num->A->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `m:num`)
                             (MP_TAC o SPECL [`m:num`; `n:num`])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:A) IN ring_coset r (ideal_pow r j m) b` MP_TAC THENL
   [SUBGOAL_THEN `(a:A) IN ring_coset r (ideal_pow r j n) a` MP_TAC THENL
     [MATCH_MP_TAC IN_RING_COSET_SELF THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ASM SET_TAC[]];
    ASM_SIMP_TAC[IN_RING_COSET; RING_IDEAL_IDEAL_POW]]);;

let ADIC_COMPLETION_RING_POLY_EVAL_COMPONENT = prove
 (`!r (j:A->bool) p x n.
        p IN ring_carrier(poly_ring (adic_completion_ring r j) (:1)) /\
        x IN ring_carrier(adic_completion_ring r j)
        ==> poly_eval (adic_completion_ring r j) p x n =
            poly_eval (quotient_ring r (ideal_pow r j n))
                      ((\y. y n) o p) (x n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`adic_completion_ring r (j:A->bool)`;
                 `quotient_ring r (ideal_pow r (j:A->bool) n)`;
                 `x:num->A->bool`; `\y:num->A->bool. y n`;
                 `p:(1->num)->num->A->bool`] POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT]);;

let ADIC_COMPLETION_RING_EQ_0 = prove
 (`!r (j:A->bool) x.
        ring_ideal r j
        ==> (x = ring_0(adic_completion_ring r j) <=>
             !n. x n = ideal_pow r j n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN
  GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN
  SIMP_TAC[RING_COSET_0; RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]);;

let ADIC_COMPLETION_RING_MUL_COMPONENT = prove
 (`!r (j:A->bool) x y n a b.
        x IN ring_carrier(adic_completion_ring r j) /\
        y IN ring_carrier(adic_completion_ring r j) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x n = ring_coset r (ideal_pow r j n) a /\
        y n = ring_coset r (ideal_pow r j n) b
        ==> ring_mul (adic_completion_ring r j) x y n =
            ring_coset r (ideal_pow r j n) (ring_mul r a b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  REWRITE_TAC[ring_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:num->A->bool`; `y:num->A->bool`] o
    last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) n`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW; ring_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let ADIC_COMPLETION_RING_UNIT = prove
 (`!r (j:A->bool) x.
        ring_ideal r j /\ x IN ring_carrier(adic_completion_ring r j) /\
        (!n. ring_unit (quotient_ring r (ideal_pow r j n)) (x n))
        ==> ring_unit (adic_completion_ring r j) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:num->A->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` (LABEL_TAC "a")) THEN
  SUBGOAL_THEN
   `!n. ?c. c IN ring_carrier r /\
            ring_mul (quotient_ring r (ideal_pow r j n))
              (ring_coset r (ideal_pow r j n) ((a:num->A) n))
              (ring_coset r (ideal_pow r j n) c) =
            ring_1 (quotient_ring r (ideal_pow r (j:A->bool) n))`
  MP_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "ring_unit"
                               with Failure _ -> false)) (concl th))) THEN
    USE_THEN "a" (fun th -> REWRITE_TAC[CONJUNCT2(SPEC `n:num` th)]) THEN
    REWRITE_TAC[ring_unit] THEN
    SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (LABEL_TAC "c")) THEN
  SUBGOAL_THEN
   `!n. ring_coset r (ideal_pow r j n) ((a:num->A) (SUC n)) =
        ring_coset r (ideal_pow r (j:A->bool) n) (a n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `n:num`) THEN
    USE_THEN "a" (MP_TAC o SPEC `SUC n`) THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(x:num->A->bool) n`)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ADIC_COMPLETION_RING_COMPONENT_MONO THEN
    EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_coset r (ideal_pow r j n) ((c:num->A) (SUC n)) =
        ring_coset r (ideal_pow r (j:A->bool) n) (c n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    USE_THEN "a" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    USE_THEN "a" (STRIP_ASSUME_TAC o SPEC `SUC n`) THEN
    USE_THEN "c" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    USE_THEN "c" (STRIP_ASSUME_TAC o SPEC `SUC n`) THEN
    TRANS_TAC EQ_TRANS
     `ring_inv (quotient_ring r (ideal_pow r j n))
        (ring_coset r (ideal_pow r (j:A->bool) n) ((a:num->A) n))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
      (CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
      (CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
      SUBGOAL_THEN
       `ring_coset r (ideal_pow r j n) ((a:num->A) n) =
        ring_coset r (ideal_pow r (j:A->bool) n) (a (SUC n))`
      SUBST1_TAC THENL
       [FIRST_ASSUM(fun th -> ACCEPT_TAC(SYM(SPEC `n:num` th))); ALL_TAC] THEN
      SUBGOAL_THEN
         `ring_sub r (ring_mul r ((a:num->A) (SUC n)) ((c:num->A) (SUC n)))
            (ring_1 r) IN ideal_pow r (j:A->bool) (SUC n)`
        MP_TAC THENL
         [USE_THEN "c" (MP_TAC o CONJUNCT2 o SPEC `SUC n`) THEN
          SIMP_TAC[QUOTIENT_RING_MUL; QUOTIENT_RING_1; RING_IDEAL_IDEAL_POW;
                   ASSUME `(a:num->A) (SUC n) IN ring_carrier r`;
                   ASSUME `(c:num->A) (SUC n) IN ring_carrier r`] THEN
          MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) (SUC n)`;
                         `ring_mul r ((a:num->A) (SUC n)) ((c:num->A) (SUC n))`;
                         `ring_1 r:A`] RING_COSET_EQ) THEN
          REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; RING_1] THEN
          SIMP_TAC[RING_MUL; ASSUME `(a:num->A) (SUC n) IN ring_carrier r`;
                   ASSUME `(c:num->A) (SUC n) IN ring_carrier r`];
          ALL_TAC] THEN
        DISCH_TAC THEN
        SIMP_TAC[QUOTIENT_RING_MUL; QUOTIENT_RING_1; RING_IDEAL_IDEAL_POW;
                 ASSUME `(a:num->A) (SUC n) IN ring_carrier r`;
                 ASSUME `(c:num->A) (SUC n) IN ring_carrier r`] THEN
        MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) n`;
                       `ring_mul r ((a:num->A) (SUC n)) ((c:num->A) (SUC n))`;
                       `ring_1 r:A`] RING_COSET_EQ) THEN
        SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; RING_1;
                 ASSUME `(a:num->A) (SUC n) IN ring_carrier r`;
                 ASSUME `(c:num->A) (SUC n) IN ring_carrier r`] THEN
        DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`] IDEAL_POW_SUC_SUBSET)
          THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      MATCH_MP_TAC RING_RINV_UNIQUE THEN
      SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `(a:num->A) n` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `(c:num->A) n` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. ring_coset r (ideal_pow r j n) ((c:num->A) n)) IN
    ring_carrier(adic_completion_ring r (j:A->bool))`
  ASSUME_TAC THENL
   [SIMP_TAC[ADIC_COMPLETION_RING; ASSUME `ring_ideal r (j:A->bool)`;
             IN_ELIM_THM] THEN
    X_GEN_TAC `n:num` THEN CONJ_TAC THENL
     [SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
      EXISTS_TAC `(c:num->A) n` THEN USE_THEN "c" (MP_TAC o SPEC `n:num`) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_coset r (ideal_pow r j n) ((c:num->A) (SUC n))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_COSET_MONO THEN ASM_SIMP_TAC[IDEAL_POW_SUC_SUBSET];
      ASM_REWRITE_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `\n. ring_coset r (ideal_pow r j n) ((c:num->A) n)` THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  USE_THEN "a" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  USE_THEN "c" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:num->A->bool`;
                 `\n. ring_coset r (ideal_pow r j n) ((c:num->A) n)`;
                 `n:num`; `(a:num->A) n`; `(c:num->A) n`]
    ADIC_COMPLETION_RING_MUL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN
  UNDISCH_TAC
   `ring_mul (quotient_ring r (ideal_pow r j n))
      (ring_coset r (ideal_pow r j n) ((a:num->A) n))
      (ring_coset r (ideal_pow r j n) ((c:num->A) n)) =
    ring_1 (quotient_ring r (ideal_pow r (j:A->bool) n))` THEN
  SIMP_TAC[QUOTIENT_RING_MUL; QUOTIENT_RING_1; RING_IDEAL_IDEAL_POW;
           ASSUME `(a:num->A) n IN ring_carrier r`;
           ASSUME `(c:num->A) n IN ring_carrier r`]);;

let ADIC_COMPLETION_RING_UNIT_ADD_IDEAL = prove
 (`!r (j:A->bool) a s.
        ring_ideal r j /\ a IN j /\ s IN ring_carrier(adic_completion_ring r j)
        ==> ring_unit (adic_completion_ring r j)
             (ring_add (adic_completion_ring r j)
               (ring_1 (adic_completion_ring r j))
               (ring_mul (adic_completion_ring r j)
                 (adic_completion_ring_map r j a) s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r j (a:A) IN
    ring_carrier(adic_completion_ring r j)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC ADIC_COMPLETION_RING_UNIT THEN
  ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  REWRITE_TAC[ring_homomorphism] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_1; RING_MUL] THEN
  MATCH_MP_TAC(CONJUNCT1 RING_UNIT_NILPOTENT_CLAUSES_1) THEN
  REWRITE_TAC[ring_nilpotent] THEN
  SUBGOAL_THEN
   `(s:num->A->bool) n IN ring_carrier(quotient_ring r (ideal_pow r j n)) /\
    adic_completion_ring_map r j (a:A) n =
    ring_coset r (ideal_pow r j n) a`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(s:num->A->bool) IN ring_carrier(adic_completion_ring r j)`
       THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_RING; IN_ELIM_THM];
      REWRITE_TAC[adic_completion_ring_map]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_coset r (ideal_pow r j n) (a:A) IN
    ring_carrier(quotient_ring r (ideal_pow r j n))`
  ASSUME_TAC THENL
   [SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `SUC n` THEN
  ASM_SIMP_TAC[RING_MUL_POW; NOT_SUC] THEN
  SUBGOAL_THEN
   `ring_pow (quotient_ring r (ideal_pow r j n))
      (ring_coset r (ideal_pow r j n) (a:A)) (SUC n) =
    ring_0 (quotient_ring r (ideal_pow r (j:A->bool) n))`
  SUBST1_TAC THENL
   [SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_POW] THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (ideal_pow r (j:A->bool) n)`;
                   `ring_coset r (ideal_pow r (j:A->bool) n)`]
      RING_HOMOMORPHISM_POW) THEN
    SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:A`; `SUC n`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW; RING_POW] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`; `SUC n`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; LE; LE_REFL] THEN
    MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> s SUBSET t ==> x IN t`) THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]]);;

let ADIC_COMPLETION_RING_PRINCIPAL_KERNEL = prove
 (`!(r:A ring) t x n.
        integral_domain r /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\
        x IN ring_carrier(adic_completion_ring r (ideal_generated r {t})) /\
        x n = ideal_pow r (ideal_generated r {t}) n
        ==> ?y. y IN ring_carrier(adic_completion_ring r (ideal_generated r
          {t})) /\
                x = ring_mul (adic_completion_ring r (ideal_generated r {t}))
                      (adic_completion_ring_map r (ideal_generated r {t})
                        (ring_pow r t n)) y`,
  REPEAT GEN_TAC THEN ABBREV_TAC `j = ideal_generated r {t:A}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m y:A. y IN ring_carrier r
            ==> (y IN ideal_pow r j m <=> ring_divides r (ring_pow r t m) y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "j" THEN
    ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ?b. b IN ring_carrier r /\
            (x:num->A->bool) (m + n) =
            ring_coset r (ideal_pow r j (m + n)) (ring_mul r (ring_pow r t n)
              b)`
  MP_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:num->A->bool`]
      ADIC_COMPLETION_RING_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o SPEC `m + n:num` o
      CONJUNCT1) THEN
    SUBGOAL_THEN `ring_divides r (ring_pow r t n) (a:A)` MP_TAC THENL
     [SUBGOAL_THEN `(x:num->A->bool) n = ring_coset r (ideal_pow r j n) a`
      MP_TAC THENL
       [MATCH_MP_TAC ADIC_COMPLETION_RING_COMPONENT_MONO THEN
        EXISTS_TAC `m + n:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `a:A`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->A` (LABEL_TAC "b")) THEN
  SUBGOAL_THEN
   `!m. ring_coset r (ideal_pow r j m) ((b:num->A) (SUC m)) =
        ring_coset r (ideal_pow r (j:A->bool) m) (b m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    USE_THEN "b" (STRIP_ASSUME_TAC o SPEC `m:num`) THEN
    USE_THEN "b" (STRIP_ASSUME_TAC o SPEC `SUC m`) THEN
    SUBGOAL_THEN
     `ring_coset r (ideal_pow r j (m + n))
        (ring_mul r (ring_pow r t n) ((b:num->A) (SUC m))) =
      ring_coset r (ideal_pow r (j:A->bool) (m + n))
        (ring_mul r (ring_pow r t n) (b m))`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `(x:num->A->bool) (m + n)`)) THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC ADIC_COMPLETION_RING_COMPONENT_MONO THEN
      EXISTS_TAC `SUC m + n` THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) (m + n)`;
                   `ring_mul r (ring_pow r t n) ((b:num->A) (SUC m))`;
                   `ring_mul r (ring_pow r t n) ((b:num->A) m)`]
      RING_COSET_EQ) THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) m`;
                   `(b:num->A) (SUC m)`; `(b:num->A) m`] RING_COSET_EQ) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; RING_POW] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW] THEN
    ASM_SIMP_TAC[GSYM RING_SUB_LDISTRIB; RING_POW] THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_POW; RING_SUB] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_pow r t n)
        (ring_sub r ((b:num->A) (SUC m)) (b m)) IN ring_carrier r`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_POW_ADD; INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_POW;
      RING_SUB;
                 INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m. ring_coset r (ideal_pow r j m) ((b:num->A) m)) IN
    ring_carrier(adic_completion_ring r (j:A->bool))`
  ASSUME_TAC THENL
   [SIMP_TAC[ADIC_COMPLETION_RING; ASSUME `ring_ideal r (j:A->bool)`;
             IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN CONJ_TAC THENL
     [SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
      EXISTS_TAC `(b:num->A) m` THEN USE_THEN "b" (MP_TAC o SPEC `m:num`) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_coset r (ideal_pow r j m) ((b:num->A) (SUC m))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_COSET_MONO THEN ASM_SIMP_TAC[IDEAL_POW_SUC_SUBSET];
      ASM_REWRITE_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  EXISTS_TAC `\m. ring_coset r (ideal_pow r j m) ((b:num->A) m)` THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
  USE_THEN "b" (STRIP_ASSUME_TAC o SPEC `m:num`) THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r j (ring_pow r t n) IN
    ring_carrier(adic_completion_ring r (j:A->bool)) /\
    adic_completion_ring_map r j (ring_pow r t n) m =
    ring_coset r (ideal_pow r j m) (ring_pow r (t:A) n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[adic_completion_ring_map]] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`;
                 `adic_completion_ring_map r j (ring_pow r t n):num->A->bool`;
                 `\m. ring_coset r (ideal_pow r j m) ((b:num->A) m)`;
                 `m:num`; `ring_pow r t n:A`; `(b:num->A) m`]
    ADIC_COMPLETION_RING_MUL_COMPONENT) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ADIC_COMPLETION_RING_COMPONENT_MONO THEN
  EXISTS_TAC `m + n:num` THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN ARITH_TAC);;

let ADIC_COMPLETION_RING_MAP_GENERATOR_NONZERO_NONUNIT = prove
 (`!(r:A ring) t.
        integral_domain r /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\
        ~ring_unit r t
        ==> ~(adic_completion_ring_map r (ideal_generated r {t}) t =
              ring_0 (adic_completion_ring r (ideal_generated r {t}))) /\
            ~ring_unit (adic_completion_ring r (ideal_generated r {t}))
                       (adic_completion_ring_map r (ideal_generated r {t}) t)`,
  REPEAT STRIP_TAC THENL
   [UNDISCH_TAC
     `adic_completion_ring_map r (ideal_generated r {t}) t =
      ring_0 (adic_completion_ring r (ideal_generated r {t:A}))` THEN
    SIMP_TAC[ADIC_COMPLETION_RING_EQ_0; RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPEC `2`) THEN REWRITE_TAC[adic_completion_ring_map]
      THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW] THEN
    ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW] THEN
    ASM_SIMP_TAC[RING_POW_2] THEN DISCH_TAC THEN
    UNDISCH_TAC `~ring_unit r (t:A)` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:A`; `t:A`; `ring_1 r:A`]
      INTEGRAL_DOMAIN_DIVIDES_LMUL2) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_DIVIDES_ONE];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_unit (adic_completion_ring r (ideal_generated r {t:A}))
      (adic_completion_ring_map r (ideal_generated r {t}) t)` THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {t:A}`; `y:num->A->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o SPEC `1` o CONJUNCT1) THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r (ideal_generated r {t}) (t:A) IN
    ring_carrier(adic_completion_ring r (ideal_generated r {t}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {t:A}`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {t:A}`;
                 `adic_completion_ring_map r (ideal_generated r {t}) (t:A)`;
                 `y:num->A->bool`; `1`; `t:A`; `b:A`]
    ADIC_COMPLETION_RING_MUL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[adic_completion_ring_map] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_RING; RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW; RING_MUL; RING_1] THEN
  ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW;
               RING_POW_1; RING_SUB; RING_MUL; RING_1] THEN
  DISCH_TAC THEN UNDISCH_TAC `~ring_unit r (t:A)` THEN
  REWRITE_TAC[GSYM RING_DIVIDES_ONE] THEN
  SUBGOAL_THEN
   `ring_1 r:A = ring_add r (ring_sub r (ring_1 r) (ring_mul r t b))
                           (ring_mul r t b)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(t:A) IN ring_carrier r` THEN
    UNDISCH_TAC `(b:A) IN ring_carrier r` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[RING_DIVIDES_REFL]]);;

let RING_IDEAL_ADIC_COMPLETION_KERNEL = prove
 (`!r (j:A->bool) n.
        ring_ideal r j
        ==> ring_ideal (adic_completion_ring r j)
             {x | x IN ring_carrier(adic_completion_ring r j) /\
                  x n = ideal_pow r j n}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_RING_KERNEL) THEN
  ASM_SIMP_TAC[ring_kernel; QUOTIENT_RING_0; RING_IDEAL_IDEAL_POW]);;

let ADIC_COMPLETION_IDEAL_SUBSET_KERNEL = prove
 (`!r (j:A->bool).
        ring_ideal r j
        ==> ideal_generated (adic_completion_ring r j)
             (IMAGE (adic_completion_ring_map r j) j) SUBSET
            {x | x IN ring_carrier(adic_completion_ring r j) /\
                 x 1 = ideal_pow r j 1}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[RING_IDEAL_ADIC_COMPLETION_KERNEL] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE];
    ASM_SIMP_TAC[adic_completion_ring_map; IDEAL_POW_1; RING_COSET_EQ_IDEAL]]);;

let ADIC_COMPLETION_IDEAL_POW_SUBSET = prove
 (`!r (j:A->bool) n.
        ring_ideal r j
        ==> ideal_pow (adic_completion_ring r j)
             (ideal_generated (adic_completion_ring r j)
               (IMAGE (adic_completion_ring_map r j) j)) n SUBSET
            {x | x IN ring_carrier(adic_completion_ring r j) /\
                 x n = ideal_pow r j n}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[IDEAL_POW_0; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:num->A->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:num->A->bool`]
      ADIC_COMPLETION_RING_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o SPEC `0` o CONJUNCT1) THEN
    ASM_SIMP_TAC[IDEAL_POW_0; RING_COSET_CARRIER];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [IDEAL_POW_SUC] THEN
  MATCH_MP_TAC IDEAL_PROD_MINIMAL THEN
  ASM_SIMP_TAC[RING_IDEAL_ADIC_COMPLETION_KERNEL] THEN
  MAP_EVERY X_GEN_TAC [`a:num->A->bool`; `b:num->A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN ring_carrier(adic_completion_ring r j) /\ a 1 = ideal_pow r j 1 /\
    b IN ring_carrier(adic_completion_ring r j) /\
    b n = ideal_pow r (j:A->bool) n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
      ADIC_COMPLETION_IDEAL_SUBSET_KERNEL) THEN
    UNDISCH_TAC
     `ideal_pow (adic_completion_ring r j)
       (ideal_generated (adic_completion_ring r j)
         (IMAGE (adic_completion_ring_map r j) j)) n SUBSET
      {x | x IN ring_carrier(adic_completion_ring r (j:A->bool)) /\
           x n = ideal_pow r j n}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `SUC n`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  DISCH_THEN(MP_TAC o SPECL [`a:num->A->bool`; `b:num->A->bool`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `a:num->A->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `b:num->A->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `beta:A` STRIP_ASSUME_TAC o
    SPEC `SUC n`) (MP_TAC o SPECL [`n:num`; `SUC n`])) THEN
  REWRITE_TAC[ARITH_RULE `n <= SUC n`] THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `alpha:A` STRIP_ASSUME_TAC o
    SPEC `SUC n`) (MP_TAC o SPECL [`1`; `SUC n`])) THEN
  REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(alpha:A) IN j /\ (beta:A) IN ideal_pow r j n`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_COSET_SELF; RING_IDEAL_IDEAL_POW; SUBSET;
                  IDEAL_POW_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) (SUC n)`]
    RING_EPIMORPHISM_RING_COSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(MP_TAC o SPECL [`alpha:A`; `beta:A`] o
    MATCH_MP RING_HOMOMORPHISM_MUL o MATCH_MP
    RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW; RING_MUL] THEN
  REWRITE_TAC[IDEAL_POW_SUC] THEN MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
  ASM_REWRITE_TAC[]);;

let ADIC_COMPLETION_KERNEL_SUBSET_IDEAL_POW = prove
 (`!r (j:A->bool) n.
        noetherian_ring r /\ ring_ideal r j
        ==> {x | x IN ring_carrier(adic_completion_ring r j) /\
                 x n = ideal_pow r j n} SUBSET
            ideal_pow (adic_completion_ring r j)
             (ideal_generated (adic_completion_ring r j)
               (IMAGE (adic_completion_ring_map r j) j)) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?b. FINITE b /\ b SUBSET ring_carrier r /\
        ideal_generated r b = ideal_pow r (j:A->bool) n`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[noetherian_ring; finitely_generated_ideal;
                  RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:num->A->bool` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:num->A->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:num->A->bool`]
    ADIC_COMPLETION_RING_ALT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  SUBGOAL_THEN
   `!k. ring_coset r (ideal_pow r j k) ((u:num->A) (k + n)) =
        ring_coset r (ideal_pow r j k) (u k) /\
        u (k + n) IN ideal_pow r j n`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN
    FIRST_ASSUM(MP_TAC o SPECL [`k:num`; `k + n:num`] o
      check (is_forall o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `k + n:num`] o
      check (is_forall o concl)) THEN
    REWRITE_TAC[ARITH_RULE `k:num <= k + n /\ n <= k + n`] THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) (k + n)`;
                   `(u:num->A) (k + n)`] IN_RING_COSET_SELF) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_RING_COSET; SUBSET; RING_IDEAL_IDEAL_POW];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c0:A->A. (!g. g IN b ==> c0 g IN ring_carrier r) /\
              (u:num->A) n = ring_sum r b (\g. ring_mul r (c0 g) g)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(u:num->A) n IN ideal_generated r b` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o SPEC `0` o check (fun th ->
        can (find_term ((=) `k + n:num`)) (concl th))) THEN
      REWRITE_TAC[ADD_CLAUSES];
      MP_TAC(ISPECL [`r:A ring`; `b:A->bool`] IDEAL_GENERATED_FINITE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d:num->A->A. !k. (!g. g IN b ==> d k g IN ideal_pow r j k) /\
       ring_sub r ((u:num->A) (SUC(k + n))) (u (k + n)) =
       ring_sum r b (\g. ring_mul r (d k g) g)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) k`; `b:A->bool`]
      IDEAL_PROD_IDEAL_GENERATED_FINITE) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    ASM_SIMP_TAC[GSYM IDEAL_POW_ADD; RING_IDEAL_IMP_SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_sub r ((u:num->A) (SUC(k + n))) (u (k + n))` o
     REWRITE_RULE[EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c0:A->A`;
                 `\(c:A->A) (k:num) (g:A).
                    ring_add r (c g) ((d:num->A->A) k g)`]
    num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:num->A->A`
   (STRIP_ASSUME_TAC o REWRITE_RULE[FUN_EQ_THM])) THEN
  SUBGOAL_THEN `!k g. g IN b ==> (C:num->A->A) k g IN ring_carrier r`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (u:num->A) (k + n) =
        ring_sum r b (\g. ring_mul r ((C:num->A->A) k g) g)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL [ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:num->A) (SUC k + n) =
      ring_add r (u (k + n)) (ring_sub r (u (SUC (k + n))) (u (k + n)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[RING_RULE `ring_add r a (ring_sub r b a) = b:A`];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT2 o SPEC `k:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `d:num->A->A`)) (concl th))) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[GSYM RING_SUM_ADD; RING_MUL] THEN
    MP_TAC(ISPECL [`r:A ring`; `\g. ring_mul r ((C:num->A->A) k g) g`;
                 `\g. ring_mul r ((d:num->A->A) k g) g`; `b:A->bool`]
    RING_SUM_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_MESON_TAC[SUBSET; RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = \(g:A) k. ring_coset r (ideal_pow r j k) ((C:num->A->A) k g)` THEN
  SUBGOAL_THEN
   `!g:A. g IN b
          ==> (y:A->num->A->bool) g IN ring_carrier(adic_completion_ring r j)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING_ALT] THEN
    EXISTS_TAC `\k. (C:num->A->A) k g` THEN CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(d:num->A->A) k g IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
        ASM_SIMP_TAC[RING_RULE `ring_sub r (ring_add r a b) a = b:A`]];
      EXPAND_TAC "y" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A. g IN b ==>
          adic_completion_ring_map r j g IN
          ring_carrier(adic_completion_ring r j) /\
          ring_mul (adic_completion_ring r j) ((y:A->num->A->bool) g)
                   (adic_completion_ring_map r j g) IN
          ring_carrier(adic_completion_ring r j)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[] `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
        RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
      ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE];
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. ring_coset r (ideal_pow r j n) ((u:num->A) n)) =
    ring_sum (adic_completion_ring r j) b
     (\g. ring_mul (adic_completion_ring r j) ((y:A->num->A->bool) g)
                   (adic_completion_ring_map r j g))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `k:num`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`\g. ring_mul (adic_completion_ring r j) ((y:A->num->A->bool) g)
                    (adic_completion_ring_map r j g)`; `b:A->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM th)) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
   `ring_sum (quotient_ring r (ideal_pow r j k)) b
     (\g:A. ring_coset r (ideal_pow r j k)
              (ring_mul r ((C:num->A->A) k g) g))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) k`]
      RING_EPIMORPHISM_RING_COSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(MP_TAC o ISPECL
     [`\g:A. ring_mul r ((C:num->A->A) k g) g`; `b:A->bool`] o
     MATCH_MP RING_HOMOMORPHISM_SUM o
     MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SMT_TAC[SUBSET];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `k:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_sum:A ring->(A->bool)->(A->A)->A`))
          (concl th))) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(y:A->num->A->bool) g`; `adic_completion_ring_map r (j:A->bool) g`] o
   check (fun th -> is_forall(concl th) &&
     can (find_term ((=) `ring_mul:(num->A->bool)ring->(num->A->bool)->
                            (num->A->bool)->(num->A->bool)`)) (concl th) &&
     can (find_term (fun t -> is_abs t &&
                              can (find_term ((=) `k:num`)) t))
         (concl th))) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "y" THEN REWRITE_TAC[adic_completion_ring_map] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) k`]
    RING_EPIMORPHISM_RING_COSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(MP_TAC o SPECL [`(C:num->A->A) k g`; `g:A`] o
    MATCH_MP RING_HOMOMORPHISM_MUL o
    MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  X_GEN_TAC `g:A` THEN DISCH_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
  SUBGOAL_THEN
   `IMAGE (adic_completion_ring_map r j) (j:A->bool) SUBSET
    ring_carrier(adic_completion_ring r j)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_REWRITE_TAC[ring_homomorphism] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `adic_completion_ring r (j:A->bool)`;
                 `adic_completion_ring_map r (j:A->bool)`; `j:A->bool`;
                 `ideal_generated (adic_completion_ring r j)
                   (IMAGE (adic_completion_ring_map r j) (j:A->bool))`;
                 `n:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
               RING_IDEAL_IDEAL_GENERATED] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `ideal_generated r b = ideal_pow r (j:A->bool) n`)) THEN
  MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[]);;

let IDEAL_POW_ADIC_COMPLETION_RING = prove
 (`!r (j:A->bool) n.
        noetherian_ring r /\ ring_ideal r j
        ==> ideal_pow (adic_completion_ring r j)
             (ideal_generated (adic_completion_ring r j)
               (IMAGE (adic_completion_ring_map r j) j)) n =
            {x | x IN ring_carrier(adic_completion_ring r j) /\
                 x n = ideal_pow r j n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_IDEAL_POW_SUBSET;
               ADIC_COMPLETION_KERNEL_SUBSET_IDEAL_POW]);;

let ADIC_COMPLETION_RING_IDEAL = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j
        ==> ideal_generated (adic_completion_ring r j)
              (IMAGE (adic_completion_ring_map r j) j) =
            {x | x IN ring_carrier(adic_completion_ring r j) /\ x 1 = j}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `1`]
    IDEAL_POW_ADIC_COMPLETION_RING) THEN
  ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IDEAL_GENERATED]);;

let ADICALLY_COMPLETE_ADIC_COMPLETION_RING = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j
        ==> adically_complete (adic_completion_ring r j)
             (ideal_generated (adic_completion_ring r j)
               (IMAGE (adic_completion_ring_map r j) j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ADICALLY_COMPLETE; RING_IDEAL_IDEAL_GENERATED;
               IDEAL_POW_ADIC_COMPLETION_RING] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:num->A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW; RING_0;
                 IN_RING_IDEAL_0];
    ALL_TAC] THEN
  X_GEN_TAC `y:num->num->A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n m. (y:num->num->A->bool) n m IN
          ring_carrier(quotient_ring r (ideal_pow r j m)) /\
          (!k. m <= k ==> y n k SUBSET y n m)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `(y:num->num->A->bool) n`]
      ADIC_COMPLETION_RING_COMPONENTS) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (y:num->num->A->bool) (SUC n) n = y n n` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o SPEC `n:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_sub:(num->A->bool)ring->(num->A->bool)->
                                    (num->A->bool)->(num->A->bool)`))
          (concl th))) THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
    DISCH_THEN(MP_TAC o SPECL [`(y:num->num->A->bool) (SUC n)`;
                               `(y:num->num->A->bool) n`] o
      MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`quotient_ring r (ideal_pow r (j:A->bool) n)`;
                   `(y:num->num->A->bool) (SUC n) n`;
                   `(y:num->num->A->bool) n n`] RING_SUB_EQ_0) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  EXISTS_TAC `\n. (y:num->num->A->bool) n n` THEN
  SUBGOAL_THEN
   `(\n. (y:num->num->A->bool) n n) IN ring_carrier(adic_completion_ring r j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ADIC_COMPLETION_RING; IN_ELIM_THM] THEN
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`SUC n`; `n:num`] (ASSUME
     `!n m. (y:num->num->A->bool) n m IN
            ring_carrier(quotient_ring r (ideal_pow r j m)) /\
            (!k. m <= k ==> y n k SUBSET y n m)`)) THEN
    DISCH_THEN(MP_TAC o SPEC `SUC n` o CONJUNCT2) THEN
    REWRITE_TAC[ARITH_RULE `n <= SUC n`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  DISCH_THEN(MP_TAC o SPECL [`\n. (y:num->num->A->bool) n n`;
                             `(y:num->num->A->bool) n`] o
    MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUB_REFL; QUOTIENT_RING_0; RING_IDEAL_IDEAL_POW]);;

let ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL = prove
 (`!r j:A->bool.
        ring_ideal r j /\ adically_complete r j
        ==> j SUBSET jacobson_radical r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") (LABEL_TAC "cauchy")) THEN
  REWRITE_TAC[SUBSET; IN_JACOBSON_RADICAL] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  ABBREV_TAC `z = ring_mul r a y:A` THEN
  SUBGOAL_THEN `(z:A) IN j /\ z IN ring_carrier r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_MUL; IN_RING_IDEAL_RMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_0 r:A`;
                 `\(t:A) (n:num). ring_add r t (ring_pow r z n)`]
    num_RECURSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. (u:num->A) n IN ring_carrier r /\
        ring_mul r (ring_sub r (ring_1 r) z) (u n) =
        ring_sub r (ring_1 r) (ring_pow r z n)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[ring_pow] THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_SUB; RING_1; RING_SUB_REFL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    ASM_REWRITE_TAC[ring_pow] THEN
    ASM_SIMP_TAC[RING_ADD; RING_POW; RING_ADD_LDISTRIB; RING_SUB; RING_1] THEN
    ASM_SIMP_TAC[RING_POW; RING_1; RING_RULE
     `ring_add r (ring_sub r (ring_1 r) p)
                 (ring_mul r (ring_sub r (ring_1 r) z) p) =
      ring_sub r (ring_1 r) (ring_mul r z p):A`];
    ALL_TAC] THEN
  USE_THEN "cauchy" (MP_TAC o SPEC `u:num->A`) THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[RING_POW; RING_RULE `ring_sub r (ring_add r a b) a = b:A`] THEN
    ASM_SIMP_TAC[RING_POW_IN_IDEAL_POW];
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)] THEN
  ASM_SIMP_TAC[ring_unit; RING_SUB; RING_1] THEN EXISTS_TAC `s:A` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r (ring_sub r (ring_1 r) z) s) (ring_1 r) =
    ring_0 (r:A ring)`
  MP_TAC THENL
   [USE_THEN "sep" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1] THEN
  X_GEN_TAC `n:num` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_pow:A ring->A->num->A`)) (concl th) &&
      can (find_term ((=) `ring_1:A ring->A`)) (concl th))) THEN
  SUBGOAL_THEN
     `ring_sub r (ring_mul r (ring_sub r (ring_1 r) z) s) (ring_1 r) =
      ring_sub r (ring_mul r (ring_sub r (ring_1 (r:A ring)) z)
                             (ring_sub r s (u n)))
                 (ring_sub r (ring_1 r)
                   (ring_mul r (ring_sub r (ring_1 r) z) ((u:num->A) n)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_1] THEN RING_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_POW; RING_1;
               RING_RULE
                `ring_sub r (ring_1 r) (ring_sub r (ring_1 r) p) = p:A`] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_POW_IN_IDEAL_POW] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_SUB; RING_1];
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_SUB; RING_1]]);;

let ADIC_COMPLETION_IDEAL_SUBSET_JACOBSON_RADICAL = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j
        ==> ideal_generated (adic_completion_ring r j)
              (IMAGE (adic_completion_ring_map r j) j) SUBSET
            jacobson_radical(adic_completion_ring r j)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED;
               ADICALLY_COMPLETE_ADIC_COMPLETION_RING]);;

let LOCAL_ADIC_COMPLETION_RING = prove
 (`!r m:A->bool.
        noetherian_ring r /\ maximal_ideal r m
        ==> local_ring(adic_completion_ring r m) /\
            maximal_ideal (adic_completion_ring r m)
             (ideal_generated (adic_completion_ring r m)
               (IMAGE (adic_completion_ring_map r m) m)) /\
            adically_complete (adic_completion_ring r m)
             (ideal_generated (adic_completion_ring r m)
               (IMAGE (adic_completion_ring_map r m) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  ASM_SIMP_TAC[ADICALLY_COMPLETE_ADIC_COMPLETION_RING] THEN
  SUBGOAL_THEN
   `ring_epimorphism(adic_completion_ring r m,
                     quotient_ring r (ideal_pow r m 1)) (\x. x 1) /\
    maximal_ideal (quotient_ring r (ideal_pow r (m:A->bool) 1))
     {ring_0 (quotient_ring r (ideal_pow r m 1))}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ring_epimorphism;
                  RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`]
          RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
        SIMP_TAC[ring_homomorphism];
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        EXISTS_TAC `adic_completion_ring_map r (m:A->bool) a` THEN
        REWRITE_TAC[adic_completion_ring_map] THEN
        MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
          RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
        ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                        adic_completion_ring_map] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[MAXIMAL_IDEAL_0] THEN
      ASM_SIMP_TAC[FIELD_QUOTIENT_RING; RING_IDEAL_IDEAL_POW; IDEAL_POW_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (adic_completion_ring r m)
     (ideal_generated (adic_completion_ring r m)
       (IMAGE (adic_completion_ring_map r m) (m:A->bool)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`adic_completion_ring r (m:A->bool)`;
                   `quotient_ring r (ideal_pow r (m:A->bool) 1)`;
                   `\x:num->A->bool. x 1`;
                   `{ring_0 (quotient_ring r (ideal_pow r (m:A->bool) 1))}`]
      MAXIMAL_IDEAL_EPIMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING_IDEAL; QUOTIENT_RING_0;
                 RING_IDEAL_IDEAL_POW; IN_SING; IDEAL_POW_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[local_ring; EXISTS_UNIQUE] THEN
  EXISTS_TAC
   `ideal_generated (adic_completion_ring r m)
     (IMAGE (adic_completion_ring_map r m) (m:A->bool))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:(num->A->bool)->bool` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
    ADIC_COMPLETION_IDEAL_SUBSET_JACOBSON_RADICAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ideal_generated (adic_completion_ring r m)
     (IMAGE (adic_completion_ring_map r m) (m:A->bool)) SUBSET k`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET t ==> t SUBSET u ==> (s:(num->A->bool)->bool) SUBSET u`)) THEN
    REWRITE_TAC[jacobson_radical; SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `maximal_ideal (adic_completion_ring r m)
     (ideal_generated (adic_completion_ring r m)
       (IMAGE (adic_completion_ring_map r m) (m:A->bool)))` THEN
  REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `k:(num->A->bool)->bool` o CONJUNCT2) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; PSUBSET] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality of adic completions. For a ring homomorphism g : r -> s     *)
(* with g(P) SUBSET Q, adic_completion_ring_hom s Q g maps a compatible      *)
(* sequence x of cosets mod P^n to the sequence of the cosets of g(x n) +    *)
(* Q^n; at level n it maps the coset of a to the coset of g a                *)
(* (ADIC_COMPLETION_RING_HOM_COMPONENT). It is a ring homomorphism of the    *)
(* completions extending g (RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM), and *)
(* mutually inverse isomorphisms f, g with f(P) SUBSET Q and g(Q) SUBSET P   *)
(* induce mutually inverse isomorphisms of the completions                   *)
(* (ADIC_COMPLETION_RING_HOM_ISOMORPHISMS).                                  *)
(* ------------------------------------------------------------------------- *)

let adic_completion_ring_hom = new_definition
 `adic_completion_ring_hom (s:B ring) Q (g:A->B) (x:num->A->bool) =
        \n. ring_setadd s (IMAGE g (x n)) (ideal_pow s Q n)`;;

let ADIC_COMPLETION_RING_HOM_COMPONENT = prove
 (`!r s (g:A->B) P Q (x:num->A->bool) n a.
        ring_homomorphism(r,s) g /\ ring_ideal r P /\ ring_ideal s Q /\
        IMAGE g P SUBSET Q /\ a IN ring_carrier r /\
        x n = ring_coset r (ideal_pow r P n) a
        ==> adic_completion_ring_hom s Q g x n =
            ring_coset s (ideal_pow s Q n) (g a)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[adic_completion_ring_hom] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`;
                 `n:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  REWRITE_TAC[ring_coset; ring_setadd; EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `z:B` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `y1:B`
     (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x2:A` MP_TAC) ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    EXISTS_TAC `ring_add s ((g:A->B) u) y1` THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier r /\ (y1:B) IN ring_carrier s`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_ADD; RING_IDEAL_IDEAL_POW;
      MATCH_MP RING_HOMOMORPHISM_ADD
       (ASSUME `ring_homomorphism(r,s) (g:A->B)`)] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_ASSOC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(g:A->B) a`; `q:B`] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `a:A` THEN REWRITE_TAC[] THEN
    EXISTS_TAC `ring_0 r:A` THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW; RING_ADD_RZERO]]);;

let RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM = prove
 (`!r s (g:A->B) P Q.
        ring_homomorphism(r,s) g /\ ring_ideal r P /\ ring_ideal s Q /\
        IMAGE g P SUBSET Q
        ==> ring_homomorphism
             (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q g) /\
            !a. a IN ring_carrier r
                ==> adic_completion_ring_hom s Q g
                      (adic_completion_ring_map r P a) =
                    adic_completion_ring_map s Q (g a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
    ADIC_COMPLETION_RING_HOM_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "comp") THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(adic_completion_ring r P)
        ==> ?a. !n. (a:num->A) n IN ring_carrier r /\
                    x n = ring_coset r (ideal_pow r P n) (a n)`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `x:num->A->bool`]
      ADIC_COMPLETION_RING_COMPONENTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a:A. a IN ring_carrier r ==> (g:A->B) a IN ring_carrier s) /\
    (!n b:B. b IN ring_carrier s
             ==> ring_coset s (ideal_pow s Q n) b IN
                 ring_carrier(quotient_ring s (ideal_pow s Q n)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `ideal_pow s (Q:B->bool) n`]
      RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_SMT_TAC[RING_IDEAL_IDEAL_POW; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[adic_completion_ring_map] THEN
    USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->A->bool` THEN DISCH_TAC THEN
    USE_THEN "rep" (X_CHOOSE_TAC `a:num->A` o C MATCH_MP
     (ASSUME `(x:num->A->bool) IN ring_carrier(adic_completion_ring r P)`)) THEN
    SUBGOAL_THEN
     `!n. adic_completion_ring_hom s Q (g:A->B) x n =
          ring_coset s (ideal_pow s Q n) (g((a:num->A) n))`
    ASSUME_TAC THENL
     [GEN_TAC THEN USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `x:num->A->bool`]
      ADIC_COMPLETION_RING_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING; IN_ELIM_THM] THEN
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `SUC n`]) THEN
    ASM_REWRITE_TAC[ARITH_RULE `n <= SUC n`] THEN
    ASM_SIMP_TAC[RING_COSET_SUBSET_RING_COSET; RING_IDEAL_IDEAL_POW;
                 IDEAL_POW_SUC_SUBSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`;
                   `Q:B->bool`; `n:num`]
      IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
     (ASSUME `ring_homomorphism(r,s) (g:A->B)`)];
    ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`\n. ring_coset r (ideal_pow r P n) (ring_0 r:A)`; `n:num`;
      `ring_0 r:A`]) THEN
    ASM_SIMP_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(r,s) (g:A->B)`)];
    ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`\n. ring_coset r (ideal_pow r P n) (ring_1 r:A)`; `n:num`;
      `ring_1 r:A`]) THEN
    ASM_SIMP_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(r,s) (g:A->B)`)];
    X_GEN_TAC `x:num->A->bool` THEN DISCH_TAC THEN
    USE_THEN "rep" (X_CHOOSE_TAC `a:num->A` o C MATCH_MP
     (ASSUME `(x:num->A->bool) IN ring_carrier(adic_completion_ring r P)`)) THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`\n. ring_setneg r ((x:num->A->bool) n)`; `n:num`;
      `ring_neg r ((a:num->A) n)`]) THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`x:num->A->bool`; `n:num`; `(a:num->A) n`]) THEN
    ASM_SIMP_TAC[RING_NEG; RING_SETNEG_COSET; RING_IDEAL_IDEAL_POW;
     MATCH_MP RING_HOMOMORPHISM_NEG
      (ASSUME `ring_homomorphism(r,s) (g:A->B)`)];
    MAP_EVERY X_GEN_TAC [`x:num->A->bool`; `y:num->A->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "rep" (X_CHOOSE_TAC `a:num->A` o C MATCH_MP
     (ASSUME `(x:num->A->bool) IN ring_carrier(adic_completion_ring r P)`)) THEN
    USE_THEN "rep" (X_CHOOSE_TAC `b:num->A` o C MATCH_MP
     (ASSUME `(y:num->A->bool) IN ring_carrier(adic_completion_ring r P)`)) THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`\n. ring_setadd r ((x:num->A->bool) n) (y n)`; `n:num`;
      `ring_add r ((a:num->A) n) (b n)`]) THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`y:num->A->bool`; `n:num`; `(b:num->A) n`]) THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`x:num->A->bool`; `n:num`; `(a:num->A) n`]) THEN
    ASM_SIMP_TAC[RING_ADD; RING_COSET_SETOPS; RING_IDEAL_IDEAL_POW;
     MATCH_MP RING_HOMOMORPHISM_ADD
      (ASSUME `ring_homomorphism(r,s) (g:A->B)`)];
    MAP_EVERY X_GEN_TAC [`x:num->A->bool`; `y:num->A->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "rep" (X_CHOOSE_TAC `a:num->A` o C MATCH_MP
     (ASSUME `(x:num->A->bool) IN ring_carrier(adic_completion_ring r P)`)) THEN
    USE_THEN "rep" (X_CHOOSE_TAC `b:num->A` o C MATCH_MP
     (ASSUME `(y:num->A->bool) IN ring_carrier(adic_completion_ring r P)`)) THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`\n. ring_setadd r (ring_setmul r ((x:num->A->bool) n) (y n))
                       (ideal_pow r P n)`; `n:num`;
      `ring_mul r ((a:num->A) n) (b n)`]) THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`y:num->A->bool`; `n:num`; `(b:num->A) n`]) THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`x:num->A->bool`; `n:num`; `(a:num->A) n`]) THEN
    ASM_SIMP_TAC[RING_MUL; RING_COSET_SETOPS; RING_IDEAL_IDEAL_POW;
     MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(r,s) (g:A->B)`)]]);;

let ADIC_COMPLETION_RING_HOM_ISOMORPHISMS = prove
 (`!r s (f:A->B) g P Q.
        ring_isomorphisms(r,s) (f,g) /\ ring_ideal r P /\ ring_ideal s Q /\
        IMAGE f P SUBSET Q /\ IMAGE g Q SUBSET P
        ==> ring_isomorphisms
             (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q f,adic_completion_ring_hom r P g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphisms] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  MP_TAC(ISPECL [`s:B ring`; `r:A ring`; `g:B->A`; `Q:B->bool`; `P:A->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `P:A->bool`; `Q:B->bool`]
    ADIC_COMPLETION_RING_HOM_COMPONENT) THEN
  MP_TAC(ISPECL [`s:B ring`; `r:A ring`; `g:B->A`; `Q:B->bool`; `P:A->bool`]
    ADIC_COMPLETION_RING_HOM_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_RING; IN_ELIM_THM; QUOTIENT_RING_CARRIER;
               RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:num->A->bool`; X_GEN_TAC `x:num->B->bool`] THEN
  DISCH_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o SPEC `n:num`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;
