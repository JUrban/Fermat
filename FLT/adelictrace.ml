(* ========================================================================= *)
(* The adelic trace. For number fields k and l and a ring homomorphism h : k *)
(* -> l, adelic_trace (k,l) h maps the adeles of l to those of k: at an      *)
(* infinite place g of k it sums the coordinates at the complex embeddings   *)
(* of l extending g along h, and at a nonzero prime p of k it sums the local *)
(* traces K_P -> K_p (via adic_completion_field_hom) over the primes P of l  *)
(* above p. It mirrors idelic_norm of FLT/adele_basechange.ml, with sums     *)
(* and traces in place of products and norms. It is additive                 *)
(* (ADELIC_TRACE_ADD), the identity when h is I (ADELIC_TRACE_RATIONAL),     *)
(* takes the principal adele of x in l to that of its field trace            *)
(* (ADELIC_TRACE_PRINCIPAL) and is continuous (ADELIC_TRACE_CONTINUOUS, from *)
(* the continuity of the local trace,                                        *)
(* CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_TRACE). It feeds the standard      *)
(* additive character of FLT/adelicfourier.ml.                               *)
(* ========================================================================= *)

needs "FLT/adele_basechange.ml";;
needs "FLT/adele_galois.ml";;

(* ------------------------------------------------------------------------- *)
(* The adelic trace.                                                         *)
(* ------------------------------------------------------------------------- *)

let adelic_trace = new_definition
 `adelic_trace (k:A ring,l:B ring) (h:A->B)
     ((z:(B->complex)->complex),
      (a:(B->bool)->(num->B->bool)#(num->B->bool)->bool)) =
    RESTRICTION (complex_embeddings k)
     (\g. vsum (ring_homomorphism_extensions (k,l,complex_ring) (h,g)) z),
    RESTRICTION {p | prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0(ring_of_integers k)})}
     (\p. ring_sum (fraction_ring(adic_completion_ring (ring_of_integers k) p))
           {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
           (\P. algebra_trace
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) P))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p P)
                 (a P)))`;;


(* ------------------------------------------------------------------------- *)
(* Additivity, the identity case and principal adeles.                       *)
(* ------------------------------------------------------------------------- *)

let ADELIC_TRACE_ADD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier(adele_ring l) /\ y IN ring_carrier(adele_ring l)
        ==> adelic_trace (k,l) h (ring_add (adele_ring l) x y) =
            ring_add (adele_ring k) (adelic_trace (k,l) h x)
                                    (adelic_trace (k,l) h y)`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`z1:(B->complex)->complex`;
    `a1:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
    `z2:(B->complex)->complex`;
    `a2:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; adelic_trace; PAIR_EQ] THEN
  REWRITE_TAC[INFINITE_ADELE_RING; FINITE_ADELE_RING; IN_ELIM_THM;
              cartesian_product; EXTENSIONAL] THEN
  STRIP_TAC THEN CONJ_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[RESTRICTION] THENL
   [X_GEN_TAC `g:A->complex` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g) SUBSET
      complex_embeddings l`
     ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                  IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `complex_embeddings(l:B ring)` THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM VSUM_ADD] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `f:B->complex` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(f:B->complex) IN complex_embeddings l` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ASM_REWRITE_TAC[RESTRICTION]];
    X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "above")) THEN
    ASM_SIMP_TAC[GSYM RING_SUM_ADD; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REMOVE_THEN "above" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = {ring_0 (k:A ring)})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(p = {ring_0(ring_of_integers (k:A ring))})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `P:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_TRACE_ADD THEN ASM_SIMP_TAC[]]);;

let ADELIC_TRACE_RATIONAL =
  let lemma_self = prove
   (`!k:A ring h x.
          (!a. a IN ring_carrier k ==> h a = a) /\ x IN ring_carrier k
          ==> algebra_trace (k,k) h x = x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism (k,k) (h:A->A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; RING_0; RING_1;
                   RING_ADD; RING_MUL; RING_NEG];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->A`; `k:A ring`; `k:A ring`; `1`;
                   `\i:num. ring_1 (k:A ring)`; `\i:num (y:A). y`; `x:A`]
           ALGEBRA_TRACE_PROJECTIVE_BASIS) THEN
    REWRITE_TAC[projective_basis; ARITH_RULE `i < 1 <=> i = 0`; SING_GSPEC] THEN
    REWRITE_TAC[IMP_CONJ; FORALL_UNWIND_THM2] THEN
    ASM_SIMP_TAC[RING_SUM_SING; RING_MUL_RID; RING_1; RING_MUL; RING_ADD]) in
  prove
   (`!(k:A ring) x.
          number_field k /\ x IN ring_carrier(adele_ring k)
          ==> adelic_trace (k,k) I x = x`,
    GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`z:(A->complex)->complex`;
      `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; adelic_trace; PAIR_EQ] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; FINITE_ADELE_RING; IN_ELIM_THM;
                cartesian_product; EXTENSIONAL] THEN
    STRIP_TAC THEN CONJ_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    REWRITE_TAC[RESTRICTION] THENL
     [X_GEN_TAC `g:A->complex` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `ring_homomorphism_extensions (k,k,complex_ring) (I,g) = {g:A->complex}`
       (fun th -> REWRITE_TAC[th; VSUM_SING]) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
      REWRITE_TAC[ring_homomorphism_extensions; complex_embeddings;
                  EXTENSION; IN_ELIM_THM; IN_SING; I_THM; EXTENSIONAL] THEN
      STRIP_TAC THEN X_GEN_TAC `f:A->complex` THEN EQ_TAC THENL
       [STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC); ASM_SMT_TAC[]] THEN
      SUBGOAL_THEN `maximal_ideal (ring_of_integers k) (p:A->bool)` MP_TAC
      THENL
       [MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
        DISCH_TAC] THEN
      SUBGOAL_THEN
       `{P | prime_ideal (ring_of_integers k) P /\ IMAGE (I:A->A) p SUBSET P} =
        {p}`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[IMAGE_I; EXTENSION; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `P:A->bool` THEN EQ_TAC THENL
         [UNDISCH_TAC `maximal_ideal (ring_of_integers k) (p:A->bool)` THEN
          REWRITE_TAC[maximal_ideal; prime_ideal; PSUBSET] THEN MESON_TAC[];
          REWRITE_TAC[GSYM EXTENSION] THEN DISCH_THEN SUBST1_TAC THEN
          ASM_REWRITE_TAC[SUBSET_REFL]];
        ALL_TAC] THEN
      REWRITE_TAC[RING_SUM_SING] THEN BETA_TAC THEN
      SUBGOAL_THEN
       `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) p IN
        ring_carrier
         (fraction_ring(adic_completion_ring (ring_of_integers k) p))`
       ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `algebra_trace
         (fraction_ring(adic_completion_ring (ring_of_integers k) p),
          fraction_ring(adic_completion_ring (ring_of_integers k) p))
         (adic_completion_field_hom (ring_of_integers k,ring_of_integers k)
            I p p)
         ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) p) = a p`
       (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC lemma_self THEN
        ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_HOM_I; DEDEKIND_RING_OF_INTEGERS];
        ASM_REWRITE_TAC[]]]);;

let ADELIC_TRACE_PRINCIPAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier l
        ==> adelic_trace (k,l) h (adele_map l x) =
            adele_map k (algebra_trace (k,l) h x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adelic_trace; adele_map; PAIR_EQ] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[infinite_adele_map; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g))
           (\s:B->complex. s x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:B->complex` THEN
      REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM; RESTRICTION;
                  complex_embeddings] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `g:A->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`; `x:B`]
      ALGEBRA_TRACE_NORM_EMBEDDINGS_SEPARABLE) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
        ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
        ASM_MESON_TAC[number_field];
        UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
        SIMP_TAC[complex_embeddings; IN_ELIM_THM]];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC COMPLEX_RING_SUM THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `complex_embeddings(l:B ring)` THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `p:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) p /\
      ~(p = {ring_0(ring_of_integers (k:A ring))})` THENL
     [FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `x:B`]
        NUMBER_FIELD_TRACE_NORM_COMPLETIONS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
      ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the local trace and of the adelic trace.                    *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_TRACE = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0)
        ==> continuous_map (adic_completion_field_topology s Q,
                            adic_completion_field_topology r P)
             (algebra_trace (fraction_ring(adic_completion_ring r P),
                            fraction_ring(adic_completion_ring s Q))
                           (adic_completion_field_hom (r,s) g P Q))`,
  let lemma_crux = prove
   (`!k l (h:A->B) n g tk tl r (j:C->A) m s (j':D->B) i.
          topological_ring k tk /\ topological_ring l tl /\
          ring_monomorphism(k,l) h /\ field k /\ field l /\
          free_basis (k,l) h n g /\
          ring_monomorphism(r,k) j /\ ring_homomorphism(s,l) j' /\
          open_in tl (IMAGE j' (ring_carrier s)) /\
          (!y. y IN IMAGE j' (ring_carrier s)
               ==> basis_coordinates (k,l) h n g y i IN
                   IMAGE j (ring_carrier r)) /\
          ring_ideal r m /\ ~(m = {ring_0 r}) /\
          (!v y. open_in tk v /\ y IN v
                 ==> ?N. !z. z IN ring_carrier k /\
                             ring_sub k y z IN IMAGE j (ideal_pow r m N)
                             ==> z IN v)
          ==> continuous_map (tl,tk) (\x. basis_coordinates (k,l) h n g x i)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `topspace tl = ring_carrier(l:B ring) /\
      topspace tk = ring_carrier(k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,l) (h:A->B) /\ ring_homomorphism(r,k) (j:C->A)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[continuous_map] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x0:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`v:A->bool`; `basis_coordinates (k,l) (h:A->B) n g x0 i`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    SUBGOAL_THEN `?t:C. t IN m /\ ~(t = ring_0 r)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:C ring`; `m:C->bool`] IN_RING_IDEAL_0) THEN
      UNDISCH_TAC `~(m:C->bool = {ring_0 r})` THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:C) IN ring_carrier r /\ (j:C->A) t IN ring_carrier k /\
      ~(j t = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?a. a IN ring_carrier(k:A ring) /\ ~(a = ring_0 k) /\
          !w. w IN ring_carrier r
              ==> ring_mul k a ((j:C->A) w) IN IMAGE j (ideal_pow r m N)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `(j:C->A) (ring_pow r t N)` THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
         (ASSUME `ring_homomorphism(r,k) (j:C->A)`)] THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
        X_GEN_TAC `w:C` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
         (ASSUME `ring_homomorphism(r,k) (j:C->A)`)); RING_POW] THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_POW_IN_IDEAL_POW]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit l ((h:A->B) a)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    EXISTS_TAC
     `{x | x IN ring_carrier l /\
           ring_mul l (ring_inv l ((h:A->B) a)) (ring_sub l x0 x) IN
           IMAGE (j':D->B) (ring_carrier s)}` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\x. ring_mul l (ring_inv l ((h:A->B) a)) (ring_sub l x0 x)`;
        `tl:B topology`; `tl:B topology`;
        `IMAGE (j':D->B) (ring_carrier s)`]
       OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN ASM_SIMP_TAC[RING_INV] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_RZERO; RING_INV] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0(s:D ring)` THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `y = ring_mul l (ring_inv l ((h:A->B) a)) (ring_sub l x0 x)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER] THEN
    SUBGOAL_THEN `x0 = ring_add l (ring_mul l ((h:A->B) a) y) x`
    SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID; RING_INV;
                   RING_SUB; RING_RULE `ring_add r (ring_sub r x y) y = x:B`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_ADD; BASIS_COORDINATES_LMUL; RING_MUL;
                 BASIS_COORDINATES_IN_CARRIER] THEN
    ASM_SIMP_TAC[RING_MUL; BASIS_COORDINATES_IN_CARRIER;
                 RING_RULE `ring_sub r (ring_add r x y) y = x:A`] THEN
    SUBGOAL_THEN
     `?w:C. basis_coordinates (k,l) (h:A->B) n g y i = j w /\
            w IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
    ASM_SIMP_TAC[]) in
  let lemma_traceg = prove
   (`!k l (h:A->B) n g tk tl.
          topological_ring k tk /\ topological_ring l tl /\
          ring_homomorphism(k,l) h /\ free_basis (k,l) h n g /\
          (!i. continuous_map (tl,tk) (\x. basis_coordinates (k,l) h n g x i))
          ==> continuous_map (tl,tk) (algebra_trace (k,l) h)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `topspace tl = ring_carrier(l:B ring) /\
      topspace tk = ring_carrier(k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x. ring_sum k {i | i < n}
           (\i. basis_coordinates (k,l) (h:A->B) n g
                 (ring_mul l x (g i)) i)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `g:num->B`;
                     `\i x. basis_coordinates (k,l) (h:A->B) n g x i`; `x:B`]
        ALGEBRA_TRACE_PROJECTIVE_BASIS) THEN
      ASM_SIMP_TAC[FREE_BASIS_PROJECTIVE];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_SUM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x. basis_coordinates (k,l) (h:A->B) n g (ring_mul l x (g i)) i) =
      (\x. basis_coordinates (k,l) h n g x i) o (\x. ring_mul l x (g i))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `tl:B topology` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID] THEN
    ASM_SMT_TAC[FREE_BASIS_IN_CARRIER]) in
  let lemma_coord = prove
   (`!r s (g:A->B) Q P n b i.
          dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
          prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
          P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
          free_basis (adic_completion_ring r P,adic_completion_ring s Q)
                     (adic_completion_ring_hom s Q g) n b /\
          free_basis (fraction_ring(adic_completion_ring r P),
                      fraction_ring(adic_completion_ring s Q))
                     (adic_completion_field_hom (r,s) g P Q) n
                     (ring_fractionate (adic_completion_ring s Q)
                       {a | ring_regular (adic_completion_ring s Q) a} o b)
          ==> continuous_map (adic_completion_field_topology s Q,
                              adic_completion_field_topology r P)
               (\x. basis_coordinates
                     (fraction_ring(adic_completion_ring r P),
                      fraction_ring(adic_completion_ring s Q))
                     (adic_completion_field_hom (r,s) g P Q) n
                     (ring_fractionate (adic_completion_ring s Q)
                       {a | ring_regular (adic_completion_ring s Q) a} o b)
                     x i)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)))) THEN
    SUBGOAL_THEN `prime_ideal r (P:A->bool) /\ IMAGE (g:A->B) P SUBSET Q`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN EXPAND_TAC "P" THENL
       [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
        EXISTS_TAC `s:B ring` THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
      `fraction_ring(adic_completion_ring (r:A ring) P)`;
      `fraction_ring(adic_completion_ring (s:B ring) Q)`;
      `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
    ASM_REWRITE_TAC[adic_completion_field_hom] THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN
    REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_MAXIMAL_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE
     [`:(num->A->bool)#(num->A->bool)->bool`,`:A`;
      `:(num->B->bool)#(num->B->bool)->bool`,`:B`;
      `:num->A->bool`,`:C`; `:num->B->bool`,`:D`] lemma_crux) THEN
    MAP_EVERY EXISTS_TAC
     [`adic_completion_ring (r:A ring) P`;
      `ring_fractionate (adic_completion_ring r (P:A->bool))
         {a | ring_regular (adic_completion_ring r P) a}`;
      `ideal_generated (adic_completion_ring r P)
         (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
      `adic_completion_ring (s:B ring) Q`;
      `ring_fractionate (adic_completion_ring s (Q:B->bool))
         {a | ring_regular (adic_completion_ring s Q) a}`] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y:num->B->bool` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`adic_completion_ring_hom (s:B ring) Q (g:A->B)`;
        `adic_completion_field_hom (r:A ring,s:B ring) g P Q`;
        `ring_fractionate (adic_completion_ring r (P:A->bool))
          {a | ring_regular (adic_completion_ring r P) a}`;
        `ring_fractionate (adic_completion_ring s (Q:B->bool))
          {a | ring_regular (adic_completion_ring s Q) a}`;
        `adic_completion_ring (r:A ring) P`;
        `adic_completion_ring (s:B ring) Q`;
        `fraction_ring(adic_completion_ring (r:A ring) P)`;
        `fraction_ring(adic_completion_ring (s:B ring) Q)`;
        `n:num`; `b:num->num->B->bool`; `y:num->B->bool`; `i:num`]
       BASIS_COORDINATES_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
                     `v:((num->A->bool)#(num->A->bool)->bool)->bool`;
                     `y:(num->A->bool)#(num->A->bool)->bool`]
        ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[LE_REFL]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `prime_ideal r (P:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC lemma_traceg THEN
  MAP_EVERY EXISTS_TAC
   [`ramification_index (r:A ring,s:B ring) g Q * residue_degree (r,s) g Q`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a} o
     (b:num->num->B->bool)`] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
      `fraction_ring(adic_completion_ring (r:A ring) P)`;
      `fraction_ring(adic_completion_ring (s:B ring) Q)`;
      `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
    ASM_REWRITE_TAC[adic_completion_field_hom] THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN
    SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    GEN_TAC THEN MATCH_MP_TAC lemma_coord THEN ASM_REWRITE_TAC[]]);;

let ADELIC_TRACE_CONTINUOUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> continuous_map (adele_topology l,adele_topology k)
                           (adelic_trace (k,l) h)`,
  let lemma_data = prove
   (`!k:A ring l:B ring h p P.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
          ==> dedekind_domain(ring_of_integers k) /\
              dedekind_domain(ring_of_integers l) /\
              ring_monomorphism(ring_of_integers k,ring_of_integers l) h /\
              ~(P = {ring_0(ring_of_integers l)}) /\
              {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} = p /\
              ~(residue_degree (ring_of_integers k,ring_of_integers l) h P =
                0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      SMT_TAC[]]) in
  let lemma_tint = prove
   (`!k:A ring l:B ring h p P y.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
          y IN IMAGE (ring_fractionate
                       (adic_completion_ring (ring_of_integers l) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers l) P) a})
                     (ring_carrier(adic_completion_ring (ring_of_integers l) P))
          ==> algebra_trace
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) P))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p P) y IN
              IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) p)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) p) a})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers k) p))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      lemma_data) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `P:B->bool`; `p:A->bool`;
                   `x:num->B->bool`]
      DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MESON_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]) in
  let lemma_inf = prove
   (`!k:A ring l:B ring h.
          number_field l /\ ring_homomorphism(k,l) h
          ==> continuous_map (infinite_adele_topology l,
                              infinite_adele_topology k)
               (\z:(B->complex)->complex.
                  RESTRICTION (complex_embeddings k)
                   (\g:A->complex. vsum (ring_homomorphism_extensions
                                          (k,l,complex_ring) ((h:A->B),g)) z))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!g. FINITE(ring_homomorphism_extensions (k,l,complex_ring)
                  ((h:A->B),g)) /\
          ring_homomorphism_extensions (k,l,complex_ring) (h,g) SUBSET
          complex_embeddings l`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MATCH_MP_TAC(MESON[FINITE_SUBSET]
       `!s t:(B->complex)->bool.
          FINITE t /\ s SUBSET t ==> FINITE s /\ s SUBSET t`) THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
      REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                  IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier(infinite_adele_ring l)
          ==> RESTRICTION (complex_embeddings k)
               (\g:A->complex. vsum (ring_homomorphism_extensions
                                      (k,l,complex_ring) ((h:A->B),g)) z) IN
              ring_carrier(infinite_adele_ring k)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:(B->complex)->complex` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ;
                   COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MAP_EVERY X_GEN_TAC [`f1:B->complex`; `f2:B->complex`] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `f1:B->complex`]
          COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
        MP_TAC(ISPECL [`l:B ring`; `f2:B->complex`]
          COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
        ASM SET_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[CNJ_VSUM] THEN
      MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `f:B->complex` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[infinite_adele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
                    RESTRICTION_IN_EXTENSIONAL];
        ALL_TAC] THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      MP_TAC(CONV_RULE (ONCE_DEPTH_CONV ETA_CONV) (BETA_RULE (ISPECL
       [`complex_ring`; `euclidean:complex topology`;
        `product_topology (complex_embeddings l)
                          (\g:B->complex. euclidean:complex topology)`;
        `\i:B->complex z:(B->complex)->complex. z i`;
        `ring_homomorphism_extensions (k,l,complex_ring)
                                      ((h:A->B),(g:A->complex))`]
       CONTINUOUS_MAP_RING_SUM))) THEN
      ASM_SIMP_TAC[COMPLEX_RING_SUM; TOPOLOGICAL_RING_COMPLEX_RING] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\g:B->complex. euclidean:complex topology`;
                     `complex_embeddings (l:B ring)`; `e:B->complex`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
      ASM_MESON_TAC[]]) in
  let lemma_fin = prove
   (`!k:A ring l:B ring h.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> continuous_map (finite_adele_topology (ring_of_integers l),
                              finite_adele_topology (ring_of_integers k))
               (\a:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
                 RESTRICTION {p | prime_ideal (ring_of_integers k) p /\
                                  ~(p = {ring_0(ring_of_integers k)})}
                  (\p. ring_sum
                    (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                        {P | prime_ideal (ring_of_integers l) P /\
                             IMAGE (h:A->B) p SUBSET P}
                        (\P. algebra_trace
                              (fraction_ring(adic_completion_ring
                                              (ring_of_integers k) p),
                               fraction_ring(adic_completion_ring
                                              (ring_of_integers l) P))
                              (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p P)
                              (a P))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring)) /\
                  dedekind_domain(ring_of_integers(l:B ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    REWRITE_TAC[finite_adele_topology] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_FIBRED THEN
    EXISTS_TAC
     `\P. {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY];
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rand o concl)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET];
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_SUM THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY; IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                    `P:B->bool`] lemma_data) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
      EXISTS_TAC
       `adic_completion_field_topology (ring_of_integers l) (P:B->bool)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_PROJECTION THEN
        ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY];
        MATCH_MP_TAC CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_TRACE THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      MAP_EVERY X_GEN_TAC
       [`x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`; `p:A->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC IN_SUBRING_SUM THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS; IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                    `P:B->bool`] lemma_data) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC lemma_tint THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `adelic_trace (k:A ring,l:B ring) (h:A->B) =
    \x. (
               (\z:(B->complex)->complex.
                  RESTRICTION (complex_embeddings k)
                   (\g:A->complex. vsum (ring_homomorphism_extensions
                                          (k,l,complex_ring) ((h:A->B),g)) z))
         o FST) x,
        (
               (\a:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
                 RESTRICTION {p | prime_ideal (ring_of_integers k) p /\
                                  ~(p = {ring_0(ring_of_integers k)})}
                  (\p. ring_sum
                    (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                        {P | prime_ideal (ring_of_integers l) P /\
                             IMAGE (h:A->B) p SUBSET P}
                        (\P. algebra_trace
                              (fraction_ring(adic_completion_ring
                                              (ring_of_integers k) p),
                               fraction_ring(adic_completion_ring
                                              (ring_of_integers l) P))
                              (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p P)
                              (a P))))
         o SND) x`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    REWRITE_TAC[FORALL_PAIR_THM; adelic_trace; o_THM];
    ALL_TAC] THEN
  REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED; ETA_AX] THEN
  CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THENL
   [EXISTS_TAC `infinite_adele_topology (l:B ring)`;
    EXISTS_TAC `finite_adele_topology (ring_of_integers (l:B ring))`] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; lemma_inf; lemma_fin]);;
