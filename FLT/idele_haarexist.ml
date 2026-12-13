(* ========================================================================= *)
(* Existence of a Haar measure on the idele group of a number field:         *)
(*                                                                           *)
(*   - EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD:                               *)
(*     for a number field k, the unit group of the adele ring with the       *)
(*     idele topology has a Haar measure.                                    *)
(*                                                                           *)
(* The idele group is the product of the infinite ideles and the finite      *)
(* ideles. The finite part comes from the index content of the               *)
(* congruence unit subgroups (open and compact, a neighbourhood base of      *)
(* 1); the infinite part is the pushforward of a product, over one           *)
(* complex embedding of each conjugate pair, of Haar measures on the         *)
(* units of C or of the real line in C (densities from Lebesgue measure);    *)
(* the product measure of the two parts is a Haar measure of the product.    *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "FLT/adelichaar.ml";;
needs "FLT/ideleclass_haar.ml";;
needs "Multivariate/complex_ring.ml";;

(* ------------------------------------------------------------------------- *)
(* Local lemmas (in order): the units-group calculus of the density          *)
(* construction, the conjugation representatives and the infinite adele      *)
(* ring as a product ring and space, the finite-adele neighbourhood          *)
(* lemmas and the congruence units, the unit groups of C and of the real     *)
(* line in C, units of product rings, and the two product assemblies.        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD =
  let IHE_UNIT_MUL = prove
       (`!(mul:A->A->A) e x y a b.
           (!x y z. mul x (mul y z) = mul (mul x y) z) /\
           (!x. mul e x = x /\ mul x e = x) /\
           mul x a = e /\ mul a x = e /\ mul y b = e /\ mul b y = e
           ==> mul (mul x y) (mul b a) = e /\ mul (mul b a) (mul x y) = e`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `(mul:A->A->A) y (mul b a) = a /\ mul a (mul x y) = y`
        STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `!x y z. (mul:A->A->A) x (mul y z) = mul (mul x y) z` THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[]) in
  let IHE_UNITS_GROUP = prove
       (`!(mul:A->A->A) e s.
           (!x y z. mul x (mul y z) = mul (mul x y) z) /\
           (!x. mul e x = x /\ mul x e = x) /\
           e IN s /\ (!x y. x IN s /\ y IN s ==> mul x y IN s) /\
           (!g h. g IN s /\ mul g h = e /\ mul h g = e ==> h IN s)
           ==> group_carrier(group({g | g IN s /\ ?h. mul g h = e /\ mul h g =
             e},
                                   e,(\g. @h. mul g h = e /\ mul h g = e),mul))
                                     =
               {g | g IN s /\ ?h. mul g h = e /\ mul h g = e} /\
               group_id(group({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                              e,(\g. @h. mul g h = e /\ mul h g = e),mul)) = e
                                /\
               group_inv(group({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                               e,(\g. @h. mul g h = e /\ mul h g = e),mul)) =
               (\g. @h. mul g h = e /\ mul h g = e) /\
               group_mul(group({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                               e,(\g. @h. mul g h = e /\ mul h g = e),mul)) =
                                 mul`,
        REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "assoc") (CONJUNCTS_THEN2
         (LABEL_TAC "ident") (CONJUNCTS_THEN2 (LABEL_TAC "es") (CONJUNCTS_THEN2
         (LABEL_TAC "cl") (LABEL_TAC "invs"))))) THEN
        MP_TAC(fst(EQ_IMP_RULE
         (ISPEC `({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                  e,(\g. @h. mul g h = e /\ mul h g = e),mul):
                 (A->bool)#A#(A->A)#(A->A->A)`
         (CONJUNCT2 group_tybij)))) THEN
        ANTS_TAC THENL
         [ABBREV_TAC `i = \g:A. @h:A. (mul:A->A->A) g h = e /\ mul h g = e` THEN
          SUBGOAL_THEN
           `!g:A. (?h:A. (mul:A->A->A) g h = e /\ mul h g = e)
                  ==> mul g ((i:A->A) g) = e /\ mul (i g) g = e`
          (LABEL_TAC "sel") THENL
           [EXPAND_TAC "i" THEN REWRITE_TAC[] THEN GEN_TAC THEN
            DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
            ALL_TAC] THEN
          REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
           [ASM_REWRITE_TAC[]; EXISTS_TAC `e:A` THEN ASM_REWRITE_TAC[];
            X_GEN_TAC `x:A` THEN
            DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `y:A`)) THEN
            USE_THEN "sel" (MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL
             [EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
            CONJ_TAC THENL
             [USE_THEN "invs" MATCH_MP_TAC THEN EXISTS_TAC `x:A` THEN
              ASM_REWRITE_TAC[];
              EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]];
            MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
            DISCH_THEN(CONJUNCTS_THEN2
             (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `a:A`))
             (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:A`))) THEN
            CONJ_TAC THENL
             [USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              EXISTS_TAC `(mul:A->A->A) b a` THEN
              MATCH_MP_TAC IHE_UNIT_MUL THEN ASM_REWRITE_TAC[]];
            REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
            USE_THEN "assoc" (fun th -> REWRITE_TAC[th]);
            REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
            USE_THEN "ident" (fun th -> REWRITE_TAC[th]);
            X_GEN_TAC `x:A` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
            USE_THEN "sel" (fun th -> DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP
              th))
              THEN
            ASM_REWRITE_TAC[]];
          SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]) in
  let IHE_INVSEL = prove
   (`!(E:B->bool) (s:B->B).
          (!x. x IN E ==> s x IN E /\ s(s x) = x)
          ==> ?I. I SUBSET E /\ (!x. x IN E ==> x IN I \/ s x IN I) /\
                  (!x. x IN I /\ s x IN I ==> s x = x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?c:B->B. !x. x IN E ==> (c x = x \/ c x = s x) /\ c(s x) = c x`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `\x:B. @y. y = x \/ y = (s:B->B) x` THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THENL
       [CONV_TAC SELECT_CONV THEN MESON_TAC[];
        AP_TERM_TAC THEN ABS_TAC THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN E ==> (c:B->B) x IN E /\ c(c x) = c x`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `IMAGE (c:B->B) E` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(c:B->B) b = c a` (fun th -> ASM_MESON_TAC[th]) THEN
    SUBGOAL_THEN `(c:B->B) a IN E /\ c(c a) = c a /\ b IN E /\
                  c(s(c a)) = c(c a) /\
                  s(s(c a)) = c a /\ s(s b) = b`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:B->B) b = b \/ c b = s b` DISJ_CASES_TAC THENL
     [ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      SUBGOAL_THEN `b:B = (c:B->B) a` (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[]]) in
  let IHE_GBAR = prove
   (`!(k:A ring) g.
          g IN complex_embeddings k
          ==> RESTRICTION (ring_carrier k) (cnj o g) IN complex_embeddings k /\
              RESTRICTION (ring_carrier k)
                (cnj o RESTRICTION (ring_carrier k) (cnj o g)) = g`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[complex_embeddings;
      IN_ELIM_THM]) THEN
    REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION; o_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[CNJ_CNJ]) in
  let IHE_RR = prove
   (`!p. ring_carrier(subring_generated complex_ring {z | p ==> real z}) =
           {z | p ==> real z} /\
         ring_0(subring_generated complex_ring {z | p ==> real z}) = Cx(&0) /\
         ring_1(subring_generated complex_ring {z | p ==> real z}) = Cx(&1) /\
         ring_neg(subring_generated complex_ring {z | p ==> real z}) =
           (\z. --z) /\
         ring_add(subring_generated complex_ring {z | p ==> real z}) =
           (\z w. z + w) /\
         ring_mul(subring_generated complex_ring {z | p ==> real z}) =
           (\z w. z * w)`,
    GEN_TAC THEN
    SUBGOAL_THEN `{z | p ==> real z} subring_of complex_ring` ASSUME_TAC THENL
     [REWRITE_TAC[subring_of; COMPLEX_RING_CLAUSES; SUBSET; IN_ELIM_THM;
                  IN_UNIV] THEN
      MESON_TAC[REAL_CX; REAL_NEG; REAL_ADD; REAL_MUL];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES; FUN_EQ_THM]]) in
  let IHE_AISO = prove
   (`!(k:A ring) J s.
     (!g. RESTRICTION (ring_carrier k) (cnj o g) = s g) /\
     J SUBSET complex_embeddings k /\
     (!g. g IN complex_embeddings k ==> s g IN complex_embeddings k /\ s(s g) =
       g) /\
     (!g. g IN complex_embeddings k ==> g IN J \/ s g IN J) /\
     (!g. g IN J /\ s g IN J ==> s g = g)
     ==> ring_isomorphisms (infinite_adele_ring k,
            product_ring J
             (\g. subring_generated complex_ring {z | s g = g ==> real z}))
          ((\z. RESTRICTION J z),
           (\w. RESTRICTION (complex_embeddings k)
                  (\g. if g IN J then w g else cnj(w(s g)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[RING_ISOMORPHISMS; ring_homomorphism] THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING; PRODUCT_RING; IHE_RR] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; cartesian_product;
                IN_UNIV; RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN REPEAT CONJ_TAC THEN
    REPEAT STRIP_TAC THEN
    TRY(REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION] THEN
        NO_TAC) THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_REWRITE_TAC[REAL_CNJ] THEN ASM_MESON_TAC[];
      UNDISCH_TAC `EXTENSIONAL (complex_embeddings k) (x:(A->complex)->complex)`
      THEN DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [GSYM IN]) THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION] THEN
      DISCH_TAC THEN X_GEN_TAC `g:A->complex` THEN
      ASM_CASES_TAC `(g:A->complex) IN complex_embeddings k` THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(s:(A->complex)->(A->complex)) g IN J` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[CNJ_CNJ]];
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `(g:A->complex) IN J` THEN
      ASM_CASES_TAC `(s:(A->complex)->(A->complex)) g IN J` THEN
      ASM_SIMP_TAC[CNJ_CNJ] THEN
      (SUBGOAL_THEN `(s:(A->complex)->(A->complex)) g = g` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ASM_MESON_TAC[REAL_CNJ]]);
      UNDISCH_TAC `EXTENSIONAL J (y:(A->complex)->complex)` THEN
      DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [GSYM IN]) THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION] THEN
      DISCH_TAC THEN X_GEN_TAC `g:A->complex` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]]) in
  let IHE_AHOM = prove
   (`!(k:A ring) J s.
     (!g. RESTRICTION (ring_carrier k) (cnj o g) = s g) /\
     J SUBSET complex_embeddings k /\
     (!g. g IN complex_embeddings k ==> s g IN complex_embeddings k /\ s(s g) =
       g) /\
     (!g. g IN complex_embeddings k ==> g IN J \/ s g IN J) /\
     (!g. g IN J /\ s g IN J ==> s g = g)
     ==> homeomorphic_maps (infinite_adele_topology k,
            product_topology J
             (\g. subtopology euclidean {z | s g = g ==> real z}))
          ((\z. RESTRICTION J z),
           (\w. RESTRICTION (complex_embeddings k)
                  (\g. if g IN J then w g else cnj(w(s g)))))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IHE_AISO) THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN
    REWRITE_TAC[RING_ISOMORPHISMS; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
    THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace (infinite_adele_topology k) =
                  ring_carrier (infinite_adele_ring (k:A ring))` ASSUME_TAC
                    THENL
     [REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
        TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
      REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `topspace (product_topology J
         (\g. subtopology euclidean {z | (s:(A->complex)->(A->complex)) g = g
                                         ==> real z})) =
      ring_carrier (product_ring J
         (\g. subring_generated complex_ring {z | s g = g ==> real z}))`
    ASSUME_TAC THENL
     [REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; IHE_RR; o_DEF;
                  TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN; INTER_UNIV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[homeomorphic_maps] THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]
      THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [REWRITE_TAC[infinite_adele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN ASM_SMT_TAC[SUBSET];
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION J (z:(A->complex)->complex) IN
        ring_carrier (product_ring J (\g. subring_generated complex_ring
          {z | (s:(A->complex)->(A->complex)) g = g ==> real z}))`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[PRODUCT_RING; IHE_RR; cartesian_product; IN_ELIM_THM;
                  RESTRICTION] THEN
      DISCH_THEN(MP_TAC o SPEC `g:A->complex` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
      REWRITE_TAC[infinite_adele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]] THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]
      THEN
    SUBGOAL_THEN
     `!h. h IN J
          ==> continuous_map
               (product_topology J
                 (\g. subtopology euclidean
                    {z | (s:(A->complex)->(A->complex)) g = g ==> real z}),
                euclidean) (\w:(A->complex)->complex. w h)`
    ASSUME_TAC THENL
     [X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\g. subtopology euclidean
               {z | (s:(A->complex)->(A->complex)) g = g ==> real z}`;
        `J:(A->complex)->bool`; `h:A->complex`]
       CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY];
      ALL_TAC] THEN
    ASM_CASES_TAC `(g:A->complex) IN J` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[];
      SUBGOAL_THEN `(s:(A->complex)->(A->complex)) g IN J` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_CNJ_EUCLIDEAN THEN ASM_SIMP_TAC[]]]) in
  let IHE_ATOP = prove
   (`!k:A ring. topspace(infinite_adele_topology k) =
                ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:((A->complex)->complex)->bool) SUBSET t ==> t INTER s = s`) THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
    REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]) in
  let IHE_PF = prove
   (`!G H top top' (f:A->B) g m.
          haar_measure G top m /\ group_isomorphisms (G,H) (f,g) /\
          homeomorphic_maps (top,top') (f,g)
          ==> haar_measure H top' (pushforward_measure f (group_carrier H) m)`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[group_isomorphism; HOMEOMORPHIC_MAP_MAPS] THEN
    ASM_MESON_TAC[]) in
  let IHE_PTOP = prove
   (`!(J:K->bool) (p:K->bool).
          topspace (product_topology J
                     (\g. subtopology euclidean {z | p g ==> real z})) =
          ring_carrier (product_ring J
                     (\g. subring_generated complex_ring {z | p g ==> real
                       z}))`,
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; o_DEF; IHE_RR;
                TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN; INTER_UNIV]) in
  let IHE_F_TOPRING_MUL_HOMEO = prove
   (`!(r:A ring) top a.
          topological_ring r top /\ ring_unit r a
          ==> homeomorphic_map (top,top) (ring_mul r a)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_REWRITE_TAC[]
          THEN
      REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
      ALL_TAC] THEN
    REWRITE_TAC[homeomorphic_maps] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                 RING_MUL_LID]) in
  let IHE_F_FACT_SUC_IMAGE = prove
   (`!(r:A ring) s n. s subring_of r
       ==> IMAGE (ring_mul r (ring_of_num r (FACT(SUC n)))) s SUBSET
           IMAGE (ring_mul r (ring_of_num r (FACT n))) s`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul r (ring_of_num r (SUC n)) (x:A)` THEN CONJ_TAC THENL
     [REWRITE_TAC[FACT; RING_OF_NUM_MUL] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      REWRITE_TAC[RING_OF_NUM];
      ASM_MESON_TAC[subring_of; IN_SUBRING_NUM]]) in
  let IHE_F_MUL_IMAGE_OCS = prove
   (`!(r:A ring) top s c. topological_ring r top /\ ring_unit r c /\
       s subring_of r /\ open_in top s /\ compact_in top s
       ==> IMAGE (ring_mul r c) s subgroup_of ring_additive_group r /\
           open_in top (IMAGE (ring_mul r c) s) /\
           compact_in top (IMAGE (ring_mul r c) s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `homeomorphic_map (top,top) (ring_mul (r:A ring) c)`
    ASSUME_TAC THENL [ASM_MESON_TAC[IHE_F_TOPRING_MUL_HOMEO]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET topspace top` ASSUME_TAC THENL
     [ASM_MESON_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_MAP_OPENNESS; HOMEOMORPHIC_MAP_COMPACTNESS] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_additive_group (r:A ring)` THEN
    ASM_SIMP_TAC[SUBRING_IMP_SUBGROUP_ADDITIVE] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_MUL_RNEG; RING_MUL_RZERO]) in
  let IHE_F_FA_NUM_UNIT = prove
   (`!(k:A ring) n. number_field k /\ ~(n = 0)
       ==> ring_unit (finite_adele_ring (ring_of_integers k))
                     (ring_of_num (finite_adele_ring (ring_of_integers k)) n)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD; RING_OF_NUM;
                 RING_OF_NUM_EQ_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO]) in
  let IHE_F_FA_RING_OF_NUM = prove
   (`!(r:A ring) m.
          ring_of_num (finite_adele_ring r) m =
          RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
           (\P. ring_of_num (fraction_ring(adic_completion_ring r P)) m)`,
    GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num; FINITE_ADELE_RING] THEN BETA_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN BETA_TAC THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  let IHE_F_FACT_IN_IDEAL_POW = prove
   (`!(r:A ring) P N.
          ring_ideal r P /\ FINITE(ring_carrier(quotient_ring r P))
          ==> ?m. !n. m <= n ==> ring_of_num r (FACT n) IN ideal_pow r P N`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `quotient_ring r (P:A->bool)` RING_CHAR_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `c = ring_char(quotient_ring r (P:A->bool))` THEN DISCH_TAC THEN
    EXISTS_TAC `c EXP N` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `c EXP N`] DIVIDES_FACT) THEN
    ASM_SIMP_TAC[LE_1; EXP_EQ_0] THEN
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
    SUBGOAL_THEN
     `!m p. ring_of_num r (m EXP p) = ring_pow r (ring_of_num (r:A ring) m) p`
    ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[EXP; ring_pow; RING_OF_NUM_1; RING_OF_NUM_MUL];
      ASM_REWRITE_TAC[RING_OF_NUM_MUL]] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_OF_NUM; RING_POW_IN_IDEAL_POW;
                 GSYM RING_CHAR_QUOTIENT_RING_DIVIDES; DIVIDES_REFL]) in
  let IHE_F_ADIC_COMPONENT = prove
   (`!(r:A ring) P N m b.
          ring_ideal r P /\ ring_of_num r m IN ideal_pow r P N /\
          b IN ring_carrier(adic_completion_ring r P)
          ==> ring_sub (fraction_ring(adic_completion_ring r P))
               (ring_0 (fraction_ring(adic_completion_ring r P)))
               (ring_mul (fraction_ring(adic_completion_ring r P))
                 (ring_of_num (fraction_ring(adic_completion_ring r P)) m)
                 (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a} b))
              IN IMAGE (ring_fractionate (adic_completion_ring r P)
                          {a | ring_regular (adic_completion_ring r P) a})
                       (ideal_pow (adic_completion_ring r P)
                         (ideal_generated (adic_completion_ring r P)
                           (IMAGE (adic_completion_ring_map r P) P)) N)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `s = adic_completion_ring (r:A ring) P` THEN
    ABBREV_TAC `f = ring_fractionate (s:(num->A->bool) ring) {a | ring_regular s
        a}` THEN
    SUBGOAL_THEN `ring_homomorphism (s,fraction_ring s)
                    (f:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     (fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
       [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
        RING_HOMOMORPHISM_RING_OF_NUM]) THENL
     [EXPAND_TAC "f" THEN REWRITE_TAC[fraction_ring] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
      REWRITE_TAC[RING_MULTSYS_REGULAR];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (r,s) (adic_completion_ring_map r
        (P:A->bool))`
     (fun th -> ASSUME_TAC th THEN
                ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)) THENL
     [EXPAND_TAC "s" THEN MATCH_MP_TAC
         RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (adic_completion_ring_map r P) (P:A->bool) SUBSET
        ring_carrier s`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (is_comb o concl)) THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num s m IN ideal_pow s (ideal_generated s
                    (IMAGE (adic_completion_ring_map r P) (P:A->bool))) N`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:(num->A->bool) ring`;
        `adic_completion_ring_map r (P:A->bool)`; `P:A->bool`;
        `ideal_generated s (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
        `N:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
       [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `ring_of_num r m:A`) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_sub s (ring_0 s) (ring_mul s (ring_of_num s m)
        (b:num->A->bool))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_0; RING_MUL; RING_OF_NUM];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; IN_RING_IDEAL_0] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
          ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]]) in
  let IHE_F_NBHD_COMPONENT = prove
   (`!(r:A ring) P w.
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          FINITE(ring_carrier(quotient_ring r P)) /\
          open_in (adic_completion_field_topology r P) w /\
          ring_0 (fraction_ring (adic_completion_ring r P)) IN w
          ==> ?m. !n a. m <= n /\
                        a IN IMAGE (ring_fractionate (adic_completion_ring r P)
                                     {a | ring_regular (adic_completion_ring r
                                         P) a})
                                   (ring_carrier(adic_completion_ring r P))
                        ==> ring_mul (fraction_ring (adic_completion_ring r P))
                             (ring_of_num (fraction_ring (adic_completion_ring r
                                 P))
                               (FACT n)) a IN w`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
      `w:((num->A->bool)#(num->A->bool)->bool)->bool`;
      `ring_0 (fraction_ring (adic_completion_ring (r:A ring) P))`]
     ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `N:num`] IHE_F_FACT_IN_IDEAL_POW)
      THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `a:(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:num->A->bool` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))
         THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `N:num`) THEN REWRITE_TAC[LE_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM; fraction_ring] THEN
      MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN
      ASM_REWRITE_TAC[RING_MULTSYS_REGULAR];
      MATCH_MP_TAC IHE_F_ADIC_COMPONENT THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]]) in
  let IHE_F_NBHD = prove
   (`!k:A ring. number_field k
     ==> !v. open_in (finite_adele_topology (ring_of_integers k)) v /\
             ring_0 (finite_adele_ring (ring_of_integers k)) IN v
             ==> ?n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                      (ring_of_num (finite_adele_ring (ring_of_integers k))
                                   (FACT n)))
                     (integral_finite_adeles (ring_of_integers k)) SUBSET v`,
    X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
    X_GEN_TAC `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC
        THENL
     [ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))` o
      GEN_REWRITE_RULE I [MATCH_MP OPEN_IN_FINITE_ADELE_TOPOLOGY
        (ASSUME `dedekind_domain (ring_of_integers (k:A ring))`)]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `w:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "open") (CONJUNCTS_THEN2 (LABEL_TAC "fin")
       (CONJUNCTS_THEN2 (LABEL_TAC "zero" o BETA_RULE o
          REWRITE_RULE[FINITE_ADELE_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                       IN_ELIM_THM])
        (LABEL_TAC "sub"))))) THEN
    SUBGOAL_THEN
     `!P. ?m. prime_ideal (ring_of_integers k) P /\
              ~(P = {ring_0 (ring_of_integers (k:A ring))})
              ==> !n a. m <= n /\
                    a IN IMAGE
                     (ring_fractionate (adic_completion_ring (ring_of_integers
                         k) P)
                      {a | ring_regular (adic_completion_ring (ring_of_integers
                          k) P) a})
                     (ring_carrier(adic_completion_ring (ring_of_integers k) P))
                    ==> ring_mul
                         (fraction_ring (adic_completion_ring (ring_of_integers
                             k) P))
                         (ring_of_num
                           (fraction_ring (adic_completion_ring
                               (ring_of_integers k) P))
                           (FACT n)) a IN w P`
    MP_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      STRIP_TAC THEN MATCH_MP_TAC IHE_F_NBHD_COMPONENT THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `M:(A->bool)->num` (LABEL_TAC "M"))] THEN
    SUBGOAL_THEN
     `?a. !P. prime_ideal (ring_of_integers k) P /\
              ~(P = {ring_0 (ring_of_integers (k:A ring))}) /\
              ~(w P = IMAGE
                       (ring_fractionate (adic_completion_ring (ring_of_integers
                           k) P)
                        {a | ring_regular (adic_completion_ring
                            (ring_of_integers k) P) a})
                       (ring_carrier (adic_completion_ring (ring_of_integers k)
                           P)))
              ==> (M:(A->bool)->num) P <= a`
    (X_CHOOSE_THEN `n:num` (LABEL_TAC "bd")) THENL
     [REMOVE_THEN "fin" (MP_TAC o MATCH_MP (ISPEC `M:(A->bool)->num`
         FINITE_IMAGE)) THEN
      REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `n:num` THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "x" o CONJUNCT2) THEN
    REMOVE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[FINITE_ADELE_RING; IHE_F_FA_RING_OF_NUM] THEN BETA_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN BETA_TAC THEN
    REMOVE_THEN "x" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ASM_CASES_TAC
     `w (P:A->bool) =
      IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers (k:A
          ring)) P)
              {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                  a})
            (ring_carrier (adic_completion_ring (ring_of_integers k) P))` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_SIMP_TAC[SUBRING_ADIC_COMPLETION_INTEGERS; IN_SUBRING_NUM];
      REMOVE_THEN "M" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let IHE_CMP = prove
   (`!(k:K->bool) (tops:K->A topology) (X:K->A->bool) (u:K->A->bool)
      (w:K->A->bool) (v:(K->A)->bool) (x:K->A).
       (!i. i IN k ==> open_in (tops i) (w i) /\ u i SUBSET X i /\
                       u i SUBSET w i /\
                       open_in (subtopology (tops i) (X i)) (u i)) /\
       open_in (restricted_product_topology k (\i. subtopology (tops i) (X i))
                                            u) v /\
       x IN v /\ x IN cartesian_product k u
       ==> ?s. open_in (restricted_product_topology k tops w) s /\ x IN s /\
               s INTER cartesian_product k u SUBSET v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K->bool`; `\i. subtopology ((tops:K->A topology) i)
      ((X:K->A->bool) i)`; `u:K->A->bool`; `v:(K->A)->bool`]
      OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:K->A`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `vv:K->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!i. ?t. i IN k ==> open_in ((tops:K->A topology) i) t /\
                          (vv:K->A->bool) i = t INTER X i` MP_TAC THENL
     [X_GEN_TAC `i:K` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      DISCH_TAC THEN REWRITE_TAC[GSYM OPEN_IN_SUBTOPOLOGY] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
    X_GEN_TAC `t:K->A->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `cartesian_product k (\i. if (vv:K->A->bool) i = u i
                                         then (w:K->A->bool) i else t i)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
      CONJ_TAC THENL
       [X_GEN_TAC `i:K` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[];
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          FINITE_SUBSET)) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; SUBSET; IN_INTER]) THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SMT_TAC[IN_INTER];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; SUBSET; IN_INTER]) THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; SUBSET; IN_INTER] THEN
      X_GEN_TAC `y:K->A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (fun t -> t = `v:(K->A)->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `i:K`)) THEN ASM_REWRITE_TAC[] THEN
      BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[IN_INTER] THEN
      ASM_MESON_TAC[]]) in
  let IHE_UCS = prove
   (`!(R:B ring) (S:B->bool) (c:B).
       S subring_of R /\ c IN S
       ==> {x | ring_unit (subring_generated R S) x /\
                ring_sub R x (ring_1 R) IN IMAGE (ring_mul R c) S}
           subgroup_of unit_group R`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    SUBGOAL_THEN `!z:B. z IN S ==> z IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_UNIT_1; RING_INV_1] THEN
      ASM_SIMP_TAC[IN_SUBRING_1; RING_SUB_REFL; RING_1] THEN
      EXISTS_TAC `ring_0 R:B` THEN ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL_RZERO];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[RING_UNIT_INV; RING_INV_INV] THEN
      EXISTS_TAC `ring_neg R (ring_mul R (ring_inv R x) (a:B))` THEN
      ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_MUL] THEN
      SUBGOAL_THEN `ring_mul R (ring_inv R x) (x:B) = ring_1 R` MP_TAC THENL
       [ASM_MESON_TAC[RING_MUL_LINV]; ALL_TAC] THEN
      UNDISCH_TAC `ring_sub R x (ring_1 R) = ring_mul R (c:B) a` THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier R /\ ring_inv R x IN ring_carrier R /\
                    a IN ring_carrier R /\ c IN ring_carrier R`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SPEC_TAC(`ring_inv R (x:B)`,`y:B`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_neg R (ring_mul R (y:B) (ring_mul R c a))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[RING_RULE
       `!R (c:B) a y. c IN ring_carrier R /\ a IN ring_carrier R /\
         y IN ring_carrier R ==> ring_mul R c (ring_neg R (ring_mul R y a)) =
         ring_neg R (ring_mul R y (ring_mul R c a))`]] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_sub R (y:B) (ring_mul R y x)` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_MESON_TAC[RING_RULE
       `!R (x:B) y. x IN ring_carrier R /\ y IN ring_carrier R ==>
         ring_sub R y (ring_mul R y x) =
         ring_neg R (ring_mul R y (ring_sub R x (ring_1 R)))`]];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `b:B`
         STRIP_ASSUME_TAC)))
      THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_INV_MUL; IN_SUBRING_MUL] THEN
      EXISTS_TAC `ring_add R (ring_add R a b) (ring_mul R a (ring_mul R c b))
                  :B` THEN
      ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL] THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier R /\ y IN ring_carrier R /\
                    a IN ring_carrier R /\ b IN ring_carrier R /\
                    c IN ring_carrier R` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `ring_sub R x (ring_1 R) = ring_mul R (c:B) a` THEN
      UNDISCH_TAC `ring_sub R y (ring_1 R) = ring_mul R (c:B) b` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_add R (ring_add R (ring_mul R c a) (ring_mul R c b))
                  (ring_mul R (ring_mul R c a) (ring_mul R (c:B) b))` THEN
      CONJ_TAC THENL
       [REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
        ASM_MESON_TAC[RING_RULE
         `!R (x:B) y. x IN ring_carrier R /\ y IN ring_carrier R ==>
           ring_sub R (ring_mul R x y) (ring_1 R) =
           ring_add R (ring_add R (ring_sub R x (ring_1 R))
                                  (ring_sub R y (ring_1 R)))
             (ring_mul R (ring_sub R x (ring_1 R)) (ring_sub R y (ring_1 R)))`];
        ASM_MESON_TAC[RING_RULE
         `!R (a:B) b c. a IN ring_carrier R /\ b IN ring_carrier R /\
           c IN ring_carrier R ==>
           ring_add R (ring_add R (ring_mul R c a) (ring_mul R c b))
             (ring_mul R (ring_mul R c a) (ring_mul R c b)) =
           ring_mul R c (ring_add R (ring_add R a b)
                                    (ring_mul R a (ring_mul R c b)))`]]]) in
  let IHE_NBG = prove
   (`!(r:A ring) v.
       dedekind_domain r /\
       (!w. open_in (finite_adele_topology r) w /\
            ring_0 (finite_adele_ring r) IN w
            ==> ?n. IMAGE (ring_mul (finite_adele_ring r)
                            (ring_of_num (finite_adele_ring r) (FACT n)))
                          (integral_finite_adeles r) SUBSET w) /\
       open_in (finite_idele_topology r) v /\ ring_1 (finite_adele_ring r) IN v
       ==> ?n. {x | ring_unit (subring_generated (finite_adele_ring r)
                                 (integral_finite_adeles r)) x /\
                    ring_sub (finite_adele_ring r) x (ring_1 (finite_adele_ring
                      r))
                    IN IMAGE (ring_mul (finite_adele_ring r)
                               (ring_of_num (finite_adele_ring r) (FACT n)))
                             (integral_finite_adeles r)} SUBSET v`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?s. open_in (finite_adele_topology (r:A ring)) s /\
          ring_1 (finite_adele_ring r) IN s /\
          s INTER {x | ring_unit (subring_generated (finite_adele_ring r)
                                 (integral_finite_adeles r)) x} SUBSET v`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES; SET_RULE
       `!s:B->bool. {x | x IN s} = s`] THEN
      REWRITE_TAC[finite_adele_topology] THEN MATCH_MP_TAC IHE_CMP THEN
      EXISTS_TAC `\P. {x | ring_unit (fraction_ring (adic_completion_ring
                        (r:A ring) P)) x}` THEN BETA_TAC THEN
      REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS;
                   ADIC_COMPLETION_FIELD_TOPOLOGY];
      UNDISCH_TAC `open_in (finite_idele_topology (r:A ring)) v` THEN
      REWRITE_TAC[finite_idele_topology] THEN DISCH_THEN ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM RING_UNIT_INTEGRAL_FINITE_ADELES; SET_RULE
       `!s:B->bool. x IN s <=> x IN {y | y IN s}`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[RING_UNIT_SUBRING_GENERATED; INTEGRAL_FINITE_ADELES_SUBRING;
               IN_SUBRING_1; RING_UNIT_1; RING_INV_1]];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP TOPOLOGICAL_RING_FINITE_ADELE_RING
       (ASSUME `dedekind_domain (r:A ring)`)) THEN
    REWRITE_TAC[TOPOLOGICAL_RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{x | x IN topspace (finite_adele_topology (r:A ring)) /\
           ring_add (finite_adele_ring r) (ring_1 (finite_adele_ring r)) x
           IN s}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `finite_adele_topology (r:A ring)` THEN
        ASM_REWRITE_TAC[ETA_AX] THEN
        MP_TAC(ISPECL [`ring_additive_group(finite_adele_ring(r:A ring))`;
                       `finite_adele_topology(r:A ring)`;
                       `ring_1(finite_adele_ring(r:A ring))`]
               TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
        ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1] THEN
        SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
        REWRITE_TAC[IN_ELIM_THM] THEN
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[CONJUNCT1(REWRITE_RULE[topological_group]
          th)]) THEN
        ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_0; RING_ADD_RZERO; RING_1]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `x IN ring_carrier (finite_adele_ring (r:A ring))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_SUBRING_GENERATED;
                    INTEGRAL_FINITE_ADELES_SUBRING; subring_of; SUBSET];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_sub (finite_adele_ring r) x (ring_1 (finite_adele_ring (r:A ring)))`
     o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    SUBGOAL_THEN `ring_add (finite_adele_ring (r:A ring)) (ring_1
      (finite_adele_ring r))
      (ring_sub (finite_adele_ring r) x (ring_1 (finite_adele_ring r))) =
      x` (fun th -> ASM_MESON_TAC[th]) THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (fun th ->
      can (find_term ((=) `ring_carrier (finite_adele_ring (r:A ring))`))
        (concl th))) THEN
    MP_TAC(ISPEC `finite_adele_ring (r:A ring)` (RING_RULE
     `!R (x:B). x IN ring_carrier R ==>
        ring_add R (ring_1 R) (ring_sub R x (ring_1 R)) = x`)) THEN
    MESON_TAC[]) in
  let IHE_UOC = prove
   (`!(k:A ring) n.
       number_field k
       ==> open_in (finite_idele_topology (ring_of_integers k))
            {x | ring_unit (subring_generated
                   (finite_adele_ring (ring_of_integers k))
                   (integral_finite_adeles (ring_of_integers k))) x /\
                 ring_sub (finite_adele_ring (ring_of_integers k)) x
                   (ring_1 (finite_adele_ring (ring_of_integers k))) IN
                 IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                   (ring_of_num (finite_adele_ring (ring_of_integers k))
                     (FACT n)))
                 (integral_finite_adeles (ring_of_integers k))} /\
           compact_in (finite_idele_topology (ring_of_integers k))
            {x | ring_unit (subring_generated
                   (finite_adele_ring (ring_of_integers k))
                   (integral_finite_adeles (ring_of_integers k))) x /\
                 ring_sub (finite_adele_ring (ring_of_integers k)) x
                   (ring_1 (finite_adele_ring (ring_of_integers k))) IN
                 IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                   (ring_of_num (finite_adele_ring (ring_of_integers k))
                     (FACT n)))
                 (integral_finite_adeles (ring_of_integers k))}`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC `r = ring_of_integers (k:A ring)` THEN
    SUBGOAL_THEN `dedekind_domain (r:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN `!P. prime_ideal r P /\ ~(P = {ring_0 r})
                      ==> FINITE(ring_carrier(quotient_ring (r:A ring) P))`
    ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN ASM_MESON_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      ALL_TAC] THEN
    ABBREV_TAC `V = IMAGE (ring_mul (finite_adele_ring r)
                      (ring_of_num (finite_adele_ring r) (FACT n)))
                    (integral_finite_adeles (r:A ring))` THEN
    SUBGOAL_THEN `open_in (finite_adele_topology r) V /\
                  compact_in (finite_adele_topology (r:A ring)) V`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN
      MP_TAC(ISPECL [`finite_adele_ring (r:A ring)`; `finite_adele_topology
        (r:A ring)`; `integral_finite_adeles (r:A ring)`;
        `ring_of_num (finite_adele_ring r) (FACT n):(A->bool)->(num->A->bool)#
         (num->A->bool)->bool`] IHE_F_MUL_IMAGE_OCS) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
        INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
        COMPACT_IN_INTEGRAL_FINITE_ADELES] THEN
      EXPAND_TAC "r" THEN MATCH_MP_TAC IHE_F_FA_NUM_UNIT THEN
      ASM_REWRITE_TAC[FACT_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (finite_idele_topology r,finite_adele_topology
      r)
       (\x. ring_sub (finite_adele_ring r) x
              (ring_1 (finite_adele_ring (r:A ring))))` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP TOPOLOGICAL_RING_FINITE_ADELE_RING
        (ASSUME `dedekind_domain (r:A ring)`)) THEN
      REWRITE_TAC[TOPOLOGICAL_RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_additive_group(finite_adele_ring(r:A ring))`;
                     `finite_adele_topology(r:A ring)`;
                     `ring_neg (finite_adele_ring r)
                       (ring_1(finite_adele_ring(r:A ring)))`]
             TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_1; RING_NEG] THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP o
        CONJUNCT1 o CONJUNCT2) THEN
      SUBGOAL_THEN
       `(\x. ring_sub (finite_adele_ring r) x
               (ring_1 (finite_adele_ring (r:A ring)))) =
        (\x. ring_add (finite_adele_ring r) x
               (ring_neg (finite_adele_ring r) (ring_1 (finite_adele_ring r))))
        o (\x. x)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; ring_sub]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `finite_adele_topology (r:A ring)` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_FINITE_IDELE_INCLUSION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | ring_unit (subring_generated (finite_adele_ring r)
                       (integral_finite_adeles r)) x /\
           ring_sub (finite_adele_ring r) x (ring_1 (finite_adele_ring r))
           IN V} =
      {x | ring_unit (subring_generated (finite_adele_ring r)
                       (integral_finite_adeles (r:A ring))) x} INTER
      {x | x IN topspace (finite_idele_topology r) /\
           (\x. ring_sub (finite_adele_ring r) x
                  (ring_1 (finite_adele_ring r))) x IN V}`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_FINITE_IDELE_TOPOLOGY; EXTENSION; IN_INTER;
        IN_ELIM_THM; RING_UNIT_SUBRING_GENERATED;
        INTEGRAL_FINITE_ADELES_SUBRING] THEN MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTER THEN
      ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_IDELES] THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `finite_adele_topology (r:A ring)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN
      ASM_SIMP_TAC[COMPACT_IN_INTEGRAL_FINITE_IDELES] THEN
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `finite_adele_topology (r:A ring)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY]]) in
  let IHE_FIN = prove
   (`!k:A ring.
       number_field k
       ==> ?m. haar_measure (unit_group(finite_adele_ring(ring_of_integers k)))
                            (finite_idele_topology(ring_of_integers k)) m`,
    X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`unit_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
      `finite_idele_topology(ring_of_integers(k:A ring))`;
      `\n. {x | ring_unit (subring_generated
                  (finite_adele_ring (ring_of_integers (k:A ring)))
                  (integral_finite_adeles (ring_of_integers k))) x /\
                ring_sub (finite_adele_ring (ring_of_integers k)) x
                  (ring_1 (finite_adele_ring (ring_of_integers k))) IN
                IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                  (ring_of_num (finite_adele_ring (ring_of_integers k))
                    (FACT n)))
                (integral_finite_adeles (ring_of_integers k))}`]
     HAAR_MEASURE_INDEX_CONTENT) THEN
    ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
    BETA_TAC THEN
    SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC
    THENL [ASM_MESON_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_FINITE_IDELES;
      HAUSDORFF_SPACE_FINITE_IDELE_TOPOLOGY;
      SECOND_COUNTABLE_FINITE_IDELE_TOPOLOGY; COUNTABLE_RING_OF_INTEGERS;
      IHE_UOC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC IHE_UCS THEN
      SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBRING; IN_SUBRING_NUM];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`finite_adele_ring(ring_of_integers(k:A ring))`;
                     `integral_finite_adeles(ring_of_integers(k:A ring))`;
                     `n:num`] IHE_F_FACT_SUC_IMAGE) THEN
      REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING] THEN SET_TAC[];
      X_GEN_TAC `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
      REWRITE_TAC[UNIT_GROUP] THEN STRIP_TAC THEN
      MATCH_MP_TAC IHE_NBG THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IHE_F_NBHD THEN ASM_REWRITE_TAC[]]) in
  let IHE_COMP2 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                      (ISPEC `euclidean:(complex)topology` CONTINUOUS_MAP_ID))
                        in
  let IHE_PC = prove
   (`!g:complex. ?P:real^2^2.
        (!c:complex. g * c = P ** c /\ c * g = P ** c) /\
        abs(det P) = abs((g:complex)$1 pow 2 + g$2 pow 2)`,
    GEN_TAC THEN
    EXISTS_TAC `vector[vector[(g:complex)$1; --(g$2)];
                       vector[g$2; g$1]]:real^2^2` THEN
    CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
      SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2;
               VECTOR_2] THEN
      REWRITE_TAC[complex_mul; complex; RE_DEF; IM_DEF; VECTOR_2] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[DET_2; VECTOR_2] THEN AP_TERM_TAC THEN CONV_TAC REAL_RING]) in
  let IHE_CU = prove
   (`?m:complex measure_space.
        haar_measure (unit_group complex_ring)
                     (subtopology euclidean {z | ring_unit complex_ring z}) m`,
    MP_TAC(BETA_RULE(ISPECL
     [`( * ):complex->complex->complex`; `Cx(&1)`; `\x:complex. x`;
      `\z:complex. z$1 pow 2 + z$2 pow 2`]
     EXISTS_HAAR_MEASURE_UNIT_SUBGROUP_PUSHFORWARD_EQ_DENSITY)) THEN
    REWRITE_TAC[IMAGE_ID; IN_UNIV; BILINEAR_COMPLEX_MUL; COMPLEX_MUL_ASSOC;
                COMPLEX_MUL_LID; COMPLEX_MUL_RID; LINEAR_ID] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[complex_mul; complex; RE_DEF; IM_DEF; VECTOR_2] THEN
        CONV_TAC REAL_RING;
        REWRITE_TAC[CX_DEF; complex; VECTOR_2] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        REPEAT(FIRST[MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
                     MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC]) THEN
        REWRITE_TAC[IHE_COMP2];
        MESON_TAC[IHE_PC];
        MESON_TAC[IHE_PC]];
      ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`; `Cx(&1)`; `(:complex)`]
      IHE_UNITS_GROUP) THEN
    REWRITE_TAC[IN_UNIV; COMPLEX_MUL_ASSOC; COMPLEX_MUL_LID; COMPLEX_MUL_RID]
      THEN
    SUBGOAL_THEN `{g:complex | ?h. g * h = Cx(&1) /\ h * g = Cx(&1)} =
                  {z | ring_unit complex_ring z}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; ring_unit; COMPLEX_RING_CLAUSES;
                  IN_UNIV] THEN MESON_TAC[COMPLEX_MUL_SYM];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu:complex measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    EXISTS_TAC `pushforward_measure (\x:complex. x)
                  (group_carrier(unit_group complex_ring)) mu` THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    FIRST_X_ASSUM(fun th -> MAP_EVERY EXISTS_TAC
      [rand(rator(rator(concl th))); rand(rator(concl th))] THEN
      ASSUME_TAC th) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `\x:complex. x` THEN
      ASM_REWRITE_TAC[group_isomorphisms; GROUP_HOMOMORPHISM; UNIT_GROUP;
                      IMAGE_ID; SUBSET_REFL; COMPLEX_RING_CLAUSES];
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `\x:complex. x` THEN
      REWRITE_TAC[HOMEOMORPHIC_MAPS_ID]]) in
  let IHE_PR = prove
   (`!a:real. ?P:real^1^1.
        (!c:real^1. Cx a * Cx(drop c) = Cx(drop(P ** c)) /\
                    Cx(drop c) * Cx a = Cx(drop(P ** c))) /\
        abs(det P) = abs(norm(Cx a))`,
    GEN_TAC THEN EXISTS_TAC `(lambda i j. a):real^1^1` THEN
    REWRITE_TAC[DET_1; COMPLEX_NORM_CX; REAL_ABS_ABS] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_1; ARITH; matrix_vector_mul; drop;
             SUM_SING_NUMSEG] THEN
    REWRITE_TAC[GSYM CX_MUL; REAL_MUL_SYM]) in
  let IHE_RU = prove
   (`?m:complex measure_space.
        haar_measure (unit_group (subring_generated complex_ring {z | real z}))
          (subtopology (subtopology euclidean {z | real z})
             {y | ring_unit (subring_generated complex_ring {z | real z}) y})
               m`,
    SUBGOAL_THEN `IMAGE (\x:real^1. Cx(drop x)) (:real^1) = {z | real z}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_ELIM_THM; REAL_EXISTS] THEN
      MESON_TAC[LIFT_DROP];
      ALL_TAC] THEN
    SUBGOAL_THEN `!g h:complex. real g /\ g * h = Cx(&1) /\ h * g = Cx(&1)
                                ==> real h` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `h = inv(g:complex)` SUBST1_TAC THENL
       [UNDISCH_TAC `(g:complex) * h = Cx(&1)` THEN CONV_TAC COMPLEX_FIELD;
        ASM_SIMP_TAC[REAL_INV]];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`( * ):complex->complex->complex`; `Cx(&1)`; `\x:real^1. Cx(drop x)`;
      `\z:complex. norm z`]
     EXISTS_HAAR_MEASURE_UNIT_SUBGROUP_PUSHFORWARD_EQ_DENSITY)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; BILINEAR_COMPLEX_MUL; COMPLEX_MUL_ASSOC;
                    COMPLEX_MUL_LID; COMPLEX_MUL_RID; REAL_CX; REAL_MUL;
                    COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM;
                    CX_INJ; DROP_EQ] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
        ACCEPT_TAC(BETA_RULE(MATCH_MP CONTINUOUS_MAP_NORM
          (ISPEC `euclidean:(complex)topology` CONTINUOUS_MAP_ID)));
        REWRITE_TAC[REAL_EXISTS] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[IHE_PR];
        REWRITE_TAC[REAL_EXISTS] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[IHE_PR]];
      ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`; `Cx(&1)`;
                   `{z:complex | real z}`] IHE_UNITS_GROUP) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; COMPLEX_MUL_ASSOC; COMPLEX_MUL_LID;
                    COMPLEX_MUL_RID; REAL_CX; REAL_MUL] THEN
    SUBGOAL_THEN
     `{g:complex | real g /\ ?h. g * h = Cx(&1) /\ h * g = Cx(&1)} =
      {y | ring_unit (subring_generated complex_ring {z | real z}) y}`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_unit; REWRITE_RULE[] (SPEC `T` IHE_RR); EXTENSION;
                  IN_ELIM_THM] THEN ASM_MESON_TAC[COMPLEX_MUL_SYM];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu:complex measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    SUBGOAL_THEN
     `subtopology (subtopology euclidean {z | real z})
        {y | ring_unit (subring_generated complex_ring {z | real z}) y} =
      subtopology euclidean
        {y | ring_unit (subring_generated complex_ring {z | real z}) y}`
    SUBST1_TAC THENL
     [REWRITE_TAC[SUBTOPOLOGY_SUBTOPOLOGY] THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; ring_unit;
                  REWRITE_RULE[] (SPEC `T` IHE_RR)] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `pushforward_measure (\x:complex. x)
       (group_carrier(unit_group (subring_generated complex_ring
         {z | real z}))) mu` THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    FIRST_X_ASSUM(fun th -> MAP_EVERY EXISTS_TAC
      [rand(rator(rator(concl th))); rand(rator(concl th))] THEN
      ASSUME_TAC th) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `\x:complex. x` THEN
      ASM_REWRITE_TAC[group_isomorphisms; GROUP_HOMOMORPHISM; UNIT_GROUP;
                      IMAGE_ID; SUBSET_REFL;
                      REWRITE_RULE[] (SPEC `T` IHE_RR)];
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `\x:complex. x` THEN
      REWRITE_TAC[HOMEOMORPHIC_MAPS_ID]]) in
  let IHE_FAC = prove
   (`!p. ?m. haar_measure
               (unit_group (subring_generated complex_ring {z | p ==> real z}))
               (subtopology (subtopology euclidean {z | p ==> real z})
                 {y | ring_unit
                       (subring_generated complex_ring {z | p ==> real z}) y})
               (m:complex measure_space) /\
             second_countable
               (subtopology (subtopology euclidean {z | p ==> real z})
                 {y | ring_unit
                       (subring_generated complex_ring {z | p ==> real z}) y}
                :complex topology)`,
    GEN_TAC THEN REWRITE_TAC[LEFT_EXISTS_AND_THM] THEN CONJ_TAC THENL
     [ALL_TAC;
      SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; SECOND_COUNTABLE_EUCLIDEAN]] THEN
    BOOL_CASES_TAC `p:bool` THEN REWRITE_TAC[IHE_RU] THEN
    REWRITE_TAC[UNIV_GSPEC; SUBTOPOLOGY_UNIV] THEN
    SUBGOAL_THEN `subring_generated complex_ring (:complex) = complex_ring`
    SUBST1_TAC THENL
     [MESON_TAC[SUBRING_GENERATED_RING_CARRIER; COMPLEX_RING_CLAUSES];
      REWRITE_TAC[IHE_CU]]) in
  let IHE_UT = prove
   (`!(r:A ring) (r':B ring) top top' f g.
       topspace top = ring_carrier r /\ topspace top' = ring_carrier r' /\
       ring_isomorphisms (r,r') (f,g) /\ homeomorphic_maps (top,top') (f,g)
       ==> group_isomorphisms (unit_group r,unit_group r') (f,g) /\
           homeomorphic_maps (subtopology top {x | ring_unit r x},
                              subtopology top' {y | ring_unit r' y}) (f,g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
      THEN
    SUBGOAL_THEN `(!x. ring_unit r x ==> ring_unit r' ((f:A->B) x)) /\
                  (!y. ring_unit r' y ==> ring_unit r ((g:B->A) y))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ring_unit] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_isomorphisms; GROUP_HOMOMORPHISM; UNIT_GROUP;
                  SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ring_unit];
      MATCH_MP_TAC HOMEOMORPHIC_MAPS_SUBTOPOLOGIES_ALT THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
      ASM_MESON_TAC[]]) in
  let IHE_UPG = prove
   (`!(J:K->bool) (r:K->B ring).
       group_isomorphisms (product_group J (\i. unit_group (r i)),
                           unit_group (product_ring J r))
                          ((\x. x),(\x. x))`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `{y | ring_unit (product_ring J r) y} =
                  cartesian_product J (\i. {y | ring_unit ((r:K->B ring) i) y})`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; RING_UNIT_PRODUCT_RING]; ALL_TAC] THEN
    REWRITE_TAC[group_isomorphisms; GROUP_HOMOMORPHISM; UNIT_GROUP;
                PRODUCT_GROUP] THEN
    ASM_REWRITE_TAC[IMAGE_ID; SUBSET_REFL; PRODUCT_RING]) in
  let IHE_UPT = prove
   (`!(J:K->bool) (r:K->B ring) (top:K->B topology).
       subtopology (product_topology J top) {y | ring_unit (product_ring J r) y}
         =
       product_topology J (\i. subtopology (top i) {y | ring_unit (r i) y})`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `{y | ring_unit (product_ring J r) y} =
                  cartesian_product J (\i. {y | ring_unit ((r:K->B ring) i) y})`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; RING_UNIT_PRODUCT_RING]; ALL_TAC] THEN
    REWRITE_TAC[SUBTOPOLOGY_CARTESIAN_PRODUCT]) in
  let IHE_EX = prove
   (`!(G:A group) (H:B group) (top:A topology) (top':B topology) f g.
       (?m. haar_measure G top m) /\ group_isomorphisms (G,H) (f,g) /\
       homeomorphic_maps (top,top') (f,g)
       ==> ?m. haar_measure H top' m`,
    MESON_TAC[IHE_PF]) in
  let IHE_INF = prove
   (`!k:A ring. number_field k
       ==> ?m:((A->complex)->complex)measure_space.
             haar_measure (unit_group(infinite_adele_ring k))
               (infinite_idele_topology k) m`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `s = \g:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o g)` THEN
    SUBGOAL_THEN
     `!g:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o g) = s g`
    ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN BETA_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g:A->complex. g IN complex_embeddings (k:A ring)
                     ==> s g IN complex_embeddings k /\ s(s g) = g`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `g:A->complex`] IHE_GBAR) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_embeddings (k:A ring)`;
                   `s:(A->complex)->(A->complex)`] IHE_INVSEL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `J:(A->complex)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `FINITE(J:(A->complex)->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
    MP_TAC(GEN `g:A->complex`
     (SPEC `(s:(A->complex)->(A->complex)) g = g` IHE_FAC)) THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `M:(A->complex)->complex measure_space`) THEN
    MP_TAC(ISPECL
     [`J:(A->complex)->bool`;
      `\g:A->complex. unit_group (subring_generated complex_ring
          {z | (s:(A->complex)->(A->complex)) g = g ==> real z})`;
      `\g:A->complex. subtopology (subtopology euclidean
          {z | (s:(A->complex)->(A->complex)) g = g ==> real z})
          {y | ring_unit (subring_generated complex_ring
                  {z | s g = g ==> real z}) y}`;
      `M:(A->complex)->complex measure_space`]
     HAAR_MEASURE_PRODUCT_GROUP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:((A->complex)->complex)measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    MAP_EVERY (fun th ->
      MP_TAC(ISPECL [`k:A ring`; `J:(A->complex)->bool`;
                     `s:(A->complex)->(A->complex)`] th) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                      DISCH_TAC])
     [IHE_AISO; IHE_AHOM] THEN
    FIRST_X_ASSUM(fun th1 -> FIRST_X_ASSUM(fun th2 ->
      MP_TAC(MATCH_MP IHE_UT (CONJ (ISPEC `k:A ring` IHE_ATOP)
       (CONJ (BETA_RULE(ISPECL [`J:(A->complex)->bool`;
                `\g:A->complex. (s:(A->complex)->(A->complex)) g = g`]
                IHE_PTOP))
        (CONJ th2 th1)))))) THEN
    REWRITE_TAC[IHE_UPT] THEN STRIP_TAC THEN
    REWRITE_TAC[infinite_idele_topology] THEN
    MATCH_MP_TAC(INST_TYPE [`:(A->complex)->complex`,`:A`] IHE_EX) THEN
    MAP_EVERY EXISTS_TAC
     [`unit_group (product_ring J (\g:A->complex. subring_generated complex_ring
          {z | (s:(A->complex)->(A->complex)) g = g ==> real z}))`;
      `product_topology J (\g:A->complex. subtopology (subtopology euclidean
          {z | (s:(A->complex)->(A->complex)) g = g ==> real z})
          {y | ring_unit (subring_generated complex_ring
                  {z | s g = g ==> real z}) y})`;
      `\w:(A->complex)->complex. RESTRICTION (complex_embeddings (k:A ring))
          (\g. if g IN J then w g
               else cnj(w((s:(A->complex)->(A->complex)) g)))`;
      `\z:(A->complex)->complex. RESTRICTION (J:(A->complex)->bool) z`] THEN
    ONCE_REWRITE_TAC[GROUP_ISOMORPHISMS_SYM; HOMEOMORPHIC_MAPS_SYM] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INST_TYPE [`:(A->complex)->complex`,`:A`] IHE_EX) THEN
    MAP_EVERY EXISTS_TAC
     [`product_group J (\g:A->complex. unit_group (subring_generated
          complex_ring {z | (s:(A->complex)->(A->complex)) g = g ==> real z}))`;
      `product_topology J (\g:A->complex. subtopology (subtopology euclidean
          {z | (s:(A->complex)->(A->complex)) g = g ==> real z})
          {y | ring_unit (subring_generated complex_ring
                  {z | s g = g ==> real z}) y})`;
      `\x:(A->complex)->complex. x`; `\x:(A->complex)->complex. x`] THEN
    REWRITE_TAC[HOMEOMORPHIC_MAPS_ID; IHE_UPG] THEN ASM_SMT_TAC[]) in
  let IHE_UPG2 = prove
   (`!(r:A ring) (r':B ring).
       group_isomorphisms (prod_group (unit_group r) (unit_group r'),
                           unit_group (prod_ring r r'))
                          ((\x. x),(\x. x))`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `{z | ring_unit (prod_ring r r') z} =
                  {x | ring_unit (r:A ring) x} CROSS {y | ring_unit (r':B ring)
                    y}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                  RING_UNIT_PROD_RING]; ALL_TAC] THEN
    ASM_REWRITE_TAC[group_isomorphisms; GROUP_HOMOMORPHISM; UNIT_GROUP;
                    PROD_GROUP; IMAGE_ID; SUBSET_REFL; FORALL_PAIR_THM;
                    IN_CROSS; IN_ELIM_THM; PROD_RING]) in
  let IHE_EX2 = prove
   (`!(G:A group) (G':B group) (top:A topology) (top':B topology)
      (H:(A#B)group) (top'':(A#B)topology).
       (?m. haar_measure G top m) /\ (?m. haar_measure G' top' m) /\
       second_countable top /\ second_countable top' /\
       group_isomorphisms (prod_group G G',H) ((\x. x),(\x. x)) /\
       top'' = prod_topology top top'
       ==> ?m. haar_measure H top'' m`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INST_TYPE [`:A#B`,`:A`; `:A#B`,`:B`] IHE_EX) THEN
    MAP_EVERY EXISTS_TAC
     [`prod_group (G:A group) (G':B group)`;
      `prod_topology (top:A topology) (top':B topology)`;
      `\x:A#B. x`; `\x:A#B. x`] THEN
    ASM_REWRITE_TAC[HOMEOMORPHIC_MAPS_ID] THEN
    ASM_MESON_TAC[HAAR_MEASURE_PROD_GROUP]) in
  prove
   (`!k:A ring. number_field k
       ==> ?m. haar_measure (unit_group(adele_ring k)) (idele_topology k) m`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[adele_ring; idele_topology] THEN
    MATCH_MP_TAC IHE_EX2 THEN
    MAP_EVERY EXISTS_TAC
     [`unit_group(infinite_adele_ring (k:A ring))`;
      `unit_group(finite_adele_ring (ring_of_integers (k:A ring)))`;
      `infinite_idele_topology (k:A ring)`;
      `finite_idele_topology (ring_of_integers (k:A ring))`] THEN
    ASM_SIMP_TAC[IHE_INF; IHE_FIN; IHE_UPG2;
                 SECOND_COUNTABLE_INFINITE_IDELE_TOPOLOGY;
                 SECOND_COUNTABLE_FINITE_IDELE_TOPOLOGY;
                 DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS]);;
