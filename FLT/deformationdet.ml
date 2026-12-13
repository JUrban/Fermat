(* ========================================================================= *)
(* Deformations with fixed determinant. For a lift rho over an Artinian      *)
(* local l-algebra (a,h,p) and a map delta from G to l (a character with     *)
(* values in the units of l, in practice), fixed_determinant says that det   *)
(* rho(g) = h(delta g) for every g in G, with module_det from                *)
(* moduletrace.ml. If rb has determinant pl o delta, this is a deformation   *)
(* condition in the sense of defcondition.ml (Gouvea, Park City lectures,    *)
(* Lecture 6, Definition 6.4 and Lemma 6.2, pp. 304-305; Mazur's chapter in  *)
(* Cornell-Silverman-Stevens, Section 24, Proposition, p. 291): it is        *)
(* invariant under strict equivalence (FIXED_DETERMINANT_STRICT, by          *)
(* MODULE_DET_ISOMORPHISM), stable under pushforward and detected along      *)
(* jointly injective pairs (FIXED_DETERMINANT_PUSHFORWARD,                   *)
(* FIXED_DETERMINANT_JOINT), and it holds over every copy of k               *)
(* (FIXED_DETERMINANT_RESIDUE_FIELD). The determinant of an endomorphism of  *)
(* a free module is that of its matrix in the standard basis                 *)
(* (MODULE_DET_FREE_MODULE, by MODULE_DET_BASIS and ANT's RING_DET_REINDEX), *)
(* so it commutes with base change along a ring homomorphism                 *)
(* (MODULE_DET_PUSHFORWARD, by RING_DET_HOMOMORPHISM), and the residue of    *)
(* det rho(g) is det rb(g) (DEFORMATION_LIFT_MODULE_DET). Under Mazur's      *)
(* hypotheses the universal deformation ring with determinant delta exists   *)
(* and is a quotient of the universal deformation ring                       *)
(* (MAZUR_FIXED_DETERMINANT; Gouvea, p. 305).                                *)
(*                                                                           *)
(* Over k[eps], det(1 + eps A) = 1 + eps tr A (RING_DET_DUAL_NUMBERS), so    *)
(* the tangent lift of a crossed homomorphism c has determinant det rb(g) (1 *)
(* + eps tr c(g)) (MODULE_DET_TANGENT_LIFT), and the tangent space of the    *)
(* deformations with determinant delta consists of the classes of crossed    *)
(* homomorphisms with values in the trace-zero endomorphisms                 *)
(* (FIXED_DETERMINANT_TANGENT; Gouvea, Lecture 6, Lemma 6.3, p. 305).        *)
(*                                                                           *)
(* The analogous facts for characteristic polynomials and traces             *)
(* (MODULE_CHARPOLY_PUSHFORWARD, DEFORMATION_LIFT_MODULE_CHARPOLY,           *)
(* MODULE_TRACE_TANGENT_LIFT) serve the unipotent condition of unipotent.ml. *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 26 theorems of this file are kept.  *)

needs "FLT/defcondition.ml";;

(* ------------------------------------------------------------------------- *)
(* Determinants and characteristic polynomials of endomorphisms of free      *)
(* modules. A sum against a standard basis vector picks out one coordinate   *)
(* (RING_SUM_FREE_MODULE_BASIS_MUL). Over a nontrivial ring the determinant  *)
(* of an endomorphism f of the free module on a finite set s is the          *)
(* determinant of the matrix (i,j) |-> f(e_i)(j) (MODULE_DET_FREE_MODULE).   *)
(* For a ring homomorphism f: a -> b, the pushforward of an endomorphism u   *)
(* of a^n has matrix f o u(e_i)(j) (PUSHFORWARD_MAP), so its determinant is  *)
(* f(det u) (MODULE_DET_PUSHFORWARD). For a deformation lift rho with        *)
(* residue map p, p(det rho(g)) = det rb(g) (DEFORMATION_LIFT_MODULE_DET),   *)
(* since the matrix of rho(g) reduces to that of rb(g).                      *)
(*                                                                           *)
(* The same holds for characteristic polynomials. Applying a ring            *)
(* homomorphism h to the coefficients of ring_charpoly gives the             *)
(* characteristic polynomial of the matrix with entries h(f i j)             *)
(* (RING_CHARPOLY_HOMOMORPHISM, by RING_DET_HOMOMORPHISM in the polynomial   *)
(* rings), and composing (X - c)^n with h gives (X - h c)^n                  *)
(* (POLY_COMPOSE_HOMOMORPHISM_X_MINUS_POW). The identity matrix has          *)
(* characteristic polynomial (X - 1)^n (RING_CHARPOLY_ID). Over a nontrivial *)
(* ring module_charpoly of an endomorphism of a free module is the           *)
(* characteristic polynomial of its matrix (MODULE_CHARPOLY_FREE_MODULE), so *)
(* a map that is the identity on the carrier has characteristic polynomial   *)
(* (X - 1)^n (MODULE_CHARPOLY_FREE_MODULE_ID), the characteristic polynomial *)
(* of a pushforward is that of u with f applied to its coefficients          *)
(* (MODULE_CHARPOLY_PUSHFORWARD), and for a deformation lift rho the residue *)
(* of the characteristic polynomial of rho(g) is that of rb(g)               *)
(* (DEFORMATION_LIFT_MODULE_CHARPOLY).                                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_DET_FREE_MODULE = prove
 (`!(r:A ring) (s:K->bool) f.
        FINITE s /\ ~(ring_1 r = ring_0 r) /\
        module_homomorphism r (free_module r s,free_module r s) f
        ==> module_det r (free_module r s) f =
            ring_det r s (\i j. f (free_module_basis r s i) j)`,
  (* Library/linear_algebra.ml *)
  MATCH_ACCEPT_TAC FREE_MODULE_DET);;

let MODULE_DET_PUSHFORWARD = prove
 (`!n (a:A ring) (b:B ring) f u.
        ring_homomorphism(a,b) f /\ ~(ring_1 b = ring_0 b) /\
        module_homomorphism a
          (free_module a {i:num | i < n},free_module a {i | i < n}) u
        ==> module_det b (free_module b {i | i < n})
              (pushforward_map n a b f u) =
            f(module_det a (free_module a {i | i < n}) u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 a = ring_0 (a:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`;
                 `u:(num->A)->num->A`] PUSHFORWARD_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_DET_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n
          ==> (u:(num->A)->num->A) (free_module_basis a {i:num | i < n} i) j IN
              ring_carrier a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `free_module (a:A ring) {i:num | i < n}`;
                   `free_module (a:A ring) {i:num | i < n}`;
                   `u:(num->A)->num->A`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `free_module_basis (a:A ring) {i:num | i < n} i`) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM] THEN
    SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`; `{i:num | i < n}`;
                 `\i j. (u:(num->A)->num->A)
                          (free_module_basis a {i:num | i < n} i) j`]
    RING_DET_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[residue_vector; RESTRICTION; IN_ELIM_THM; o_THM]);;


let MODULE_CHARPOLY_PUSHFORWARD = prove
 (`!n (a:A ring) (b:B ring) f u.
        ring_homomorphism(a,b) f /\ ~(ring_1 b = ring_0 b) /\
        module_homomorphism a
          (free_module a {i:num | i < n},free_module a {i | i < n}) u
        ==> module_charpoly b (free_module b {i | i < n})
              (pushforward_map n a b f u) =
            f o module_charpoly a (free_module a {i | i < n}) u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 a = ring_0 (a:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`;
                 `u:(num->A)->num->A`] PUSHFORWARD_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_CHARPOLY_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n
          ==> (u:(num->A)->num->A) (free_module_basis a {i:num | i < n} i) j IN
              ring_carrier a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `free_module (a:A ring) {i:num | i < n}`;
                   `free_module (a:A ring) {i:num | i < n}`;
                   `u:(num->A)->num->A`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `free_module_basis (a:A ring) {i:num | i < n} i`) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM] THEN
    SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`; `{i:num | i < n}`;
                 `\i j. (u:(num->A)->num->A)
                          (free_module_basis a {i:num | i < n} i) j`]
    RING_CHARPOLY_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_CHARPOLY_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[residue_vector; RESTRICTION; IN_ELIM_THM; o_THM]);;

let DEFORMATION_LIFT_MODULE_CHARPOLY = prove
 (`!(G:H group) n (k:K ring) rb (a:A ring) p rho g.
        ring_homomorphism(a,k) p /\ ~(ring_1 k = ring_0 k) /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        deformation_lift G n k rb a p rho /\ g IN group_carrier G
        ==> p o module_charpoly a (free_module a {i | i < n}) (rho g) =
            module_charpoly k (free_module k {i | i < n}) (rb g)`,
  REWRITE_TAC[deformation_lift; group_module] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `k:K ring`; `p:A->K`;
                 `(rho:H->(num->A)->num->A) g`]
    MODULE_CHARPOLY_PUSHFORWARD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `k:K ring`; `p:A->K`;
                 `(rho:H->(num->A)->num->A) g`] PUSHFORWARD_MAP) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_CHARPOLY_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC RING_CHARPOLY_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `k:K ring`; `p:A->K`]
    RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Determinants and traces over the dual numbers (Gouvea, Lecture 6, proof   *)
(* of Lemma 6.3, p. 305: the part 1 + eps M_n(k) of a lift has determinant 1 *)
(* + eps times the trace). For a matrix a over k, the matrix with entries    *)
(* (delta_ij,a_ij) over k[eps] has determinant (1,tr a)                      *)
(* (RING_DET_DUAL_NUMBERS): in the expansion only the identity permutation   *)
(* contributes, since a permutation that moves i also moves p i, and a       *)
(* product over k[eps] with two factors in eps k is 0                        *)
(* (DUAL_NUMBERS_RING_PRODUCT_INFINITESIMALS), while the diagonal product is *)
(* (1,sum_i a_ii) (DUAL_NUMBERS_RING_PRODUCT_UNIT). x |-> (x,0) is a ring    *)
(* homomorphism k -> k[eps] (RING_HOMOMORPHISM_DUAL_NUMBERS_INCLUSION).      *)
(*                                                                           *)
(* For k-linear A and B, dual_map n k A B sends the standard basis vector    *)
(* e_i of k[eps]^n, the dual vector (e_i,0)                                  *)
(* (FREE_MODULE_BASIS_DUAL_NUMBERS), to (A e_i,B e_i) (DUAL_MAP_BASIS). So   *)
(* det(dual_map I B) = (1,tr B), the trace being the sum of the diagonal     *)
(* matrix entries (FREE_MODULE_TRACE, representations.ml), and               *)
(* det(dual_map A 0) = (det A,0) (MODULE_DET_DUAL_MAP_ID,                    *)
(* MODULE_DET_DUAL_MAP_ZERO). At g, the tangent lift of a crossed            *)
(* homomorphism c is dual_map I (c g) o dual_map (rb g) 0, so its            *)
(* determinant is (det rb(g),det rb(g) tr c(g)) (MODULE_DET_TANGENT_LIFT);   *)
(* det rb(g) is a unit, with inverse det rb(g^-1) (GROUP_MODULE_DET_INV).    *)
(*                                                                           *)
(* Sums over k[eps] are taken componentwise (DUAL_NUMBERS_RING_SUM), so the  *)
(* trace of dual_map n k A B is (tr A,tr B) (MODULE_TRACE_DUAL_MAP). The     *)
(* tangent lift of c at g is dual_map (rb g) (c g o rb g) (deformation.ml's  *)
(* TANGENT_LIFT_DUAL_MAP), so its trace is (tr rb(g),tr(c(g) rb(g)))         *)
(* (MODULE_TRACE_TANGENT_LIFT).                                              *)
(* ------------------------------------------------------------------------- *)

let DUAL_NUMBERS_RING_PRODUCT_UNIT = prove
 (`!(k:K ring) (a:A->K) s.
        FINITE s /\ (!i. i IN s ==> a i IN ring_carrier k)
        ==> ring_product (dual_numbers_ring k) s (\i. ring_1 k,a i) =
            (ring_1 k,ring_sum k s a)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES; DUAL_NUMBERS_RING] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES; DUAL_NUMBERS_RING;
               IN_CROSS; RING_1; RING_SUM; RING_MUL_LID; PAIR_EQ] THEN
  ASM_SIMP_TAC[RING_ADD_SYM; RING_SUM]);;

let DUAL_NUMBERS_RING_PRODUCT_INFINITESIMALS = prove
 (`!(k:K ring) (f:A->K#K) s i j.
        FINITE s /\ i IN s /\ j IN s /\ ~(i = j) /\
        (!m. m IN s ==> f m IN ring_carrier(dual_numbers_ring k)) /\
        FST(f i) = ring_0 k /\ FST(f j) = ring_0 k
        ==> ring_product (dual_numbers_ring k) s f =
            ring_0(dual_numbers_ring k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s = (i:A) INSERT j INSERT (s DELETE i DELETE j)`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; FINITE_INSERT;
               IN_INSERT; IN_DELETE] THEN
  SUBGOAL_THEN
   `ring_product (dual_numbers_ring k) (s DELETE i DELETE j) (f:A->K#K) IN
    ring_carrier(dual_numbers_ring k)`
  ASSUME_TAC THENL [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `ring_mul (dual_numbers_ring k) ((f:A->K#K) i) (f j) =
    ring_0(dual_numbers_ring k)`
   (fun th -> ASM_SIMP_TAC[th; RING_MUL_LZERO]) THEN
  SUBGOAL_THEN `SND((f:A->K#K) i) IN ring_carrier k /\
                SND((f:A->K#K) j) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!z:K#K. z IN ring_carrier(dual_numbers_ring k)
             ==> SND z IN ring_carrier k`
    (fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_SIMP_TAC[]) THEN
    REWRITE_TAC[DUAL_NUMBERS_RING; FORALL_PAIR_THM; IN_CROSS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->K#K) i = (ring_0 k,SND(f i)) /\ f j = (ring_0 k,SND(f j))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_MESON_TAC[PAIR]; ALL_TAC] THEN
  ASM_SIMP_TAC[DUAL_NUMBERS_RING; RING_MUL_LZERO; RING_ADD_LZERO; RING_0]);;

let DUAL_NUMBERS_RING_SUM = prove
 (`!(k:K ring) (x:A->K) y s.
        FINITE s /\
        (!i. i IN s ==> x i IN ring_carrier k /\ y i IN ring_carrier k)
        ==> ring_sum (dual_numbers_ring k) s (\i. x i,y i) =
            (ring_sum k s x,ring_sum k s y)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; DUAL_NUMBERS_RING] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; DUAL_NUMBERS_RING; IN_CROSS]);;

let RING_DET_DUAL_NUMBERS = prove
 (`!(k:K ring) s (a:A->A->K).
        FINITE s /\ (!i j. i IN s /\ j IN s ==> a i j IN ring_carrier k)
        ==> ring_det (dual_numbers_ring k) s
              (\i j. (if i = j then ring_1 k else ring_0 k),a i j) =
            (ring_1 k,ring_sum k s (\i. a i i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_det] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (dual_numbers_ring k) {p | p permutes (s:A->bool)}
      (\p:A->A. if p = I then (ring_1 (k:K ring),ring_sum k s (\i. a i i))
                else ring_0(dual_numbers_ring k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:A->A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[RING_SIGN_I; I_THM] THEN
      ASM_SIMP_TAC[DUAL_NUMBERS_RING_PRODUCT_UNIT; RING_MUL_LID;
                   RING_PRODUCT] THEN
      ASM_SIMP_TAC[GSYM DUAL_NUMBERS_RING_PRODUCT_UNIT] THEN
      MATCH_MP_TAC RING_MUL_LID THEN REWRITE_TAC[RING_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN `?x:A. x IN s /\ ~(x = p x)` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [FUN_EQ_THM]) THEN
      REWRITE_TAC[NOT_FORALL_THM; I_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[permutes];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:A->A) x IN s /\ ~(p x = p(p x))` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PERMUTES_IN_IMAGE; PERMUTES_INJECTIVE]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`;
      `\i:A. (if i = (p:A->A) i then ring_1 (k:K ring) else ring_0 k),
             (a:A->A->K) i (p i)`;
      `s:A->bool`; `x:A`; `(p:A->A) x`]
      DUAL_NUMBERS_RING_PRODUCT_INFINITESIMALS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:A` THEN DISCH_TAC THEN
      REWRITE_TAC[DUAL_NUMBERS_RING; IN_CROSS] THEN
      CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
                      ASM_MESON_TAC[PERMUTES_IN_IMAGE]];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_RZERO THEN
      REWRITE_TAC[RING_SIGN]];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; PERMUTES_I] THEN
    REWRITE_TAC[DUAL_NUMBERS_RING; IN_CROSS; RING_1; RING_SUM]]);;

let RING_HOMOMORPHISM_DUAL_NUMBERS_INCLUSION = prove
 (`!k:K ring. ring_homomorphism(k,dual_numbers_ring k) (\x. x,ring_0 k)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `ring_module(k:K ring)`]
    RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION) THEN
  REWRITE_TAC[MODULE_RING_MODULE; GSYM dual_numbers_ring;
              RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]);;

let FREE_MODULE_BASIS_DUAL_NUMBERS = prove
 (`!(k:K ring) n i.
        free_module_basis (dual_numbers_ring k) {i:num | i < n} i =
        dual_vector n (free_module_basis k {i | i < n} i)
                      (group_id(FST(free_module k {i | i < n})))`,
  REWRITE_TAC[free_module_basis; dual_vector; FREE_MODULE_OPERATIONS;
              DUAL_NUMBERS_RING; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let DUAL_MAP_BASIS = prove
 (`!n (k:K ring) A B i.
        module_homomorphism k
          (free_module k {i:num | i < n},free_module k {i | i < n}) A /\
        module_homomorphism k
          (free_module k {i:num | i < n},free_module k {i | i < n}) B /\
        i < n
        ==> dual_map n k A B
              (free_module_basis (dual_numbers_ring k) {i | i < n} i) =
            dual_vector n (A(free_module_basis k {i | i < n} i))
                          (B(free_module_basis k {i | i < n} i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FREE_MODULE_BASIS_DUAL_NUMBERS] THEN
  SUBGOAL_THEN
   `free_module_basis k {i:num | i < n} i IN
    group_carrier(FST(free_module (k:K ring) {i | i < n}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DUAL_MAP_DUAL_VECTOR; GROUP_ID] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(A:(num->K)->num->K) (group_id(FST(free_module k {i:num | i < n}))) =
    group_id(FST(free_module k {i | i < n}))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN;
                  group_homomorphism];
    MATCH_MP_TAC GROUP_MUL_LID THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]]);;

let MODULE_DET_DUAL_MAP_ID = prove
 (`!n (k:K ring) B.
        ~(ring_1 k = ring_0 k) /\
        module_homomorphism k
          (free_module k {i:num | i < n},free_module k {i | i < n}) B
        ==> module_det (dual_numbers_ring k)
              (free_module (dual_numbers_ring k) {i | i < n})
              (dual_map n k (\x. x) B) =
            (ring_1 k,module_trace k (free_module k {i | i < n}) B)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_1 (dual_numbers_ring k) = ring_0 (dual_numbers_ring (k:K ring)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[DUAL_NUMBERS_RING; PAIR_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_DET_FREE_MODULE; FREE_MODULE_TRACE;
               FINITE_NUMSEG_LT; MODULE_HOMOMORPHISM_DUAL_MAP;
               MODULE_HOMOMORPHISM_ID] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n
          ==> (B:(num->K)->num->K) (free_module_basis k {i | i < n} i) j IN
              ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                   `free_module (k:K ring) {i:num | i < n}`;
                   `B:(num->K)->num->K`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `free_module_basis (k:K ring) {i:num | i < n} i`) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM] THEN
    SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_det (dual_numbers_ring k) {i:num | i < n}
      (\i j. (if i = j then ring_1 k else ring_0 k),
             (B:(num->K)->num->K) (free_module_basis k {i | i < n} i) j)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DUAL_MAP_BASIS; MODULE_HOMOMORPHISM_ID] THEN
    ASM_REWRITE_TAC[dual_vector; RESTRICTION; IN_ELIM_THM; free_module_basis;
                    PAIR_EQ] THEN
    MESON_TAC[];
    MP_TAC(ISPECL [`k:K ring`; `{i:num | i < n}`;
                   `\i j. (B:(num->K)->num->K)
                            (free_module_basis k {i:num | i < n} i) j`]
      RING_DET_DUAL_NUMBERS) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]]);;

let MODULE_DET_DUAL_MAP_ZERO = prove
 (`!n (k:K ring) A.
        ~(ring_1 k = ring_0 k) /\
        module_homomorphism k
          (free_module k {i:num | i < n},free_module k {i | i < n}) A
        ==> module_det (dual_numbers_ring k)
              (free_module (dual_numbers_ring k) {i | i < n})
              (dual_map n k A
                 (\x. group_id(FST(free_module k {i | i < n})))) =
            (module_det k (free_module k {i | i < n}) A,ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_1 (dual_numbers_ring k) = ring_0 (dual_numbers_ring (k:K ring)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[DUAL_NUMBERS_RING; PAIR_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`]
    MODULE_HOMOMORPHISM_ZERO) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULE_DET_FREE_MODULE; FINITE_NUMSEG_LT;
               MODULE_HOMOMORPHISM_DUAL_MAP] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n
          ==> (A:(num->K)->num->K) (free_module_basis k {i | i < n} i) j IN
              ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                   `free_module (k:K ring) {i:num | i < n}`;
                   `A:(num->K)->num->K`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `free_module_basis (k:K ring) {i:num | i < n} i`) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM] THEN
    SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `dual_numbers_ring(k:K ring)`;
                 `\x:K. x,ring_0(k:K ring)`; `{i:num | i < n}`;
                 `\i j. (A:(num->K)->num->K)
                          (free_module_basis k {i:num | i < n} i) j`]
    RING_DET_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_DUAL_NUMBERS_INCLUSION; FINITE_NUMSEG_LT;
               IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DUAL_MAP_BASIS] THEN
  ASM_REWRITE_TAC[dual_vector; RESTRICTION; IN_ELIM_THM;
                  FREE_MODULE_OPERATIONS]);;

let MODULE_TRACE_DUAL_MAP = prove
 (`!n (k:K ring) A B.
        ~(ring_1 k = ring_0 k) /\
        module_homomorphism k
          (free_module k {i:num | i < n},free_module k {i | i < n}) A /\
        module_homomorphism k
          (free_module k {i:num | i < n},free_module k {i | i < n}) B
        ==> module_trace (dual_numbers_ring k)
              (free_module (dual_numbers_ring k) {i | i < n})
              (dual_map n k A B) =
            (module_trace k (free_module k {i | i < n}) A,
             module_trace k (free_module k {i | i < n}) B)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_1 (dual_numbers_ring k) = ring_0 (dual_numbers_ring (k:K ring)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[DUAL_NUMBERS_RING; PAIR_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[FREE_MODULE_TRACE; FINITE_NUMSEG_LT;
               MODULE_HOMOMORPHISM_DUAL_MAP] THEN
  SUBGOAL_THEN
   `!C. module_homomorphism k
          (free_module k {i:num | i < n},free_module k {i | i < n}) C
        ==> !i j. i < n /\ j < n
                  ==> (C:(num->K)->num->K)
                        (free_module_basis k {i | i < n} i) j IN
                      ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                   `free_module (k:K ring) {i:num | i < n}`;
                   `C:(num->K)->num->K`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `free_module_basis (k:K ring) {i:num | i < n} i`) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM] THEN
    SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (dual_numbers_ring k) {i:num | i < n}
      (\i. (A:(num->K)->num->K) (free_module_basis k {i | i < n} i) i,
           (B:(num->K)->num->K) (free_module_basis k {i | i < n} i) i)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[DUAL_MAP_BASIS; dual_vector; RESTRICTION; IN_ELIM_THM];
    MP_TAC(ISPECL
     [`k:K ring`;
      `\i. (A:(num->K)->num->K) (free_module_basis k {i:num | i < n} i) i`;
      `\i. (B:(num->K)->num->K) (free_module_basis k {i:num | i < n} i) i`;
      `{i:num | i < n}`] DUAL_NUMBERS_RING_SUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_ACCEPT_TAC]);;

let GROUP_MODULE_DET_INV = prove
 (`!(G:H group) n (k:K ring) rb g.
        group_module k G (free_module k {i:num | i < n}) rb /\
        g IN group_carrier G
        ==> ring_mul k
              (module_det k (free_module k {i | i < n}) (rb(group_inv G g)))
              (module_det k (free_module k {i | i < n}) (rb g)) =
            ring_1 k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier G
        ==> module_homomorphism k
              (free_module k {i:num | i < n},free_module k {i | i < n})
              ((rb:H->(num->K)->num->K) h)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
    `(rb:H->(num->K)->num->K) (group_inv G g)`;
    `(rb:H->(num->K)->num->K) g`;
    `IMAGE (free_module_basis (k:K ring) {i:num | i < n}) {i | i < n}`]
    MODULE_DET_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_IMAGE; FINITE_NUMSEG_LT;
               MODULE_BASIS_FREE_MODULE; GROUP_INV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `module_det k (free_module k {i:num | i < n}) (\x:num->K. x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_DET_EQ THEN X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[GROUP_INV; GROUP_MUL_LINV];
    MATCH_MP_TAC MODULE_DET_ID THEN
    EXISTS_TAC `IMAGE (free_module_basis (k:K ring) {i:num | i < n})
                  {i | i < n}` THEN
    REWRITE_TAC[MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE] THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT]]);;

let MODULE_DET_TANGENT_LIFT = prove
 (`!(G:H group) n (k:K ring) rb c g.
        ~(ring_1 k = ring_0 k) /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        c IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb) /\
        g IN group_carrier G
        ==> module_det (dual_numbers_ring k)
              (free_module (dual_numbers_ring k) {i | i < n})
              (tangent_lift n k rb c g) =
            (module_det k (free_module k {i | i < n}) (rb g),
             ring_mul k (module_det k (free_module k {i | i < n}) (rb g))
               (module_trace k (free_module k {i | i < n}) (c g)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module k {i:num | i < n},free_module k {i | i < n})
      ((rb:H->(num->K)->num->K) g) /\
    module_homomorphism k
      (free_module k {i:num | i < n},free_module k {i | i < n})
      ((c:H->(num->K)->num->K) g)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    UNDISCH_TAC
     `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
        (hom_module k (free_module k {i:num | i < n},
                       free_module k {i | i < n}))
        (hom_module_action G (free_module k {i | i < n}) rb rb)` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:H` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[HOM_MODULE_GEN; MODULE_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`]
    MODULE_HOMOMORPHISM_ZERO) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `module_det (dual_numbers_ring k)
      (free_module (dual_numbers_ring k) {i:num | i < n})
      (dual_map n k (\x. x) ((c:H->(num->K)->num->K) g) o
       dual_map n k ((rb:H->(num->K)->num->K) g)
         (\x. group_id(FST(free_module k {i | i < n}))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_DET_EQ THEN
    REWRITE_TAC[FORALL_DUAL_VECTOR; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`v:num->K`; `w:num->K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(rb:H->(num->K)->num->K) g v IN
      group_carrier(FST(free_module (k:K ring) {i:num | i < n})) /\
      rb g w IN group_carrier(FST(free_module k {i | i < n})) /\
      (c:H->(num->K)->num->K) g (rb g v) IN
      group_carrier(FST(free_module k {i | i < n}))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[TANGENT_LIFT_DUAL_VECTOR; DUAL_MAP_DUAL_VECTOR; GROUP_ID;
                 GROUP_MUL_RID; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1 (dual_numbers_ring k) = ring_0 (dual_numbers_ring (k:K ring)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[DUAL_NUMBERS_RING; PAIR_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`dual_numbers_ring(k:K ring)`;
    `free_module (dual_numbers_ring(k:K ring)) {i:num | i < n}`;
    `dual_map n (k:K ring) (\x. x) ((c:H->(num->K)->num->K) g)`;
    `dual_map n (k:K ring) ((rb:H->(num->K)->num->K) g)
       (\x. group_id(FST(free_module k {i:num | i < n})))`;
    `IMAGE (free_module_basis (dual_numbers_ring (k:K ring)) {i:num | i < n})
       {i | i < n}`] MODULE_DET_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_IMAGE; FINITE_NUMSEG_LT;
                 MODULE_BASIS_FREE_MODULE; MODULE_HOMOMORPHISM_DUAL_MAP;
                 MODULE_HOMOMORPHISM_ID];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[MODULE_DET_DUAL_MAP_ID; MODULE_DET_DUAL_MAP_ZERO] THEN
  SUBGOAL_THEN
   `module_det k (free_module k {i:num | i < n})
      ((rb:H->(num->K)->num->K) g) IN ring_carrier k /\
    module_trace k (free_module k {i:num | i < n})
      ((c:H->(num->K)->num->K) g) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_DET_FREE_MODULE; FREE_MODULE_TRACE;
                 FINITE_NUMSEG_LT; RING_DET; RING_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DUAL_NUMBERS_RING; RING_MUL_LID; RING_MUL_RZERO; RING_1;
               RING_ADD_LZERO; RING_MUL]);;


let MODULE_TRACE_TANGENT_LIFT = prove
 (`!(G:H group) n (k:K ring) rb c g.
        ~(ring_1 k = ring_0 k) /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        c IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb) /\
        g IN group_carrier G
        ==> module_trace (dual_numbers_ring k)
              (free_module (dual_numbers_ring k) {i | i < n})
              (tangent_lift n k rb c g) =
            (module_trace k (free_module k {i | i < n}) (rb g),
             module_trace k (free_module k {i | i < n}) (c g o rb g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module k {i:num | i < n},free_module k {i | i < n})
      ((rb:H->(num->K)->num->K) g) /\
    module_homomorphism k
      (free_module k {i:num | i < n},free_module k {i | i < n})
      ((c:H->(num->K)->num->K) g)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    UNDISCH_TAC
     `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
        (hom_module k (free_module k {i:num | i < n},
                       free_module k {i | i < n}))
        (hom_module_action G (free_module k {i | i < n}) rb rb)` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:H` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[HOM_MODULE_GEN; MODULE_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  SIMP_TAC[TANGENT_LIFT_DUAL_MAP] THEN
  MATCH_MP_TAC MODULE_TRACE_DUAL_MAP THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `free_module (k:K ring) {i:num | i < n}` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fixed-determinant condition. Over an Artinian local l-algebra 1 is    *)
(* not 0 (ARTINIAN_LOCAL_ALGEBRA_NONTRIVIAL). Strictly equivalent lifts have *)
(* the same determinants (MODULE_DET_ISOMORPHISM), so the condition is       *)
(* invariant (FIXED_DETERMINANT_STRICT). By MODULE_DET_PUSHFORWARD, det(f_*  *)
(* rho)(g) = f(det rho(g)), which gives stability under pushforward          *)
(* (FIXED_DETERMINANT_PUSHFORWARD) and detection along a jointly injective   *)
(* pair d -> a, d -> b (FIXED_DETERMINANT_JOINT). If det rb(g) = pl(delta    *)
(* g), then over a copy (a,h,p) of k, p(det rho(g)) = det rb(g) = p(h(delta  *)
(* g)), and p is injective (FIXED_DETERMINANT_RESIDUE_FIELD).                *)
(* ------------------------------------------------------------------------- *)

let fixed_determinant = new_definition
 `fixed_determinant (G:H group) n (delta:H->L) (a:A ring,h:L->A,p:A->K)
                    (rho:H->(num->A)->num->A) <=>
        !g. g IN group_carrier G
            ==> module_det a (free_module a {i:num | i < n}) (rho g) =
                h(delta g)`;;

let ARTINIAN_LOCAL_ALGEBRA_NONTRIVIAL = prove
 (`!l k (pl:L->K) (a:A ring) h p.
        artinian_local_algebra (l,k,pl) (a,h,p) ==> ~(ring_1 a = ring_0 a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_NONTRIVIAL o
    MATCH_MP RESIDUE_MAP_FIELD o
    CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [artinian_local_algebra]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0]);;

let FIXED_DETERMINANT_STRICT = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) (delta:H->L).
        lift_condition_strict G n k rb (l,pl)
          (fixed_determinant G n delta:
             A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)`,
  REWRITE_TAC[lift_condition_strict; fixed_determinant;
              strictly_equivalent_lifts; deformation_lift; group_module] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM((fun th ->
    REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(g:H) IN group_carrier G`))]) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "module_det")) (concl th))) THEN
  MATCH_MP_TAC MODULE_DET_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`f:(num->A)->num->A`;
    `IMAGE (free_module_basis (a:A ring) {i:num | i < n}) {i | i < n}`] THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_IMAGE; FINITE_NUMSEG_LT;
               MODULE_BASIS_FREE_MODULE]);;

let FIXED_DETERMINANT_PUSHFORWARD = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) (delta:H->L).
        (!g. g IN group_carrier G ==> delta g IN ring_carrier l)
        ==> lift_condition_pushforward G n k rb (l,pl)
              (fixed_determinant G n delta:
                 A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)
              (fixed_determinant G n delta:
                 B ring#(L->B)#(B->K)->(H->(num->B)->num->B)->bool)`,
  REWRITE_TAC[lift_condition_pushforward; fixed_determinant;
              pushforward_lift; deformation_lift; group_module] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`;
                 `(rho:H->(num->A)->num->A) g`] MODULE_DET_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ARTINIAN_LOCAL_ALGEBRA_NONTRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`l:L ring`; `k:K ring`; `pl:L->K`; `h':L->B`;
                          `p':B->K`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tangent space with fixed determinant (Gouvea, Lecture 6, Lemma 6.3    *)
(* and its proof, p. 305). If rb has determinant pl o delta, the tangent     *)
(* lift of a crossed homomorphism c has determinant delta exactly when tr    *)
(* c(g) = 0 for every g (FIXED_DETERMINANT_TANGENT_LIFT), since det rb(g) is *)
(* nonzero in the field k. So the cocycles of the condition are the crossed  *)
(* homomorphisms with values in Ad^0, the trace-zero endomorphisms           *)
(* (FIXED_DETERMINANT_COCYCLES), and the classes over k[eps] with            *)
(* determinant delta are the classes of their tangent lifts                  *)
(* (FIXED_DETERMINANT_TANGENT, from DEFORMATION_CONDITION_TANGENT): the      *)
(* image of H^1(G,Ad^0) in H^1(G,Ad), which Gouvea's Lemma 6.3 identifies    *)
(* with H^1(G,Ad^0) when the characteristic of k does not divide n.          *)
(* ------------------------------------------------------------------------- *)

let FIXED_DETERMINANT_TANGENT_LIFT = prove
 (`!(G:H group) n (k:K ring) rb (pl:L->K) delta c.
        field k /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        (!g. g IN group_carrier G
             ==> module_det k (free_module k {i | i < n}) (rb g) =
                 pl(delta g)) /\
        c IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb)
        ==> (fixed_determinant G n delta
               (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
               (tangent_lift n k rb c) <=>
             !g. g IN group_carrier G
                 ==> module_trace k (free_module k {i | i < n}) (c g) =
                     ring_0 k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fixed_determinant] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(g:H) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `c:H->(num->K)->num->K`; `g:H`] MODULE_DET_TANGENT_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP
   (ASSUME `(g:H) IN group_carrier G`) o check (fun th ->
     is_forall(concl th) &&
     can (find_term (fun t -> is_const t &&
       fst(dest_const t) = "module_det")) (concl th))) THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier G
        ==> module_homomorphism k
              (free_module k {i:num | i < n},free_module k {i | i < n})
              ((rb:H->(num->K)->num->K) h)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module k {i:num | i < n},free_module k {i | i < n})
      ((c:H->(num->K)->num->K) g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
        (hom_module k (free_module k {i:num | i < n},
                       free_module k {i | i < n}))
        (hom_module_action G (free_module k {i | i < n}) rb rb)` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:H` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[HOM_MODULE_GEN; MODULE_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier G
        ==> module_det k (free_module k {i:num | i < n})
              ((rb:H->(num->K)->num->K) h) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_DET_FREE_MODULE; FINITE_NUMSEG_LT; RING_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_trace k (free_module k {i:num | i < n})
      ((c:H->(num->K)->num->K) g) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE_TRACE; FINITE_NUMSEG_LT; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(module_det k (free_module k {i:num | i < n})
        ((rb:H->(num->K)->num->K) g) = ring_0 k)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `g:H`] GROUP_MODULE_DET_INV) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; GROUP_INV] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]);;

let FIXED_DETERMINANT_COCYCLES = prove
 (`!(G:H group) n (k:K ring) rb (pl:L->K) delta.
        field k /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        (!g. g IN group_carrier G
             ==> module_det k (free_module k {i | i < n}) (rb g) =
                 pl(delta g))
        ==> condition_cocycles G n k rb pl (fixed_determinant G n delta) =
            {c | c IN crossed_homomorphisms G
                        (hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n}))
                        (hom_module_action G (free_module k {i | i < n})
                           rb rb) /\
                 !g. g IN group_carrier G
                     ==> module_trace k (free_module k {i | i < n}) (c g) =
                         ring_0 k}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[condition_cocycles; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `c:H->(num->K)->num->K` THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN MATCH_MP_TAC FIXED_DETERMINANT_TANGENT_LIFT THEN
  ASM_REWRITE_TAC[]);;
