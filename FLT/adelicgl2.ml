(* ========================================================================= *)
(* Adelic GL_N and GL_2.                                                     *)
(*                                                                           *)
(* Contents:                                                                 *)
(* - finite_adele_splice, local_gl_embedding, finite_gl_embedding: the       *)
(* splice of a finite adele at P and the group monomorphisms GL_N(K_P) ->    *)
(* GL_N(A_f) -> GL_N(A_k), K_P the fraction field of the P-adic completion;  *)
(* the image of the second is finite_adelic_gl_subgroup;                     *)
(* - finite_adele_ideal_ball and the level subgroups finite_level_zero/one,  *)
(* adelic_level_zero/one, local_level_one of GL_2;                           *)
(* - hecke_generator: diag(w, 1) at P, in GL_2(A_k);                         *)
(* - GROUP_MONOMORPHISM_ADELE_MATRIX_MAP: GL_N(k) -> GL_N(A_k).              *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 58 theorems of this file are kept.  *)

needs "Library/matrix_groups.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "FLT/adeles.ml";;
needs "FLT/adele_ring.ml";;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The finite adele a with P-component t.                                   *)

let finite_adele_splice = new_definition
 `finite_adele_splice (r:A ring) (P:A->bool)
     (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (t:(num->A->bool)#(num->A->bool)->bool) =
        RESTRICTION {q | prime_ideal r q /\ ~(q = {ring_0 r})}
                    (\q. if q = P then t else a q)`;;

(* Any size N: g at P, the identity matrix at the other primes. A group     *)
(* homomorphism on GL_N(K_P) (theorem, P a nonzero prime).                  *)

let local_gl_embedding = new_definition
 `local_gl_embedding (r:A ring) (P:A->bool)
     (g:((num->A->bool)#(num->A->bool)->bool)^N^N) =
        (lambda i j. finite_adele_splice r P
                      (if i = j then ring_1 (finite_adele_ring r)
                       else ring_0 (finite_adele_ring r))
                      (g$i$j))
        :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`;;

(* GL_N(A_f) -> GL_N(A_k), the identity matrix at the infinite places.      *)

let finite_gl_embedding = new_definition
 `finite_gl_embedding (k:A ring)
     (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) =
        (lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                      else ring_0 (infinite_adele_ring k)),
                     g$i$j)
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N`;;

(* The x with x_P in N O_P at every nonzero prime P (= {0} for N = {0}).    *)

let finite_adele_ideal_ball = new_definition
 `finite_adele_ideal_ball (r:A ring) (n:A->bool) =
        {x | x IN ring_carrier(finite_adele_ring r) /\
             !q. prime_ideal r q /\ ~(q = {ring_0 r})
                 ==> x q IN
                     IMAGE (ring_fractionate (adic_completion_ring r q)
                             {a | ring_regular (adic_completion_ring r q) a})
                           (ideal_generated (adic_completion_ring r q)
                             (IMAGE (adic_completion_ring_map r q) n))}`;;

(* finite_level_zero_matrix / finite_level_one_matrix and the subgroups     *)
(* finite_level_zero, finite_level_one of GL2(A_f) (g and g^-1 both level). *)

let finite_level_zero_matrix = new_definition
 `finite_level_zero_matrix (r:A ring) (n:A->bool)
     (m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) <=>
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> m$i$j IN integral_finite_adeles r) /\
        m$2$1 IN finite_adele_ideal_ball r n`;;

let finite_level_one_matrix = new_definition
 `finite_level_one_matrix (r:A ring) (n:A->bool)
     (m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) <=>
        finite_level_zero_matrix r n m /\
        ring_sub (finite_adele_ring r) (m$2$2) (ring_1 (finite_adele_ring r))
        IN finite_adele_ideal_ball r n`;;

let finite_level_zero = new_definition
 `finite_level_zero (r:A ring) (n:A->bool) =
        {g | g IN group_carrier(general_linear_group(finite_adele_ring r)) /\
             finite_level_zero_matrix r n g /\
             finite_level_zero_matrix r n
              (ring_matrix_inv (finite_adele_ring r) g)}`;;

let finite_level_one = new_definition
 `finite_level_one (r:A ring) (n:A->bool) =
        {g | g IN group_carrier(general_linear_group(finite_adele_ring r)) /\
             finite_level_one_matrix r n g /\
             finite_level_one_matrix r n
              (ring_matrix_inv (finite_adele_ring r) g)}`;;

(* The preimages of the finite subgroups under the entrywise finite part    *)
(* SND.                                                                     *)

let adelic_level_zero = new_definition
 `adelic_level_zero (k:A ring) (n:A->bool) =
        {g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
         g IN group_carrier(general_linear_group(adele_ring k)) /\
         ((lambda i j. SND(g$i$j))
          :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
         IN finite_level_zero (ring_of_integers k) n}`;;

let adelic_level_one = new_definition
 `adelic_level_one (k:A ring) (n:A->bool) =
        {g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
         g IN group_carrier(general_linear_group(adele_ring k)) /\
         ((lambda i j. SND(g$i$j))
          :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
         IN finite_level_one (ring_of_integers k) n}`;;

(* The preimage of finite_level_one N under local_gl_embedding.             *)

let local_level_one = new_definition
 `local_level_one (r:A ring) (P:A->bool) (n:A->bool) =
        {g:((num->A->bool)#(num->A->bool)->bool)^2^2 |
         g IN group_carrier(general_linear_group
                             (fraction_ring(adic_completion_ring r P))) /\
         local_gl_embedding r P g IN finite_level_one r n}`;;

(* diag(w, 1) at P, through the two embeddings, with w a uniformizer (an    *)
(* element of O_k of P-valuation 1, by choice; the same choice as           *)
(* Elliptic's nf_uniformizer, not cited to keep the Elliptic closure out).  *)

let hecke_generator = new_definition
 `hecke_generator (k:A ring) (P:A->bool) =
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P
           (ring_mat2
             (finite_adele_map (ring_of_integers k,k) I
               (@w. w IN ring_carrier(ring_of_integers k) /\
                    ~(w = ring_0 k) /\
                    dedekind_valuation (ring_of_integers k,k) I P w = &1) P)
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_1
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)))))`;;

(* The kernel of the entrywise infinite part FST, any size N.               *)

let finite_adelic_gl_subgroup = new_definition
 `finite_adelic_gl_subgroup (k:A ring) =
        {g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N |
         g IN group_carrier(general_linear_group(adele_ring k)) /\
         !i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
               ==> FST(g$i$j) = (if i = j then ring_1 (infinite_adele_ring k)
                                 else ring_0 (infinite_adele_ring k))}`;;

(* ------------------------------------------------------------------------- *)
(* A. The splice of a finite adele at P: components and carrier.             *)
(* ------------------------------------------------------------------------- *)

let ADELICGL2_FINITE_ADELE_EVAL = prove
 (`!(r:A ring) (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) q.
        x IN ring_carrier(finite_adele_ring r) /\
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> x q IN ring_carrier(fraction_ring(adic_completion_ring r q))`,
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  SMT_TAC[]);;

let ADELICGL2_FINITE_ADELE_CARTESIAN = prove
 (`!(r:A ring) (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        x IN ring_carrier(finite_adele_ring r)
        ==> x IN cartesian_product {q | prime_ideal r q /\ ~(q = {ring_0 r})}
                 (\q. ring_carrier(fraction_ring(adic_completion_ring r q)))`,
  SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM]);;

let ADELICGL2_RING_HOMOMORPHISM_EVAL = prove
 (`!(r:A ring) q.
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> ring_homomorphism
             (finite_adele_ring r,fraction_ring(adic_completion_ring r q))
             (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_ring] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
   `\P:A->bool. fraction_ring(adic_completion_ring (r:A ring) P)`
   RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let ADELICGL2_PAIR_EQ = prove
 (`!p q:A#B. p = q <=> FST p = FST q /\ SND p = SND q`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]);;

let FINITE_ADELE_SPLICE_COMPONENT = prove
 (`!(r:A ring) (P:A->bool)
   (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
   (t:(num->A->bool)#(num->A->bool)->bool) q.
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> finite_adele_splice r P a t q = (if q = P then t else a q)`,
  SIMP_TAC[finite_adele_splice; RESTRICTION; IN_ELIM_THM]);;

let FINITE_ADELE_SPLICE_IN_CARRIER = prove
 (`!(r:A ring) (P:A->bool)
   (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
   (t:(num->A->bool)#(num->A->bool)->bool).
        a IN ring_carrier(finite_adele_ring r) /\
        t IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> finite_adele_splice r P a t IN
            ring_carrier(finite_adele_ring r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              STRIP_ASSUME_TAC(REWRITE_RULE[FINITE_ADELE_RING; IN_ELIM_THM] th))
   ASSUME_TAC) THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; finite_adele_splice;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[ADELICGL2_FINITE_ADELE_EVAL];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `(P:A->bool) INSERT
      {q | prime_ideal r q /\ ~(q = {ring_0 r}) /\
           ~((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) q IN
             IMAGE (ring_fractionate (adic_completion_ring r q)
                     {x | ring_regular (adic_completion_ring r q) x})
                   (ring_carrier(adic_completion_ring r q)))}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; RESTRICTION] THEN
    X_GEN_TAC `q:A->bool` THEN
    ASM_CASES_TAC `q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* B. Matrices over A_f are equal iff all their components are; over A_k iff *)
(* their archimedean and finite parts are.                                   *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_MATRIX_EQ = prove
 (`!(r:A ring)
   (m1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^M) m2.
        ring_matrix (finite_adele_ring r) m1 /\
        ring_matrix (finite_adele_ring r) m2
        ==> (m1 = m2 <=>
             !q. prime_ideal r q /\ ~(q = {ring_0 r})
                 ==> ring_matrix_map (\x. x q) m1 =
                     ring_matrix_map (\x. x q) m2)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  EXISTS_TAC `{q:A->bool | prime_ideal r q /\ ~(q = {ring_0 r})}` THEN
  EXISTS_TAC
   `\q:A->bool. ring_carrier(fraction_ring(adic_completion_ring r q))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ADELICGL2_FINITE_ADELE_CARTESIAN THEN
    ASM_SMT_TAC[ring_matrix];
    MATCH_MP_TAC ADELICGL2_FINITE_ADELE_CARTESIAN THEN
    ASM_SMT_TAC[ring_matrix];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:A->bool`) THEN
    ASM_REWRITE_TAC[CART_EQ] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]]);;

let ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP = prove
 (`!(r:A ring)
   (m1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^M) m2.
        ring_matrix (finite_adele_ring r) m1 /\
        ring_matrix (finite_adele_ring r) m2 /\
        (!q. prime_ideal r q /\ ~(q = {ring_0 r})
             ==> ring_matrix_map (\x. x q) m1 = ring_matrix_map (\x. x q) m2)
        ==> m1 = m2`,
  SMT_TAC[FINITE_ADELE_MATRIX_EQ]);;

let RING_MATRIX_MAP_FST_SND_EQ = prove
 (`!(m1:(A#B)^N^M) m2.
        m1 = m2 <=>
        ring_matrix_map FST m1 = ring_matrix_map FST m2 /\
        ring_matrix_map SND m1 = ring_matrix_map SND m2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  REWRITE_TAC[ADELICGL2_PAIR_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* C. The local embedding GL_N(K_P) -> GL_N(A_f): components, a              *)
(* group homomorphism, injective at a nonzero prime.                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_GL_EMBEDDING_COMPONENT = prove
 (`!(r:A ring) (P:A->bool)
   (g:((num->A->bool)#(num->A->bool)->bool)^N^N) q.
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> ring_matrix_map (\x. x q) (local_gl_embedding r P g) =
            (if q = P then g
             else ring_matrix_1 (fraction_ring(adic_completion_ring r q)))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; local_gl_embedding; LAMBDA_BETA;
               FINITE_ADELE_SPLICE_COMPONENT; ring_matrix_1] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM]);;

let ADELICGL2_EVAL_MATRIX = prove
 (`(!(r:A ring) q
     (m1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
     (m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N).
        prime_ideal r q /\ ~(q = {ring_0 r}) /\
        ring_matrix (finite_adele_ring r) m1 /\
        ring_matrix (finite_adele_ring r) m2
        ==> ring_matrix_map (\x. x q)
              (ring_matrix_mul (finite_adele_ring r) m1 m2) =
            ring_matrix_mul (fraction_ring(adic_completion_ring r q))
              (ring_matrix_map (\x. x q) m1) (ring_matrix_map (\x. x q) m2)) /\
   (!(r:A ring) q.
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> ring_matrix_map
             (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x q)
             (ring_matrix_1 (finite_adele_ring r)
               :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) =
            ring_matrix_1 (fraction_ring(adic_completion_ring r q)))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_MUL; MATCH_MP_TAC RING_MATRIX_MAP_1] THEN
  ASM_SIMP_TAC[ADELICGL2_RING_HOMOMORPHISM_EVAL]);;

let ADELICGL2_FST_SND_MATRIX = prove
 (`(!(k:A ring)
     (m1:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)
     (m2:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N).
        ring_matrix (adele_ring k) m1 /\ ring_matrix (adele_ring k) m2
        ==> ring_matrix_map FST (ring_matrix_mul (adele_ring k) m1 m2) =
            ring_matrix_mul (infinite_adele_ring k)
              (ring_matrix_map FST m1) (ring_matrix_map FST m2) /\
            ring_matrix_map SND (ring_matrix_mul (adele_ring k) m1 m2) =
            ring_matrix_mul (finite_adele_ring(ring_of_integers k))
              (ring_matrix_map SND m1) (ring_matrix_map SND m2)) /\
   (!k:A ring.
        ring_matrix_map FST
         (ring_matrix_1 (adele_ring k)
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) =
        ring_matrix_1 (infinite_adele_ring k) /\
        ring_matrix_map SND
         (ring_matrix_1 (adele_ring k)
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) =
        ring_matrix_1 (finite_adele_ring(ring_of_integers k)))`,
  REWRITE_TAC[adele_ring] THEN REPEAT STRIP_TAC THEN
  (MATCH_MP_TAC RING_MATRIX_MAP_MUL ORELSE
   MATCH_MP_TAC RING_MATRIX_MAP_1) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND]);;

let ADELICGL2_RING_UNIT_DET_RINV = prove
 (`!r (m:A^N^N) m'.
        ring_matrix r m /\ ring_matrix r m' /\
        ring_matrix_mul r m m' = ring_matrix_1 r
        ==> ring_unit r (ring_matrix_det r m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
  EXISTS_TAC `ring_matrix_det r (m':A^N^N)` THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_DET_MUL; RING_MATRIX_DET; RING_MATRIX_DET_1]);;

let ADELICGL2_LGE_RING_MATRIX = prove
 (`!(r:A ring) (P:A->bool) (g:((num->A->bool)#(num->A->bool)->bool)^N^N).
        ring_matrix (fraction_ring(adic_completion_ring r P)) g
        ==> ring_matrix (finite_adele_ring r) (local_gl_embedding r P g)`,
  REWRITE_TAC[ring_matrix] THEN
  SIMP_TAC[local_gl_embedding; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_ADELE_SPLICE_IN_CARRIER THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let ADELICGL2_LGE_MUL = prove
 (`!(r:A ring) (P:A->bool) (g:((num->A->bool)#(num->A->bool)->bool)^N^N) h.
        ring_matrix (fraction_ring(adic_completion_ring r P)) g /\
        ring_matrix (fraction_ring(adic_completion_ring r P)) h
        ==> local_gl_embedding r P
             (ring_matrix_mul (fraction_ring(adic_completion_ring r P)) g h) =
            ring_matrix_mul (finite_adele_ring r)
             (local_gl_embedding r P g) (local_gl_embedding r P h)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; ADELICGL2_LGE_RING_MATRIX] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ADELICGL2_EVAL_MATRIX; ADELICGL2_LGE_RING_MATRIX;
               LOCAL_GL_EMBEDDING_COMPONENT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_1]);;

let ADELICGL2_LGE_1 = prove
 (`!(r:A ring) (P:A->bool).
        local_gl_embedding r P
         (ring_matrix_1 (fraction_ring(adic_completion_ring r P))
            :((num->A->bool)#(num->A->bool)->bool)^N^N) =
        ring_matrix_1 (finite_adele_ring r)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP THEN
  EXISTS_TAC `r:A ring` THEN
  SIMP_TAC[RING_MATRIX_1; ADELICGL2_LGE_RING_MATRIX] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ADELICGL2_EVAL_MATRIX; LOCAL_GL_EMBEDDING_COMPONENT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING = prove
 (`!(r:A ring) (P:A->bool).
        group_homomorphism
         (general_linear_group(fraction_ring(adic_completion_ring r P))
            :(((num->A->bool)#(num->A->bool)->bool)^N^N)group,
          general_linear_group(finite_adele_ring r))
         (local_gl_embedding r P)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:((num->A->bool)#(num->A->bool)->bool)^N^N` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[ADELICGL2_LGE_RING_MATRIX] THEN
    MATCH_MP_TAC ADELICGL2_RING_UNIT_DET_RINV THEN
    EXISTS_TAC
     `local_gl_embedding r P
       (ring_matrix_inv (fraction_ring(adic_completion_ring r P)) g)
        :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N` THEN
    ASM_SIMP_TAC[ADELICGL2_LGE_RING_MATRIX; RING_MATRIX_INV;
                 GSYM ADELICGL2_LGE_MUL; RING_MATRIX_MUL_RINV;
                 ADELICGL2_LGE_1];
    SIMP_TAC[ADELICGL2_LGE_MUL]]);;

let GROUP_MONOMORPHISM_LOCAL_GL_EMBEDDING = prove
 (`!(r:A ring) (P:A->bool).
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> group_monomorphism
             (general_linear_group(fraction_ring(adic_completion_ring r P))
                :(((num->A->bool)#(num->A->bool)->bool)^N^N)group,
              general_linear_group(finite_adele_ring r))
             (local_gl_embedding r P)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING] THEN
  MAP_EVERY X_GEN_TAC
   [`g:((num->A->bool)#(num->A->bool)->bool)^N^N`;
    `h:((num->A->bool)#(num->A->bool)->bool)^N^N`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
   `ring_matrix_map
     (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x P)
     :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N
      ->((num->A->bool)#(num->A->bool)->bool)^N^N`) THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* D. The finite embedding GL_N(A_f) -> GL_N(A_k): a group monomorphism      *)
(* with image the finite adelic subgroup; local elements at two different    *)
(* primes commute.                                                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_GL_EMBEDDING_COMPONENTS = prove
 (`!(k:A ring)
   (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N).
        ring_matrix_map FST (finite_gl_embedding k g) =
        ring_matrix_1 (infinite_adele_ring k) /\
        ring_matrix_map SND (finite_gl_embedding k g) = g`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; finite_gl_embedding;
           ring_matrix_1; LAMBDA_BETA; FST; SND]);;

let ADELICGL2_FGE_RING_MATRIX = prove
 (`!(k:A ring)
   (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N).
        ring_matrix (finite_adele_ring(ring_of_integers k)) g
        ==> ring_matrix (adele_ring k) (finite_gl_embedding k g)`,
  SIMP_TAC[ring_matrix; adele_ring; PROD_RING; IN_CROSS;
           finite_gl_embedding; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let ADELICGL2_FGE_MUL = prove
 (`!(k:A ring)
   (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) h.
        ring_matrix (finite_adele_ring(ring_of_integers k)) g /\
        ring_matrix (finite_adele_ring(ring_of_integers k)) h
        ==> finite_gl_embedding k
             (ring_matrix_mul (finite_adele_ring(ring_of_integers k)) g h) =
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k g) (finite_gl_embedding k h)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; ADELICGL2_FGE_RING_MATRIX;
               FINITE_GL_EMBEDDING_COMPONENTS] THEN
  SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_1]);;

let ADELICGL2_FGE_1 = prove
 (`!k:A ring.
        finite_gl_embedding k
         (ring_matrix_1 (finite_adele_ring(ring_of_integers k))
            :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) =
        ring_matrix_1 (adele_ring k)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS; ADELICGL2_FST_SND_MATRIX]);;

let GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING = prove
 (`!(k:A ring).
        group_monomorphism
         (general_linear_group(finite_adele_ring(ring_of_integers k))
            :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)group,
          general_linear_group(adele_ring k))
         (finite_gl_embedding k)`,
  GEN_TAC THEN
  REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[ADELICGL2_FGE_MUL; ADELICGL2_FGE_RING_MATRIX] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N` THEN
    STRIP_TAC THEN MATCH_MP_TAC ADELICGL2_RING_UNIT_DET_RINV THEN
    EXISTS_TAC
     `finite_gl_embedding k
       (ring_matrix_inv (finite_adele_ring(ring_of_integers k)) g)
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N` THEN
    ASM_SIMP_TAC[ADELICGL2_FGE_RING_MATRIX; RING_MATRIX_INV;
                 GSYM ADELICGL2_FGE_MUL; RING_MATRIX_MUL_RINV;
                 ADELICGL2_FGE_1];
    MAP_EVERY X_GEN_TAC
     [`g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`;
      `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
     `ring_matrix_map SND
       :(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N
        ->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`) THEN
    REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS]]);;

let ADELICGL2_SND_GL = prove
 (`!(k:A ring)
   (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N).
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_map SND g IN
            group_carrier(general_linear_group
                           (finite_adele_ring(ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`infinite_adele_ring(k:A ring)`;
                 `finite_adele_ring(ring_of_integers(k:A ring))`]
                RING_HOMOMORPHISM_SND) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
  REWRITE_TAC[GSYM adele_ring; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

let IMAGE_FINITE_GL_EMBEDDING = prove
 (`!(k:A ring).
        IMAGE (finite_gl_embedding k)
              (group_carrier
                (general_linear_group(finite_adele_ring(ring_of_integers k))
                  :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
                   group)) =
        finite_adelic_gl_subgroup k`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; finite_adelic_gl_subgroup; IN_ELIM_THM] THEN
  X_GEN_TAC
   `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN
     `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`
     STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING) THEN
      REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[];
      SIMP_TAC[finite_gl_embedding; LAMBDA_BETA]];
    STRIP_TAC THEN
    EXISTS_TAC
     `ring_matrix_map SND
       (g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)` THEN
    ASM_SIMP_TAC[ADELICGL2_SND_GL] THEN
    ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
    REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; ring_matrix_1;
             LAMBDA_BETA] THEN
    ASM_SIMP_TAC[]]);;

let FINITE_ADELIC_GL_SUBGROUP = prove
 (`!(k:A ring).
        (finite_adelic_gl_subgroup k
          :((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)->bool)
        subgroup_of general_linear_group(adele_ring k)`,
  GEN_TAC THEN REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC
   `general_linear_group(finite_adele_ring(ring_of_integers(k:A ring)))
     :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)group` THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  MESON_TAC[GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING;
            GROUP_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let FINITE_GL_EMBEDDING_LOCAL_COMM = prove
 (`!(k:A ring) (P:A->bool) Q
   (g:((num->A->bool)#(num->A->bool)->bool)^N^N) h.
        ~(P = Q) /\
        g IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        h IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) Q)))
        ==> ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P g))
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) Q h)) =
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) Q h))
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P g))`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM ADELICGL2_FGE_MUL; ADELICGL2_LGE_RING_MATRIX] THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP THEN
  EXISTS_TAC `ring_of_integers(k:A ring)` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ADELICGL2_EVAL_MATRIX; ADELICGL2_LGE_RING_MATRIX;
               LOCAL_GL_EMBEDDING_COMPONENT] THEN
  ASM_CASES_TAC `q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `q:A->bool = Q` THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID; RING_MATRIX_1]);;

(* ------------------------------------------------------------------------- *)
(* E. The ideal ball and the level subgroups.                                *)
(* ------------------------------------------------------------------------- *)

let ADELICGL2_IMAGE_IDEAL = prove
 (`!(r1:A ring) (r2:B ring) (f:A->B) j.
        ring_homomorphism(r1,r2) f /\ ring_ideal r1 j
        ==> IMAGE f j SUBSET IMAGE f (ring_carrier r1) /\
            ring_0 r2 IN IMAGE f j /\
            (!x. x IN IMAGE f j ==> ring_neg r2 x IN IMAGE f j) /\
            (!x y. x IN IMAGE f j /\ y IN IMAGE f j
                   ==> ring_add r2 x y IN IMAGE f j) /\
            (!x y. x IN IMAGE f (ring_carrier r1) /\ y IN IMAGE f j
                   ==> ring_mul r2 x y IN IMAGE f j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  ASM_SIMP_TAC[IMAGE_SUBSET] THEN REWRITE_TAC[IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ring_0 r1:A` THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0; IN_RING_IDEAL_0];
    X_GEN_TAC `x:B` THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_neg r1 a:A` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; IN_RING_IDEAL_NEG; SUBSET];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_add r1 a b:A` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; IN_RING_IDEAL_ADD; SUBSET];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul r1 a b:A` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; IN_RING_IDEAL_LMUL; SUBSET]]);;

let ADELICGL2_BALL_COMPONENTS = prove
 (`!(r:A ring) (n:A->bool) q.
        IMAGE (ring_fractionate (adic_completion_ring r q)
                {a | ring_regular (adic_completion_ring r q) a})
              (ideal_generated (adic_completion_ring r q)
                (IMAGE (adic_completion_ring_map r q) n)) SUBSET
        IMAGE (ring_fractionate (adic_completion_ring r q)
                {a | ring_regular (adic_completion_ring r q) a})
              (ring_carrier(adic_completion_ring r q)) /\
        ring_0 (fraction_ring(adic_completion_ring r q)) IN
        IMAGE (ring_fractionate (adic_completion_ring r q)
                {a | ring_regular (adic_completion_ring r q) a})
              (ideal_generated (adic_completion_ring r q)
                (IMAGE (adic_completion_ring_map r q) n)) /\
        (!x. x IN IMAGE (ring_fractionate (adic_completion_ring r q)
                          {a | ring_regular (adic_completion_ring r q) a})
                        (ideal_generated (adic_completion_ring r q)
                          (IMAGE (adic_completion_ring_map r q) n))
             ==> ring_neg (fraction_ring(adic_completion_ring r q)) x IN
                 IMAGE (ring_fractionate (adic_completion_ring r q)
                         {a | ring_regular (adic_completion_ring r q) a})
                       (ideal_generated (adic_completion_ring r q)
                         (IMAGE (adic_completion_ring_map r q) n))) /\
        (!x y. x IN IMAGE (ring_fractionate (adic_completion_ring r q)
                            {a | ring_regular (adic_completion_ring r q) a})
                          (ideal_generated (adic_completion_ring r q)
                            (IMAGE (adic_completion_ring_map r q) n)) /\
               y IN IMAGE (ring_fractionate (adic_completion_ring r q)
                            {a | ring_regular (adic_completion_ring r q) a})
                          (ideal_generated (adic_completion_ring r q)
                            (IMAGE (adic_completion_ring_map r q) n))
               ==> ring_add (fraction_ring(adic_completion_ring r q)) x y IN
                   IMAGE (ring_fractionate (adic_completion_ring r q)
                           {a | ring_regular (adic_completion_ring r q) a})
                         (ideal_generated (adic_completion_ring r q)
                           (IMAGE (adic_completion_ring_map r q) n))) /\
        (!x y. x IN IMAGE (ring_fractionate (adic_completion_ring r q)
                            {a | ring_regular (adic_completion_ring r q) a})
                          (ring_carrier(adic_completion_ring r q)) /\
               y IN IMAGE (ring_fractionate (adic_completion_ring r q)
                            {a | ring_regular (adic_completion_ring r q) a})
                          (ideal_generated (adic_completion_ring r q)
                            (IMAGE (adic_completion_ring_map r q) n))
               ==> ring_mul (fraction_ring(adic_completion_ring r q)) x y IN
                   IMAGE (ring_fractionate (adic_completion_ring r q)
                           {a | ring_regular (adic_completion_ring r q) a})
                         (ideal_generated (adic_completion_ring r q)
                           (IMAGE (adic_completion_ring_map r q) n)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ADELICGL2_IMAGE_IDEAL THEN
  SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
           RING_MONOMORPHISM_FRACTIONATE]);;

let RING_IDEAL_FINITE_ADELE_IDEAL_BALL = prove
 (`!(r:A ring) (n:A->bool).
        ring_ideal (subring_generated (finite_adele_ring r)
                                      (integral_finite_adeles r))
                   (finite_adele_ideal_ball r n)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING;
           INTEGRAL_FINITE_ADELES_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; finite_adele_ideal_ball; SUBSET;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP
      ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
    REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ADELICGL2_BALL_COMPONENTS; SUBSET];
    REWRITE_TAC[RING_0];
    SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
             ADELICGL2_BALL_COMPONENTS];
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
                 ADELICGL2_BALL_COMPONENTS];
    MAP_EVERY X_GEN_TAC
     [`x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
                 ADELICGL2_BALL_COMPONENTS];
    MAP_EVERY X_GEN_TAC
     [`x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(finite_adele_ring r)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of; SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    UNDISCH_TAC
     `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      integral_finite_adeles r` THEN
    REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
                 ADELICGL2_BALL_COMPONENTS]]);;

let ADELICGL2_BALL_IDEAL = prove
 (`!(r:A ring) (n:A->bool).
        finite_adele_ideal_ball r n SUBSET integral_finite_adeles r /\
        ring_0 (finite_adele_ring r) IN finite_adele_ideal_ball r n /\
        (!x y. x IN finite_adele_ideal_ball r n /\
               y IN finite_adele_ideal_ball r n
               ==> ring_add (finite_adele_ring r) x y IN
                   finite_adele_ideal_ball r n) /\
        (!x y. x IN integral_finite_adeles r /\
               y IN finite_adele_ideal_ball r n
               ==> ring_mul (finite_adele_ring r) x y IN
                   finite_adele_ideal_ball r n)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `n:A->bool`]
    RING_IDEAL_FINITE_ADELE_IDEAL_BALL) THEN
  SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING;
           INTEGRAL_FINITE_ADELES_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN MESON_TAC[]);;

let ADELICGL2_LEVEL_MAT2 = prove
 (`!(r:A ring) (n:A->bool) a b c d.
        (finite_level_zero_matrix r n (ring_mat2 a b c d) <=>
         a IN integral_finite_adeles r /\ b IN integral_finite_adeles r /\
         c IN integral_finite_adeles r /\ d IN integral_finite_adeles r /\
         c IN finite_adele_ideal_ball r n) /\
        (finite_level_one_matrix r n (ring_mat2 a b c d) <=>
         a IN integral_finite_adeles r /\ b IN integral_finite_adeles r /\
         c IN integral_finite_adeles r /\ d IN integral_finite_adeles r /\
         c IN finite_adele_ideal_ball r n /\
         ring_sub (finite_adele_ring r) d (ring_1 (finite_adele_ring r)) IN
         finite_adele_ideal_ball r n)`,
  REWRITE_TAC[finite_level_one_matrix; finite_level_zero_matrix;
              FORALL_1_2_2; RING_MAT2_COMPONENT; CONJ_ASSOC]);;

let ADELICGL2_LEVEL_ALGEBRA = prove
 (`!(R:A ring) o1 b1 a b c d a' b' c' d'.
        o1 subring_of R /\ b1 SUBSET o1 /\
        (!x y. x IN b1 /\ y IN b1 ==> ring_add R x y IN b1) /\
        (!x y. x IN o1 /\ y IN b1 ==> ring_mul R x y IN b1) /\
        a IN o1 /\ b IN o1 /\ c IN o1 /\ d IN o1 /\ c IN b1 /\
        a' IN o1 /\ b' IN o1 /\ c' IN o1 /\ d' IN o1 /\ c' IN b1
        ==> ring_add R (ring_mul R a a') (ring_mul R b c') IN o1 /\
            ring_add R (ring_mul R a b') (ring_mul R b d') IN o1 /\
            ring_add R (ring_mul R c a') (ring_mul R d c') IN o1 /\
            ring_add R (ring_mul R c b') (ring_mul R d d') IN o1 /\
            ring_add R (ring_mul R c a') (ring_mul R d c') IN b1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN o1 ==> x IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL] THEN
  SUBGOAL_THEN `ring_mul R c a' = ring_mul R a' c:A` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]; ASM_MESON_TAC[]]);;

let ADELICGL2_LEVEL_ALGEBRA_ONE = prove
 (`!(R:A ring) o1 b1 a b c d a' b' c' d'.
        o1 subring_of R /\ b1 SUBSET o1 /\
        (!x y. x IN b1 /\ y IN b1 ==> ring_add R x y IN b1) /\
        (!x y. x IN o1 /\ y IN b1 ==> ring_mul R x y IN b1) /\
        a IN o1 /\ b IN o1 /\ c IN o1 /\ d IN o1 /\ c IN b1 /\
        ring_sub R d (ring_1 R) IN b1 /\
        a' IN o1 /\ b' IN o1 /\ c' IN o1 /\ d' IN o1 /\ c' IN b1 /\
        ring_sub R d' (ring_1 R) IN b1
        ==> ring_add R (ring_mul R a a') (ring_mul R b c') IN o1 /\
            ring_add R (ring_mul R a b') (ring_mul R b d') IN o1 /\
            ring_add R (ring_mul R c a') (ring_mul R d c') IN o1 /\
            ring_add R (ring_mul R c b') (ring_mul R d d') IN o1 /\
            ring_add R (ring_mul R c a') (ring_mul R d c') IN b1 /\
            ring_sub R (ring_add R (ring_mul R c b') (ring_mul R d d'))
                     (ring_1 R) IN b1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `o1:A->bool`; `b1:A->bool`; `a:A`; `b:A`;
                 `c:A`; `d:A`; `a':A`; `b':A`; `c':A`; `d':A`]
                ADELICGL2_LEVEL_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x:A. x IN o1 ==> x IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub R (ring_add R (ring_mul R c b') (ring_mul R d d')) (ring_1 R) =
    ring_add R (ring_mul R b' c)
     (ring_add R (ring_mul R d' (ring_sub R d (ring_1 R)))
                 (ring_sub R d' (ring_1 R))):A`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(c:A) IN ring_carrier R /\ (b':A) IN ring_carrier R /\
      (d:A) IN ring_carrier R /\ (d':A) IN ring_carrier R`
    MP_TAC THENL [ASM_SIMP_TAC[]; RING_TAC];
    ASM_MESON_TAC[]]);;

let ADELICGL2_SUBGROUP_LEMMA = prove
 (`!(G:A group) L.
        L(group_id G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ L x /\ L y
               ==> L(group_mul G x y))
        ==> {g | g IN group_carrier G /\ L g /\ L(group_inv G g)}
            subgroup_of G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_INV; GROUP_INV_INV; GROUP_MUL;
               GROUP_INV_MUL]);;

let FINITE_LEVEL_ZERO_SUBGROUP = prove
 (`!(r:A ring) (n:A->bool).
        finite_level_zero r n subgroup_of
        general_linear_group(finite_adele_ring r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_level_zero] THEN
  MP_TAC(ISPECL
   [`general_linear_group(finite_adele_ring(r:A ring))
      :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `finite_level_zero_matrix (r:A ring) n`] ADELICGL2_SUBGROUP_LEMMA) THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_MATRIX_1_MAT2; ADELICGL2_LEVEL_MAT2] THEN
    SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; INTEGRAL_FINITE_ADELES_SUBRING;
             ADELICGL2_BALL_IDEAL];
    REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
                ADELICGL2_LEVEL_MAT2] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; ADELICGL2_LEVEL_MAT2] THEN
    MATCH_MP_TAC ADELICGL2_LEVEL_ALGEBRA THEN
    ASM_REWRITE_TAC[ADELICGL2_BALL_IDEAL; INTEGRAL_FINITE_ADELES_SUBRING]]);;

let FINITE_LEVEL_ONE_SUBGROUP = prove
 (`!(r:A ring) (n:A->bool).
        finite_level_one r n subgroup_of
        general_linear_group(finite_adele_ring r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_level_one] THEN
  MP_TAC(ISPECL
   [`general_linear_group(finite_adele_ring(r:A ring))
      :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `finite_level_one_matrix (r:A ring) n`] ADELICGL2_SUBGROUP_LEMMA) THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_MATRIX_1_MAT2; ADELICGL2_LEVEL_MAT2] THEN
    SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; INTEGRAL_FINITE_ADELES_SUBRING;
             ADELICGL2_BALL_IDEAL; RING_SUB_REFL; RING_1];
    REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
                ADELICGL2_LEVEL_MAT2] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; ADELICGL2_LEVEL_MAT2] THEN
    MATCH_MP_TAC ADELICGL2_LEVEL_ALGEBRA_ONE THEN
    ASM_REWRITE_TAC[ADELICGL2_BALL_IDEAL; INTEGRAL_FINITE_ADELES_SUBRING]]);;

let FINITE_LEVEL_ONE_SUBSET = prove
 (`!(r:A ring) (n:A->bool). finite_level_one r n SUBSET finite_level_zero r n`,
  REWRITE_TAC[finite_level_one; finite_level_zero; finite_level_one_matrix;
              SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let ADELIC_LEVEL_ZERO_SUBGROUP = prove
 (`!(k:A ring) (n:A->bool).
        adelic_level_zero k n subgroup_of general_linear_group(adele_ring k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring(k:A ring))
      :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `general_linear_group(finite_adele_ring(ring_of_integers(k:A ring)))
      :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `ring_matrix_map SND
      :(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
       ->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
    `finite_level_zero (ring_of_integers(k:A ring)) n`]
   SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[FINITE_LEVEL_ZERO_SUBGROUP] THEN ANTS_TAC THENL
   [REWRITE_TAC[adele_ring] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    REWRITE_TAC[RING_HOMOMORPHISM_SND];
    REWRITE_TAC[adelic_level_zero; ring_matrix_map]]);;

let ADELIC_LEVEL_ONE_SUBGROUP = prove
 (`!(k:A ring) (n:A->bool).
        adelic_level_one k n subgroup_of general_linear_group(adele_ring k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring(k:A ring))
      :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `general_linear_group(finite_adele_ring(ring_of_integers(k:A ring)))
      :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `ring_matrix_map SND
      :(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
       ->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
    `finite_level_one (ring_of_integers(k:A ring)) n`]
   SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[FINITE_LEVEL_ONE_SUBGROUP] THEN ANTS_TAC THENL
   [REWRITE_TAC[adele_ring] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    REWRITE_TAC[RING_HOMOMORPHISM_SND];
    REWRITE_TAC[adelic_level_one; ring_matrix_map]]);;

let ADELIC_LEVEL_ONE_SUBSET = prove
 (`!(k:A ring) (n:A->bool). adelic_level_one k n SUBSET adelic_level_zero k n`,
  REWRITE_TAC[adelic_level_one; adelic_level_zero; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[FINITE_LEVEL_ONE_SUBSET; SUBSET]);;

let FINITE_GL_EMBEDDING_ADELIC_LEVEL = prove
 (`!(k:A ring) (n:A->bool)
   (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
        (finite_gl_embedding k g IN adelic_level_zero k n <=>
         g IN finite_level_zero (ring_of_integers k) n) /\
        (finite_gl_embedding k g IN adelic_level_one k n <=>
         g IN finite_level_one (ring_of_integers k) n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adelic_level_zero; adelic_level_one; IN_ELIM_THM;
              GSYM ring_matrix_map; FINITE_GL_EMBEDDING_COMPONENTS] THEN
  MP_TAC(INST_TYPE [`:2`,`:N`]
   (ISPEC `k:A ring` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[finite_level_zero; finite_level_one; IN_ELIM_THM] THEN
  SMT_TAC[]);;

let ADELICGL2_FRACTIONATE_CARRIER = prove
 (`!R:A ring.
        IMAGE (ring_fractionate R {a | ring_regular R a}) (ring_carrier R)
        SUBSET ring_carrier(fraction_ring R)`,
  SMT_TAC[RING_MONOMORPHISM_FRACTIONATE;
            RING_MONOMORPHISM_IMP_HOMOMORPHISM; ring_homomorphism]);;

let ADELICGL2_FINITE_ADELE_0_BALL = prove
 (`!(r:A ring) (n:A->bool) q.
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> ring_0 (finite_adele_ring r) q IN
            IMAGE (ring_fractionate (adic_completion_ring r q)
                    {a | ring_regular (adic_completion_ring r q) a})
                  (ideal_generated (adic_completion_ring r q)
                    (IMAGE (adic_completion_ring_map r q) n))`,
  SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
           ADELICGL2_BALL_COMPONENTS]);;

let ADELICGL2_SPLICE_INTEGRAL = prove
 (`!(r:A ring) (P:A->bool)
    (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
    (t:(num->A->bool)#(num->A->bool)->bool).
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        a IN integral_finite_adeles r
        ==> (finite_adele_splice r P a t IN integral_finite_adeles r <=>
             t IN IMAGE (ring_fractionate (adic_completion_ring r P)
                          {x | ring_regular (adic_completion_ring r P) x})
                        (ring_carrier(adic_completion_ring r P)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o CONJUNCT2 o
    REWRITE_RULE[integral_finite_adeles; IN_CARTESIAN_PRODUCT;
                 IN_ELIM_THM]))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[integral_finite_adeles; finite_adele_splice;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let ADELICGL2_SPLICE_BALL = prove
 (`!(r:A ring) (P:A->bool) (n:A->bool)
    (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
    (t:(num->A->bool)#(num->A->bool)->bool).
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        a IN ring_carrier(finite_adele_ring r) /\
        (!q. prime_ideal r q /\ ~(q = {ring_0 r}) /\ ~(q = P)
             ==> a q IN
                 IMAGE (ring_fractionate (adic_completion_ring r q)
                         {x | ring_regular (adic_completion_ring r q) x})
                       (ideal_generated (adic_completion_ring r q)
                         (IMAGE (adic_completion_ring_map r q) n)))
        ==> (finite_adele_splice r P a t IN finite_adele_ideal_ball r n <=>
             t IN IMAGE (ring_fractionate (adic_completion_ring r P)
                          {x | ring_regular (adic_completion_ring r P) x})
                        (ideal_generated (adic_completion_ring r P)
                          (IMAGE (adic_completion_ring_map r P) n)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
    ASM_SIMP_TAC[FINITE_ADELE_SPLICE_COMPONENT];
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_ADELE_SPLICE_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ISPEC
        `adic_completion_ring (r:A ring) P` ADELICGL2_FRACTIONATE_CARRIER)) THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] (CONJUNCT1(SPECL
        [`r:A ring`; `n:A->bool`; `P:A->bool`] ADELICGL2_BALL_COMPONENTS))) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[FINITE_ADELE_SPLICE_COMPONENT] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]]]);;

let ADELICGL2_SPLICE_SUB_1 = prove
 (`!(r:A ring) (P:A->bool) (t:(num->A->bool)#(num->A->bool)->bool).
        ring_sub (finite_adele_ring r)
         (finite_adele_splice r P (ring_1 (finite_adele_ring r)) t)
         (ring_1 (finite_adele_ring r)) =
        finite_adele_splice r P (ring_0 (finite_adele_ring r))
         (ring_sub (fraction_ring(adic_completion_ring r P)) t
                   (ring_1 (fraction_ring(adic_completion_ring r P))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[FINITE_ADELE_RING_SUB; FINITE_ADELE_RING; finite_adele_splice;
              RESTRICTION; IN_ELIM_THM] THEN
  ASM_CASES_TAC `prime_ideal (r:A ring) q /\ ~(q = {ring_0 r})` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `q:A->bool = P` THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_1]);;

let ADELICGL2_LGE_MAT2_ENTRIES = prove
 (`!(r:A ring) (P:A->bool) (m:((num->A->bool)#(num->A->bool)->bool)^2^2).
        (local_gl_embedding r P m)$1$1 =
        finite_adele_splice r P (ring_1 (finite_adele_ring r)) (m$1$1) /\
        (local_gl_embedding r P m)$1$2 =
        finite_adele_splice r P (ring_0 (finite_adele_ring r)) (m$1$2) /\
        (local_gl_embedding r P m)$2$1 =
        finite_adele_splice r P (ring_0 (finite_adele_ring r)) (m$2$1) /\
        (local_gl_embedding r P m)$2$2 =
        finite_adele_splice r P (ring_1 (finite_adele_ring r)) (m$2$2)`,
  SIMP_TAC[local_gl_embedding; LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let LOCAL_LEVEL_ONE_SUBGROUP = prove
 (`!(r:A ring) (P:A->bool) (n:A->bool).
        local_level_one r P n subgroup_of
        general_linear_group(fraction_ring(adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(fraction_ring(adic_completion_ring (r:A ring) P))
      :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `general_linear_group(finite_adele_ring(r:A ring))
      :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `local_gl_embedding (r:A ring) P
      :((num->A->bool)#(num->A->bool)->bool)^2^2
       ->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
    `finite_level_one (r:A ring) n`]
   SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[FINITE_LEVEL_ONE_SUBGROUP;
              GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING] THEN
  REWRITE_TAC[local_level_one]);;

let LOCAL_GL_EMBEDDING_LEVEL_MATRIX = prove
 (`!(r:A ring) (P:A->bool) (n:A->bool)
   (m:((num->A->bool)#(num->A->bool)->bool)^2^2).
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> (finite_level_zero_matrix r n (local_gl_embedding r P m) <=>
             (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                    ==> m$i$j IN
                        IMAGE (ring_fractionate (adic_completion_ring r P)
                                {a | ring_regular (adic_completion_ring r P)
                                                  a})
                              (ring_carrier(adic_completion_ring r P))) /\
             m$2$1 IN
             IMAGE (ring_fractionate (adic_completion_ring r P)
                     {a | ring_regular (adic_completion_ring r P) a})
                   (ideal_generated (adic_completion_ring r P)
                     (IMAGE (adic_completion_ring_map r P) n))) /\
            (finite_level_one_matrix r n (local_gl_embedding r P m) <=>
             finite_level_zero_matrix r n (local_gl_embedding r P m) /\
             ring_sub (fraction_ring(adic_completion_ring r P)) (m$2$2)
                      (ring_1 (fraction_ring(adic_completion_ring r P))) IN
             IMAGE (ring_fractionate (adic_completion_ring r P)
                     {a | ring_regular (adic_completion_ring r P) a})
                   (ideal_generated (adic_completion_ring r P)
                     (IMAGE (adic_completion_ring_map r P) n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. finite_adele_splice r P (ring_0 (finite_adele_ring r)) s IN
        finite_adele_ideal_ball r n <=>
        s IN IMAGE (ring_fractionate (adic_completion_ring r P)
                     {x | ring_regular (adic_completion_ring r P) x})
                   (ideal_generated (adic_completion_ring (r:A ring) P)
                     (IMAGE (adic_completion_ring_map r P) n))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ADELICGL2_SPLICE_BALL THEN
    ASM_REWRITE_TAC[RING_0] THEN SIMP_TAC[ADELICGL2_FINITE_ADELE_0_BALL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[finite_level_zero_matrix; FORALL_1_2_2;
                ADELICGL2_LGE_MAT2_ENTRIES] THEN
    ASM_SIMP_TAC[ADELICGL2_SPLICE_INTEGRAL; IN_SUBRING_0; IN_SUBRING_1;
                 INTEGRAL_FINITE_ADELES_SUBRING];
    REWRITE_TAC[finite_level_one_matrix; ADELICGL2_LGE_MAT2_ENTRIES] THEN
    ASM_REWRITE_TAC[ADELICGL2_SPLICE_SUB_1]]);;

let IN_LOCAL_LEVEL_ONE = prove
 (`!(r:A ring) (P:A->bool) (n:A->bool)
   (g:((num->A->bool)#(num->A->bool)->bool)^2^2).
        g IN local_level_one r P n <=>
        g IN group_carrier(general_linear_group
                            (fraction_ring(adic_completion_ring r P))) /\
        finite_level_one_matrix r n (local_gl_embedding r P g) /\
        finite_level_one_matrix r n
         (local_gl_embedding r P
           (ring_matrix_inv (fraction_ring(adic_completion_ring r P)) g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[local_level_one; finite_level_one; IN_ELIM_THM] THEN
  MP_TAC(INST_TYPE [`:2`,`:N`]
   (ISPECL [`r:A ring`; `P:A->bool`]
     GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_INV) th) THEN
    MP_TAC(CONJUNCT1(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET;
                                  FORALL_IN_IMAGE] th))) THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* F. The Hecke generator diag(w, 1) at P: in GL_2(A_k) and in the finite    *)
(* adelic subgroup. The uniformizer w is proved to exist inline (the proof   *)
(* of Elliptic NF_UNIFORMIZER, not cited, to keep the Elliptic closure       *)
(* out).                                                                     *)
(* ------------------------------------------------------------------------- *)

let ADELICGL2_FGE_LGE_GL = prove
 (`!(k:A ring) (P:A->bool) (m:((num->A->bool)#(num->A->bool)->bool)^N^N).
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P m)
            IN group_carrier(general_linear_group(adele_ring k)) /\
            finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P m)
            IN finite_adelic_gl_subgroup k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `local_gl_embedding (ring_of_integers k) P
     (m:((num->A->bool)#(num->A->bool)->bool)^N^N) IN
    group_carrier(general_linear_group
     (finite_adele_ring(ring_of_integers(k:A ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING) THEN
    REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* FINITE_GL_EMBEDDING_LOCAL_INTEGRAL_LEVEL_ONE: for P a nonzero prime not   *)
(* containing the ideal n, a matrix of GL_2(K_P) with integral entries and   *)
(* integral inverse entries goes, through both embeddings, into              *)
(* adelic_level_one k n INTER finite_adelic_gl_subgroup k.                   *)
(* Local lemmas: lemma_mapunit, lemma_idfull (n O_P is all of O_P) and       *)
(* lemma_intsub (x - 1 is integral with x).                                  *)
let FINITE_GL_EMBEDDING_LOCAL_INTEGRAL_LEVEL_ONE =
  let lemma_mapunit = prove
   (`!(r:A ring) (P:A->bool) (a:A).
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          a IN ring_carrier r /\ ~(a IN P)
          ==> ring_unit (adic_completion_ring r P)
                        (adic_completion_ring_map r P a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `maximal_ideal r (P:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal r (P:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `a:A`]
      RING_UNIT_QUOTIENT_RING_MAXIMAL) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `a:A`]
      RING_UNIT_QUOTIENT_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
                   `ring_sub r (ring_mul r a y) (ring_1 r):A`;
                   `ring_1 (adic_completion_ring r (P:A->bool))`]
      ADIC_COMPLETION_RING_UNIT_ADD_IDEAL) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(fun th ->
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_SUB th) THEN
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_1; RING_SUB] THEN
    SUBGOAL_THEN
     `adic_completion_ring_map r (P:A->bool) (a:A) IN
        ring_carrier(adic_completion_ring r P) /\
      adic_completion_ring_map r P (y:A) IN
        ring_carrier(adic_completion_ring r P)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism; SUBSET; IN_IMAGE]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_SUB; RING_MUL; RING_1;
      RING_RULE `ring_add r (ring_1 r) (ring_sub r x (ring_1 r)) = x:A`] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL_EQ]) in
  let lemma_idfull = prove
   (`!(r:A ring) (P:A->bool) (n:A->bool).
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ring_ideal r n /\ ~(n SUBSET P)
          ==> ideal_generated (adic_completion_ring r P)
                (IMAGE (adic_completion_ring_map r P) n) =
              ring_carrier(adic_completion_ring r P)`,
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~((n:A->bool) SUBSET P)` THEN
    REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
      RING_IDEAL_EQ_CARRIER_UNIT) THEN
    DISCH_THEN(MP_TAC o SPEC
     `ideal_generated (adic_completion_ring r P)
        (IMAGE (adic_completion_ring_map r P) (n:A->bool))`) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `adic_completion_ring_map r (P:A->bool) (a:A)` THEN
    ASM_SIMP_TAC[lemma_mapunit] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [ASM_MESON_TAC[lemma_mapunit; RING_UNIT_IN_CARRIER];
      REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]]) in
  let lemma_intsub = prove
   (`!(r:A ring) (x:A#A->bool).
          x IN IMAGE (ring_fractionate r {a | ring_regular r a}) (ring_carrier
              r)
          ==> ring_sub (fraction_ring r) x (ring_1(fraction_ring r)) IN
              IMAGE (ring_fractionate r {a | ring_regular r a}) (ring_carrier
                  r)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_sub r (y:A) (ring_1 r)` THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    MP_TAC(ISPECL [`r:A ring`; `{a:A | ring_regular r a}`]
      RING_HOMOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th);
      MATCH_MP RING_HOMOMORPHISM_SUB th; RING_1])) in
  prove
   (`!(k:A ring) (P:A->bool) (n:A->bool)
     (m:((num->A->bool)#(num->A->bool)->bool)^2^2).
          number_field k /\ prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0 k}) /\ ring_ideal (ring_of_integers k) n /\
          ~(n SUBSET P) /\
          m IN group_carrier(general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
                     /\
          (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> m$i$j IN
                     IMAGE (ring_fractionate
                             (adic_completion_ring (ring_of_integers k) P)
                             {a | ring_regular
                                   (adic_completion_ring (ring_of_integers k) P)
                                   a})
                           (ring_carrier
                             (adic_completion_ring (ring_of_integers k) P)) /\
                     (ring_matrix_inv
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)) m)$i$j
                             IN
                     IMAGE (ring_fractionate
                             (adic_completion_ring (ring_of_integers k) P)
                             {a | ring_regular
                                   (adic_completion_ring (ring_of_integers k) P)
                                   a})
                           (ring_carrier
                             (adic_completion_ring (ring_of_integers k) P)))
          ==> finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P m) IN
              adelic_level_one k n INTER finite_adelic_gl_subgroup k`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_INTER; ADELICGL2_FGE_LGE_GL;
                 FINITE_GL_EMBEDDING_ADELIC_LEVEL] THEN
    SUBGOAL_THEN
     `(m:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      local_level_one (ring_of_integers k) P n`
    MP_TAC THENL [ALL_TAC; SIMP_TAC[local_level_one; IN_ELIM_THM]] THEN
    SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_LOCAL_LEVEL_ONE; LOCAL_GL_EMBEDDING_LEVEL_MATRIX] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `n:A->bool`]
      lemma_idfull) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[lemma_intsub; ARITH]);;

let ADELICGL2_HECKE_MAT_GL = prove
 (`!(k:A ring) (P:A->bool) w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k)
        ==> ring_mat2 (finite_adele_map (ring_of_integers k,k) I w P)
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_1
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
            IN group_carrier(general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (finite_adele_map (ring_of_integers k,k) I (w:A) P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)`;
      `\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x P`;
      `finite_adele_map (ring_of_integers k,k) I (w:A)`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_FINITE_ADELE_MAP THEN
        ASM_MESON_TAC[RING_OF_INTEGERS_FRACTION_FIELD];
        ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD] THEN
        ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO]);;

let HECKE_GENERATOR = prove
 (`!(k:A ring) (P:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> hecke_generator k P IN
            group_carrier(general_linear_group(adele_ring k)) /\
            hecke_generator k P IN finite_adelic_gl_subgroup k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hecke_generator] THEN
  MATCH_MP_TAC ADELICGL2_FGE_LGE_GL THEN
  MATCH_MP_TAC ADELICGL2_HECKE_MAT_GL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
          dedekind_valuation (ring_of_integers k,k) I P w = (&1:int)`
  (MP_TAC o SELECT_RULE) THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
    SUBGOAL_THEN `~(P = ring_carrier(ring_of_integers k):A->bool)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL_ALT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `1`; `2`]
      DEDEKIND_IDEAL_POW_SUBSET) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; IDEAL_POW_1] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:A` THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(u:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~(ring_0 k IN ideal_pow (ring_of_integers k) P 2:A->bool)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                     `ideal_pow (ring_of_integers k) P 2:A->bool`]
        IN_RING_IDEAL_0) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_RING_OF_INTEGERS; INT_OF_NUM_EQ] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                   `ideal_generated (ring_of_integers k) {u:A}`]
      DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                    RING_OF_INTEGERS] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_MINIMAL_EQ; RING_IDEAL_IDEAL_POW;
                 IDEAL_POW_1; SET_RULE
     `(x:A) IN s ==> (s INTER {x} SUBSET t <=> x IN t)`] THEN
    ARITH_TAC;
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* G. The diagonal embedding GL_N(k) -> GL_N(A_k) is a group monomorphism.   *)
(* ------------------------------------------------------------------------- *)

let GROUP_MONOMORPHISM_ADELE_MATRIX_MAP = prove
 (`!(k:A ring).
        number_field k
        ==> group_monomorphism
             (general_linear_group k:(A^N^N)group,
              general_linear_group(adele_ring k))
             (ring_matrix_map (adele_map k))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MONOMORPHISM_GENERAL_LINEAR_GROUP THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP]);;
