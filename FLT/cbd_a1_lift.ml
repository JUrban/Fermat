(* ========================================================================= *)
(* Langlands-Tunnell: the theta lift at the infinite places. Its central     *)
(* character is a Hecke character and, under the determinant condition, the  *)
(* idele norm; a right translation by a matrix over the infinite adeles is   *)
(* a change of the Gaussian parameters; invariance under SU(2); the torus    *)
(* average (no new definition).                                              *)
(*                                                                           *)
(* Setting (FLT/thetadatum.ml, thetakernel.ml): k and m number fields        *)
(* on one type, m of degree 2 over k (the inclusion is I), k without real    *)
(* embedding, chi a Hecke character of m of finite order; s the conjugation, *)
(* mu a Haar measure of the ideles of m, d a fundamental domain of the       *)
(* principal ideles, R a transversal of the unit ideles of k modulo norms.   *)
(* F = theta_level_lift (k,m) chi s mu d (theta_weil_act (k,m),              *)
(* theta_weil_ev (k,m)) (theta_weil_vector (k,m) chi) R is the level lift of *)
(* the concrete datum, XI = theta_central_character (k,m) chi                *)
(* (theta_weil_eps (k,m)) its central character.                             *)
(*                                                                           *)
(* Interface theorems.                                                       *)
(* THETA_WEIL_CENTRAL_CHARACTER_HECKE                                        *)
(*     XI is a Hecke character of k.                                         *)
(* THETA_WEIL_CENTRAL_CHARACTER_IDELE_NORM                                   *)
(*     If chi(P1) chi(P2) = 1 at the primes of m above the split primes of   *)
(*     k and chi(Q) = -1 at the primes of residue degree 2, outside a finite *)
(*     set, then XI is the idele norm on the ideles of k.                    *)
(* THETA_WEIL_LIFT_ARCH                                                      *)
(*     For y in GL2 of the infinite adeles: F(g * arch_gl_embedding k y) is  *)
(*     the product over the infinite places v of |det y_v| times the level   *)
(*     lift, at g, of the vector with the Gaussian parameters weil_arch_act  *)
(*     (y_v,(det y_v,1)) (0,1,1) (y_v the complex matrix of y at v).         *)
(* THETA_WEIL_LIFT_SLICE                                                     *)
(*     The case of one place: F(g * arch_gl_incl_at k w c) = |det c| times   *)
(*     the level lift of the vector with the parameter weil_arch_act         *)
(*     (c,(det c,1)) (0,1,1) at w.                                           *)
(* THETA_WEIL_LIFT_UNITARY_INVARIANT                                         *)
(*     has_arch_character_at0 k w (\u. Cx(&1)) F: F is right invariant under *)
(*     the matrices of SU(2) at every infinite place.                        *)
(* THETA_WEIL_LIFT_PAIRS_TORUS                                               *)
(*     For every vector (par,fam) of the space and rho > 0 the lift on the   *)
(*     pairs does not change when the parameter (b,al,be) at w is replaced   *)
(*     by (b,al rho^2,be / rho^2).                                           *)
(* THETA_WEIL_ACT_INFINITE_PAIR (a pair with finite parts 1 acts on the      *)
(* Gaussian parameters only).                                                *)
(*                                                                           *)
(* Route. The theorems of FLT/thetalift.ml on the lift on the pairs          *)
(* hold for every vector of the space: A1L_LIFT_EQ_PAIRS (THETA_LIFT_EQ_     *)
(* PAIRS for any vector, by THLF_LIFT_PAIRS_INDEPENDENT) and                 *)
(* THETA_LIFT_PAIRS_MUL give A1L_LIFT_MUL_PAIR: for a pair (x,h), theta_lift *)
(* v (g x) = sqrt |h| chi(h) theta_lift (act (x,h) v) g (both sides are 0    *)
(* where det g is not in k^x Nm(J(m))), and A1L_LEVEL_LIFT_MUL_PAIR for the  *)
(* level lift when x commutes with the diagonal matrices of the transversal. *)
(* For y over the infinite adeles the idele h of m with finite part 1 and    *)
(* the components det y_v, 1 at the two embeddings above the place v         *)
(* (A1L_IDELE_COMPONENTS: an idele with given components; A1L_ARCH_PAIR)     *)
(* pairs with arch_gl_embedding k y: its norm to k is det y by               *)
(* INFINITE_ADELE_EQ_PLACE_EMBEDDINGS (two infinite adeles that agree at the *)
(* embeddings chosen for the places are equal). A Hecke character of finite  *)
(* order is 1 at h (TLVL_HECKE_INFINITE_TRIVIAL), sqrt |h| is the product of *)
(* the |det y_v| (THETA_WEIL_EMBEDDINGS), and act (y,h) changes only the     *)
(* parameters: a pair with finite parts 1 is (1,1) at every prime, which     *)
(* acts as the identity (A1L_WEIL_PAIR_ONE, from WREP_PAIR_1 and WREP_REP of *)
(* FLT/weilrep.ml). The slice is the case y = arch_inf_gl_incl_at k w c      *)
(* (FLT/archsplitmatch.ml), the invariance under SU(2) is                    *)
(* WEIL_ARCH_UNITARY, and the torus statement is THETA_LIFT_PAIRS_NORM_ONE   *)
(* and _MUL at the pair (1,t), t the idele with the components rho, 1 / rho  *)
(* above w.                                                                  *)
(* XI = (chi o adele_transport (k,m) I) * eps * norm is a product of three   *)
(* Hecke characters: HECKE_CHARACTER_BASECHANGE; A1L_EPS_HECKE (eps is 1 on  *)
(* the open subgroup k^x Nm(J(m)), so it is continuous:                      *)
(* CONTINUOUS_MAP_RIGHT_INVARIANT_OPEN); the idele norm. XI is unramified    *)
(* outside the bad primes (the three factors: A1L_TRANSPORT_LOCAL_UNIT,      *)
(* A1L_EPS_LOCAL_UNIT, HECKE_UNRAMIFIED_AT_IDELE_NORM) and has the value of  *)
(* the idele norm at the uniformizer ideles (THHK_CENTRAL_CHARACTER_SPLIT,   *)
(* _INERT of FLT/thetahecke.ml), so HECKE_CHARACTER_EQ_UNIFORMIZER_          *)
(* IDELES (FLT/heckecharartin.ml) gives the second statement.                *)
(*                                                                           *)
(* The first section holds general lemmas. Loading: the three needs lines    *)
(* below in this order; the file sets its numeral priorities and restores    *)
(* the interface at its end; a1l_adele and a1l_vec are type abbreviations    *)
(* for this file only. LT_DIHEDRAL_THETA_LIFT is in                          *)
(* FLT/cbd_a1_dihedral.ml (it needs FLT/ltdihedralform.ml).                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetadihedral.ml        *)
(* comes first (the tree's own order of the theta chain).                    *)
(* ------------------------------------------------------------------------- *)

let cbd_a1_lift_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetadihedral.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := cbd_a1_lift_saved_tie;;

let cbd_a1_lift_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The type of an adele of a field on the type A (an abbreviation for this   *)
(* file only: it is removed at the end).                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("a1l_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two infinite adeles that agree at the embedding chosen for every infinite *)
(* place are equal: the other embeddings are the conjugates.                 *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_EQ_PLACE_EMBEDDINGS = prove
 (`!(k:A ring) z z'.
        z IN ring_carrier(infinite_adele_ring k) /\
        z' IN ring_carrier(infinite_adele_ring k) /\
        (!v. v IN infinite_places k
             ==> z(infinite_place_embedding k v) =
                 z'(infinite_place_embedding k v))
        ==> z = z'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_ADELE_EQ THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `gk:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x:A. norm((gk:A->complex) x)) IN infinite_places k`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `gk:A->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = infinite_place_embedding (k:A ring) (\x. norm((gk:A->complex) x))` THEN
  SUBGOAL_THEN
   `(e:A->complex) IN complex_embeddings k /\
    (z:(A->complex)->complex) e = z' e`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gk:A->complex`]
    INFINITE_PLACE_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (fun th -> ASM_MESON_TAC[th])
   (fun th ->
      SUBGOAL_THEN
       `gk = RESTRICTION (ring_carrier (k:A ring)) (cnj o (e:A->complex))`
      SUBST1_TAC THENL
       [REWRITE_TAC[th] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC COMPLEX_EMBEDDINGS_CNJ_CNJ THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[INFINITE_ADELE_CNJ]])));;

(* ------------------------------------------------------------------------- *)
(* The finite idele norm of 1 (the form for the integers of a number         *)
(* field is FINITE_IDELE_NORM_1 of FLT/cbd_real_partner.ml, which            *)
(* this file does not load).                                                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_NORM_RING_1 = prove
 (`!r:A ring.
        dedekind_domain r
        ==> finite_idele_norm r (ring_1(finite_adele_ring r)) = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_idele_norm] THEN
  MATCH_MP_TAC(MESON[PRODUCT_CLAUSES]
   `s = {} ==> product s (f:(A->bool)->real) = &1`) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  X_GEN_TAC `P:A->bool` THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] FINITE_ADELE_VALUATION_1) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion arch_gl_embedding of the matrices over the infinite adeles  *)
(* (FLT/spectralleaves.ml): its two projections, the determinant,            *)
(* membership in GL, and that it commutes with the diagonal matrices         *)
(* [t 0; 0 1] of infinite part 1.                                            *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_FST_ARCH_GL_EMBEDDING = prove
 (`!(k:A ring) (y:((A->complex)->complex)^N^N).
        ring_matrix_map FST (arch_gl_embedding k y) = y`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; arch_gl_embedding;
           LAMBDA_BETA; FST]);;

let RING_MATRIX_MAP_SND_ARCH_GL_EMBEDDING = prove
 (`!(k:A ring) (y:((A->complex)->complex)^N^N).
        ring_matrix_map SND (arch_gl_embedding k y) =
        ring_matrix_1 (finite_adele_ring(ring_of_integers k))`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT;
           arch_gl_embedding; LAMBDA_BETA; SND]);;

let RING_MATRIX_MAP_EVAL_ARCH_GL_EMBEDDING = prove
 (`!(k:A ring) (y:((A->complex)->complex)^N^N) (gk:A->complex).
        ring_matrix_map (\a. FST a gk) (arch_gl_embedding k y) =
        ring_matrix_map (\z. z gk) y`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; arch_gl_embedding;
           LAMBDA_BETA; FST]);;

let RING_MATRIX_ARCH_GL_EMBEDDING = prove
 (`!(k:A ring) (y:((A->complex)->complex)^N^N).
        ring_matrix (infinite_adele_ring k) y
        ==> ring_matrix (adele_ring k) (arch_gl_embedding k y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN DISCH_TAC THEN
  SIMP_TAC[arch_gl_embedding; LAMBDA_BETA; adele_ring; PROD_RING;
           IN_CROSS] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]]);;

let RING_MATRIX_DET_ARCH_GL_EMBEDDING = prove
 (`!(k:A ring) (y:((A->complex)->complex)^N^N).
        ring_matrix (infinite_adele_ring k) y
        ==> ring_matrix_det (adele_ring k) (arch_gl_embedding k y) =
            (ring_matrix_det (infinite_adele_ring k) y,
             ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_ARCH_GL_EMBEDDING) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
    `FST:a1l_adele->(A->complex)->complex`;
    `arch_gl_embedding (k:A ring) (y:((A->complex)->complex)^N^N)`]
   RING_MATRIX_DET_MAP) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `finite_adele_ring(ring_of_integers (k:A ring))`;
    `SND:a1l_adele->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `arch_gl_embedding (k:A ring) (y:((A->complex)->complex)^N^N)`]
   RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[ADELE_RING_FST_SND; RING_MATRIX_MAP_FST_ARCH_GL_EMBEDDING;
                  RING_MATRIX_MAP_SND_ARCH_GL_EMBEDDING;
                  RING_MATRIX_DET_1] THEN
  SIMP_TAC[]);;

let ARCH_GL_EMBEDDING_IN_GENERAL_LINEAR_GROUP = prove
 (`!(k:A ring) (y:((A->complex)->complex)^N^N).
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_gl_embedding k y IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_ARCH_GL_EMBEDDING;
               RING_MATRIX_DET_ARCH_GL_EMBEDDING] THEN
  ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1]);;

let ARCH_GL_EMBEDDING_MAT2_DIAG_COMMUTE = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2) t.
        ring_matrix (infinite_adele_ring k) y /\
        t IN ring_carrier(adele_ring k) /\
        FST t = ring_1(infinite_adele_ring k)
        ==> ring_matrix_mul (adele_ring k) (arch_gl_embedding k y)
              (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                           (ring_1(adele_ring k))) =
            ring_matrix_mul (adele_ring k)
              (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                           (ring_1(adele_ring k)))
              (arch_gl_embedding k y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_ARCH_GL_EMBEDDING) THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring))
      (ring_mat2 (t:a1l_adele) (ring_0(adele_ring k)) (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(t:a1l_adele) IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN
    ASM_REWRITE_TAC[ADELE_RING_FST_SND];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX] THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_FST_ARCH_GL_EMBEDDING;
                  RING_MATRIX_MAP_SND_ARCH_GL_EMBEDDING;
                  RING_MATRIX_MAP_MAT2; ADELE_RING_FST_SND;
                  GSYM RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID; RING_MATRIX_MAT2;
               RING_0; RING_1]);;

(* ========================================================================= *)
(* Ideles of m with finite part 1 and given components at the two            *)
(* embeddings chosen above every infinite place of k.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For infinite ideles u1, u2 of k there is an idele h of m with finite part *)
(* 1 and with the components u1 e, u2 e at theta_weil_emb1 (k,m) v and       *)
(* theta_weil_emb2 (k,m) v, e the embedding of k chosen for the place v      *)
(* (the components at the conjugate embeddings are the conjugates). The      *)
(* witness: f |-> u1 (f restricted to k) at the embeddings f of m that are   *)
(* some theta_weil_emb1 (k,m) v or its conjugate, and u2 (f restricted to k) *)
(* at the others.                                                            *)
(* ------------------------------------------------------------------------- *)

let A1L_IDELE_COMPONENTS = prove
 (`!(k:A ring) (m:A ring) u1 u2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        ring_unit (infinite_adele_ring k) u1 /\
        ring_unit (infinite_adele_ring k) u2
        ==> ?h. ring_unit (adele_ring m) h /\
                SND h = ring_1(finite_adele_ring(ring_of_integers m)) /\
                !v. v IN infinite_places k
                    ==> FST h (theta_weil_emb1 (k,m) v) =
                        u1(infinite_place_embedding k v) /\
                        FST h (theta_weil_emb2 (k,m) v) =
                        u2(infinite_place_embedding k v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `r = \f:A->complex. RESTRICTION (ring_carrier (k:A ring)) (f o (I:A->A))`
  THEN
  ABBREV_TAC
   `cm = \f:A->complex. RESTRICTION (ring_carrier (m:A ring)) (cnj o f)` THEN
  ABBREV_TAC
   `ck = \gk:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o gk)` THEN
  ABBREV_TAC `pl = \(gk:A->complex) (x:A). norm(gk x)` THEN
  ABBREV_TAC `em1 = theta_weil_emb1 (k:A ring,m:A ring)` THEN
  ABBREV_TAC `em2 = theta_weil_emb2 (k:A ring,m:A ring)` THEN
  ABBREV_TAC `e = infinite_place_embedding (k:A ring)` THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> x IN ring_carrier m`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (k:A ring,m:A ring) I` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; I_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->complex.
        f IN complex_embeddings m
        ==> (r:(A->complex)->A->complex) f IN complex_embeddings k /\
            (cm:(A->complex)->A->complex) f IN complex_embeddings m /\
            cm(cm f) = f /\
            r(cm f) = (ck:(A->complex)->A->complex) (r f)`
  (LABEL_TAC "fm") THENL
   [X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["r"; "cm"; "ck"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN
      EXISTS_TAC `m:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COMPLEX_EMBEDDINGS_CNJ THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COMPLEX_EMBEDDINGS_CNJ_CNJ THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM; I_THM] THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gk:A->complex.
        gk IN complex_embeddings k
        ==> ~((ck:(A->complex)->A->complex) gk = gk) /\
            (pl:(A->complex)->A->real) (ck gk) = pl gk /\
            (u1:(A->complex)->complex) (ck gk) = cnj(u1 gk) /\
            (u2:(A->complex)->complex) (ck gk) = cnj(u2 gk)`
  (LABEL_TAC "fk") THENL
   [X_GEN_TAC `gk:A->complex` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["pl"; "ck"] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `gk:A->complex`] REAL_EMBEDDINGS_CNJ) THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY];
      MATCH_MP_TAC NORM_CONJUGATE_EMBEDDING THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A->real.
        v IN infinite_places k
        ==> (e:(A->real)->A->complex) v IN complex_embeddings k /\
            (pl:(A->complex)->A->real) (e v) = v /\
            (em1:(A->real)->A->complex) v IN complex_embeddings m /\
            (em2:(A->real)->A->complex) v IN complex_embeddings m /\
            ~(em1 v = em2 v) /\
            (r:(A->complex)->A->complex) (em1 v) = e v /\
            r (em2 v) = e v`
  (LABEL_TAC "fv") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["pl"; "e"; "em1"; "em2"; "r"] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `v:A->real`]
      TINF_EMBEDDINGS_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->complex.
        f IN complex_embeddings m
        ==> ((?v:A->real. v IN infinite_places k /\
                          ((cm:(A->complex)->A->complex) f = em1 v \/
                           cm f = cm(em1 v))) <=>
             (?v. v IN infinite_places k /\ (f = em1 v \/ f = cm(em1 v))))`
  (LABEL_TAC "ft") THENL
   [USE_THEN "fm" MP_TAC THEN USE_THEN "fv" MP_TAC THEN SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = RESTRICTION (complex_embeddings (m:A ring))
         (\f:A->complex.
              if ?v:A->real. v IN infinite_places k /\
                             (f = em1 v \/
                              f = (cm:(A->complex)->A->complex) (em1 v))
              then (u1:(A->complex)->complex)
                     ((r:(A->complex)->A->complex) f)
              else (u2:(A->complex)->complex) (r f))` THEN
  SUBGOAL_THEN
   `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring m)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier (m:A ring)) (cnj o (f:A->complex)) =
      (cm:(A->complex)->A->complex) f`
    SUBST1_TAC THENL [EXPAND_TAC "cm" THEN REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `(z:(A->complex)->complex),
    ring_1(finite_adele_ring(ring_of_integers (m:A ring)))` THEN
  REWRITE_TAC[FST; SND; adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN
    X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN EXPAND_TAC "z" THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN EXPAND_TAC "z" THEN
  REWRITE_TAC[RESTRICTION] THEN
  USE_THEN "fv" (MP_TAC o SPEC `v:A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(?v':A->real. v' IN infinite_places k /\
                  ((em1:(A->real)->A->complex) v = em1 v' \/
                   em1 v = (cm:(A->complex)->A->complex) (em1 v'))) /\
    ~(?v':A->real. v' IN infinite_places k /\
                   ((em2:(A->real)->A->complex) v = em1 v' \/
                    em2 v = cm(em1 v')))`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `v:A->real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ (b \/ c)) <=> a ==> ~b /\ ~c`] THEN
  X_GEN_TAC `v':A->real` THEN DISCH_TAC THEN
  USE_THEN "fv" (MP_TAC o SPEC `v':A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
  USE_THEN "fm" (MP_TAC o SPEC `(em1:(A->real)->A->complex) v'`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
  USE_THEN "fk" (MP_TAC o SPEC `(e:(A->real)->A->complex) v'`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
  CONJ_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN
    MP_TAC(AP_TERM `pl:(A->complex)->A->real`
            (AP_TERM `r:(A->complex)->A->complex` th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THENL
   [DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SYM o AP_TERM `r:(A->complex)->A->complex`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An idele h of m with finite part 1: its infinite part is a unit, the      *)
(* square root of its idele norm is the product over the places of k of the  *)
(* absolute values of its two components, its norm to k has finite part 1,   *)
(* and a Hecke character of finite order is 1 at it.                         *)
(* ------------------------------------------------------------------------- *)

let A1L_IDELE_FINITE_ONE = prove
 (`!(k:A ring) (m:A ring) h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        ring_unit (adele_ring m) h /\
        SND h = ring_1(finite_adele_ring(ring_of_integers m))
        ==> ring_unit (infinite_adele_ring m) (FST h) /\
            (FST h,ring_1(finite_adele_ring(ring_of_integers m))) = h /\
            sqrt(idele_norm m h) =
            product (infinite_places k)
              (\v. norm(FST h (theta_weil_emb1 (k,m) v)) *
                   norm(FST h (theta_weil_emb2 (k,m) v))) /\
            FST(idelic_norm (k,m) I h) IN
            ring_carrier(infinite_adele_ring k) /\
            SND(idelic_norm (k,m) I h) =
            ring_1(finite_adele_ring(ring_of_integers k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(FST(h:a1l_adele),
     ring_1(finite_adele_ring(ring_of_integers (m:A ring)))) = h`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (infinite_adele_ring (m:A ring)) (FST(h:a1l_adele))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`infinite_adele_ring (m:A ring)`;
      `finite_adele_ring(ring_of_integers (m:A ring))`;
      `FST(h:a1l_adele)`;
      `ring_1(finite_adele_ring(ring_of_integers (m:A ring)))`]
     RING_UNIT_PROD_RING) THEN
    ASM_REWRITE_TAC[GSYM adele_ring; RING_UNIT_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[idele_norm] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FINITE_IDELE_NORM_RING_1; DEDEKIND_RING_OF_INTEGERS;
                 REAL_MUL_RID] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `FST(h:a1l_adele)` o CONJUNCT1)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[PRODUCT_POW] THEN MATCH_MP_TAC POW_2_SQRT THEN
    MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE];
    REWRITE_TAC[idelic_norm; FST] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      INFINITE_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    REWRITE_TAC[idelic_norm; SND] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THSM_IDELIC_NORM_1) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[idelic_norm; adele_ring; PROD_RING; PAIR_EQ; FST; SND] THEN
    SIMP_TAC[]]);;

let A1L_HECKE_FINITE_ONE = prove
 (`!(k:A ring) (m:A ring) chi h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        ring_unit (adele_ring m) h /\
        SND h = ring_1(finite_adele_ring(ring_of_integers m))
        ==> chi h = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `h:a1l_adele`]
    A1L_IDELE_FINITE_ONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A ring`; `chi:a1l_adele->complex`; `FST(h:a1l_adele)`]
    TLVL_HECKE_INFINITE_TRIVIAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] TBND_REAL_EMBEDDINGS_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The norm to k of such an idele is the adele of k with finite part 1 whose *)
(* component at the embedding chosen for a place is the product of the two   *)
(* components above it.                                                      *)
(* ------------------------------------------------------------------------- *)

let A1L_IDELIC_NORM_FINITE_ONE = prove
 (`!(k:A ring) (m:A ring) h z.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        ring_unit (adele_ring m) h /\
        SND h = ring_1(finite_adele_ring(ring_of_integers m)) /\
        z IN ring_carrier(infinite_adele_ring k) /\
        (!v. v IN infinite_places k
             ==> z(infinite_place_embedding k v) =
                 FST h (theta_weil_emb1 (k,m) v) *
                 FST h (theta_weil_emb2 (k,m) v))
        ==> idelic_norm (k,m) I h =
            (z,ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `h:a1l_adele`]
    A1L_IDELE_FINITE_ONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  MATCH_MP_TAC INFINITE_ADELE_EQ_PLACE_EMBEDDINGS THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    THETA_WEIL_COMPONENTS_INFINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `h:a1l_adele` o el 8 o CONJUNCTS) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

(* ========================================================================= *)
(* A pair with finite parts 1 acts on the Gaussian parameters only.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The local pair (1,1) acts as the identity on the Schwartz space           *)
(* (WREP_PAIR_1 and WREP_REP of FLT/weilrep.ml).                             *)
(* ------------------------------------------------------------------------- *)

let A1L_WEIL_PAIR_ONE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi ms n top.
        weil_datum (k,l,h,nv,p0,psi,ms) n top
        ==> weil_selfdual (k,l,h,nv,p0,psi,ms)
            ==> !f. weil_schwartz (k,l,h,nv,p0,psi,ms) f
                    ==> weil_pair (k,l,h,nv,p0,psi,ms)
                          (ring_matrix_1 k,ring_1 l) f = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `ms:B measure_space`; `n:int`; `top:B topology`;
    `f:B->complex`; `ring_matrix_1 (k:A ring):A^2^2`] WREP_PAIR_1) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_1;
                  RING_MATRIX_DET_1; RING_UNIT_1] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP WREP_NORM_1) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `ms:B measure_space`; `n:int`; `top:B topology`]
   WREP_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B->complex` o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A pair (x,h) whose finite parts are 1 does not change a family of         *)
(* Schwartz functions: at every nonzero prime its components are (1,1).      *)
(* ------------------------------------------------------------------------- *)

let A1L_FAM_ACT_FINITE_ONE = prove
 (`!(k:A ring) (m:A ring) (x:a1l_adele^2^2) (h:a1l_adele) fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> SND(x$i$j) =
                   if i = j
                   then ring_1(finite_adele_ring(ring_of_integers k))
                   else ring_0(finite_adele_ring(ring_of_integers k))) /\
        SND h = ring_1(finite_adele_ring(ring_of_integers m)) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> weil_schwartz (theta_weil_local (k,m) P) (fam P))
        ==> theta_weil_fam_act (k,m) (x,h) fam = fam`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_weil_fam_act] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
  BETA_TAC THEN
  ASM_CASES_TAC
   `prime_ideal (ring_of_integers k) (P:A->bool) /\
    ~(P = {ring_0 (k:A ring)})` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[theta_weil_act_at] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 4 (CONJUNCTS th)) THEN
    ASSUME_TAC(REWRITE_RULE[ADELE_RING_FST_SND] (el 8 (CONJUNCTS th))) THEN
    ASSUME_TAC(REWRITE_RULE[ADELE_RING_FST_SND] (el 9 (CONJUNCTS th)))) THEN
  SUBGOAL_THEN
   `ring_matrix_map (\a:a1l_adele. SND a (P:A->bool)) (x:a1l_adele^2^2) =
    ring_matrix_1
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT;
             DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `semilocal_idele (k:A ring,m:A ring) I (P:A->bool) (h:a1l_adele) =
    ring_1(completion_fibre (k,m) I P)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `semilocal_idele (k:A ring,m:A ring) I (P:A->bool)
        (ring_1(adele_ring m))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[semilocal_idele] THEN ASM_REWRITE_TAC[ADELE_RING_FST_SND];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TACT_LOCAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[theta_weil_local] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP A1L_WEIL_PAIR_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The recommended statement of the hand-over.                               *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_ACT_INFINITE_PAIR = prove
 (`!(k:A ring) (m:A ring) (x:a1l_adele^2^2) h par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (x,h) IN theta_pairs (k,m) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> SND(x$i$j) =
                   if i = j
                   then ring_1(finite_adele_ring(ring_of_integers k))
                   else ring_0(finite_adele_ring(ring_of_integers k))) /\
        SND h = ring_1(finite_adele_ring(ring_of_integers m)) /\
        (par,fam) IN theta_weil_space (k,m)
        ==> theta_weil_act (k,m) (x,h) (par,fam) =
            (theta_weil_par_act (k,m) (x,h) par,fam)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[theta_weil_act; PAIR_EQ] THEN
  MATCH_MP_TAC A1L_FAM_ACT_FINITE_ONE THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The lift of any vector of the concrete datum: right translation by the    *)
(* matrix of a pair is the action of the pair on the vector.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The type of the vectors of the concrete datum of FLT/thetakernel.ml       *)
(* (an abbreviation for this file only: it is removed at the end), and the   *)
(* theorems on an abstract theta kernel datum at the concrete datum for the  *)
(* standing objects k, m, chi, s, ms, d of a goal.                           *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("a1l_vec",
 `:((A->real)->complex#real#real)#
   ((A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`);;

let a1l_datum_tms =
  [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
   `ms:a1l_adele measure_space`; `d:a1l_adele->bool`;
   `theta_weil_space (k:A ring,m:A ring)`;
   `theta_weil_act (k:A ring,m:A ring)`;
   `theta_weil_ev (k:A ring,m:A ring)`;
   `theta_weil_eps (k:A ring,m:A ring)`;
   `theta_weil_vector (k:A ring,m:A ring) chi`;
   `theta_weil_level (k:A ring,m:A ring) chi`;
   `theta_weil_bad (k:A ring,m:A ring) chi`];;

let a1l_at_datum th = ISPECL a1l_datum_tms th;;

let A1L_DATUM_TAC : tactic =
  SUBGOAL_THEN
   `theta_kernel_datum (k:A ring,m:A ring) chi
      (theta_weil_space (k,m),theta_weil_act (k,m),theta_weil_ev (k,m),
       theta_weil_eps (k,m),theta_weil_vector (k,m) chi,
       theta_weil_level (k,m) chi,theta_weil_bad (k,m) chi)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THETA_KERNEL_DATUM_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* THETA_LIFT_EQ_PAIRS of FLT/thetalift.ml for every vector of the           *)
(* space (there: for the vector of the datum): the value of the lift is the  *)
(* value of the lift on the pairs at any pair over the matrix.               *)
(* ------------------------------------------------------------------------- *)

let A1L_LIFT_EQ_PAIRS = prove
 (`!(k:A ring) (m:A ring) chi s ms d v gg a h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        v IN theta_weil_space (k,m) /\
        gg IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) gg =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)
        ==> theta_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m)) v gg =
            theta_lift_pairs (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m)) v
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_map (adele_map k)
                    (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k)
                               (ring_1 k)))
                 gg,h)`,
  REPEAT STRIP_TAC THEN A1L_DATUM_TAC THEN REWRITE_TAC[theta_lift] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `h:a1l_adele`] o
      REWRITE_RULE[NOT_EXISTS_THM] o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC
   `p0 = @p. ?a h.
             ring_unit k a /\ ring_unit (adele_ring (m:A ring)) h /\
             ring_matrix_det (adele_ring (k:A ring)) (gg:a1l_adele^2^2) =
             ring_mul (adele_ring k) (adele_map k a)
                      (idelic_norm (k,m) I h) /\
             p = (ring_matrix_mul (adele_ring k)
                   (ring_matrix_map (adele_map k)
                     (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k)
                                (ring_1 k)))
                   gg,h)` THEN
  SUBGOAL_THEN
   `?a' h'.
        ring_unit k a' /\ ring_unit (adele_ring (m:A ring)) h' /\
        ring_matrix_det (adele_ring (k:A ring)) (gg:a1l_adele^2^2) =
        ring_mul (adele_ring k) (adele_map k a') (idelic_norm (k,m) I h') /\
        p0 = (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k)
                 (ring_mat2 (ring_inv k a') (ring_0 k) (ring_0 k) (ring_1 k)))
               gg,h')`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p0" THEN CONV_TAC SELECT_CONV THEN
    MAP_EVERY EXISTS_TAC
     [`ring_matrix_mul (adele_ring k)
        (ring_matrix_map (adele_map (k:A ring))
          (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
        (gg:a1l_adele^2^2),(h:a1l_adele)`; `a:A`; `h:a1l_adele`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(a1l_at_datum THLF_LIFT_PAIRS_INDEPENDENT) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Right translation by the matrix of a pair (x,h): the lift of v at gg x is *)
(* sqrt |h| chi(h) times the lift of the vector act (x,h) v at gg. Where det *)
(* gg is a k^x Nm(J(m)) this is THETA_LIFT_PAIRS_MUL; elsewhere both sides   *)
(* are 0.                                                                    *)
(* ------------------------------------------------------------------------- *)

let A1L_LIFT_MUL_PAIR = prove
 (`!(k:A ring) (m:A ring) chi s ms d v gg x h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        v IN theta_weil_space (k,m) /\
        gg IN group_carrier(general_linear_group(adele_ring k)) /\
        (x,h) IN theta_pairs (k,m)
        ==> theta_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m)) v
              (ring_matrix_mul (adele_ring k) gg x) =
            Cx(sqrt(idele_norm m h)) * chi h *
            theta_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              (theta_weil_act (k,m) (x,h) v) gg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN A1L_DATUM_TAC THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [THLF_IN_PAIRS] th) in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; SYM(el 2 cs)]) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  SUBGOAL_THEN
   `theta_weil_act (k:A ring,m:A ring) (x,h) (v:a1l_vec) IN
    theta_weil_space (k,m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`]
      THETA_WEIL_K1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?a h1. ring_unit k a /\ ring_unit (adele_ring (m:A ring)) h1 /\
           ring_matrix_det (adele_ring (k:A ring)) (gg:a1l_adele^2^2) =
           ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h1)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h1:a1l_adele`
      STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC
     `dg:a1l_adele^2^2 =
      ring_matrix_map (adele_map (k:A ring))
        (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k))` THEN
    SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring)) (dg:a1l_adele^2^2)`
    ASSUME_TAC THENL
     [EXPAND_TAC "dg" THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_INV; RING_0; RING_1;
                   RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring (m:A ring)) (ring_mul (adele_ring m) h1 h)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) (gg:a1l_adele^2^2)
        (x:a1l_adele^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_det (adele_ring (k:A ring))
        (ring_matrix_mul (adele_ring k) gg (x:a1l_adele^2^2)) =
      ring_mul (adele_ring k) (adele_map k a)
        (idelic_norm (k,m) I (ring_mul (adele_ring m) h1 h))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ring_matrix_mul (adele_ring (k:A ring)) (dg:a1l_adele^2^2)
         (gg:a1l_adele^2^2),
       (h1:a1l_adele)) IN theta_pairs (k,m)`
    ASSUME_TAC THENL
     [EXPAND_TAC "dg" THEN MATCH_MP_TAC THLF_DIAG_PAIR THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
      `ms:a1l_adele measure_space`; `d:a1l_adele->bool`; `v:a1l_vec`;
      `ring_matrix_mul (adele_ring (k:A ring)) (gg:a1l_adele^2^2)
        (x:a1l_adele^2^2)`;
      `a:A`; `ring_mul (adele_ring (m:A ring)) h1 h`]
     A1L_LIFT_EQ_PAIRS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
      `ms:a1l_adele measure_space`; `d:a1l_adele->bool`;
      `theta_weil_act (k:A ring,m:A ring) (x,h) (v:a1l_vec)`;
      `gg:a1l_adele^2^2`; `a:A`; `h1:a1l_adele`]
     A1L_LIFT_EQ_PAIRS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`v:a1l_vec`;
      `ring_matrix_mul (adele_ring (k:A ring)) (dg:a1l_adele^2^2)
         (gg:a1l_adele^2^2),
       (h1:a1l_adele)`;
      `x:a1l_adele^2^2`; `h:a1l_adele`]
     (a1l_at_datum THETA_LIFT_PAIRS_MUL)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[theta_pair_mul] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
    `ms:a1l_adele measure_space`; `d:a1l_adele->bool`;
    `theta_weil_act (k:A ring,m:A ring)`;
    `theta_weil_ev (k:A ring,m:A ring)`; `v:a1l_vec`; `gg:a1l_adele^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring)) (gg:a1l_adele^2^2)
        (x:a1l_adele^2^2)`;
    `idelic_norm (k:A ring,m:A ring) I (h:a1l_adele)`]
   THLF_LIFT_OUTSIDE_PAIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ring_1 (k:A ring)`; `h:a1l_adele`] THEN
      ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_UNIT_IN_CARRIER];
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MATRIX_DET]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
    `ms:a1l_adele measure_space`; `d:a1l_adele->bool`;
    `theta_weil_act (k:A ring,m:A ring)`;
    `theta_weil_ev (k:A ring,m:A ring)`;
    `theta_weil_act (k:A ring,m:A ring) (x,h) (v:a1l_vec)`;
    `gg:a1l_adele^2^2`]
   THLF_LIFT_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The same for the lift with the level, for a matrix x that commutes with   *)
(* the diagonal matrices of the transversal.                                 *)
(* ------------------------------------------------------------------------- *)

let A1L_LEVEL_LIFT_MUL_PAIR = prove
 (`!(k:A ring) (m:A ring) chi s ms d R v gg x h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
        v IN theta_weil_space (k,m) /\
        gg IN group_carrier(general_linear_group(adele_ring k)) /\
        (x,h) IN theta_pairs (k,m) /\
        (!t. t IN R
             ==> ring_matrix_mul (adele_ring k) x
                   (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                                (ring_1(adele_ring k))) =
                 ring_matrix_mul (adele_ring k)
                   (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                                (ring_1(adele_ring k))) x)
        ==> theta_level_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m)) v R
              (ring_matrix_mul (adele_ring k) gg x) =
            Cx(sqrt(idele_norm m h)) * chi h *
            theta_level_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              (theta_weil_act (k,m) (x,h) v) R gg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  SUBGOAL_THEN `FINITE(R:a1l_adele->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `theta_unit_transversal (k:A ring,m:A ring)
        (theta_weil_bad (k,m) chi) R` THEN
    REWRITE_TAC[theta_unit_transversal] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[theta_level_lift] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:a1l_adele` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `theta_weil_bad (k:A ring,m:A ring) chi`;
    `R:a1l_adele->bool`; `t:a1l_adele`] THLF_TRANSVERSAL_DIAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:a1l_adele`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `dt:a1l_adele^2^2 =
    ring_mat2 (t:a1l_adele) (ring_0(adele_ring (k:A ring)))
              (ring_0(adele_ring k)) (ring_1(adele_ring k))` THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) (gg:a1l_adele^2^2)
                       (x:a1l_adele^2^2)) (dt:a1l_adele^2^2) =
    ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) gg dt) x`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_matrix (adele_ring (k:A ring)) (gg:a1l_adele^2^2) /\
      ring_matrix (adele_ring k) (x:a1l_adele^2^2) /\
      ring_matrix (adele_ring k) (dt:a1l_adele^2^2)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_mul (adele_ring (k:A ring)) (gg:a1l_adele^2^2)
        (ring_matrix_mul (adele_ring k) (x:a1l_adele^2^2)
                         (dt:a1l_adele^2^2))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC A1L_LIFT_MUL_PAIR THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* The lift at the infinite places (what a1c integrates): a right            *)
(* translation by a matrix over the infinite adeles is a change of the       *)
(* Gaussian parameters.                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The idele of m that pairs with arch_gl_embedding k y: finite part 1, the  *)
(* determinant of the complex matrix of y at the first embedding above       *)
(* every place and 1 at the second.                                          *)
(* ------------------------------------------------------------------------- *)

let A1L_ARCH_PAIR = prove
 (`!(k:A ring) (m:A ring) (y:((A->complex)->complex)^2^2).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ?h. ring_unit (adele_ring m) h /\
                SND h = ring_1(finite_adele_ring(ring_of_integers m)) /\
                (arch_gl_embedding k y,h) IN theta_pairs (k,m) /\
                !v. v IN infinite_places k
                    ==> FST h (theta_weil_emb1 (k,m) v) =
                        ring_matrix_det complex_ring
                          (ring_matrix_map
                            (\a:(A->complex)->complex.
                                 a (infinite_place_embedding k v)) y
                           :complex^2^2) /\
                        FST h (theta_weil_emb2 (k,m) v) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (y:((A->complex)->complex)^2^2) /\
    ring_unit (infinite_adele_ring k)
      (ring_matrix_det (infinite_adele_ring k) y)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
    `ring_matrix_det (infinite_adele_ring (k:A ring))
       (y:((A->complex)->complex)^2^2)`;
    `ring_1(infinite_adele_ring (k:A ring))`] A1L_IDELE_COMPONENTS) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h:a1l_adele` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp0"))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> infinite_place_embedding k v IN complex_embeddings k /\
            ring_1(infinite_adele_ring k) (infinite_place_embedding k v) =
            Cx(&1)`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[THLF_IN_PAIRS] THEN
    ASM_SIMP_TAC[ARCH_GL_EMBEDDING_IN_GENERAL_LINEAR_GROUP;
                 RING_MATRIX_DET_ARCH_GL_EMBEDDING] THEN
    MATCH_MP_TAC A1L_IDELIC_NORM_FINITE_ONE THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "comp0" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RID];
    ALL_TAC] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  USE_THEN "comp0" (MP_TAC o SPEC `v:A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  USE_THEN "one" (MP_TAC o SPEC `v:A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`; `complex_ring`;
    `\a:(A->complex)->complex. a (infinite_place_embedding (k:A ring) v)`;
    `y:((A->complex)->complex)^2^2`] RING_MATRIX_DET_MAP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL]);;

(* ------------------------------------------------------------------------- *)
(* THETA_WEIL_LIFT_ARCH: for y in GL2 of the infinite adeles the lift at g * *)
(* arch_gl_embedding k y is the product over the places of the absolute      *)
(* values of the determinants of the complex matrices y_v of y, times the    *)
(* lift of the vector with the parameters weil_arch_act (y_v,                *)
(* (det y_v,1)) (0,1,1) at g.                                                *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_LIFT_ARCH = prove
 (`!(k:A ring) (m:A ring) chi s mu d R g
    (y:((A->complex)->complex)^2^2).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> theta_level_lift (k,m) chi s mu d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              (theta_weil_vector (k,m) chi) R
              (ring_matrix_mul (adele_ring k) g (arch_gl_embedding k y)) =
            Cx(product (infinite_places k)
                 (\v. norm(ring_matrix_det complex_ring
                        (ring_matrix_map
                          (\a:(A->complex)->complex.
                               a (infinite_place_embedding k v)) y
                         :complex^2^2)))) *
            theta_level_lift (k,m) chi s mu d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              ((\v:A->real.
                  if v IN infinite_places k
                  then weil_arch_act
                        ((ring_matrix_map
                           (\a:(A->complex)->complex.
                                a (infinite_place_embedding k v)) y
                          :complex^2^2),
                         (ring_matrix_det complex_ring
                           (ring_matrix_map
                             (\a:(A->complex)->complex.
                                  a (infinite_place_embedding k v)) y
                            :complex^2^2),Cx(&1)))
                        (Cx(&0),&1,&1)
                  else (Cx(&0),&1,&1)),
               SND(theta_weil_vector (k,m) chi))
              R g`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
    `ms:a1l_adele measure_space`; `d:a1l_adele->bool`; `R:a1l_adele->bool`;
    `gg:a1l_adele^2^2`; `y:((A->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `theta_weil_vector (k:A ring,m:A ring) chi IN theta_weil_space (k,m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TLVL_VECTOR_IN_SPACE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `finite_order_hecke_character (m:A ring) (chi:a1l_adele->complex)` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (y:((A->complex)->complex)^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:((A->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
    THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `y:((A->complex)->complex)^2^2`]
   A1L_ARCH_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:a1l_adele`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
    `ms:a1l_adele measure_space`; `d:a1l_adele->bool`; `R:a1l_adele->bool`;
    `theta_weil_vector (k:A ring,m:A ring) chi`; `gg:a1l_adele^2^2`;
    `arch_gl_embedding (k:A ring) (y:((A->complex)->complex)^2^2)`;
    `h:a1l_adele`] A1L_LEVEL_LIFT_MUL_PAIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:a1l_adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `theta_weil_bad (k:A ring,m:A ring) chi`;
      `R:a1l_adele->bool`; `t:a1l_adele`] THLF_TRANSVERSAL_DIAG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC ARCH_GL_EMBEDDING_MAT2_DIAG_COMMUTE THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    UNDISCH_TAC
     `theta_unit_transversal (k:A ring,m:A ring)
        (theta_weil_bad (k,m) chi) R` THEN
    REWRITE_TAC[theta_unit_transversal] THEN
    DISCH_THEN(MP_TAC o SPEC `t:a1l_adele` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `h:a1l_adele`]
   A1L_HECKE_FINITE_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `h:a1l_adele`]
    A1L_IDELE_FINITE_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS)] THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "comp" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_RID];
    ALL_TAC] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `theta_weil_act (k:A ring,m:A ring)
      (arch_gl_embedding k (y:((A->complex)->complex)^2^2),h)
      (theta_weil_vector (k,m) chi) =
    (theta_weil_par_act (k,m) (arch_gl_embedding k y,h)
       (FST(theta_weil_vector (k,m) chi)),
     SND(theta_weil_vector (k,m) chi))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `arch_gl_embedding (k:A ring) (y:((A->complex)->complex)^2^2)`;
      `h:a1l_adele`; `FST(theta_weil_vector (k:A ring,m:A ring) chi)`;
      `SND(theta_weil_vector (k:A ring,m:A ring) chi)`]
     THETA_WEIL_ACT_INFINITE_PAIR) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[arch_gl_embedding; LAMBDA_BETA; DIMINDEX_2; SND];
    ALL_TAC] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  REWRITE_TAC[theta_weil_par_act; theta_weil_vector; FST;
              RING_MATRIX_MAP_EVAL_ARCH_GL_EMBEDDING] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `v:A->real` THEN
  BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "comp" (MP_TAC o SPEC `v:A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC);;

(* ========================================================================= *)
(* The slice at one infinite place, and the invariance under SU(2).          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* arch_gl_incl_at k w c is arch_gl_embedding k of the matrix                *)
(* arch_inf_gl_incl_at k w c over the infinite adeles (FLT/                  *)
(* archsplitmatch.ml), which is in GL2 for det c not 0 and has the complex   *)
(* matrix c at the place w and 1 at the other places. The first lemma is     *)
(* the local lemma hc of ARCH_GL_INCL_AT_IN_GL (FLT/cuspconstituent          *)
(* .ml), which is not exported there.                                        *)
(* ------------------------------------------------------------------------- *)

let A1L_INCL_ENTRY_CNJ = prove
 (`!(k:A ring) (e:A->complex) (gk:A->complex) (a:complex) (c0:complex).
        e IN complex_embeddings k /\
        ~(RESTRICTION (ring_carrier k) (cnj o e) = e) /\
        gk IN complex_embeddings k /\ cnj c0 = c0
        ==> (if RESTRICTION (ring_carrier k) (cnj o gk) = e then a
             else if RESTRICTION (ring_carrier k) (cnj o gk) =
                     RESTRICTION (ring_carrier k) (cnj o e)
             then cnj a else c0) =
            cnj(if gk = e then a
                else if gk = RESTRICTION (ring_carrier k) (cnj o e)
                then cnj a else c0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `gk:A->complex = e` THEN ASM_REWRITE_TAC[CNJ_CNJ] THEN
  ASM_CASES_TAC
   `gk = RESTRICTION (ring_carrier (k:A ring)) (cnj o (e:A->complex))` THEN
  ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ; CNJ_CNJ] THEN
  SUBGOAL_THEN
   `~(RESTRICTION (ring_carrier (k:A ring)) (cnj o gk) = (e:A->complex)) /\
    ~(RESTRICTION (ring_carrier k) (cnj o gk) =
      RESTRICTION (ring_carrier k) (cnj o (e:A->complex)))`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]);;

let A1L_INCL_MATRIX = prove
 (`!(k:A ring) w (c:complex^2^2).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k
        ==> ring_matrix (infinite_adele_ring k) (arch_inf_gl_incl_at k w c) /\
            arch_gl_incl_at k w c =
            arch_gl_embedding k (arch_inf_gl_incl_at k w c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(RESTRICTION (ring_carrier (k:A ring))
        (cnj o infinite_place_embedding k w) =
      infinite_place_embedding k w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) w`]
      REAL_EMBEDDINGS_CNJ) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SIMP_TAC[ring_matrix; arch_inf_gl_incl_at; arch_gl_incl_at; LAMBDA_BETA;
             FST; RESTRICTION_IN_INFINITE_ADELES] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC A1L_INCL_ENTRY_CNJ THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
    SIMP_TAC[CART_EQ; arch_gl_incl_at; arch_gl_embedding;
             arch_inf_gl_incl_at; LAMBDA_BETA; FST]]);;

let A1L_INCL_COMPONENT = prove
 (`!(k:A ring) w (c:complex^2^2) v.
        number_field k /\ real_embeddings k = {} /\
        w IN infinite_places k /\ v IN infinite_places k
        ==> ring_matrix_map (\a. a (infinite_place_embedding k v))
              (arch_inf_gl_incl_at k w c) =
            if v = w then c else ring_matrix_1 complex_ring`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT] THEN
  ASM_CASES_TAC `v:A->real = w` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(infinite_place_embedding (k:A ring) v = infinite_place_embedding k w) /\
    ~(infinite_place_embedding k v =
      RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w))`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(v:A->real = w)` THEN REWRITE_TAC[] THEN
  UNDISCH_THEN
   `(\x:A. norm(infinite_place_embedding (k:A ring) v x)) = v`
   (SUBST1_TAC o SYM) THEN
  UNDISCH_THEN
   `(\x:A. norm(infinite_place_embedding (k:A ring) w x)) = w`
   (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NORM_CONJUGATE_EMBEDDING THEN ASM_REWRITE_TAC[]);;

let A1L_INCL_IN_GL = prove
 (`!(k:A ring) w (c:complex^2^2).
        number_field k /\ real_embeddings k = {} /\
        w IN infinite_places k /\
        ~(ring_matrix_det complex_ring c = Cx(&0))
        ==> arch_inf_gl_incl_at k w c IN
            group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
  ASM_SIMP_TAC[A1L_INCL_MATRIX] THEN
  X_GEN_TAC `gk:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THENL
   [SUBGOAL_THEN
     `(lambda i j. cnj((c:complex^2^2)$i$j)):complex^2^2 =
      ring_matrix_map cnj c`
    SUBST1_TAC THENL [REWRITE_TAC[ring_matrix_map]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `cnj`; `c:complex^2^2`]
      RING_MATRIX_DET_MAP) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_CNJ; ring_matrix; COMPLEX_RING_CLAUSES;
                IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[CNJ_EQ_0];
    REWRITE_TAC[RING_MATRIX_DET_1; COMPLEX_RING_CLAUSES; CX_INJ;
                REAL_OF_NUM_EQ; ARITH_EQ]]);;

let A1L_ARCH_ACT_ONE = prove
 (`weil_arch_act (ring_matrix_1 complex_ring,(Cx(&1),Cx(&1)))
                 (Cx(&0),&1,&1) =
   (Cx(&0),&1,&1)`,
  MP_TAC(ISPECL
   [`ring_matrix_1 complex_ring:complex^2^2`;
    `ring_matrix_1 complex_ring:complex^2^2`;
    `(Cx(&1),Cx(&1))`; `(Cx(&1),Cx(&1))`; `Cx(&0)`; `&1:real`; `&1:real`]
   WEIL_ARCH_ACT) THEN
  REWRITE_TAC[FST; SND; RING_MATRIX_DET_1; COMPLEX_RING_CLAUSES;
              COMPLEX_MUL_LID; REAL_LT_01; CX_INJ; REAL_OF_NUM_EQ;
              ARITH_EQ] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THETA_WEIL_LIFT_SLICE: the case of one place.                             *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_LIFT_SLICE = prove
 (`!(k:A ring) (m:A ring) chi s mu d R w g (c:complex^2^2).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
        w IN infinite_places k /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ~(ring_matrix_det complex_ring c = Cx(&0))
        ==> theta_level_lift (k,m) chi s mu d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              (theta_weil_vector (k,m) chi) R
              (ring_matrix_mul (adele_ring k) g (arch_gl_incl_at k w c)) =
            Cx(norm(ring_matrix_det complex_ring c)) *
            theta_level_lift (k,m) chi s mu d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              ((\v:A->real.
                  if v = w
                  then weil_arch_act
                        (c,(ring_matrix_det complex_ring c,Cx(&1)))
                        (Cx(&0),&1,&1)
                  else (Cx(&0),&1,&1)),
               SND(theta_weil_vector (k,m) chi))
              R g`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
    `ms:a1l_adele measure_space`; `d:a1l_adele->bool`; `R:a1l_adele->bool`;
    `w:A->real`; `gg:a1l_adele^2^2`; `c:complex^2^2`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:complex^2^2`]
    A1L_INCL_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
    `ms:a1l_adele measure_space`; `d:a1l_adele->bool`; `R:a1l_adele->bool`;
    `gg:a1l_adele^2^2`;
    `arch_inf_gl_incl_at (k:A ring) w (c:complex^2^2)`]
   THETA_WEIL_LIFT_ARCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC A1L_INCL_IN_GL THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `product (infinite_places (k:A ring))
        (\v. if v = w then norm(ring_matrix_det complex_ring (c:complex^2^2))
             else &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[A1L_INCL_COMPONENT] THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_MATRIX_DET_1; COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX;
                  REAL_ABS_NUM];
      ASM_REWRITE_TAC[PRODUCT_DELTA]];
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `v:A->real` THEN BETA_TAC THEN
    ASM_CASES_TAC `v:A->real = w` THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[A1L_INCL_COMPONENT];
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[A1L_INCL_COMPONENT; RING_MATRIX_DET_1;
                   COMPLEX_RING_CLAUSES; A1L_ARCH_ACT_ONE]]]);;

(* ------------------------------------------------------------------------- *)
(* THETA_WEIL_LIFT_UNITARY_INVARIANT: the lift is right invariant under the  *)
(* matrices of SU(2) at an infinite place, because weil_arch_act (u,(1,1))   *)
(* fixes the parameter (0,1,1) (WEIL_ARCH_UNITARY).                          *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_LIFT_UNITARY_INVARIANT = prove
 (`!(k:A ring) (m:A ring) chi s mu d R w.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
        w IN infinite_places k
        ==> has_arch_character_at0 k w (\u:complex^2^2. Cx(&1))
              (theta_level_lift (k,m) chi s mu d
                 (theta_weil_act (k,m),theta_weil_ev (k,m))
                 (theta_weil_vector (k,m) chi) R)`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
    `ms:a1l_adele measure_space`; `d:a1l_adele->bool`; `R:a1l_adele->bool`;
    `w:A->real`] THEN
  STRIP_TAC THEN REWRITE_TAC[has_arch_character_at0] THEN
  MAP_EVERY X_GEN_TAC [`u:complex^2^2`; `gg:a1l_adele^2^2`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
    `ms:a1l_adele measure_space`; `d:a1l_adele->bool`; `R:a1l_adele->bool`;
    `w:A->real`; `gg:a1l_adele^2^2`; `u:complex^2^2`]
   THETA_WEIL_LIFT_SLICE) THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  SUBGOAL_THEN
   `weil_arch_act (u:complex^2^2,(Cx(&1),Cx(&1))) (Cx(&0),&1,&1) =
    (Cx(&0),&1,&1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC WEIL_ARCH_UNITARY THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `complex_row_isometry (u:complex^2^2)` THEN
    REWRITE_TAC[complex_row_isometry] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COND_ID; COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_MUL_LID] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[theta_weil_vector]);;

(* ========================================================================= *)
(* The pairs on the torus at an infinite place (what a1c averages).          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The action of the pair (1,(t1,t2)) on a Gaussian parameter.               *)
(* ------------------------------------------------------------------------- *)

let A1L_ARCH_ACT_TORUS = prove
 (`!t1 t2 (q:complex#real#real).
        weil_arch_act (ring_matrix_1 complex_ring,(t1,t2)) q =
        (FST q,FST(SND q) * norm t1 pow 2,SND(SND q) * norm t2 pow 2)`,
  REWRITE_TAC[FORALL_PAIR_THM; weil_arch_act; FST; SND] THEN
  SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH;
           COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_LID; COMPLEX_MUL_RID;
              COMPLEX_ADD_LID; COMPLEX_ADD_RID; CNJ_CX; COMPLEX_MUL_RZERO;
              COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; COMPLEX_DIV_1; REAL_DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* THETA_WEIL_LIFT_PAIRS_TORUS: the lift on the pairs does not change when   *)
(* the parameter (b,al,be) at the place w is replaced by                     *)
(* (b,al rho^2,be / rho^2). The idele t of m with the components rho and     *)
(* 1 / rho at the two embeddings above w (and 1 elsewhere, finite part 1)    *)
(* has norm 1 over k, so THETA_LIFT_PAIRS_NORM_ONE and THETA_LIFT_PAIRS_MUL  *)
(* at the pair (1,t) give the statement: sqrt |t| = 1 and chi t = 1.         *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_LIFT_PAIRS_TORUS = prove
 (`!(k:A ring) (m:A ring) chi s mu d w par fam p rho.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        w IN infinite_places k /\ (par,fam) IN theta_weil_space (k,m) /\
        p IN theta_pairs (k,m) /\ &0 < rho
        ==> theta_lift_pairs (k,m) chi s mu d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              ((\v:A->real. if v = w
                            then (FST(par w),FST(SND(par w)) * rho pow 2,
                                  SND(SND(par w)) / rho pow 2)
                            else par v),fam) p =
            theta_lift_pairs (k,m) chi s mu d
              (theta_weil_act (k,m),theta_weil_ev (k,m)) (par,fam) p`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `s:A->A`;
    `ms:a1l_adele measure_space`; `d:a1l_adele->bool`; `w:A->real`;
    `par:(A->real)->complex#real#real`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)
         ->complex`;
    `p:a1l_adele^2^2#a1l_adele`; `rho:real`] THEN
  STRIP_TAC THEN A1L_DATUM_TAC THEN
  ABBREV_TAC
   `ur = \r:real. RESTRICTION (complex_embeddings (k:A ring))
                   (\gk:A->complex. if (\x:A. norm(gk x)) = (w:A->real)
                                    then Cx r else Cx(&1))` THEN
  SUBGOAL_THEN
   `!r. ~(r = &0)
        ==> ring_unit (infinite_adele_ring (k:A ring))
              ((ur:real->(A->complex)->complex) r) /\
            (!v. v IN infinite_places k
                 ==> ur r (infinite_place_embedding k v) =
                     if v = w then Cx r else Cx(&1))`
  (LABEL_TAC "ur") THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN EXPAND_TAC "ur" THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING;
                RESTRICTION_IN_INFINITE_ADELES] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `gk:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[NORM_CONJUGATE_EMBEDDING] THEN COND_CASES_TAC THEN
      REWRITE_TAC[CNJ_CX];
      X_GEN_TAC `gk:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
      X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rho = &0) /\ ~(inv rho = &0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < rho` THEN REWRITE_TAC[REAL_INV_EQ_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `(ur:real->(A->complex)->complex) rho`;
    `(ur:real->(A->complex)->complex) (inv rho)`]
   A1L_IDELE_COMPONENTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:a1l_adele`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "comp0")))) THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> FST (h:a1l_adele) (theta_weil_emb1 (k,m) v) =
            (if v = w then Cx rho else Cx(&1)) /\
            FST h (theta_weil_emb2 (k,m) v) =
            (if v = w then Cx(inv rho) else Cx(&1))`
  (LABEL_TAC "comp") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "comp0" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idelic_norm (k:A ring,m:A ring) I (h:a1l_adele) = ring_1(adele_ring k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; PROD_RING] THEN
    MATCH_MP_TAC A1L_IDELIC_NORM_FINITE_ONE THEN ASM_REWRITE_TAC[RING_1] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "comp" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[GSYM CX_MUL; REAL_MUL_RINV; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_1 (adele_ring (k:A ring)):a1l_adele^2^2,(h:a1l_adele)) IN
    theta_pairs (k,m)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[THLF_IN_PAIRS; RING_MATRIX_DET_1; GENERAL_LINEAR_GROUP;
                    IN_ELIM_THM; RING_MATRIX_1; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:a1l_adele->complex) h = Cx(&1)` ASSUME_TAC THENL
   [MATCH_MP_TAC A1L_HECKE_FINITE_ONE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(idele_norm (m:A ring) (h:a1l_adele)) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `h:a1l_adele`]
      A1L_IDELE_FINITE_ONE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS)] THEN
    MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `v:A->real` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "comp" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_CX; GSYM REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_MUL_LID; REAL_ABS_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_weil_act (k:A ring,m:A ring)
      (ring_matrix_1 (adele_ring k),(h:a1l_adele)) (par,fam) =
    ((\v:A->real. if v = w
                  then (FST(par w),FST(SND(par w)) * rho pow 2,
                        SND(SND(par w)) / rho pow 2)
                  else par v),fam)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `ring_matrix_1 (adele_ring (k:A ring)):a1l_adele^2^2`; `h:a1l_adele`;
      `par:(A->real)->complex#real#real`;
      `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)
           ->complex`]
     THETA_WEIL_ACT_INFINITE_PAIR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; adele_ring;
               PROD_RING] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[SND];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[PAIR_EQ; theta_weil_par_act] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `v:A->real` THEN
    BETA_TAC THEN
    ASM_CASES_TAC `(v:A->real) IN infinite_places k` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `ring_matrix_map
          (\a:a1l_adele. FST a (infinite_place_embedding (k:A ring) v))
          (ring_matrix_1 (adele_ring k)) =
        (ring_matrix_1 complex_ring:complex^2^2)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_ADELE_FST_EVAL THEN
        ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING];
        ALL_TAC] THEN
      USE_THEN "comp" (MP_TAC o SPEC `v:A->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      REWRITE_TAC[A1L_ARCH_ACT_TORUS] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_POW2_ABS; real_div;
                      REAL_INV_POW; REAL_ABS_NUM; REAL_POW_ONE;
                      REAL_MUL_RID; PAIR];
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `~((v:A->real) IN infinite_places k)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `p:a1l_adele^2^2#a1l_adele` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `gp:a1l_adele^2^2`
   (X_CHOOSE_THEN `hp:a1l_adele` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring)) (gp:a1l_adele^2^2)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `(gp:a1l_adele^2^2,hp:a1l_adele) IN theta_pairs (k:A ring,m:A ring)`)
    THEN SIMP_TAC[THLF_IN_PAIRS; IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_lift_pairs (k:A ring,m:A ring) chi s ms d
      (theta_weil_act (k,m),theta_weil_ev (k,m)) (par,fam)
      (gp:a1l_adele^2^2,ring_mul (adele_ring m) hp h) =
    theta_lift_pairs (k,m) chi s ms d
      (theta_weil_act (k,m),theta_weil_ev (k,m))
      ((\v:A->real. if v = w
                    then (FST(par w),FST(SND(par w)) * rho pow 2,
                          SND(SND(par w)) / rho pow 2)
                    else par v),fam) (gp,hp)`
  (SUBST1_TAC o SYM) THENL
   [MP_TAC(ISPECL
     [`(par,fam):a1l_vec`; `(gp:a1l_adele^2^2,hp:a1l_adele)`;
      `ring_matrix_1 (adele_ring (k:A ring)):a1l_adele^2^2`; `h:a1l_adele`]
     (a1l_at_datum THETA_LIFT_PAIRS_MUL)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[theta_pair_mul] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_RID; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC(a1l_at_datum THETA_LIFT_PAIRS_NORM_ONE) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* The central character of the lift is a Hecke character of k.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function on a topological group that is invariant under right           *)
(* multiplication by the elements of an open neighbourhood of 1 is           *)
(* continuous (locally constant).                                            *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_RIGHT_INVARIANT_OPEN = prove
 (`!G (top:A topology) (top':B topology) (f:A->B) u.
        topological_group G top /\ open_in top u /\ group_id G IN u /\
        (!x. x IN group_carrier G ==> f x IN topspace top') /\
        (!x y. x IN group_carrier G /\ y IN u
               ==> f(group_mul G x y) = f x)
        ==> continuous_map (top,top') f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  EXISTS_TAC `left_coset G (x:A) u` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `u:A->bool`]
      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_RID];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A Hecke character of an extension l restricted to the ideles of k is      *)
(* a Hecke character of k.                                                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_BASECHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
    (chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        hecke_character l chi
        ==> hecke_character k (chi o adele_transport (k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "map") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `group_homomorphism(unit_group(adele_ring k),unit_group(adele_ring l))
     (adele_transport (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    UNDISCH_TAC
     `ring_monomorphism (adele_ring k,adele_ring l)
        (adele_transport (k:A ring,l:B ring) h)` THEN
    SIMP_TAC[ring_monomorphism];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  REWRITE_TAC[hecke_character] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `unit_group(adele_ring(l:B ring))` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[principal_ideles; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `(h:A->B) y` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology(l:B ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EMBEDDING_IMP_CONTINUOUS_MAP THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      IDELE_BASECHANGE_CLOSED_EMBEDDING) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm is a Hecke character (HECKE_CHARACTER_IDELE_NORM of        *)
(* FLT/ltheckechar.ml with its proof: that file is outside the closure       *)
(* of this one).                                                             *)
(* ------------------------------------------------------------------------- *)

let A1L_HECKE_CHARACTER_IDELE_NORM = prove
 (`!k:A ring.
        number_field k ==> hecke_character k (\x. Cx(idele_norm k x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM; principal_ideles;
              FORALL_IN_IMAGE; GSYM CX_MUL; CX_INJ] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:a1l_adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:a1l_adele`] IDELE_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[IDELE_NORM_MUL];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The quadratic character theta_weil_eps (k,m) of the datum is a Hecke      *)
(* character of k: values 1 or -1 and multiplicative (TLVL_EPS_VALUES,       *)
(* TLVL_EPS_MUL), 1 on the principal ideles (clause K5 of the datum), and    *)
(* continuous because it is 1 on the open subgroup k^x Nm(J(m)).             *)
(* ------------------------------------------------------------------------- *)

let A1L_EPS_HECKE = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> hecke_character k (theta_weil_eps (k,m))`,
  REPEAT STRIP_TAC THEN A1L_DATUM_TAC THEN
  FIRST_ASSUM(fun th ->
    LABEL_TAC "principal"
     (el 7 (CONJUNCTS(GEN_REWRITE_RULE I [theta_kernel_datum] th)))) THEN
  SUBGOAL_THEN
   `!x y. ring_unit (adele_ring (k:A ring)) x /\ ring_unit (adele_ring k) y
          ==> theta_weil_eps (k,m:A ring) (ring_mul (adele_ring k) x y) =
              theta_weil_eps (k,m) x * theta_weil_eps (k,m) y`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TLVL_EPS_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM; principal_ideles;
              FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:a1l_adele` THEN DISCH_TAC THEN
    DISJ_CASES_THEN SUBST1_TAC
     (ISPECL [`k:A ring`; `m:A ring`; `z:a1l_adele`] TLVL_EPS_VALUES) THEN
    REWRITE_TAC[COMPLEX_NEG_EQ_0; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    USE_THEN "mul" MATCH_ACCEPT_TAC;
    USE_THEN "principal" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RIGHT_INVARIANT_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring (k:A ring))`;
    `{z | ?a h. ring_unit k a /\ ring_unit (adele_ring (m:A ring)) h /\
                z = ring_mul (adele_ring (k:A ring)) (adele_map k a)
                             (idelic_norm (k,m) I h)}`] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; OPEN_IN_PRINCIPAL_IDELIC_NORMS] THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`]
      SUBGROUP_OF_PRINCIPAL_IDELIC_NORMS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o MATCH_MP IN_SUBGROUP_ID);
    ALL_TAC] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:a1l_adele`; `y:a1l_adele`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:a1l_adele`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `h:a1l_adele`] TLVL_EPS_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; COMPLEX_MUL_LID; COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* THETA_WEIL_CENTRAL_CHARACTER_HECKE: the central character chi(j z)        *)
(* eps(z) |z| is the product of three Hecke characters of k.                 *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_CENTRAL_CHARACTER_HECKE = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> hecke_character k
              (theta_central_character (k,m) chi (theta_weil_eps (k,m)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_order_hecke_character]) THEN
  SUBGOAL_THEN
   `theta_central_character (k:A ring,m:A ring) chi (theta_weil_eps (k,m)) =
    (\z. (chi o adele_transport (k,m) I) z *
         (\z. theta_weil_eps (k,m) z * Cx(idele_norm k z)) z)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    REWRITE_TAC[theta_central_character; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC HECKE_CHARACTER_MUL THEN REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_CHARACTER_BASECHANGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HECKE_CHARACTER_MUL THEN REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC A1L_EPS_HECKE THEN
    EXISTS_TAC `chi:a1l_adele->complex` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC A1L_HECKE_CHARACTER_IDELE_NORM THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The central character of the lift is the idele norm under the             *)
(* determinant condition.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The idele norm is unramified at every prime.                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_UNRAMIFIED_AT_IDELE_NORM = prove
 (`!(k:A ring) P.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> hecke_unramified_at k (\x. Cx(idele_norm k x)) P`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_unramified_at; hecke_local_character] THEN
  X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[CX_INJ] THEN REWRITE_TAC[idele_norm; FST; SND] THEN
  MATCH_MP_TAC(REAL_RING `x = &1 /\ y = &1 ==> x * y = &1`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[infinite_idele_norm; INFINITE_ADELE_RING] THEN
    MATCH_MP_TAC PRODUCT_EQ_1 THEN
    SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[finite_idele_norm] THEN
  MATCH_MP_TAC(MESON[PRODUCT_CLAUSES]
   `s = {} ==> product (s:(A->bool)->bool) (f:(A->bool)->real) = &1`) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  X_GEN_TAC `Q:A->bool` THEN
  REWRITE_TAC[TAUT `~(p /\ q /\ ~r) <=> p /\ q ==> r`] THEN STRIP_TAC THEN
  REWRITE_TAC[finite_adele_valuation; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(Q = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `Q:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM)
  THEN COND_CASES_TAC THENL
   [ALL_TAC; MATCH_MP_TAC DEDEKIND_VALUATION_1 THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  UNDISCH_TAC `c IN higher_units_at (ring_of_integers(k:A ring)) P 0` THEN
  REWRITE_TAC[higher_units_at; PRINCIPAL_UNITS_0; UNIT_GROUP; IN_IMAGE;
              IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers(k:A ring)) P`;
    `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers(k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `c:(num->A->bool)#(num->A->bool)->bool`] DEDEKIND_VALUATION_UNIT) THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers(k:A ring)) P` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ring_unit];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A local unit c at P (an element of higher_units_at (ring_of_integers k) P *)
(* 0) is a unit of the completion with absolute value 1; the quadratic       *)
(* character theta_weil_eps (k,m) is 1 at its idele when P is a good prime.  *)
(* ------------------------------------------------------------------------- *)

let A1L_LOCAL_UNIT_FACTS = prove
 (`!(k:A ring) (m:A ring) P c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        c IN higher_units_at (ring_of_integers k) P 0
        ==> ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) c /\
            c IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
            adic_completion_abs (ring_of_integers k) P c = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `c:(num->A->bool)#(num->A->bool)->bool`]
   HCA_LOCAL_IDELE_HIGHER_UNITS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[finite_adele_valuation; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TACT_LOCAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `c:(num->A->bool)#(num->A->bool)->bool`] FIELD_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[adic_completion_abs; INT_NEG_0; REAL_ZPOW_0]);;

let A1L_EPS_LOCAL_UNIT = prove
 (`!(k:A ring) (m:A ring) P c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        P IN theta_weil_good (k,m) /\
        c IN higher_units_at (ring_of_integers k) P 0
        ==> theta_weil_eps (k,m)
              (ring_1(infinite_adele_ring k),
               RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                ~(Q = {ring_0 k})}
                (\Q. if Q = P then c
                     else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) Q)))) =
            Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers k) (P:A->bool) /\
    ~(P = {ring_0 (k:A ring)})`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(P:A->bool) IN theta_weil_good (k:A ring,m:A ring)` THEN
    REWRITE_TAC[theta_weil_good; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `c:(num->A->bool)#(num->A->bool)->bool`] A1L_LOCAL_UNIT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[theta_weil_eps; SND] THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC TACT_ETA_UNIT_AT THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLVL_ETA_ONE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* chi o adele_transport (k,m) I is 1 at the idele of a local unit at a      *)
(* prime P outside the bad set: the transported idele is the product of the  *)
(* local ideles at the primes of m above P (two, or one of residue degree    *)
(* 2), their components are local units again, and chi is unramified there.  *)
(* ------------------------------------------------------------------------- *)

let A1L_TRANSPORT_LOCAL_UNIT = prove
 (`!(k:A ring) (m:A ring) chi P c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN theta_weil_bad (k,m) chi) /\
        c IN higher_units_at (ring_of_integers k) P 0
        ==> chi(adele_transport (k,m) I
                 (ring_1(infinite_adele_ring k),
                  RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                   ~(Q = {ring_0 k})}
                   (\Q. if Q = P then c
                        else ring_1(fraction_ring(adic_completion_ring
                                                  (ring_of_integers k) Q))))) =
            Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN A1L_DATUM_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_order_hecke_character]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `c:(num->A->bool)#(num->A->bool)->bool`] A1L_LOCAL_UNIT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I (P:A->bool) SUBSET Q
        ==> ring_unit (adele_ring m)
              (theta_local_idele (k:A ring,m:A ring) P Q c) /\
            (chi:a1l_adele->complex) (theta_local_idele (k,m) P Q c) =
            Cx(&1)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC THHK_THETA_LOCAL_IDELE_UNIT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`]
      THETA_WEIL_K13) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`P:A->bool`; `Q:A->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[hecke_unramified_at] THEN
    DISCH_THEN(MP_TAC o SPEC
     `adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I
        (P:A->bool) (Q:A->bool) (c:(num->A->bool)#(num->A->bool)->bool)`)
    THEN ANTS_TAC THENL
     [MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_HIGHER_UNITS_0 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[hecke_local_character; theta_local_idele];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`;
    `theta_weil_space (k:A ring,m:A ring)`;
    `theta_weil_act (k:A ring,m:A ring)`;
    `theta_weil_ev (k:A ring,m:A ring)`;
    `theta_weil_eps (k:A ring,m:A ring)`;
    `theta_weil_vector (k:A ring,m:A ring) chi`;
    `theta_weil_level (k:A ring,m:A ring) chi`;
    `theta_weil_bad (k:A ring,m:A ring) chi`; `P:A->bool`]
   THRZ_SPLIT_OR_INERT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `P1:A->bool` (X_CHOOSE_THEN `P2:A->bool` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC)) THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`; `P2:A->bool`;
      `c:(num->A->bool)#(num->A->bool)->bool`]
     THHK_ADELE_TRANSPORT_LOCAL_IDELE_SPLIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`m:A ring`; `chi:a1l_adele->complex`] HECKE_CHARACTER) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`theta_local_idele (k:A ring,m:A ring) (P:A->bool) (P1:A->bool)
         (c:(num->A->bool)#(num->A->bool)->bool)`;
      `theta_local_idele (k:A ring,m:A ring) (P:A->bool) (P2:A->bool)
         (c:(num->A->bool)#(num->A->bool)->bool)`] o
     CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `P:A->bool`; `Q:A->bool`;
      `c:(num->A->bool)#(num->A->bool)->bool`]
     THHK_ADELE_TRANSPORT_LOCAL_IDELE_INERT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The central character is unramified at the primes outside the bad set,    *)
(* and its value at the uniformizer idele of such a prime is the idele norm  *)
(* when chi(P1) chi(P2) = 1 resp. chi(Q) = -1 above it (THHK_CENTRAL_        *)
(* CHARACTER_SPLIT, _INERT of FLT/thetahecke.ml).                            *)
(* ------------------------------------------------------------------------- *)

let A1L_CENTRAL_UNRAMIFIED = prove
 (`!(k:A ring) (m:A ring) chi P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN theta_weil_bad (k,m) chi)
        ==> hecke_unramified_at k
              (theta_central_character (k,m) chi (theta_weil_eps (k,m))) P`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_unramified_at; hecke_local_character;
              theta_central_character] THEN
  X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_order_hecke_character]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`; `P:A->bool`;
    `c:(num->A->bool)#(num->A->bool)->bool`] A1L_TRANSPORT_LOCAL_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `c:(num->A->bool)#(num->A->bool)->bool`] A1L_EPS_LOCAL_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`]
      TLVL_BAD_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_UNRAMIFIED_AT_IDELE_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[hecke_unramified_at; hecke_local_character] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->A->bool)#(num->A->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let A1L_CENTRAL_UNIFORMIZER = prove
 (`!(k:A ring) (m:A ring) chi P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN theta_weil_bad (k,m) chi) /\
        (!P1 P2. prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
                 prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
                 ~(P1 = P2)
                 ==> chi(uniformizer_idele m P1) *
                     chi(uniformizer_idele m P2) = Cx(&1)) /\
        (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
             residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2
             ==> chi(uniformizer_idele m Q) = --Cx(&1))
        ==> theta_central_character (k,m) chi (theta_weil_eps (k,m))
              (uniformizer_idele k P) =
            Cx(idele_norm k (uniformizer_idele k P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN A1L_DATUM_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_order_hecke_character]) THEN
  ASM_SIMP_TAC[IDELE_NORM_UNIFORMIZER_IDELE; CX_INV] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`;
    `theta_weil_space (k:A ring,m:A ring)`;
    `theta_weil_act (k:A ring,m:A ring)`;
    `theta_weil_ev (k:A ring,m:A ring)`;
    `theta_weil_eps (k:A ring,m:A ring)`;
    `theta_weil_vector (k:A ring,m:A ring) chi`;
    `theta_weil_level (k:A ring,m:A ring) chi`;
    `theta_weil_bad (k:A ring,m:A ring) chi`; `P:A->bool`]
   THRZ_SPLIT_OR_INERT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `P1:A->bool` (X_CHOOSE_THEN `P2:A->bool` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC)) THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`;
      `theta_weil_space (k:A ring,m:A ring)`;
      `theta_weil_act (k:A ring,m:A ring)`;
      `theta_weil_ev (k:A ring,m:A ring)`;
      `theta_weil_eps (k:A ring,m:A ring)`;
      `theta_weil_vector (k:A ring,m:A ring) chi`;
      `theta_weil_level (k:A ring,m:A ring) chi`;
      `theta_weil_bad (k:A ring,m:A ring) chi`; `P:A->bool`; `P1:A->bool`;
      `P2:A->bool`] THHK_CENTRAL_CHARACTER_SPLIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RID];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`;
      `theta_weil_space (k:A ring,m:A ring)`;
      `theta_weil_act (k:A ring,m:A ring)`;
      `theta_weil_ev (k:A ring,m:A ring)`;
      `theta_weil_eps (k:A ring,m:A ring)`;
      `theta_weil_vector (k:A ring,m:A ring) chi`;
      `theta_weil_level (k:A ring,m:A ring) chi`;
      `theta_weil_bad (k:A ring,m:A ring) chi`; `P:A->bool`; `Q:A->bool`]
     THHK_CENTRAL_CHARACTER_INERT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NEG_NEG; COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* THETA_WEIL_CENTRAL_CHARACTER_IDELE_NORM: two Hecke characters that are    *)
(* unramified and agree at the uniformizer ideles outside a finite set are   *)
(* equal (HECKE_CHARACTER_EQ_UNIFORMIZER_IDELES).                            *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_CENTRAL_CHARACTER_IDELE_NORM = prove
 (`!(k:A ring) (m:A ring) chi t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        FINITE t /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN t)
             ==> (!P1 P2. prime_ideal (ring_of_integers m) P1 /\
                          IMAGE I P SUBSET P1 /\
                          prime_ideal (ring_of_integers m) P2 /\
                          IMAGE I P SUBSET P2 /\
                          ~(P1 = P2)
                          ==> chi(uniformizer_idele m P1) *
                              chi(uniformizer_idele m P2) = Cx(&1)) /\
                 (!Q. prime_ideal (ring_of_integers m) Q /\
                      IMAGE I P SUBSET Q /\
                      residue_degree
                       (ring_of_integers k,ring_of_integers m) I Q = 2
                      ==> chi(uniformizer_idele m Q) = --Cx(&1)))
        ==> !z. ring_unit (adele_ring k) z
                ==> theta_central_character (k,m) chi (theta_weil_eps (k,m))
                      z =
                    Cx(idele_norm k z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_order_hecke_character]) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `theta_central_character (k:A ring,m:A ring) chi (theta_weil_eps (k,m))`;
    `\z:a1l_adele. Cx(idele_norm (k:A ring) z)`;
    `(t:(A->bool)->bool) UNION theta_weil_bad (k:A ring,m:A ring) chi`]
   HECKE_CHARACTER_EQ_UNIFORMIZER_IDELES) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[THETA_WEIL_CENTRAL_CHARACTER_HECKE;
               A1L_HECKE_CHARACTER_IDELE_NORM; FINITE_UNION] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:a1l_adele->complex`]
      TLVL_BAD_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[HECKE_UNRAMIFIED_AT_IDELE_NORM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC A1L_CENTRAL_UNRAMIFIED THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC A1L_CENTRAL_UNIFORMIZER THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The end of the file.                                                      *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "a1l_adele";;
remove_type_abbrev "a1l_vec";;
the_interface := cbd_a1_lift_saved_interface;;
