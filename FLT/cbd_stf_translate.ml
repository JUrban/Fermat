(* ========================================================================= *)
(* Langlands-Tunnell at 3: right translates of the members of a class space  *)
(* by elements of the finite adelic group. Statements: STF_TRANSLATE,        *)
(* STF_TRANSLATE_SHRINK and RS_TRANSLATE.                                    *)
(*                                                                           *)
(* Notation: G = GL2 of the adeles of a number field k, T g0 f =             *)
(* right_translate k g0 f = (\x. if x IN G then f(x * g0) else Cx(&0)) (the  *)
(* function of the three statements), emb r = finite_gl_embedding k          *)
(* (local_gl_embedding (ring_of_integers k) p r) for r in GL2 of the         *)
(* completion at a prime p, CJ(g0,lev) = {z | z IN G /\ g0^-1 * z * g0 IN    *)
(* lev} the conjugated level.                                                *)
(*                                                                           *)
(* PART 1, GENERAL STATEMENTS (standard form):                               *)
(*   IMAGE_GROUP_CONJUGATION_ALT   IMAGE (group_conjugation G a) u is the    *)
(*                             set {x | a^-1 x a in u} (the form of the      *)
(*                             conjugated level in the statements)           *)
(*   SUBGROUP_OF_CONJUGATE_SET   the conjugate of a subgroup, written        *)
(*                             {x | a^-1 x a in u}, is a subgroup            *)
(*   OPEN_IN_CONJUGATE_SET     in a topological group it is open in a        *)
(*                             subgroup h when u is and a is in h            *)
(*   HECKE_COSET_SYSTEM_CONJUGATE_COMMUTING, HECKE_COSET_SYSTEM_CONJUGATE    *)
(*                             a Hecke coset system of u for u d u is one    *)
(*                             of the conjugate a u a^-1 when conjugation    *)
(*                             by a agrees on d and on the representatives   *)
(*                             with conjugation by an element of u           *)
(*                                                                           *)
(* PART 2, THE CLAUSES OF A CLASS SPACE FOR THE TRANSLATE:                   *)
(*   STFT_TRANSLATE_CUSP       the cusp form clauses (automorphic, square    *)
(*                             integrable on the domain, cuspidal,           *)
(*                             continuous): a continuous cusp form that is   *)
(*                             right invariant under a level is a cuspidal   *)
(*                             member (STFT_CUSP_MEMBER), and                *)
(*                             RIGHT_TRANSLATE_MEM_CUSP_MEMBER_SUBMODULE of  *)
(*                             FLT/spectralcuspops.ml translates those       *)
(*   STFT_TRANSLATE_INVARIANT  T g0 f is right invariant under every set     *)
(*                             that conjugation by g0^-1 maps into the level *)
(*   STFT_TRANSLATE_HECKE      the Hecke equation at a prime pr outside the  *)
(*                             bad set, where g0 is integral: for embedded   *)
(*                             representatives e, (x * e) * g0 = (((x * g0)  *)
(*                             * u^-1) * e) * u with u = emb(local_at k pr   *)
(*                             g0) in the level (STFT_EMBED_CONJ, from       *)
(*                             STA_EMBED_CONJ of FLT/cbd_stf_action.ml)      *)
(*   STFT_TRANSLATE_CENTRAL    equations f(z * x) = c * f x                  *)
(*   STFT_TRANSLATE_ARCH_CHARACTER, STFT_TRANSLATE_ARCH_CONV   the           *)
(*                             archimedean clauses: elements with finite     *)
(*                             part 1 commute with g0                        *)
(*                             (GL2_ADELE_ARCH_FIN_MUL_COMM of               *)
(*                             FLT/spectralcuspcosetsum.ml)                  *)
(*   STFT_TRANSLATE_ISOTYPIC, STFT_TRANSLATE_GEN   T g0 f is a member of the *)
(*                             class space of the same table at a target     *)
(*                             lev' with bad set s' when s is inside s',     *)
(*                             lev' is open in the finite adelic group,      *)
(*                             contains 1, is mapped into the level by       *)
(*                             conjugation with g0^-1, and at every prime    *)
(*                             outside s' some embedded Hecke coset system   *)
(*                             is one of the level and of lev'               *)
(*                                                                           *)
(* PART 3, THE STATEMENTS (with GPS_COSET_SYSTEM of FLT/cbd_gps_domain.ml,   *)
(* and for RS_TRANSLATE with GPS_LEVEL_CONJUGATE of FLT/cbd_gps_levels.ml):  *)
(*   STF_TRANSLATE_SHRINK      lev' a level with bad set s' containing s     *)
(*                             (general in the family chis); the systems of  *)
(*                             GPS_COSET_SYSTEM serve every level            *)
(*   STF_TRANSLATE             lev' = CJ(g0,lev), s' = s: it is open         *)
(*                             (STFT_CONJUGATE_LEVEL) and the systems of     *)
(*                             GPS_COSET_SYSTEM are systems of it            *)
(*                             (STFT_COSET_SYSTEM_CONJUGATE)                 *)
(*   RS_TRANSLATE              STF_TRANSLATE_SHRINK at lev INTER CJ(g0,lev), *)
(*                             a level by GPS_LEVEL_CONJUGATE                *)
(*                                                                           *)
(* Loading: the needs lines of FLT/cbd_stf_action.ml (the block of           *)
(* FLT/cbd_defs.ml, the definitions of FLT/cbd_gps_defs.ml, five more        *)
(* files), FLT/localhaar.ml, then FLT/cbd_stf_testfn.ml and                  *)
(* FLT/cbd_stf_action.ml, of which the lemmas STA_GL_MUL, STA_LEVEL_FACTS,   *)
(* STA_EMBED_CONJ, STA_EMBED_LOCAL_AT, STA_EMBED_INTEGRAL_IN_LEVEL,          *)
(* STA_LOCAL_AT_HOM, STA_HECKE_OP_SYSTEM_EQ, STA_ARCH_EMBED,                 *)
(* STA_FINITE_ADELIC_GL_SUBGROUP, STA_HECKE_GENERATOR_LOCAL and              *)
(* HECKE_COSET_SYSTEM_IN_CARRIER are used (and                               *)
(* MEASURE_INTEGRAL_EQ_ON_CARRIER of the first), then FLT/cbd_gps_domain.ml  *)
(* (also its lemma GPSD_EMBED_HOMOMORPHISM) and FLT/cbd_gps_levels.ml.       *)
(* The file pins the numeral priorities after them and restores the          *)
(* interface at its end; type_invention_error is on for its text.            *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 25 theorems of this file are kept.  *)

let cbd_stf_translate_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspcosetsum.ml";;
type_invention_error := false;;
needs "FLT/convcomm.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/adelicheckecoset.ml";;
type_invention_error := false;;
needs "FLT/orbscalar.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_action.ml";;
(* GPS_COSET_SYSTEM and the lemma GPSD_EMBED_HOMOMORPHISM.                   *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* GPS_LEVEL_CONJUGATE.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_gps_levels.ml";;
type_invention_error := true;;

let cbd_stf_translate_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Membership in GL2 of the adeles of products and inverses of members (the  *)
(* simplifier with GROUP_MUL and GROUP_INV gives up at nesting depth 4).     *)

let STFT_GL_MEM_TAC =
  REWRITE_TAC[GSYM STA_GL_MUL] THEN
  REPEAT(FIRST [CONJ_TAC; MATCH_MP_TAC GROUP_MUL; MATCH_MP_TAC GROUP_INV]) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The finite adelic subgroup of GL2 in the form of the pins (the matrices   *)
(* with infinite part 1) is STA_FINITE_ADELIC_GL_SUBGROUP of                 *)
(* FLT/cbd_stf_action.ml. Its members lie in GL2 of the adeles. What a       *)
(* level gives for the clauses of a cusp form.                               *)
(* ------------------------------------------------------------------------- *)

let STFT_FINITE_SUBSET_GL = prove
 (`!(k:A ring)
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2). y IN
   finite_adelic_gl_subgroup k ==> y IN
   group_carrier(general_linear_group(adele_ring k))`,
  SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM]);;

let STFT_LEVEL_OPEN = prove
 (`!(k:A ring) s lev.
        cbd_level k s lev
        ==> open_in
          (subtopology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (finite_adelic_gl_subgroup k)) lev /\
            group_id
              (general_linear_group(adele_ring (k:A ring)):
              ((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) IN
              lev /\ FINITE s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    REWRITE_TAC[el 2 l; el 3 l] THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ACCEPT_TAC(el 0 l)));;

(* ------------------------------------------------------------------------- *)
(* A continuous cusp form at the production pins that is right invariant     *)
(* under a level is a cuspidal member in the sense of                        *)
(* FLT/spectralcarrier.ml, and its right translates by elements of GL2 of    *)
(* the adeles are cusp forms again                                           *)
(* (RIGHT_TRANSLATE_MEM_CUSP_MEMBER_SUBMODULE of FLT/spectralcuspops.ml:     *)
(* left invariance, central character, square integrability on the domain,   *)
(* constant terms, continuity).                                              *)
(* ------------------------------------------------------------------------- *)

let STFT_CUSP_MEMBER = prove
 (`!(k:A ring) s0 xc lev s
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        cbd_level k s lev /\
        adelic_cusp_form k
          (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) s0
          {x | ring_unit (adele_ring k) x} xc
          (measure_scale
          (inv(measure_value
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w))))
          (restrict_measure
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w)))) f /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
          (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> f(ring_matrix_mul (adele_ring k) x y) = f x)
        ==> f IN cusp_member_submodule k s0 xc`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP STFT_LEVEL_OPEN) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[cusp_member_submodule; IN_ELIM_THM; is_kf_smooth] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
    `lev:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool` THEN
    ASM_REWRITE_TAC[]);;

let STFT_TRANSLATE_CUSP = prove
 (`!(k:A ring) alpha beta s0 xc lev s
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (g0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s lev /\
        g0 IN group_carrier(general_linear_group(adele_ring k)) /\
        adelic_cusp_form k
          (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) s0
          {x | ring_unit (adele_ring k) x} xc
          (measure_scale
          (inv(measure_value
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w))))
          (restrict_measure
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w)))) f /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
          (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> f(ring_matrix_mul (adele_ring k) x y) = f x)
        ==> adelic_cusp_form k
          (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) s0
          {x | ring_unit (adele_ring k) x} xc
          (measure_scale
          (inv(measure_value
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w))))
          (restrict_measure
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w))))
              (right_translate k g0 f) /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean) (right_translate k g0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
     `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
    `xc:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))->complex`;
      `g0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   RIGHT_TRANSLATE_MEM_CUSP_MEMBER_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `hecke_character (k:A ring) xc` THEN
      SIMP_TAC[hecke_character];
      MATCH_MP_TAC STFT_CUSP_MEMBER THEN
      MAP_EVERY EXISTS_TAC
        [`lev:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
        `s:(A->bool)->bool`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[cusp_member_submodule; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The right translate (\x. f(x * g0)), cut off outside GL2 of the adeles    *)
(* (right_translate k g0 f of FLT/cuspconstituent.ml): if f is right         *)
(* invariant under lev, the translate is right invariant under every set     *)
(* that conjugation by g0^-1 maps into lev; an equation f(z * x) = c * f x   *)
(* passes to the translate.                                                  *)
(* ------------------------------------------------------------------------- *)

let STFT_TRANSLATE_INVARIANT = prove
 (`!(k:A ring) lev lev'
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (g0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        g0 IN group_carrier(general_linear_group(adele_ring k)) /\
        (!z. z IN lev'
             ==> z IN group_carrier(general_linear_group(adele_ring k)) /\
                 ring_matrix_mul (adele_ring k)
                   (ring_matrix_mul (adele_ring k)
                   (group_inv
                   (general_linear_group(adele_ring (k:A ring)):
                   ((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)group) g0) z) g0 IN lev) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> f(ring_matrix_mul (adele_ring k) x y) = f x)
        ==>
          (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev' ==> (right_translate k g0 f)
          (ring_matrix_mul (adele_ring k) x y) = (right_translate k g0 f) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cj") (LABEL_TAC "ri"))) THEN
  MAP_EVERY X_GEN_TAC
    [`x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `z:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] THEN
    STRIP_TAC THEN
  USE_THEN "cj"
    (MP_TAC o SPEC
    `z:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k)) /\ ring_matrix_mul
     (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [STFT_GL_MEM_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (ring_matrix_mul (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) =
    ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) x g0)
      (ring_matrix_mul (adele_ring k)
      (ring_matrix_mul (adele_ring k)
      (group_inv
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g0) z) g0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN GROUP_TAC; ALL_TAC] THEN
  USE_THEN "ri" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let STFT_TRANSLATE_CENTRAL = prove
 (`!(k:A ring)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (g0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
   (z:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) c.
        g0 IN group_carrier(general_linear_group(adele_ring k)) /\ z IN
          group_carrier(general_linear_group(adele_ring k)) /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k)) ==>
          f(ring_matrix_mul (adele_ring k) z x) = c * f x)
        ==> !x. x IN group_carrier(general_linear_group(adele_ring k))
                ==> right_translate k g0 f (ring_matrix_mul (adele_ring k) z x)
                  =
                    c * right_translate k g0 f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zc"))) THEN
  X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k)) /\ ring_matrix_mul
     (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [STFT_GL_MEM_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (ring_matrix_mul (adele_ring k)
     (z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) = ring_matrix_mul
     (adele_ring k) z (ring_matrix_mul (adele_ring k) x g0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN GROUP_TAC; ALL_TAC] THEN
  USE_THEN "zc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Elements embedded at a prime p (emb r = finite_gl_embedding k             *)
(* (local_gl_embedding (ring_of_integers k) p r)): conjugation by g0 acts on *)
(* them as conjugation by the embedded component of g0 at p (from            *)
(* STA_EMBED_CONJ and STA_LOCAL_AT_HOM of FLT/cbd_stf_action.ml and          *)
(* GPSD_EMBED_HOMOMORPHISM of FLT/cbd_gps_domain.ml).                        *)
(* ------------------------------------------------------------------------- *)

let STFT_EMBED_CONJ = prove
 (`!(k:A ring) p
   (g0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
   (r:((num->A->bool)# (num->A->bool)->bool)^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ g0 IN
          group_carrier(general_linear_group(adele_ring k)) /\
        r IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        ==> group_mul
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
          (group_mul
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
          (group_inv
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g0)
          (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) p r))) g0 =
            group_mul
              (general_linear_group(adele_ring (k:A ring)):
              ((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
              (group_mul
                (general_linear_group(adele_ring (k:A ring)):
                ((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
                (group_inv
                (general_linear_group(adele_ring (k:A ring)):
                ((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
                (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) p (local_at k p g0))))
                             (finite_gl_embedding k
                               (local_gl_embedding (ring_of_integers k) p r)))
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) p
                (local_at k p g0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STA_LOCAL_AT_HOM) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
    `g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "em") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "ei") (LABEL_TAC "eh")))) THEN
  SUBGOAL_THEN
   `finite_gl_embedding k
     (local_gl_embedding (ring_of_integers k) p
     (r:((num->A->bool)# (num->A->bool)->bool)^2^2)) IN
     group_carrier(general_linear_group(adele_ring k)) /\ finite_gl_embedding k
     (local_gl_embedding (ring_of_integers k) p
     (local_at k p
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))) IN
     group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `p:A->bool`;
    `g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `r:((num->A->bool)# (num->A->bool)->bool)^2^2`]
    STA_EMBED_CONJ) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  REWRITE_TAC[GSYM STA_GL_MUL] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The eigenvalue equation of a right invariant function for one Hecke coset *)
(* system of a level holds for every other one (STA_HECKE_OP_SYSTEM_EQ).     *)
(* ------------------------------------------------------------------------- *)

let STFT_HECKE_EIGEN_SYSTEM = prove
 (`!(k:A ring) lev pr reps reps'
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) c.
        number_field k /\ prime_ideal (ring_of_integers k) pr /\
          ~(pr = {ring_0 k}) /\ lev subgroup_of
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers k) pr) reps /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers k) pr) reps' /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> f(ring_matrix_mul (adele_ring k) x y) = f x) /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> vsum (0..ideal_norm (ring_of_integers k) pr)
                      (\i. f(ring_matrix_mul (adele_ring k) x (reps i))) = c *
                        f x)
        ==> !x. x IN group_carrier(general_linear_group(adele_ring k))
                ==> vsum (0..ideal_norm (ring_of_integers k) pr)
                         (\i. f(ring_matrix_mul (adele_ring k) x (reps' i))) =
                           c * f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "eg" (el 7 l) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
       `pr:A->bool`;
       `reps:num->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `reps':num->(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
        `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
        STA_HECKE_OP_SYSTEM_EQ) THEN
    REWRITE_TAC(map (fun i -> el i l) [0;1;2;3;4;5;6])) THEN
  DISCH_TAC THEN X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`) THEN
  ASM_REWRITE_TAC[cbd_hecke_op] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "eg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Hecke equation of the translate. At a prime pr outside the bad set    *)
(* where g0 has an integral component, u = emb(local_at k pr g0) lies in the *)
(* level, and for an embedded representative e at pr                         *)
(* (x * e) * g0 = (((x * g0) * u^-1) * e) * u (STFT_EMBED_CONJ); so the sum  *)
(* of the values of the translate at the x * reps i is the sum of the values *)
(* of f at the ((x * g0) * u^-1) * reps i.                                   *)
(* ------------------------------------------------------------------------- *)

let STFT_TRANSLATE_HECKE = prove
 (`!(k:A ring) s lev pr reps
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (g0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) c.
        number_field k /\ cbd_level k s lev /\
        g0 IN finite_adelic_gl_subgroup k /\
        prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
          ~(pr IN s) /\
        local_at k pr g0 IN local_integral_set k pr /\
        (!i. i IN 0..ideal_norm (ring_of_integers k) pr
             ==> ?r. r IN group_carrier
               (general_linear_group
               (fraction_ring(adic_completion_ring
               (ring_of_integers (k:A ring)) pr)):
               (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\ reps i =
               finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) pr r)) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> f(ring_matrix_mul (adele_ring k) x y) = f x) /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> vsum (0..ideal_norm (ring_of_integers k) pr)
                      (\i. f(ring_matrix_mul (adele_ring k) x (reps i))) = c *
                        f x)
        ==> !x. x IN group_carrier(general_linear_group(adele_ring k))
                ==> vsum (0..ideal_norm (ring_of_integers k) pr)
                         (\i. right_translate k g0 f
                           (ring_matrix_mul (adele_ring k) x (reps i))) =
                    c * right_translate k g0 f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5;6]) THEN
    LABEL_TAC "em" (el 7 l) THEN LABEL_TAC "ri" (el 8 l) THEN
    LABEL_TAC "eg" (el 9 l)) THEN
  X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `(g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC STFT_FINITE_SUBSET_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STA_LEVEL_FACTS) THEN
  FIRST_ASSUM(LABEL_TAC "sub" o GEN_REWRITE_RULE I [SUBSET] o
              MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
    `(finite_gl_embedding (k:A ring)
    (local_gl_embedding (ring_of_integers k) (pr:A->bool)
    (local_at k pr
    (g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)))) IN lev`
    ASSUME_TAC THENL
   [MATCH_MP_TAC STA_EMBED_INTEGRAL_IN_LEVEL THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(finite_gl_embedding (k:A ring)
     (local_gl_embedding (ring_of_integers k) (pr:A->bool)
     (local_at k pr
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)))) IN
     group_carrier(general_linear_group(adele_ring k)) /\ group_inv
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     (finite_gl_embedding (k:A ring)
     (local_gl_embedding (ring_of_integers k) (pr:A->bool)
     (local_at k pr
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)))) IN lev /\
     group_inv
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     (finite_gl_embedding (k:A ring)
     (local_gl_embedding (ring_of_integers k) (pr:A->bool)
     (local_at k pr
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)))) IN
     group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
    (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
    (g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    (ring_matrix_mul (adele_ring (k:A ring))
    (ring_matrix_mul (adele_ring k)
    (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
    (g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))
    (group_inv
    (general_linear_group(adele_ring (k:A ring)):
    ((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
    (finite_gl_embedding (k:A ring)
    (local_gl_embedding (ring_of_integers k) (pr:A->bool)
    (local_at k pr
    (g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)))))) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [STFT_GL_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN 0..ideal_norm (ring_of_integers (k:A ring)) pr
        ==> right_translate k
          (g0:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
          (f:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
              (ring_matrix_mul (adele_ring k)
                (x:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
                ((reps:num->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i)) =
            f(ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring (k:A ring))
              (ring_matrix_mul (adele_ring k)
              (x:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
              (g0:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))
              (group_inv
              (general_linear_group(adele_ring (k:A ring)):
              ((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
              (finite_gl_embedding (k:A ring)
              (local_gl_embedding (ring_of_integers k) (pr:A->bool)
              (local_at k pr
              (g0:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))))))
              (reps i))`
  (LABEL_TAC "ca") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "em" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:((num->A->bool)#(num->A->bool)->bool)^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `finite_gl_embedding k
      (local_gl_embedding (ring_of_integers k) pr
      (r:((num->A->bool)# (num->A->bool)->bool)^2^2)) IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `pr:A->bool`;
       `r:((num->A->bool)# (num->A->bool)->bool)^2^2`]
        ADELICGL2_FGE_LGE_GL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k)
       (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
       (finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) pr
       (r:((num->A->bool)# (num->A->bool)->bool)^2^2))) IN
       group_carrier(general_linear_group(adele_ring k)) /\
      ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_mul (adele_ring k)
        (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
        (g0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))
        (group_inv
        (general_linear_group(adele_ring (k:A ring)):
        ((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
        (finite_gl_embedding (k:A ring)
        (local_gl_embedding (ring_of_integers k) (pr:A->bool)
        (local_at k pr
        (g0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))))))
        (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) pr
        (r:((num->A->bool)# (num->A->bool)->bool)^2^2))) IN
        group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [STFT_GL_MEM_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k)
       (ring_matrix_mul (adele_ring k)
       (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
       (finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) pr
       (r:((num->A->bool)# (num->A->bool)->bool)^2^2))))
       (g0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) =
      ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_mul (adele_ring k)
        (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
        (g0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))
        (group_inv
        (general_linear_group(adele_ring (k:A ring)):
        ((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
        (finite_gl_embedding (k:A ring)
        (local_gl_embedding (ring_of_integers k) (pr:A->bool)
        (local_at k pr
        (g0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))))))
        (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) pr r)))
        (finite_gl_embedding (k:A ring)
        (local_gl_embedding (ring_of_integers k) (pr:A->bool)
        (local_at k pr
        (g0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `pr:A->bool`;
       `g0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
       `r:((num->A->bool)# (num->A->bool)->bool)^2^2`]
        STFT_EMBED_CONJ) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM STA_GL_MUL] THEN GROUP_TAC;
      ALL_TAC] THEN
    USE_THEN "ri" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum (0..ideal_norm (ring_of_integers (k:A ring)) pr)
         (\i.
           (f:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
           (ring_matrix_mul (adele_ring k)
           (ring_matrix_mul (adele_ring (k:A ring))
           (ring_matrix_mul (adele_ring k)
           (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
           (g0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))
           (group_inv
           (general_linear_group(adele_ring (k:A ring)):
           ((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
           (finite_gl_embedding (k:A ring)
           (local_gl_embedding (ring_of_integers k) (pr:A->bool)
           (local_at k pr
           (g0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))))))
           ((reps:num->(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "ca" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "eg"
      (MP_TAC o SPEC
      `(ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
      (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (g0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
      (group_inv
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
      (finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) (pr:A->bool)
      (local_at k pr
      (g0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))))))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN USE_THEN "ri" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The archimedean clauses of a class space pass to the translate by an      *)
(* element g0 of the finite adelic group: an element with finite part 1      *)
(* (the inclusion at an infinite place, the inclusion of GL2 of the infinite *)
(* adeles) commutes with g0 (GL2_ADELE_ARCH_FIN_MUL_COMM of                  *)
(* FLT/spectralcuspcosetsum.ml), so the character equation and the           *)
(* equation of the archimedean convolution of f are used at the point        *)
(* x * g0.                                                                   *)
(* ------------------------------------------------------------------------- *)

let STFT_TRANSLATE_ARCH_CHARACTER = prove
 (`!(k:A ring) w chw
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (g0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        w IN infinite_places k /\ g0 IN finite_adelic_gl_subgroup k /\
        has_arch_character_at0 k w chw f
        ==> has_arch_character_at0 k w chw (right_translate k g0 f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_arch_character_at0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ac"))) THEN
  MAP_EVERY X_GEN_TAC
    [`m:complex^2^2`;
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN
    `(g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC STFT_FINITE_SUBSET_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `arch_gl_incl_at (k:A ring) w (m:complex^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_AT_IN_GL THEN
    ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (arch_gl_incl_at (k:A ring) w (m:complex^2^2))
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) =
    ring_matrix_mul (adele_ring k) g0 (arch_gl_incl_at k w m)`
  (LABEL_TAC "cm") THENL
   [MATCH_MP_TAC GL2_ADELE_ARCH_FIN_MUL_COMM THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; arch_gl_incl_at; LAMBDA_BETA;
             ring_matrix_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (arch_gl_incl_at (k:A ring) w (m:complex^2^2)) IN
     group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k)
      (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
      (g0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [STFT_GL_MEM_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (ring_matrix_mul (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (arch_gl_incl_at (k:A ring) w (m:complex^2^2)))
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) =
    ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) x g0)
      (arch_gl_incl_at k w m)`
  SUBST1_TAC THENL
   [USE_THEN "cm" MP_TAC THEN REWRITE_TAC[GSYM STA_GL_MUL] THEN GROUP_TAC;
    ALL_TAC] THEN
  USE_THEN "ac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let STFT_TRANSLATE_ARCH_CONV = prove
 (`!(k:A ring) (fa:((A->complex)->complex)^2^2->complex)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (g0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) c.
        number_field k /\ g0 IN finite_adelic_gl_subgroup k /\
        cbd_arch_conv k fa f = (\x. c * f x)
        ==> cbd_arch_conv k fa (right_translate k g0 f) =
            (\x. c * right_translate k g0 f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "av"))) THEN
  SUBGOAL_THEN
    `(g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC STFT_FINITE_SUBSET_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (arch_haar_gl2 (k:A ring)) =
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `haar_measure
       (general_linear_group(infinite_adele_ring (k:A ring)):
       (((A->complex)->complex)^2^2)group)
        (general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k))
        (arch_haar_gl2 k)`
    MP_TAC THENL
     [REWRITE_TAC[arch_haar_gl2] THEN CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD];
      REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; cbd_arch_conv] THEN X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
    `(x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` THENL
   [ALL_TAC; ASM_REWRITE_TAC[right_translate; COMPLEX_MUL_RZERO]] THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
    (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
    (g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [STFT_GL_MEM_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY] THEN
  REMOVE_THEN "av"
    (MP_TAC o C AP_THM `ring_matrix_mul (adele_ring k)
    (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
    (g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`) THEN
  ASM_REWRITE_TAC[cbd_arch_conv] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:((A->complex)->complex)^2^2`]
    STA_ARCH_EMBED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
    (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
    (arch_gl_embedding k (y:((A->complex)->complex)^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [STFT_GL_MEM_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `arch_gl_embedding (k:A ring) (y:((A->complex)->complex)^2^2)`;
     `g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
   GL2_ADELE_ARCH_FIN_MUL_COMM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM STA_GL_MUL] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The translate of an isotypic cusp form at the production pins of the      *)
(* level lev is one at the pins of a target lev' and a bad set s', when s    *)
(* is inside s', lev' is open in the finite adelic group, contains 1, is     *)
(* mapped into lev by conjugation with g0^-1, and at every prime outside s'  *)
(* some embedded Hecke coset system is one of lev and of lev'. The clauses   *)
(* of isotypic_cusp_form_at one by one; the Hecke clause: the equation of f  *)
(* for its own system holds for the common one (STFT_HECKE_EIGEN_SYSTEM)     *)
(* and passes to the translate (STFT_TRANSLATE_HECKE).                       *)
(* ------------------------------------------------------------------------- *)

let STFT_TRANSLATE_ISOTYPIC = prove
 (`!(k:A ring) alpha beta s0 xc lev s lev' s' nn a b
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (g0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s lev /\
        g0 IN finite_adelic_gl_subgroup k /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN s)
             ==> local_at k p g0 IN local_integral_set k p) /\
        FINITE s' /\ s SUBSET s' /\
        open_in
          (subtopology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (finite_adelic_gl_subgroup k)) lev' /\
        group_id
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) IN
          lev' /\
        (!z. z IN lev'
             ==> ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k)
               (group_inv
               (general_linear_group(adele_ring (k:A ring)):
               ((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
               g0) z) g0 IN lev) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN s')
             ==> ?reps.
                   (!i. i IN 0..ideal_norm (ring_of_integers k) p
                        ==> ?r. r IN group_carrier
                          (general_linear_group
                          (fraction_ring(adic_completion_ring
                          (ring_of_integers (k:A ring)) p)):
                          (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                                reps i = finite_gl_embedding k
                                  (local_gl_embedding (ring_of_integers k) p
                                  r)) /\
                   hecke_coset_system
                     (general_linear_group(adele_ring (k:A ring)):
                     ((((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)group) lev
                     (hecke_generator k p)
                     (0..ideal_norm (ring_of_integers k) p) reps /\
                   hecke_coset_system
                     (general_linear_group(adele_ring (k:A ring)):
                     ((((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)group) lev'
                     (hecke_generator k p)
                     (0..ideal_norm (ring_of_integers k) p) reps) /\
        isotypic_cusp_form_at k
          (production_pins_of k s0 (\J:A->bool. lev) (hecke_generator k)
             (adelic_box (k:A ring)
               (@w. free_basis (integer_ring, ring_of_integers k)
               (ring_of_int k)
               (extension_degree (subfield_generated k {}, k) I) w))) xc nn s
               (nn, a, b) f
        ==> isotypic_cusp_form_at k
              (production_pins_of k s0 (\J:A->bool. lev') (hecke_generator k)
                 (adelic_box (k:A ring)
                   (@w. free_basis (integer_ring, ring_of_integers k)
                   (ring_of_int k)
                   (extension_degree (subfield_generated k {}, k) I) w))) xc nn
                   s' (nn, a, b) (right_translate k g0 f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[production_pins_of; isotypic_cusp_form_at] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i l) [0;1;2;3;4;6;7;8;9;12;13;14;15;16;18]) THEN
    LABEL_TAC "ig" (el 5 l) THEN LABEL_TAC "cj" (el 10 l) THEN
    LABEL_TAC "cs" (el 11 l) THEN LABEL_TAC "ri" (el 19 l) THEN
    LABEL_TAC "v9" (el 20 l) THEN LABEL_TAC "v10" (el 21 l)) THEN
  SUBGOAL_THEN
    `(g0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC STFT_FINITE_SUBSET_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STA_LEVEL_FACTS) THEN
  SUBGOAL_THEN
    `!z:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. z IN lev' ==> z IN
    group_carrier(general_linear_group(adele_ring k))` (LABEL_TAC "sub'") THENL
   [X_GEN_TAC
     `z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
     DISCH_TAC THEN
    MATCH_MP_TAC STFT_FINITE_SUBSET_GL THEN
    UNDISCH_TAC
     `open_in
       (subtopology (general_linear_topology (adele_ring k) (adele_topology k))
       (finite_adelic_gl_subgroup (k:A ring)))
              (lev':(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))^2^2->bool)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; IN_INTER] THEN
    DISCH_THEN(MP_TAC o SPEC
      `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`) THEN
      ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN lev'
     ==>
     (right_translate k
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex))
     (ring_matrix_mul (adele_ring k) x y) =
     (right_translate k
     (g0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)) x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STFT_TRANSLATE_INVARIANT THEN
    EXISTS_TAC
      `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
    X_GEN_TAC
      `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC
      THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
     `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
    `xc:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))->complex`;
      `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `s:(A->bool)->bool`;
    `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `g0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      STFT_TRANSLATE_CUSP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    SIMP_TAC[right_translate];
    FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC
      `lev':(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool` THEN
    ASM_REWRITE_TAC[GSYM STA_FINITE_ADELIC_GL_SUBGROUP];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `pr:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((pr:A->bool) IN s)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((pr:A->bool) IN s')` THEN
      UNDISCH_TAC `(s:(A->bool)->bool) SUBSET s'` THEN SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "ig" (MP_TAC o SPEC `pr:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "cs" (MP_TAC o SPEC `pr:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`
     (CONJUNCTS_THEN2 (LABEL_TAC "em")
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    USE_THEN "v9" (MP_TAC o SPEC `pr:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `repsf:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` (fun th ->
      let l = CONJUNCTS th in
      LABEL_TAC "egf" (el 3 l) THEN
      SUBGOAL_THEN
       `hecke_coset_system
         (general_linear_group(adele_ring (k:A ring)):
         ((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
         (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers (k:A ring)) pr)
          (repsf:num->(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`
      ASSUME_TAC THENL
       [REWRITE_TAC[hecke_coset_system; el 0 l; el 1 l; el 2 l];
        ALL_TAC])) THEN
    EXISTS_TAC
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
    UNDISCH_TAC
     `hecke_coset_system
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (lev':(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool)
       (hecke_generator k pr)
        (0..ideal_norm (ring_of_integers (k:A ring)) pr)
        (reps:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)` THEN
    REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STFT_TRANSLATE_HECKE THEN
    MAP_EVERY EXISTS_TAC
      [`s:(A->bool)->bool`;
      `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STFT_HECKE_EIGEN_SYSTEM THEN
    MAP_EVERY EXISTS_TAC
      [`lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `repsf:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
      [`pr:A->bool`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] THEN
      STRIP_TAC THEN
    SUBGOAL_THEN `~((pr:A->bool) IN s)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((pr:A->bool) IN s')` THEN
      UNDISCH_TAC `(s:(A->bool)->bool) SUBSET s'` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
       `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
       `g0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `ring_matrix_scalar (adele_ring (k:A ring))
         (ring_matrix_det (adele_ring k)
            (hecke_generator k (pr:A->bool))):(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `inv(Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr))) *
       (b:(A->bool)->complex) pr`]
     STFT_TRANSLATE_CENTRAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR;
                      GSYM COMPLEX_MUL_ASSOC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] HECKE_GENERATOR) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
        X_GEN_TAC
          `y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
          DISCH_TAC THEN
        USE_THEN "v10" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC
        `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`) THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC]]]);;

(* ------------------------------------------------------------------------- *)
(* The translate of a member of a class space of the level lev is a member   *)
(* of the class space of the same table at a target lev' with bad set s',    *)
(* under the conditions of STFT_TRANSLATE_ISOTYPIC on lev' and s' (general   *)
(* in the family chis): the cusp form clauses, the characters                *)
(* at the infinite places, the character of the archimedean algebra.         *)
(* ------------------------------------------------------------------------- *)

let STFT_TRANSLATE_GEN = prove
 (`!(k:A ring) alpha beta s0 xc lev s lev' s' chis nn a b chi cht
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (g0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s lev /\
        g0 IN finite_adelic_gl_subgroup k /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN s)
             ==> local_at k p g0 IN local_integral_set k p) /\
        FINITE s' /\ s SUBSET s' /\
        open_in
          (subtopology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (finite_adelic_gl_subgroup k)) lev' /\
        group_id
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) IN
          lev' /\
        (!z. z IN lev'
             ==> ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k)
               (group_inv
               (general_linear_group(adele_ring (k:A ring)):
               ((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
               g0) z) g0 IN lev) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN s')
             ==> ?reps.
                   (!i. i IN 0..ideal_norm (ring_of_integers k) p
                        ==> ?r. r IN group_carrier
                          (general_linear_group
                          (fraction_ring(adic_completion_ring
                          (ring_of_integers (k:A ring)) p)):
                          (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                                reps i = finite_gl_embedding k
                                  (local_gl_embedding (ring_of_integers k) p
                                  r)) /\
                   hecke_coset_system
                     (general_linear_group(adele_ring (k:A ring)):
                     ((((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)group) lev
                     (hecke_generator k p)
                     (0..ideal_norm (ring_of_integers k) p) reps /\
                   hecke_coset_system
                     (general_linear_group(adele_ring (k:A ring)):
                     ((((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)group) lev'
                     (hecke_generator k p)
                     (0..ideal_norm (ring_of_integers k) p) reps) /\
        f IN cbd_class_space k s0 xc lev s chis ((nn,a,b),chi,cht)
        ==> right_translate k g0 f IN
            cbd_class_space k s0 xc lev' s' chis ((nn,a,b),chi,cht)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_class_space; IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i l) [0;1;2;3;4;5;6;7;8;9;10;11;12]) THEN
    LABEL_TAC "vb" (el 13 l) THEN LABEL_TAC "vc" (el 14 l)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STFT_TRANSLATE_ISOTYPIC THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
       `s:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC STFT_TRANSLATE_ARCH_CHARACTER THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "vb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `fa:((A->complex)->complex)^2^2->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC STFT_TRANSLATE_ARCH_CONV THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "vc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* STF_TRANSLATE_SHRINK (general in the family chis): the target is a level  *)
(* lev' with bad set s' containing s that conjugation by g0^-1 maps into     *)
(* lev. The common embedded Hecke coset systems are those of                 *)
(* GPS_COSET_SYSTEM, which serve every level.                                *)
(* ------------------------------------------------------------------------- *)

let STFT_TRANSLATE_SHRINK_COMPONENTS = prove
 (`!(k:A ring) alpha beta s0 xc lev s chis nn a b chi cht
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (g0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) lev' s'.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s lev /\
        g0 IN finite_adelic_gl_subgroup k /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN s)
             ==> local_at k p g0 IN local_integral_set k p) /\
        f IN cbd_class_space k s0 xc lev s chis ((nn,a,b),chi,cht) /\
        cbd_level k s' lev' /\ s SUBSET s' /\
        (!z. z IN lev'
             ==> ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k)
               (group_inv
               (general_linear_group(adele_ring (k:A ring)):
               ((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
               g0) z) g0 IN lev)
        ==> right_translate k g0 f IN
            cbd_class_space k s0 xc lev' s' chis ((nn,a,b),chi,cht)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC STFT_TRANSLATE_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `beta:real`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `s:(A->bool)->bool`] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `s':(A->bool)->bool`;
    `lev':(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]
    STFT_LEVEL_OPEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `pr:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((pr:A->bool) IN s)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((pr:A->bool) IN s')` THEN
    UNDISCH_TAC `(s:(A->bool)->bool) SUBSET s'` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] GPS_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `reps:num->(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sy"))) THEN
  EXISTS_TAC
    `reps:num->(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
    ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN USE_THEN "sy" MATCH_MP_TAC THENL
   [EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `s':(A->bool)->bool` THEN ASM_REWRITE_TAC[]]);;

let STF_TRANSLATE_SHRINK = prove
 (`!(k:A ring) alpha beta s0 xi U s chis tb f g0 U' s'.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xi /\ cbd_level k s U /\
     g0 IN finite_adelic_gl_subgroup k /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN s)
          ==> local_at k p g0 IN local_integral_set k p) /\
     f IN cbd_class_space k s0 xi U s chis tb /\
     cbd_level k s' U' /\ s SUBSET s' /\
     (!x. x IN U'
          ==> ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                   (group_inv (general_linear_group(adele_ring k)) g0) x)
                g0 IN U)
     ==> (\g. if g IN group_carrier(general_linear_group(adele_ring k))
              then f(ring_matrix_mul (adele_ring k) g g0) else Cx(&0)) IN
         cbd_class_space k s0 xi U' s' chis tb`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM right_translate] THEN
  MATCH_ACCEPT_TAC STFT_TRANSLATE_SHRINK_COMPONENTS);;

(* ------------------------------------------------------------------------- *)
(* RS_TRANSLATE:                                                             *)
(* STF_TRANSLATE_SHRINK at the intersection of the level with its conjugate, *)
(* which is a level for the same bad set by GPS_LEVEL_CONJUGATE.             *)
(* ------------------------------------------------------------------------- *)

let RS_TRANSLATE = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f
    (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2).
   number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
       hecke_character k xc /\ cbd_level k s U /\ f IN cbd_class_space k s0 xc
       U s chis tb /\
   h IN finite_adelic_gl_subgroup k /\
   (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P IN s)
       ==> local_at k P (h) IN local_integral_set k P)
   ==> ?U'. cbd_level k s U' /\ U' SUBSET U /\
            (\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))^2^2.
                if gx IN group_carrier(general_linear_group(adele_ring k)) then
                f((ring_matrix_mul (adele_ring k) (gx) (h))) else Cx(&0)) IN
                cbd_class_space k s0 xc U' s chis tb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN s)
        ==> local_at (k:A ring) p
          (h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
          local_integral_set k p`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `(U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool) INTER
    {z | z IN group_carrier(general_linear_group(adele_ring k)) /\
      ring_matrix_mul (adele_ring k)
      (ring_matrix_mul (adele_ring k)
      (group_inv
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
      (h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) z) h IN U}` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `h:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
   GPS_LEVEL_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[INTER_SUBSET] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
     `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
    `xc:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))->complex`;
      `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `s:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
      `tb:((A->bool)# ((A->bool)->complex)# ((A->bool)->complex))#
      ((A->real)->complex^2^2->complex)#
      ((((A->complex)->complex)^2^2->complex)->complex)`;
    `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `(U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool) INTER
     {z | z IN group_carrier(general_linear_group(adele_ring k)) /\
       ring_matrix_mul (adele_ring k)
       (ring_matrix_mul (adele_ring k)
       (group_inv
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) z) h IN U}`;
    `s:(A->bool)->bool`]
   STF_TRANSLATE_SHRINK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN SIMP_TAC[IN_INTER; IN_ELIM_THM];
    DISCH_THEN ACCEPT_TAC]);;

the_interface := cbd_stf_translate_saved_interface;;
type_invention_error := cbd_stf_translate_saved_tie;;

