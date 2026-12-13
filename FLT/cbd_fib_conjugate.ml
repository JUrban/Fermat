(* ========================================================================= *)
(* Conjugation of class spaces by a field automorphism (Langlands-Tunnell).  *)
(*                                                                           *)
(* For a ring automorphism sg of a number field k the map                    *)
(*   f |-> (gx |-> f(sigma_adelic_act k sg gx) on GL2 of the adeles, 0 off)  *)
(* takes the class space of a table (N,a,b),chi,ac for the character xc,     *)
(* the level U and the bad set s to the class space of the conjugate table   *)
(* (a, b composed with P |-> IMAGE sg P; ac composed with the cut-off        *)
(* transport of the archimedean factors by the inverse of sg) for the        *)
(* character xc o (transport by sg), the preimage of U and the set of the    *)
(* primes whose image is in s.                                               *)
(*                                                                           *)
(*   FIB_CONJUGATE_CHARACTER   the conjugate character is a Hecke character  *)
(*                             with the same modulus and positivity          *)
(*   FIB_CONJUGATE             the conjugate level is a level and the        *)
(*                             conjugate of a member is a member (family     *)
(*                             cbd_ktypes k)                                 *)
(*   FIBA_CONJUGATE_STABLE     the same for any family of K-types whose      *)
(*                             archimedean algebra is stable under the       *)
(*                             transport by the inverse of sg                *)
(*   FIBA_TABLE_CUSPIDAL, FIBA_TABLE_SPHERICAL                               *)
(*                             the cuspidal and the spherical clause of      *)
(*                             FIB_CONJUGATE_TABLE                           *)
(*   FIBA_TABLE_MODULO_TRANSPORT                                             *)
(*                             FIB_CONJUGATE_TABLE with one more hypothesis, *)
(*                             the transport identity of the left Casimir    *)
(*                             operator (it is FIBC_CASIMIR_TRANSPORT of     *)
(*                             FLT/cbd_fib_table.ml, which proves            *)
(*                             FIB_CONJUGATE_TABLE)                          *)
(*                                                                           *)
(* Method: every lemma is proved for an element of the Galois group of k     *)
(* over its prime field (a finite group, so the element has finite order     *)
(* and its inverse is one too); a ring automorphism agrees on the field      *)
(* with such an element and the transports depend on the values on the       *)
(* field only. The clauses of the class space are transported one by one     *)
(* (sections below); the proofs of the general lemmas follow those of        *)
(* FLT/cbd_stf_twisted.ml and FLT/cbd_stf_twisted_member.ml for a            *)
(* cyclic extension of prime degree.                                         *)
(*                                                                           *)
(* GPS_DOMAIN and GPSD_EMBED_INTEGRAL_IN_LEVEL are theorems of               *)
(* FLT/cbd_gps_domain.ml. The file uses LS_ARCH_TRANSPORT_CUTOFF,            *)
(* LS_TRANSPORT_ACCEPTED (FLT/cbd_split_tensors.ml). Numeral priorities are  *)
(* pinned for the text and the interface is restored at the end;             *)
(* type_invention_error is on for the text.                                  *)
(* ========================================================================= *)

let cbd_fib_conjugate_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/twistedcutshift.ml";;
type_invention_error := false;;
needs "FLT/oddvanishingnorm.ml";;
(* GPS_DOMAIN, GPSD_EMBED_INTEGRAL_IN_LEVEL and general lemmas.              *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* LS_ARCH_TRANSPORT_CUTOFF, LS_TRANSPORT_ACCEPTED.                          *)
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;
type_invention_error := true;;

let cbd_fib_conjugate_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Types of the adeles of k:A ring, of the 2 x 2 matrices over them, of the  *)
(* finite adeles, of the infinite adeles and the matrices over them, of the  *)
(* completions (parsing only; removed at the end of the file).               *)

new_type_abbrev("fiba_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("fiba_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("fiba_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("fiba_ia",`:(A->complex)->complex`);;
new_type_abbrev("fiba_ig",`:((A->complex)->complex)^2^2`);;
new_type_abbrev("fiba_lf",`:(num->A->bool)#(num->A->bool)->bool`);;
let fiba_haar =
 `(@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring k) (adele_topology k)) m)
  :(fiba_gl)measure_space`;;
let fiba_gla = `general_linear_group(adele_ring (k:A ring)):(fiba_gl)group`;;
let fiba_gltop =
 `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
  :(fiba_gl)topology`;;
(* ========================================================================= *)
(* General lemmas (no constant of FLT/cbd_defs.ml). The first is new;        *)
(* the others are copies, under names of this file, of lemmas of             *)
(* FLT/cbd_stf_twisted.ml and FLT/cbd_stf_twisted_member.ml, which           *)
(* cannot be loaded here: FLT/cbd_stf_twisted.ml needs FIB_CONJUGATE.        *)
(* ========================================================================= *)

let FIBA_IN_GL = prove
 (`!(r:A ring) (m:A^N^N).
        m IN group_carrier(general_linear_group r) <=>
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;


(* copy of HAAR_MEASURE_AUTOMORPHISM_PUSHFORWARD *)

let FIBA_HAAR_AUTOMORPHISM_PUSHFORWARD = prove
 (`!(gr:A group) top m (au:A->A) n.
        haar_measure gr top m /\ second_countable top /\
        group_automorphism gr au /\ homeomorphic_map (top,top) au /\
        ~(n = 0) /\ (!x. x IN group_carrier gr ==> ITER n au x = x)
        ==> pushforward_measure au (group_carrier gr) m = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (gr:A group)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure gr top (m:A measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. group_automorphism gr (ITER j (au:A->A)) /\
        homeomorphic_map (top,top) (ITER j au) /\
        haar_modulus gr top (ITER j au) = haar_modulus gr top au pow j`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER_POINTLESS; real_pow] THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[group_automorphism; I_DEF; GROUP_ISOMORPHISM_ID];
        REWRITE_TAC[HOMEOMORPHIC_MAP_I];
        MATCH_MP_TAC HAAR_MODULUS_ID THEN
        EXISTS_TAC `m:A measure_space` THEN ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM STRIP_ASSUME_TAC THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`gr:A group`; `gr:A group`; `gr:A group`; `ITER j (au:A->A)`;
          `au:A->A`] GROUP_ISOMORPHISM_COMPOSE) THEN
        ASM_REWRITE_TAC[GSYM group_automorphism];
        MATCH_MP_TAC HOMEOMORPHIC_MAP_COMPOSE THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`gr:A group`; `top:A topology`; `m:A measure_space`; `au:A->A`;
          `ITER j (au:A->A)`] HAAR_MODULUS_COMPOSE) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `haar_modulus gr top (au:A->A) = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`gr:A group`; `top:A topology`; `m:A measure_space`; `au:A->A`]
     HAAR_MODULUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `haar_modulus gr top (ITER n (au:A->A)) = &1` MP_TAC THENL
     [FIRST_ASSUM(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC o
        MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS) THEN
      MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`m:A measure_space`; `u:A->bool`] THEN
      ASM_REWRITE_TAC[REAL_MUL_LID] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `(!x. x IN s ==> (f:A->A) x = x) ==> IMAGE f s = s`) THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `u:A->bool`]
        MEASURE_FINITE_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`haar_modulus gr top (au:A->A)`; `n:num`]
        REAL_POW_EQ_1_IMP) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < haar_modulus gr top (au:A->A)` THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gr:A group`; `top:A topology`; `m:A measure_space`; `au:A->A`]
   HAAR_MODULUS_EQ_1) THEN
  ASM_REWRITE_TAC[]);;

(* copy of STFTW_MATRIX_MAP_AUTOMORPHISM *)

let FIBA_MATRIX_MAP_AUTOMORPHISM = prove
 (`!(r:A ring) (top:A topology) (f:A->A) f' n.
        ring_homomorphism (r,r) f /\ ring_homomorphism (r,r) f' /\
        (!x. x IN ring_carrier r ==> f'(f x) = x) /\
        (!x. x IN ring_carrier r ==> f(f' x) = x) /\
        topspace top = ring_carrier r /\
        continuous_map (top,top) f /\ continuous_map (top,top) f' /\
        (!x. x IN ring_carrier r ==> ITER n f x = x)
        ==> group_automorphism (general_linear_group r:(A^N^N)group)
              (ring_matrix_map f) /\
            homeomorphic_map
             (general_linear_topology r top:(A^N^N)topology,
              general_linear_topology r top) (ring_matrix_map f) /\
            (!m:A^N^N. m IN group_carrier(general_linear_group r)
                       ==> ITER n (ring_matrix_map f) m = m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_isomorphisms
      (general_linear_group r:(A^N^N)group,general_linear_group r)
      (ring_matrix_map (f:A->A),ring_matrix_map (f':A->A)) /\
    homeomorphic_maps
      (general_linear_topology r top:(A^N^N)topology,
       general_linear_topology r top)
      (ring_matrix_map f,ring_matrix_map f')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_isomorphisms; homeomorphic_maps;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
                 CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP] THEN
    REWRITE_TAC[FIBA_IN_GL] THEN
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_automorphism] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM THEN
    EXISTS_TAC `ring_matrix_map (f':A->A):A^N^N->A^N^N` THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_MAP]) THEN
    SIMP_TAC[];
    X_GEN_TAC `m:A^N^N` THEN
    REWRITE_TAC[FIBA_IN_GL; ring_matrix] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!j (q:A^N^N). ITER j (ring_matrix_map (f:A->A)) q =
                    ring_matrix_map (ITER j f) q`
     (fun th -> REWRITE_TAC[th])
    THENL
     [INDUCT_TAC THEN
      ASM_SIMP_TAC[ITER; CART_EQ; ring_matrix_map; LAMBDA_BETA];
      ALL_TAC] THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN ASM_SIMP_TAC[]]);;

(* copy of STFTW_ACTION_FINITE_ORDER *)

let FIBA_ACTION_FINITE_ORDER = prove
 (`!G s (a:A->X->X) p n x.
        group_action G s a /\ p IN group_carrier G /\
        group_pow G p n = group_id G /\ x IN s
        ==> ITER n (a p) x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `s:X->bool`; `a:A->X->X`; `p:A`; `x:X`; `n:num`]
   GROUP_ACTION_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_action]) THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* copies of STFTW_HAAR_CARRIER, STFTW_PUSHFORWARD_INTEGRAL *)

let FIBA_HAAR_CARRIER = prove
 (`!(gr:A group) top m.
        haar_measure gr top m ==> measure_carrier m = group_carrier gr`,
  SIMP_TAC[haar_measure; left_invariant_measure]);;

let FIBA_PUSHFORWARD_INTEGRAL = prove
 (`!(p:A->A) c (m:A measure_space) (f:A->real^N).
        measure_carrier m = c /\ (!x. x IN c ==> p x IN c) /\
        pushforward_measure p c m = m
        ==> (measure_integrable m (\x. f(p x)) <=> measure_integrable m f) /\
            measure_integral m (\x. f(p x)) = measure_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:A->A`; `c:A->bool`; `m:A measure_space`; `f:A->real^N`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[o_DEF] THEN SIMP_TAC[]);;

(* copy of STFTW_AUTOMORPHISM_CARRIER *)

let FIBA_AUTOMORPHISM_CARRIER = prove
 (`!(gr:A group) au.
        group_automorphism gr au
        ==> !x. x IN group_carrier gr ==> au x IN group_carrier gr`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

(* copy of STFTW_HAAR_GL2 *)

let FIBA_HAAR_GL2 = prove
 (`!k:A ring.
        number_field k
        ==> haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k))
              ((@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               :((((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                measure_space) /\
            measure_carrier
              ((@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               :((((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                measure_space) =
            group_carrier(general_linear_group(adele_ring k))`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[]]);;

(* copy of FUNDAMENTAL_DOMAIN_PUSHFORWARD_TRANSFER_EQUIVARIANT *)

let FIBA_FUNDAMENTAL_DOMAIN_TRANSFER = prove
 (`!(h:B->bool) (act:B->A->A) (m:A measure_space) (n:A measure_space)
    (p:A->A) (perm:B->B) (s:A->bool).
        fundamental_domain h act m s /\
        (!x. x IN measure_carrier n ==> p x IN measure_carrier m) /\
        pushforward_measure p (measure_carrier m) n = m /\
        (!z. z IN h ==> perm z IN h) /\
        (!z. z IN h ==> ?w. w IN h /\ perm w = z) /\
        (!z w. z IN h /\ w IN h /\ perm z = perm w ==> z = w) /\
        (!z x. z IN h /\ x IN measure_carrier n
               ==> act z x IN measure_carrier n /\
                   p(act z x) = act (perm z) (p x))
        ==> fundamental_domain h act n
              {x | x IN measure_carrier n /\ p x IN s}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "in" (el 3 ths) THEN LABEL_TAC "su" (el 4 ths) THEN
    LABEL_TAC "inj" (el 5 ths) THEN LABEL_TAC "eq" (el 6 ths)) THEN
  MP_TAC(ISPECL [`p:A->A`; `measure_carrier(m:A measure_space)`;
                 `n:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `fundamental_domain (h:B->bool) (act:B->A->A) m s` THEN
  REWRITE_TAC[fundamental_domain] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ae") (LABEL_TAC "nu"))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`p:A->A`; `measure_carrier(m:A measure_space)`;
                   `n:A measure_space`;
                   `\x:A. ?z:B. z IN h /\ (act:B->A->A) z x IN s`]
      MEASURE_AE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[measure_ae; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    DISCH_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    USE_THEN "su" (MP_TAC o SPEC `z:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w:B` THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `{x:A | x IN measure_carrier n /\
                       p x IN IMAGE ((act:B->A->A) ((perm:B->B) z)) s INTER
                              IMAGE (act (perm w)) s}` THEN
    CONJ_TAC THENL
     [USE_THEN "nu" (MP_TAC o SPECL [`(perm:B->B) z`; `(perm:B->B) w`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC `~(z:B = w)` THEN REWRITE_TAC[] THEN
        USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[measure_null; IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_cond o lhs o concl)) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]]]);;

(* copy of MEASURE_LP_PUSHFORWARD *)

let FIBA_MEASURE_LP_PUSHFORWARD = prove
 (`!(f:A->B) u (m:A measure_space) p (h:B->real^N).
        (!x. x IN measure_carrier m ==> f x IN u)
        ==> (h IN measure_lp (pushforward_measure f u m) p <=>
             (h o f) IN measure_lp m p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[measure_lp; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_PUSHFORWARD;
               MEASURE_REAL_INTEGRAL_PUSHFORWARD] THEN
  REWRITE_TAC[o_DEF]);;

(* ========================================================================= *)
(* The elements of the Galois group of a number field over its prime field   *)
(* (a finite group): what the lemmas below use, and the reduction of a ring  *)
(* automorphism to such an element (the transports of the adeles depend on   *)
(* the values of the automorphism on the field only).                        *)
(* ========================================================================= *)

let FIBA_GALOIS_BASICS = prove
 (`!(k:A ring) sg.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> inverse sg IN
            group_carrier(galois_group (subfield_generated k {},k) I) /\
            ring_automorphism k sg /\ ring_automorphism k (inverse sg) /\
            ring_homomorphism (k,k) sg /\
            ring_homomorphism (k,k) (inverse sg) /\
            (!x. inverse sg (sg x) = x) /\ (!x. sg (inverse sg x) = x) /\
            ?n. ~(n = 0) /\
                group_pow (galois_group (subfield_generated k {},k) I) sg n =
                I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_INVERSE) THEN
  MP_TAC(ISPECL [`I:A->A`; `sg:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`] IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `inverse(sg:A->A)`;
                 `subfield_generated (k:A ring) {}`; `k:A ring`]
    IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `sg:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`] GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `inverse(sg:A->A)`;
                 `subfield_generated (k:A ring) {}`; `k:A ring`]
    GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`sg:A->A`; `ring_carrier (k:A ring)`] PERMUTES_INVERSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `group_element_order (galois_group (subfield_generated (k:A ring) {},k) I)
      sg` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_GROUP_ELEMENT_ORDER_NONZERO THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    UNDISCH_TAC `number_field (k:A ring)` THEN SIMP_TAC[number_field];
    ASM_SIMP_TAC[GROUP_POW_ELEMENT_ORDER] THEN REWRITE_TAC[GALOIS_GROUP]]);;

let FIBA_GALOIS_OF_AUTOMORPHISM = prove
 (`!(k:A ring) sg.
        number_field k /\ ring_automorphism k sg
        ==> ?sg0. sg0 IN group_carrier
                    (galois_group (subfield_generated k {},k) I) /\
                  !x. x IN ring_carrier k ==> sg0 x = sg x`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x:A. if x IN ring_carrier k then (sg:A->A) x else x` THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED; NOT_IN_EMPTY] THEN
  MATCH_MP_TAC RING_AUTOMORPHISM_RESTRICT THEN ASM_REWRITE_TAC[]);;

let FIBA_GALOIS_INVERSE_EQ = prove
 (`!(k:A ring) sg0 sg sgi.
        number_field k /\
        sg0 IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        (!x. x IN ring_carrier k ==> sg0 x = sg x) /\
        (!x. x IN ring_carrier k ==> sgi(sg x) = x)
        ==> !x. x IN ring_carrier k ==> inverse sg0 x = sgi x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg0:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `inverse (sg0:A->A) x IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `inverse(sg0:A->A)`;
                   `subfield_generated (k:A ring) {}`; `k:A ring`]
      IN_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE o CONJUNCT1) THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(sg:A->A) (inverse (sg0:A->A) x) = x` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

(* The transports for two maps that agree on the field.                      *)

let FIBA_TRANSPORT_EQ = prove
 (`!(k:A ring) sg sg0.
        number_field k /\ ring_automorphism k sg /\
        (!x. x IN ring_carrier k ==> sg0 x = sg x)
        ==> infinite_adele_transport (k,k) sg0 =
            infinite_adele_transport (k,k) sg /\
            adele_transport (k,k) sg0 = adele_transport (k,k) sg /\
            sigma_adelic_act k sg0 = sigma_adelic_act k sg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`; `sg0:A->A`]
    INFINITE_ADELE_TRANSPORT_EQ) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_of_integers (k:A ring)`;
                 `sg:A->A`; `sg0:A->A`] FINITE_ADELE_TRANSPORT_EQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC RING_ISOMORPHISM_RING_OF_INTEGERS THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; adele_transport];
    DISCH_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM; sigma_adelic_act]]);;

(* ========================================================================= *)
(* The transports of the adeles and of the infinite adeles by an element of  *)
(* the Galois group and by its inverse: ring homomorphisms, continuous,      *)
(* inverse to each other on the carrier, of finite order (ADELE_GALOIS_      *)
(* ACTION, INFINITE_ADELE_GALOIS_ACTION, GROUP_ACTION_LINV, _RINV, _ITER).   *)
(* (The proofs follow STFTW_TRANSPORT_BASE, _BASE_INF.)                      *)
(* ========================================================================= *)

let FIBA_TRANSPORT_BASE = prove
 (`!(k:A ring) sg.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> ring_homomorphism (adele_ring k,adele_ring k)
              (adele_transport (k,k) sg) /\
            ring_homomorphism (adele_ring k,adele_ring k)
              (adele_transport (k,k) (inverse sg)) /\
            continuous_map (adele_topology k,adele_topology k)
              (adele_transport (k,k) sg) /\
            continuous_map (adele_topology k,adele_topology k)
              (adele_transport (k,k) (inverse sg)) /\
            (!z. z IN ring_carrier(adele_ring k)
                 ==> adele_transport (k,k) (inverse sg)
                       (adele_transport (k,k) sg z) = z) /\
            (!z. z IN ring_carrier(adele_ring k)
                 ==> adele_transport (k,k) sg
                       (adele_transport (k,k) (inverse sg) z) = z) /\
            (!x. x IN ring_carrier k
                 ==> adele_transport (k,k) sg (adele_map k x) =
                     adele_map k (sg x)) /\
            ?n. ~(n = 0) /\
                !z. z IN ring_carrier(adele_ring k)
                    ==> ITER n (adele_transport (k,k) sg) z = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN
    X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC (el 7 ths)) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`]
    ADELE_GALOIS_ACTION) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gal")) THEN
  USE_THEN "gal" (MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ring_automorphism]] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM)
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  USE_THEN "gal" (MP_TAC o SPEC `inverse (sg:A->A)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ring_automorphism]] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM)
   (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:fiba_ad` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`galois_group (subfield_generated (k:A ring) {},k) I`;
      `ring_carrier(adele_ring (k:A ring))`;
      `adele_transport (k:A ring,k)`; `sg:A->A`; `z:fiba_ad`]
     GROUP_ACTION_LINV) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))];
    X_GEN_TAC `z:fiba_ad` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`galois_group (subfield_generated (k:A ring) {},k) I`;
      `ring_carrier(adele_ring (k:A ring))`;
      `adele_transport (k:A ring,k)`; `sg:A->A`; `z:fiba_ad`]
     GROUP_ACTION_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))];
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:fiba_ad` THEN
    DISCH_TAC THEN MATCH_MP_TAC FIBA_ACTION_FINITE_ORDER THEN
    MAP_EVERY EXISTS_TAC
     [`galois_group (subfield_generated (k:A ring) {},k) I`;
      `ring_carrier(adele_ring (k:A ring))`] THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]]);;

let FIBA_TRANSPORT_BASE_INF = prove
 (`!(k:A ring) sg.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> ring_homomorphism (infinite_adele_ring k,infinite_adele_ring k)
              (infinite_adele_transport (k,k) sg) /\
            ring_homomorphism (infinite_adele_ring k,infinite_adele_ring k)
              (infinite_adele_transport (k,k) (inverse sg)) /\
            continuous_map
              (infinite_adele_topology k,infinite_adele_topology k)
              (infinite_adele_transport (k,k) sg) /\
            continuous_map
              (infinite_adele_topology k,infinite_adele_topology k)
              (infinite_adele_transport (k,k) (inverse sg)) /\
            (!z. z IN ring_carrier(infinite_adele_ring k)
                 ==> infinite_adele_transport (k,k) (inverse sg)
                       (infinite_adele_transport (k,k) sg z) = z) /\
            (!z. z IN ring_carrier(infinite_adele_ring k)
                 ==> infinite_adele_transport (k,k) sg
                       (infinite_adele_transport (k,k) (inverse sg) z) = z) /\
            ?n. ~(n = 0) /\
                !z. z IN ring_carrier(infinite_adele_ring k)
                    ==> ITER n (infinite_adele_transport (k,k) sg) z = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 3 ths) THEN
    ASSUME_TAC(el 4 ths) THEN
    X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC (el 7 ths)) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`]
    INFINITE_ADELE_GALOIS_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gal")) THEN
  USE_THEN "gal" (MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  USE_THEN "gal" (MP_TAC o SPEC `inverse (sg:A->A)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:fiba_ia` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`galois_group (subfield_generated (k:A ring) {},k) I`;
      `ring_carrier(infinite_adele_ring (k:A ring))`;
      `infinite_adele_transport (k:A ring,k)`; `sg:A->A`; `z:fiba_ia`]
     GROUP_ACTION_LINV) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))];
    X_GEN_TAC `z:fiba_ia` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`galois_group (subfield_generated (k:A ring) {},k) I`;
      `ring_carrier(infinite_adele_ring (k:A ring))`;
      `infinite_adele_transport (k:A ring,k)`; `sg:A->A`; `z:fiba_ia`]
     GROUP_ACTION_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))];
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:fiba_ia` THEN
    DISCH_TAC THEN MATCH_MP_TAC FIBA_ACTION_FINITE_ORDER THEN
    MAP_EVERY EXISTS_TAC
     [`galois_group (subfield_generated (k:A ring) {},k) I`;
      `ring_carrier(infinite_adele_ring (k:A ring))`] THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]]);;

(* ========================================================================= *)
(* The action of an element of the Galois group on GL2 of the adeles: it     *)
(* maps GL2 into itself, is inverse to the action of the inverse element,    *)
(* multiplicative, maps the scalar matrix of an idele to that of its         *)
(* transport, keeps the idele norm of the determinant, and maps the global   *)
(* points to global points. (After STF_SIGMA_ACTION,                         *)
(* STFTW_SIGMA_GLOBAL_POINTS, which are for a generator of a cyclic          *)
(* extension of prime degree.)                                               *)
(* ========================================================================= *)

let FIBA_SIGMA_ACTION = prove
 (`!(k:A ring) sg.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> (!x:fiba_gl.
                x IN group_carrier(general_linear_group(adele_ring k))
                ==> sigma_adelic_act k sg x IN
                    group_carrier(general_linear_group(adele_ring k)) /\
                    sigma_adelic_act k (inverse sg) x IN
                    group_carrier(general_linear_group(adele_ring k)) /\
                    sigma_adelic_act k (inverse sg)
                      (sigma_adelic_act k sg x) = x /\
                    sigma_adelic_act k sg
                      (sigma_adelic_act k (inverse sg) x) = x /\
                    idele_norm k (ring_matrix_det (adele_ring k)
                                    (sigma_adelic_act k sg x)) =
                    idele_norm k (ring_matrix_det (adele_ring k) x)) /\
            (!(x:fiba_gl) y.
                x IN group_carrier(general_linear_group(adele_ring k)) /\
                y IN group_carrier(general_linear_group(adele_ring k))
                ==> sigma_adelic_act k sg
                      (ring_matrix_mul (adele_ring k) x y) =
                    ring_matrix_mul (adele_ring k)
                      (sigma_adelic_act k sg x) (sigma_adelic_act k sg y)) /\
            (!z. ring_unit (adele_ring k) z
                 ==> sigma_adelic_act k sg
                       (ring_matrix_scalar (adele_ring k) z:fiba_gl) =
                     ring_matrix_scalar (adele_ring k)
                       (adele_transport (k,k) sg z) /\
                     ring_unit (adele_ring k) (adele_transport (k,k) sg z) /\
                     idele_norm k (adele_transport (k,k) sg z) =
                     idele_norm k z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_TRANSPORT_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `inverse (sg:A->A) o sg = I /\ sg o inverse sg = I`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. ring_unit (adele_ring (k:A ring)) w
        ==> idele_norm k (adele_transport (k,k) sg w) = idele_norm k w`
  (LABEL_TAC "nm") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELE_NORM_GALOIS_INVARIANT THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:fiba_gl` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `x:fiba_gl`]
      SIGMA_ADELIC_ACT_DET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `inverse (sg:A->A)`; `x:fiba_gl`]
      SIGMA_ADELIC_ACT_DET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `inverse (sg:A->A)`; `sg:A->A`;
                     `x:fiba_gl`] SIGMA_ADELIC_ACT_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[SIGMA_ADELIC_ACT_ONE];
      MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `inverse (sg:A->A)`;
                     `x:fiba_gl`] SIGMA_ADELIC_ACT_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[SIGMA_ADELIC_ACT_ONE];
      USE_THEN "nm" MATCH_MP_TAC THEN
      UNDISCH_TAC
       `(x:fiba_gl) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:fiba_gl`; `y:fiba_gl`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `adele_ring (k:A ring)`;
      `adele_transport (k:A ring,k) sg`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:fiba_gl`; `y:fiba_gl`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[sigma_adelic_act];
    X_GEN_TAC `z:fiba_ad` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[sigma_adelic_act] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[];
      USE_THEN "nm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let FIBA_SIGMA_GLOBAL_POINTS = prove
 (`!(k:A ring) sg (z:fiba_gl).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        z IN IMAGE (ring_matrix_map (adele_map k))
                   (group_carrier(general_linear_group k:(A^2^2)group))
        ==> sigma_adelic_act k sg z IN
            IMAGE (ring_matrix_map (adele_map k))
                  (group_carrier(general_linear_group k:(A^2^2)group))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A^2^2`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_matrix_map (sg:A->A) (q:A^2^2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SIGMA_ADELIC_ACT_GLOBAL_POINTS THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* The automorphisms that an element of the Galois group induces preserve    *)
(* the Haar measures: each is a group automorphism and a homeomorphism of    *)
(* finite order (FIBA_HAAR_AUTOMORPHISM_PUSHFORWARD). GL2 of the adeles with *)
(* the Haar measure chosen by the class spaces, the additive group of the    *)
(* adeles, GL2 of the infinite adeles with arch_haar_gl2. (After             *)
(* STFTW_SIGMA_GL2_PUSHFORWARD, _ADELE_, _ARCH_PUSHFORWARD.)                 *)
(* ========================================================================= *)

let FIBA_SIGMA_GL2_PUSHFORWARD = prove
 (`!(k:A ring) sg.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> group_automorphism (general_linear_group(adele_ring k))
              (sigma_adelic_act k sg) /\
            homeomorphic_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               general_linear_topology (adele_ring k) (adele_topology k))
              (sigma_adelic_act k sg) /\
            pushforward_measure (sigma_adelic_act k sg)
              (group_carrier(general_linear_group(adele_ring k)))
              (@m. haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k)
                                              (adele_topology k)) m) =
            (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k)
                                            (adele_topology k)) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_TRANSPORT_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
    `adele_transport (k:A ring,k) sg`;
    `adele_transport (k:A ring,k) (inverse sg)`; `n:num`]
   (INST_TYPE [`:2`,`:N`] FIBA_MATRIX_MAP_AUTOMORPHISM)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_transport (k:A ring,k) sg) =
    sigma_adelic_act k sg`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; sigma_adelic_act]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIBA_HAAR_AUTOMORPHISM_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [fiba_gltop; `n:num`] THEN
  ASM_SIMP_TAC[FIBA_HAAR_GL2;
               SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]);;

let FIBA_SIGMA_ADELE_PUSHFORWARD = prove
 (`!(k:A ring) sg mA.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) mA
        ==> pushforward_measure (adele_transport (k,k) sg)
              (group_carrier(ring_additive_group(adele_ring k))) mA = mA`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_TRANSPORT_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FIBA_HAAR_AUTOMORPHISM_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [`adele_topology (k:A ring)`; `n:num`] THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY; RING_ADDITIVE_GROUP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_automorphism] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM THEN
    EXISTS_TAC `adele_transport (k:A ring,k) (inverse sg)` THEN
    REWRITE_TAC[group_isomorphisms; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP];
    MP_TAC(ISPECL
     [`adele_topology (k:A ring)`; `adele_topology (k:A ring)`;
      `adele_transport (k:A ring,k) sg`;
      `adele_transport (k:A ring,k) (inverse sg)`]
     HOMEOMORPHIC_MAPS_MAP) THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> q`) THEN
    REWRITE_TAC[homeomorphic_maps] THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY]]);;

let FIBA_SIGMA_ARCH_PUSHFORWARD = prove
 (`!(k:A ring) sg.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> group_automorphism
              (general_linear_group(infinite_adele_ring k):(fiba_ig)group)
              (ring_matrix_map (infinite_adele_transport (k,k) sg)) /\
            pushforward_measure
              (ring_matrix_map (infinite_adele_transport (k,k) sg))
              (group_carrier(general_linear_group(infinite_adele_ring k)))
              (arch_haar_gl2 k) = arch_haar_gl2 k /\
            measure_carrier (arch_haar_gl2 k) =
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            (!x:fiba_ig.
                x IN group_carrier(general_linear_group(infinite_adele_ring k))
                ==> ring_matrix_map
                      (infinite_adele_transport (k,k) (inverse sg))
                      (ring_matrix_map (infinite_adele_transport (k,k) sg) x) =
                    x) /\
            (!x:fiba_ig.
                x IN group_carrier(general_linear_group(infinite_adele_ring k))
                ==> ring_matrix_map (infinite_adele_transport (k,k) sg)
                      (ring_matrix_map
                        (infinite_adele_transport (k,k) (inverse sg)) x) =
                    x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_TRANSPORT_BASE_INF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`; `infinite_adele_topology (k:A ring)`;
    `infinite_adele_transport (k:A ring,k) sg`;
    `infinite_adele_transport (k:A ring,k) (inverse sg)`; `n:num`]
   (INST_TYPE [`:2`,`:N`] FIBA_MATRIX_MAP_AUTOMORPHISM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(infinite_adele_ring (k:A ring)))
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k)) (arch_haar_gl2 k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[arch_haar_gl2] THEN CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIBA_HAAR_AUTOMORPHISM_PUSHFORWARD THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(fiba_ig)topology`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
    MATCH_MP_TAC FIBA_HAAR_CARRIER THEN
    EXISTS_TAC
     `general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(fiba_ig)topology` THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:fiba_ig` THEN REWRITE_TAC[FIBA_IN_GL] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `infinite_adele_ring (k:A ring)` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:fiba_ig` THEN REWRITE_TAC[FIBA_IN_GL] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `infinite_adele_ring (k:A ring)` THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The action of an element of the Galois group maps a slab fundamental      *)
(* domain to a slab fundamental domain: the transfer of fundamental domains  *)
(* (FIBA_FUNDAMENTAL_DOMAIN_TRANSFER) at the global points acting on the     *)
(* slab, p = perm = the action of the inverse element, which preserves the   *)
(* Haar measure restricted to the slab                                       *)
(* (PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE). (The proof follows               *)
(* STFTW_SIGMA_DOMAIN_GL2.)                                                  *)
(* ========================================================================= *)

let FIBA_SIGMA_DOMAIN_GL2 = prove
 (`!(k:A ring) sg alpha beta (s0:fiba_gl->bool).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        is_slab_fundamental_domain k alpha beta s0
        ==> is_slab_fundamental_domain k alpha beta
              (IMAGE (sigma_adelic_act k sg) s0)`,
  let x = `x:fiba_gl` and y = `y:fiba_gl` and z = `z:fiba_gl`
  and w = `w:fiba_gl` in
  let sa = `sigma_adelic_act (k:A ring) sg`
  and ta = `sigma_adelic_act (k:A ring) (inverse sg)`
  and slab = `det_norm_slab (k:A ring) alpha beta`
  and gam = `IMAGE (ring_matrix_map (adele_map (k:A ring)))
               (group_carrier(general_linear_group k:(A^2^2)group))`
  and s0 = `s0:fiba_gl->bool` in
  let rm = mk_icomb(mk_icomb(`restrict_measure:(C)measure_space->(C->bool)
                                ->(C)measure_space`,fiba_haar),slab) in
  let act = `\(a:fiba_gl) (b:fiba_gl).
               ring_matrix_mul (adele_ring (k:A ring)) a b` in
  let fst_lemma = MESON[]
   `(!z:C. P z ==> Q z /\ R z) ==> (!z. P z ==> Q z)` in
  let gam_tac =
    USE_THEN "g1" (fun th -> MATCH_MP_TAC(MATCH_MP fst_lemma th)) THEN
    FIRST_ASSUM ACCEPT_TAC
  and slab_tac =
    USE_THEN "s0" (fun th -> MATCH_MP_TAC(MATCH_MP fst_lemma th)) THEN
    FIRST_ASSUM ACCEPT_TAC in
  let img_tac =
    SUBGOAL_THEN (mk_comb(mk_comb(`(IN):fiba_gl->(fiba_gl->bool)->bool`,w),
                          slab)) ASSUME_TAC THENL
     [USE_THEN "ss" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "s0" (MP_TAC o SPEC w) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "a" (MP_TAC o SPEC w) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sl"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "a" (el 0 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `inverse (sg:A->A)`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "a'" (el 0 ths) THEN LABEL_TAC "m'" (el 1 ths)) THEN
  SUBGOAL_THEN
   `!(x:fiba_gl) y.
          x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
          y IN group_carrier(general_linear_group(adele_ring k))
          ==> sigma_adelic_act k (inverse sg)
                (ring_matrix_mul (adele_ring k) x y) =
              ring_matrix_mul (adele_ring k)
                (sigma_adelic_act k (inverse sg) x)
                (sigma_adelic_act k (inverse sg) y) /\
              idele_norm k (ring_matrix_det (adele_ring k)
                (sigma_adelic_act k (inverse sg) x)) =
              idele_norm k (ring_matrix_det (adele_ring k) x)`
  (LABEL_TAC "b") THENL
   [MAP_EVERY X_GEN_TAC [x; y] THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "m'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "a'" (MP_TAC o SPEC x) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  (* the slab, the global points *)
  SUBGOAL_THEN
   `!x. x IN det_norm_slab (k:A ring) alpha beta
        ==> x IN group_carrier(general_linear_group(adele_ring k)) /\
            alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
            idele_norm k (ring_matrix_det (adele_ring k) x) <= beta`
  (LABEL_TAC "s0") THENL
   [REWRITE_TAC[det_norm_slab; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
        idele_norm k (ring_matrix_det (adele_ring k) x) <= beta
        ==> x IN det_norm_slab k alpha beta`
  (LABEL_TAC "s1") THENL
   [REWRITE_TAC[det_norm_slab; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; s0]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "gs"
     (CONJUNCT1(GEN_REWRITE_RULE I [subgroup_of] (el 0 ths))) THEN
    LABEL_TAC "sm" (el 3 ths)) THEN
  USE_THEN "sl" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [is_slab_fundamental_domain] th) in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "ss" (el 2 ths) THEN LABEL_TAC "fd" (el 3 ths)) THEN
  SUBGOAL_THEN
   `!z. z IN IMAGE (ring_matrix_map (adele_map (k:A ring)))
               (group_carrier(general_linear_group k:(A^2^2)group))
        ==> z IN group_carrier(general_linear_group(adele_ring k)) /\
            idele_norm k (ring_matrix_det (adele_ring k) z) = &1`
  (LABEL_TAC "g1") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "gs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC IDELE_NORM_DET_GLOBAL_POINTS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the inverse action maps the slab to itself *)
  SUBGOAL_THEN
   `!x. x IN det_norm_slab (k:A ring) alpha beta
        ==> sigma_adelic_act k (inverse sg) x IN det_norm_slab k alpha beta`
  (LABEL_TAC "ts") THENL
   [X_GEN_TAC x THEN DISCH_TAC THEN
    USE_THEN "s0" (MP_TAC o SPEC x) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "a" (MP_TAC o SPEC x) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "b" (MP_TAC o SPECL [x; x]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the restricted measure is preserved by the inverse action *)
  MP_TAC(ISPECL [`k:A ring`; `inverse (sg:A->A)`]
    FIBA_SIGMA_GL2_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "p0" o CONJUNCT2 o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
         sigma_adelic_act k (inverse sg) x IN det_norm_slab k alpha beta} =
    det_norm_slab k alpha beta`
  (LABEL_TAC "pre") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC x THEN EQ_TAC THENL
     [STRIP_TAC THEN
      USE_THEN "s0" (MP_TAC o SPEC (mk_comb(ta,x))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "b" (MP_TAC o SPECL [x; x]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      STRIP_TAC THEN USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN CONJ_TAC THENL
       [slab_tac; USE_THEN "ts" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [fiba_haar; fiba_haar; ta; slab]
    PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT2(MATCH_MP FIBA_HAAR_GL2 th)]) THEN
  USE_THEN "pre" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC x THEN DISCH_TAC THEN
      USE_THEN "a" (MP_TAC o SPEC x) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "p0" ACCEPT_TAC;
      USE_THEN "sm" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "pf")] THEN
  MP_TAC(ISPECL [fiba_haar; slab] RESTRICT_MEASURE) THEN
  ANTS_TAC THENL
   [USE_THEN "sm" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "rc" o CONJUNCT1)] THEN
  (* the transfer *)
  MP_TAC(ISPECL [gam; act; rm; rm; ta; ta; s0]
    FIBA_FUNDAMENTAL_DOMAIN_TRANSFER) THEN
  USE_THEN "rc" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fd" ACCEPT_TAC;
      USE_THEN "ts" ACCEPT_TAC;
      USE_THEN "pf" ACCEPT_TAC;
      X_GEN_TAC z THEN DISCH_TAC THEN
      MATCH_MP_TAC FIBA_SIGMA_GLOBAL_POINTS THEN ASM_REWRITE_TAC[];
      X_GEN_TAC z THEN DISCH_TAC THEN EXISTS_TAC (mk_comb(sa,z)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FIBA_SIGMA_GLOBAL_POINTS THEN ASM_REWRITE_TAC[];
        USE_THEN "a" (MP_TAC o SPEC z) THEN
        ANTS_TAC THENL [gam_tac; SIMP_TAC[]]];
      MAP_EVERY X_GEN_TAC [z; w] THEN STRIP_TAC THEN
      USE_THEN "a" (fun th -> MP_TAC(SPEC z th) THEN MP_TAC(SPEC w th)) THEN
      ANTS_TAC THENL
       [gam_tac; DISCH_THEN(SUBST1_TAC o SYM o el 3 o CONJUNCTS)] THEN
      ANTS_TAC THENL
       [gam_tac; DISCH_THEN(SUBST1_TAC o SYM o el 3 o CONJUNCTS)] THEN
      AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [z; x] THEN STRIP_TAC THEN
      USE_THEN "g1" (MP_TAC o SPEC z) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "s0" (MP_TAC o SPEC x) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "s1" MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; z; x] IDELE_NORM_DET_RING_MATRIX_MUL) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[REAL_MUL_LID] THEN
        REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
        MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
        USE_THEN "b" (MP_TAC o SPECL [z; x]) THEN
        ANTS_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]]];
    ALL_TAC] THEN
  (* the preimage of s0 is the image of s0; the assembly *)
  SUBGOAL_THEN
   `{x | x IN det_norm_slab (k:A ring) alpha beta /\
         sigma_adelic_act k (inverse sg) x IN s0} =
    IMAGE (sigma_adelic_act k sg) s0`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC x THEN
    EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC (mk_comb(ta,x)) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "a" (MP_TAC o SPEC x) THEN
      ANTS_TAC THENL [slab_tac; SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN w (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      img_tac THEN CONJ_TAC THENL
       [USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[is_slab_fundamental_domain] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC w THEN DISCH_TAC THEN img_tac THEN
  USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Tools for levels: the local component as a group homomorphism, the finite *)
(* adelic group by infinite parts, and a criterion for levels. (The local    *)
(* component as a matrix map is GPSD_LOCAL_AT of                             *)
(* FLT/cbd_gps_domain.ml.) The lemmas are copies, under names of this        *)
(* file, of IN_FINITE_ADELIC_GL_SUBGROUP_FST (FLT/convslabassembly.ml)       *)
(* and of GPSL_LOCAL_AT_HOMOMORPHISM, GPSL_LOCAL_AT_CLAUSES,                 *)
(* GPSL_LEVEL_INTRO (FLT/cbd_gps_levels.ml): files outside the needs         *)
(* lines of this file.                                                       *)
(* ========================================================================= *)

let FIBA_IN_FINSUB_FST = prove
 (`!(k:A ring) (x:((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)).
        x IN finite_adelic_gl_subgroup k <=>
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_matrix_map FST x =
        group_id(general_linear_group(infinite_adele_ring k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM;
              GENERAL_LINEAR_GROUP] THEN
  AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; ring_matrix_1; LAMBDA_BETA] THEN
  MESON_TAC[]);;

let FIBA_LOCAL_AT_HOMOMORPHISM = prove
 (`!(k:A ring) p.
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> group_homomorphism
             (general_linear_group(adele_ring k),
              general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
             (local_at k p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `local_at (k:A ring) p =
    (ring_matrix_map (\a:fiba_fa. a p):fiba_fa^2^2->fiba_lf^2^2) o
    (ring_matrix_map SND:fiba_ad^2^2->fiba_fa^2^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; GPSD_LOCAL_AT]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `general_linear_group(finite_adele_ring(ring_of_integers (k:A ring)))
    :(fiba_fa^2^2)group` THEN
  CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THENL
   [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
    MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]]);;

let FIBA_LOCAL_AT_CLAUSES = prove
 (`!(k:A ring) p.
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> (!x. x IN group_carrier(general_linear_group(adele_ring k))
                 ==> local_at k p x IN
                     group_carrier(general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) p)))) /\
            local_at k p (group_id(general_linear_group(adele_ring k))) =
            group_id(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
            (!x. x IN group_carrier(general_linear_group(adele_ring k))
                 ==> local_at k p
                      (group_inv (general_linear_group(adele_ring k)) x) =
                     group_inv (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) p)))
                      (local_at k p x)) /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN group_carrier(general_linear_group(adele_ring k))
                   ==> local_at k p
                        (group_mul (general_linear_group(adele_ring k)) x y) =
                       group_mul (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p)))
                        (local_at k p x) (local_at k p y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP FIBA_LOCAL_AT_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let FIBA_LEVEL_INTRO = prove
 (`!(k:A ring) s (lev:fiba_ad^2^2->bool) (Up:(A->bool)->fiba_lf^2^2->bool).
        FINITE s /\
        (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\
                        ~(p = {ring_0 k})) /\
        lev subgroup_of general_linear_group(adele_ring k) /\
        open_in (subtopology
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  (finite_adelic_gl_subgroup k)) lev /\
        (!x. x IN lev <=>
             x IN finite_adelic_gl_subgroup k /\
             x IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
             !p. p IN s ==> local_at k p x IN Up p)
        ==> cbd_level k s lev`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_level] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[is_integral_level; GSYM ring_matrix_map] THEN
    X_GEN_TAC `x:fiba_ad^2^2` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FIBA_IN_FINSUB_FST; adelic_level_zero;
                IN_ELIM_THM; GSYM ring_matrix_map] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:fiba_ad^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(fiba_ad^2^2)group`;
      `lev:fiba_ad^2^2->bool`] IN_SUBGROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `p:A->bool` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[FIBA_LOCAL_AT_CLAUSES];
    EXISTS_TAC `Up:(A->bool)->fiba_lf^2^2->bool` THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ========================================================================= *)
(* The level clause of FIB_CONJUGATE: the preimage of a level under the      *)
(* action of an element sg of the Galois group is a level for the set of the *)
(* primes P with IMAGE sg P in the bad set. The action moves the component   *)
(* at P to the component at IMAGE sg P (ADELE_GALOIS_COMPONENTS), keeps the  *)
(* finite adelic group and the integral elements (ADELIC_LEVEL_ZERO_CARRIER_ *)
(* ENTRIES, FINITE_ADELE_TRANSPORT_INTEGRAL), and is continuous.             *)
(* ========================================================================= *)

let FIBA_PRIME_IMAGE = prove
 (`!(k:A ring) sg P.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> prime_ideal (ring_of_integers k) (IMAGE sg P) /\
            ~(IMAGE sg P = {ring_0 k}) /\
            IMAGE (inverse sg) (IMAGE sg P) = P /\
            IMAGE sg (IMAGE (inverse sg) P) = P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `sg:A->A`; `P:A->bool`] GALOIS_ADIC_COMPLETION_HOM_ISO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  SUBGOAL_THEN `inverse (sg:A->A) o sg = I /\ sg o inverse sg = I`
   (fun th -> REWRITE_TAC[th; IMAGE_I]) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM]);;

let FIBA_LOCAL_AT_SIGMA = prove
 (`!(k:A ring) sg p (x:fiba_gl).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> local_at k (IMAGE sg p) (sigma_adelic_act k sg x) =
            ring_matrix_map
              (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers k) sg p (IMAGE sg p))
              (local_at k p x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:fiba_ad.
        SND(adele_transport (k:A ring,k) sg a) (IMAGE sg p) =
        adic_completion_field_hom
          (ring_of_integers k,ring_of_integers k) sg p (IMAGE sg p)
          (SND a p)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `sg:A->A`; `a:fiba_ad`] ADELE_GALOIS_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`p:A->bool`; `IMAGE (sg:A->A) p`] o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[local_at; sigma_adelic_act; ring_matrix_map] THEN
  ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

let FIBA_SIGMA_FINSUB_IMP = prove
 (`!(k:A ring) sg (x:fiba_gl).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        x IN finite_adelic_gl_subgroup k
        ==> sigma_adelic_act k sg x IN finite_adelic_gl_subgroup k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FIBA_IN_FINSUB_FST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:fiba_gl` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (sigma_adelic_act (k:A ring) sg x):fiba_ig =
    ring_matrix_map (infinite_adele_transport (k,k) sg)
      (ring_matrix_map FST x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[sigma_adelic_act; ring_matrix_map; adele_transport] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; FST];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ARCH_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_automorphism; group_isomorphism; group_isomorphisms;
              group_homomorphism] THEN
  STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let FIBA_SIGMA_LEVEL_ZERO_IMP = prove
 (`!(k:A ring) sg (x:fiba_gl).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        x IN adelic_level_zero k (ring_carrier(ring_of_integers k))
        ==> sigma_adelic_act k sg x IN
            adelic_level_zero k (ring_carrier(ring_of_integers k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[ADELIC_LEVEL_ZERO_CARRIER_ENTRIES; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int")) THEN
  SUBGOAL_THEN
   `ring_isomorphism (ring_of_integers (k:A ring),ring_of_integers k)
      (sg:A->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ring_automorphism] THEN
    MATCH_MP_TAC GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:fiba_gl` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_GL2_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_automorphism; group_isomorphism; group_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:fiba_gl->fiba_gl` (MP_TAC o CONJUNCT1)) THEN
  DISCH_THEN(MP_TAC o SPEC `x:fiba_gl` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  USE_THEN "int" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[sigma_adelic_act; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2;
               adele_transport] THEN
  CONJ_TAC THEN MATCH_MP_TAC FINITE_ADELE_TRANSPORT_INTEGRAL THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]);;

let FIBA_CONJUGATE_LEVEL = prove
 (`!(k:A ring) sg s (U:fiba_gl->bool).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        cbd_level k s U
        ==> cbd_level k
              {P | prime_ideal (ring_of_integers k) P /\ IMAGE sg P IN s}
              {gx | gx IN group_carrier(general_linear_group(adele_ring k)) /\
                    sigma_adelic_act k sg gx IN U}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    ASSUME_TAC(el 3 ths) THEN
    LABEL_TAC "li" (el 5 ths) THEN LABEL_TAC "ri" (el 6 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "a" o CONJUNCT1) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] th) in
    let iff_lemma = MESON[]
     `(!y:fiba_gl. P y <=> Q y)
      ==> (!y. P y ==> Q y) /\ (!y. Q y ==> P y)` in
    LABEL_TAC "sub" (el 0 ths) THEN LABEL_TAC "op" (el 2 ths) THEN
    LABEL_TAC "fin" (el 3 ths) THEN LABEL_TAC "pr" (el 4 ths) THEN
    X_CHOOSE_THEN `Up:(A->bool)->fiba_lf^2^2->bool`
     (fun uth ->
        let um = MATCH_MP iff_lemma
                  (REWRITE_RULE[EXTENSION; IN_ELIM_THM] uth) in
        LABEL_TAC "um1" (CONJUNCT1 um) THEN LABEL_TAC "um2" (CONJUNCT2 um))
     (el 6 ths)) THEN
  SUBGOAL_THEN
   `!x:fiba_gl.
        x IN group_carrier(general_linear_group(adele_ring (k:A ring)))
        ==> (sigma_adelic_act k sg x IN finite_adelic_gl_subgroup k <=>
             x IN finite_adelic_gl_subgroup k)`
  (LABEL_TAC "ffin") THENL
   [X_GEN_TAC `x:fiba_gl` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [USE_THEN "a" (MP_TAC o SPEC `x:fiba_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o el 2 o CONJUNCTS) THEN
      MATCH_MP_TAC FIBA_SIGMA_FINSUB_IMP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FIBA_SIGMA_FINSUB_IMP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:fiba_gl.
        x IN group_carrier(general_linear_group(adele_ring (k:A ring)))
        ==> (sigma_adelic_act k sg x IN
             adelic_level_zero k (ring_carrier(ring_of_integers k)) <=>
             x IN adelic_level_zero k (ring_carrier(ring_of_integers k)))`
  (LABEL_TAC "flev") THENL
   [X_GEN_TAC `x:fiba_gl` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [USE_THEN "a" (MP_TAC o SPEC `x:fiba_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o el 2 o CONJUNCTS) THEN
      MATCH_MP_TAC FIBA_SIGMA_LEVEL_ZERO_IMP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FIBA_SIGMA_LEVEL_ZERO_IMP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ IMAGE (sg:A->A) p IN s
        ==> ~(p = {ring_0 k})`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `IMAGE (sg:A->A) {ring_0 (k:A ring)}`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_CLAUSES] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FIBA_LEVEL_INTRO THEN
  EXISTS_TAC
   `\p:A->bool.
      {m:fiba_lf^2^2 |
       ring_matrix_map
         (adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers k) sg p
            (IMAGE sg p)) m IN
       (Up:(A->bool)->fiba_lf^2^2->bool) (IMAGE sg p)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (IMAGE (inverse (sg:A->A))) (s:(A->bool)->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fin" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `P:A->bool` THEN
    STRIP_TAC THEN EXISTS_TAC `IMAGE (sg:A->A) P` THEN
    ASM_REWRITE_TAC[GSYM IMAGE_o] THEN
    SUBGOAL_THEN `inverse (sg:A->A) o sg = I`
     (fun th -> REWRITE_TAC[th; IMAGE_I]) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM];
    X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN EXISTS_TAC fiba_gla THEN
    CONJ_TAC THENL [REWRITE_TAC[ETA_AX]; USE_THEN "sub" ACCEPT_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_GL2_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[group_automorphism; group_isomorphism; group_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:fiba_gl->fiba_gl` (ACCEPT_TAC o CONJUNCT1));
    USE_THEN "op" MP_TAC THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:fiba_gl->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ut"))) THEN
    EXISTS_TAC
     `{x:fiba_gl |
       x IN topspace(general_linear_topology (adele_ring (k:A ring))
                       (adele_topology k)) /\
       sigma_adelic_act k sg x IN t}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC fiba_gltop THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_SIGMA_ADELIC_ACT THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:fiba_gl` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      ASM_CASES_TAC
       `(x:fiba_gl) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
      ASM_REWRITE_TAC[] THEN
      TRY(USE_THEN "ut" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])) THEN
      REWRITE_TAC[IN_INTER] THEN AP_TERM_TAC THEN
      USE_THEN "ffin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `x:fiba_gl` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `(x:fiba_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    THENL [ALL_TAC; ASM_REWRITE_TAC[FIBA_IN_FINSUB_FST]] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "um1" (MP_TAC o SPEC `sigma_adelic_act (k:A ring) sg x`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h"))) THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "ffin" (MP_TAC o SPEC `x:fiba_gl`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC];
        USE_THEN "flev" (MP_TAC o SPEC `x:fiba_gl`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      USE_THEN "h" (MP_TAC o SPEC `IMAGE (sg:A->A) p`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `p:A->bool`; `x:fiba_gl`]
        FIBA_LOCAL_AT_SIGMA) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "nz" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h"))) THEN
      USE_THEN "um2" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "ffin" (MP_TAC o SPEC `x:fiba_gl`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        USE_THEN "flev" (MP_TAC o SPEC `x:fiba_gl`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      USE_THEN "pr" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `inverse (sg:A->A)`; `q:A->bool`]
        FIBA_PRIME_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))] THEN
      SUBGOAL_THEN
       `IMAGE (sg:A->A) (IMAGE (inverse sg) (q:A->bool)) = q`
      ASSUME_TAC THENL
       [REWRITE_TAC[GSYM IMAGE_o] THEN
        SUBGOAL_THEN `(sg:A->A) o inverse sg = I`
         (fun th -> REWRITE_TAC[th; IMAGE_I]) THEN
        ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM];
        ALL_TAC] THEN
      USE_THEN "h" (MP_TAC o SPEC `IMAGE (inverse (sg:A->A)) q`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `IMAGE (inverse (sg:A->A)) q`;
                     `x:fiba_gl`] FIBA_LOCAL_AT_SIGMA) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* The transport of a function v on GL2 of the adeles by an element sg of    *)
(* the Galois group is the function that is v o (sigma_adelic_act k sg) on   *)
(* GL2 and 0 elsewhere. It keeps the invariance under the global points and  *)
(* takes the central character xc to xc o (transport by sg); it keeps        *)
(* continuity; and square integrability on a slab domain s0 comes from that  *)
(* of v on the image of s0. (After STFTM_CUT_LSXI, _CUT_CONTINUOUS,          *)
(* _SIGMA_RESTRICT_PUSHFORWARD, _CUT_L2.)                                    *)
(* ========================================================================= *)

let FIBA_CUT_LSXI = prove
 (`!(k:A ring) sg xc (v:fiba_gl->complex).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v
        ==> is_ls_xi_function k {z | ring_unit (adele_ring k) z}
              (\u. xc(adele_transport (k,k) sg u))
              (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                   then v(sigma_adelic_act k sg x) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "a" (el 0 ths) THEN LABEL_TAC "m" (el 1 ths) THEN
    LABEL_TAC "z" (el 2 ths)) THEN
  REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "cen")) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:A^2^2`; `gx:fiba_gl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GPSD_GLOBAL_POINTS_IN_GL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_map (adele_map k) (q:A^2^2)) (gx:fiba_gl) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "m" (MP_TAC o SPECL
     [`ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)`;
      `gx:fiba_gl`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `sg:A->A`;
                   `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)`]
      FIBA_SIGMA_GLOBAL_POINTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `q':A^2^2`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "a" (MP_TAC o SPEC `gx:fiba_gl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`z:fiba_ad`; `gx:fiba_gl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ring_matrix_scalar (adele_ring (k:A ring)) (z:fiba_ad):fiba_gl) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_scalar (adele_ring k) (z:fiba_ad)) (gx:fiba_gl) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "m" (MP_TAC o SPECL
     [`ring_matrix_scalar (adele_ring (k:A ring)) (z:fiba_ad):fiba_gl`;
      `gx:fiba_gl`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "z" (MP_TAC o SPEC `z:fiba_ad`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    USE_THEN "a" (MP_TAC o SPEC `gx:fiba_gl`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    USE_THEN "cen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let FIBA_CUT_CONTINUOUS = prove
 (`!(k:A ring) sg (v:fiba_gl->complex).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
             (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                  then v(sigma_adelic_act k sg x) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `(v:fiba_gl->complex) o sigma_adelic_act (k:A ring) sg` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC fiba_gltop THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_SIGMA_ADELIC_ACT THEN
    ASM_REWRITE_TAC[]]);;

let FIBA_SIGMA_RESTRICT_PUSHFORWARD = prove
 (`!(k:A ring) sg alpha beta (s0:fiba_gl->bool).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        is_slab_fundamental_domain k alpha beta s0
        ==> pushforward_measure (sigma_adelic_act k sg)
              (IMAGE (sigma_adelic_act k sg) s0)
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) =
            restrict_measure
              (@m. haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k)
                                              (adele_topology k)) m)
              (IMAGE (sigma_adelic_act k sg) s0) /\
            measure_carrier
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) = s0 /\
            (!x. x IN s0
                 ==> x IN group_carrier(general_linear_group(adele_ring k)))`,
  let x = `x:fiba_gl` and w = `w:fiba_gl`
  and s0 = `s0:fiba_gl->bool`
  and sa = `sigma_adelic_act (k:A ring) sg`
  and img = `IMAGE (sigma_adelic_act (k:A ring) sg) (s0:fiba_gl->bool)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sl"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "a" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_GL2_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "p0" o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; s0; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "c0" (el 1 ths) THEN
      LABEL_TAC "g0" (GEN_REWRITE_RULE I [SUBSET] (el 2 ths)))] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `alpha:real`; `beta:real`; s0]
    FIBA_SIGMA_DOMAIN_GL2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "sl" ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; img; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "m1" o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `{x:fiba_gl | x IN group_carrier(general_linear_group(adele_ring k)) /\
                 sigma_adelic_act (k:A ring) sg x IN
                 IMAGE (sigma_adelic_act k sg) s0} = s0`
  (LABEL_TAC "pre") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC x THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN w (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      USE_THEN "g0" (MP_TAC o SPEC w) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      USE_THEN "a" (fun th -> MP_TAC(SPEC x th) THEN MP_TAC(SPEC w th)) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS)] THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(MP_TAC o el 2 o CONJUNCTS)] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "g0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC x THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [fiba_haar; fiba_haar; sa; img]
    PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT2(MATCH_MP FIBA_HAAR_GL2 th)]) THEN
  USE_THEN "pre" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC x THEN DISCH_TAC THEN
      USE_THEN "a" (MP_TAC o SPEC x) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "p0" ACCEPT_TAC;
      USE_THEN "m1" ACCEPT_TAC];
    DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "c0" ACCEPT_TAC;
    USE_THEN "g0" ACCEPT_TAC]);;

let FIBA_CUT_L2 = prove
 (`!(k:A ring) sg alpha beta (s0:fiba_gl->bool) (v:fiba_gl->complex).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        is_slab_fundamental_domain k alpha beta s0 /\
        v IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                (IMAGE (sigma_adelic_act k sg) s0)) (&2)
        ==> (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                 then v(sigma_adelic_act k sg x) else Cx(&0)) IN
            measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2)`,
  let s0 = `s0:fiba_gl->bool`
  and sa = `sigma_adelic_act (k:A ring) sg`
  and img = `IMAGE (sigma_adelic_act (k:A ring) sg) (s0:fiba_gl->bool)` in
  let m0 = mk_icomb(mk_icomb(`restrict_measure:(C)measure_space->(C->bool)
                                ->(C)measure_space`,fiba_haar),s0) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "sl" (el 2 ths) THEN MP_TAC(el 3 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `alpha:real`; `beta:real`; s0]
    FIBA_SIGMA_RESTRICT_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "sl" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "pf" (el 0 ths) THEN LABEL_TAC "c0" (el 1 ths) THEN
    LABEL_TAC "g0" (el 2 ths)) THEN
  USE_THEN "pf" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [sa; img; m0; `&2`; `v:fiba_gl->complex`]
    FIBA_MEASURE_LP_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC MEASURE_LP_EQ_ON THEN
  EXISTS_TAC `(v:fiba_gl->complex) o sigma_adelic_act (k:A ring) sg` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "c0" (fun th -> REWRITE_TAC[th; o_THM]) THEN
  X_GEN_TAC `x:fiba_gl` THEN DISCH_TAC THEN
  USE_THEN "g0" (MP_TAC o SPEC `x:fiba_gl`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

(* ========================================================================= *)
(* The constant term. The integral over the adelic box of a continuous       *)
(* function on the adeles that is invariant under the translations by the    *)
(* field does not change when the function is composed with the transport    *)
(* by an element of the Galois group: the transport preserves the Haar       *)
(* measure, the preimage of the box is a fundamental domain for the field    *)
(* again (FIBA_FUNDAMENTAL_DOMAIN_TRANSFER), and two fundamental domains     *)
(* give the same integral (FUNDAMENTAL_DOMAIN_INTEGRAL_INVARIANT_EQ).        *)
(* ========================================================================= *)

let FIBA_ADELE_BOX_TRANSPORT_INTEGRAL = prove
 (`!(k:A ring) sg hm wb (ft:fiba_ad->complex).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) ft /\
        (!b x. b IN ring_carrier k /\ x IN ring_carrier(adele_ring k)
               ==> ft(ring_add (adele_ring k) (adele_map k b) x) = ft x)
        ==> measure_integral (restrict_measure hm (adelic_box k wb))
              (\x. ft(adele_transport (k,k) sg x)) =
            measure_integral (restrict_measure hm (adelic_box k wb)) ft`,
  let gam = `IMAGE (adele_map (k:A ring)) (ring_carrier k)`
  and tr = `adele_transport (k:A ring,k) sg`
  and box = `adelic_box (k:A ring) wb`
  and hm = `hm:(fiba_ad)measure_space`
  and tt = `{x:fiba_ad | x IN ring_carrier(adele_ring (k:A ring)) /\
                         adele_transport (k,k) sg x IN adelic_box k wb}` in
  let carrier_tac =
    USE_THEN "hom" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths] THEN
    LABEL_TAC "per" (el 5 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "hs" (el 3 ths) THEN LABEL_TAC "hi" (el 4 ths) THEN
    LABEL_TAC "ri" (el 6 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_TRANSPORT_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "hom" (el 0 ths) THEN LABEL_TAC "cont" (el 2 ths) THEN
    LABEL_TAC "tl" (el 4 ths) THEN LABEL_TAC "tm" (el 6 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; hm] FIBA_SIGMA_ADELE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN(LABEL_TAC "pt") THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [haar_measure] th) in
    let lth = REWRITE_RULE[left_invariant_measure; RING_ADDITIVE_GROUP]
               (el 4 ths) in
    LABEL_TAC "rad" (el 3 ths) THEN ASSUME_TAC(CONJUNCT1 lth) THEN
    LABEL_TAC "lt" (CONJUNCT2 lth)) THEN
  SUBGOAL_THEN `ring_homomorphism (k,adele_ring k) (adele_map (k:A ring))`
  (LABEL_TAC "am") THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier (k:A ring)
        ==> adele_map k b IN ring_carrier(adele_ring k)`
  (LABEL_TAC "amc") THENL
   [USE_THEN "am" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN IMAGE (adele_map (k:A ring)) (ring_carrier k)
        ==> z IN ring_carrier(adele_ring k)`
  (LABEL_TAC "gc") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN USE_THEN "amc" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier (k:A ring)
        ==> (sg:A->A) b IN ring_carrier k /\
            inverse sg b IN ring_carrier k`
  (LABEL_TAC "sc") THENL
   [USE_THEN "hs" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [ring_homomorphism]) THEN
    USE_THEN "hi" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (adele_map (k:A ring)) (ring_carrier k) subgroup_of
    ring_additive_group(adele_ring k)`
  (LABEL_TAC "sub") THENL
   [REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; FORALL_IN_IMAGE;
                IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "am" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]);
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 k:A` THEN
      REWRITE_TAC[RING_0] THEN
      USE_THEN "am" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_neg k a:A` THEN ASM_SIMP_TAC[RING_NEG] THEN
      USE_THEN "am" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]);
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_add k a b:A` THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      USE_THEN "am" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `COUNTABLE (IMAGE (adele_map (k:A ring)) (ring_carrier k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COUNTABLE_IMAGE THEN
    MATCH_MP_TAC NUMBER_FIELD_CARRIER_COUNTABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the box is a fundamental domain, and so is its preimage *)
  SUBGOAL_THEN
   `fundamental_domain (IMAGE (adele_map (k:A ring)) (ring_carrier k))
      (ring_add (adele_ring k)) hm (adelic_box k wb)`
  (LABEL_TAC "fd") THENL
   [MATCH_MP_TAC ADELIC_BOX_FUNDAMENTAL_DOMAIN THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rad" (ACCEPT_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [gam; `ring_add (adele_ring (k:A ring))`; hm; hm; tr; tr; box]
    FIBA_FUNDAMENTAL_DOMAIN_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [carrier_tac;
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      USE_THEN "tm" (fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN X_GEN_TAC `b:A` THEN
      DISCH_TAC THEN EXISTS_TAC `inverse (sg:A->A) b` THEN
      USE_THEN "sc" (MP_TAC o SPEC `b:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "tm" (fun th -> ASM_SIMP_TAC[th]);
      MAP_EVERY X_GEN_TAC [`z:fiba_ad`; `w:fiba_ad`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(MESON[]
       `!(t:fiba_ad->fiba_ad) t' z w.
            t'(t z) = z /\ t'(t w) = w /\ t z = t w ==> z = w`) THEN
      MAP_EVERY EXISTS_TAC
       [tr; `adele_transport (k:A ring,k) (inverse sg)`] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "tl" MATCH_MP_TAC THEN USE_THEN "gc" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "tl" MATCH_MP_TAC THEN USE_THEN "gc" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`z:fiba_ad`; `x:fiba_ad`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(z:fiba_ad) IN ring_carrier(adele_ring (k:A ring))`
      ASSUME_TAC THENL
       [USE_THEN "gc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      USE_THEN "hom" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th])];
    DISCH_THEN(LABEL_TAC "fdt")] THEN
  (* the two fundamental domains give the same integral *)
  MP_TAC(ISPECL
   [`subgroup_generated (ring_additive_group(adele_ring (k:A ring)))
       (IMAGE (adele_map k) (ring_carrier k))`;
    `ring_add (adele_ring (k:A ring))`; hm; box; tt;
    `\x:fiba_ad. (ft:fiba_ad->complex)(adele_transport (k:A ring,k) sg x)`]
   FUNDAMENTAL_DOMAIN_INTEGRAL_INVARIANT_EQ) THEN
  USE_THEN "sub" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[group_action] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "gc" (fun gc ->
        ASM_SIMP_TAC[RING_ADD; RING_ADD_LZERO; GSYM RING_ADD_ASSOC; gc]);
      X_GEN_TAC `z:fiba_ad` THEN DISCH_TAC THEN
      USE_THEN "lt" MATCH_MP_TAC THEN USE_THEN "gc" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN
      CONJ_TAC THENL [USE_THEN "rad" ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(\x:fiba_ad.
            (ft:fiba_ad->complex)(adele_transport (k:A ring,k) sg x)) =
        ft o adele_transport (k,k) sg`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`z:fiba_ad`; `x:fiba_ad`] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
       ASSUME_TAC) THEN
      SUBGOAL_THEN
       `adele_map (k:A ring) b IN ring_carrier(adele_ring k) /\
        (sg:A->A) b IN ring_carrier k /\
        adele_transport (k,k) sg (x:fiba_ad) IN ring_carrier(adele_ring k)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "amc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "sc" (MP_TAC o SPEC `b:A`) THEN ASM_SIMP_TAC[];
          carrier_tac THEN DISCH_THEN MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      USE_THEN "hom" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
      USE_THEN "tm" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "per" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  (* the change of variable on the preimage of the box *)
  MP_TAC(ISPECL [hm; hm; tr; box] PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [carrier_tac;
      USE_THEN "fd" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [fundamental_domain])];
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [SYM th])] THEN
  MP_TAC(ISPECL
   [tr; box;
    `restrict_measure (hm:(fiba_ad)measure_space)
       {x:fiba_ad | x IN ring_carrier(adele_ring (k:A ring)) /\
                    adele_transport (k,k) sg x IN adelic_box k wb}`;
    `ft:fiba_ad->complex`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [hm; tt] RESTRICT_MEASURE) THEN
    ANTS_TAC THENL
     [USE_THEN "fdt" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [fundamental_domain]);
      DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* The constant term clause: the transport of a continuous function that is  *)
(* invariant under the global points on the left and has constant terms 0    *)
(* (for the box measure of a Haar measure hm and an integral basis wb) has   *)
(* constant terms 0. The constant term of the transport at gx is the box     *)
(* integral of x |-> v(n(tr x) * sg gx), n(y) the upper unipotent matrix.    *)
(* ------------------------------------------------------------------------- *)

let FIBA_BOX_SCALE_INTEGRAL = prove
 (`!(k:A ring) hm wb (f:fiba_ad->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb
        ==> measure_integral
              (measure_scale (inv(measure_value hm (adelic_box k wb)))
                             (restrict_measure hm (adelic_box k wb))) f =
            Cx(inv(measure_value hm (adelic_box k wb))) *
            measure_integral (restrict_measure hm (adelic_box k wb)) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:(fiba_ad)measure_space`; `wb:num->A`;
    `measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
       (restrict_measure (hm:(fiba_ad)measure_space) (adelic_box k wb))`;
    `f:fiba_ad->complex`] THWH_ADELIC_BOX_MEASURE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let FIBA_CUT_CUSPIDAL = prove
 (`!(k:A ring) sg hm wb (v:fiba_gl->complex).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        (!(q:A^2^2) gx.
            q IN group_carrier(general_linear_group k) /\
            gx IN group_carrier(general_linear_group(adele_ring k))
            ==> v(ring_matrix_mul (adele_ring k)
                    (ring_matrix_map (adele_map k) q) gx) = v gx) /\
        (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
              ==> constant_term (general_linear_group(adele_ring k))
                    (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                   (restrict_measure hm (adelic_box k wb)))
                    (\x. ring_mat2 (ring_1(adele_ring k)) x
                                   (ring_0(adele_ring k))
                                   (ring_1(adele_ring k)))
                    v gx = Cx(&0))
        ==> !gx. gx IN group_carrier(general_linear_group(adele_ring k))
                 ==> constant_term (general_linear_group(adele_ring k))
                       (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                      (restrict_measure hm (adelic_box k wb)))
                       (\x. ring_mat2 (ring_1(adele_ring k)) x
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k)))
                       (\x. if x IN group_carrier
                                      (general_linear_group(adele_ring k))
                            then v(sigma_adelic_act k sg x) else Cx(&0))
                       gx = Cx(&0)`,
  let nx = `ring_mat2 (ring_1(adele_ring (k:A ring))) (x:fiba_ad)
              (ring_0(adele_ring k)) (ring_1(adele_ring k)):fiba_gl` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths] THEN
    LABEL_TAC "inv" (el 5 ths) THEN LABEL_TAC "ct" (el 6 ths)) THEN
  X_GEN_TAC `gx:fiba_gl` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "a" (el 0 ths) THEN LABEL_TAC "m" (el 1 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_TRANSPORT_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "hom" (el 0 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `ring_homomorphism (k,adele_ring k) (adele_map (k:A ring))`
  (LABEL_TAC "am") THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "a" (MP_TAC o SPEC `gx:fiba_gl`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  USE_THEN "ct" (MP_TAC o SPEC `sigma_adelic_act (k:A ring) sg gx`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[constant_term] THEN
  ASM_SIMP_TAC[FIBA_BOX_SCALE_INTEGRAL] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sg:A->A`; `hm:(fiba_ad)measure_space`; `wb:num->A`;
    `\y:fiba_ad.
       (v:fiba_gl->complex)
       (group_mul (general_linear_group(adele_ring (k:A ring)))
          (ring_mat2 (ring_1(adele_ring k)) y (ring_0(adele_ring k))
                     (ring_1(adele_ring k)))
          (sigma_adelic_act k sg gx))`]
   FIBA_ADELE_BOX_TRANSPORT_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GL2_UNIPOTENT_MUL_COMPOSE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b:A`; `x:fiba_ad`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `adele_map (k:A ring) b IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
     [USE_THEN "am" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GENERAL_LINEAR_GROUP_UNIPOTENT_MUL] THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1(adele_ring (k:A ring))) (adele_map k b)
        (ring_0(adele_ring k)) (ring_1(adele_ring k)):fiba_gl IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_mat2 (ring_1(adele_ring (k:A ring))) (x:fiba_ad)
        (ring_0(adele_ring k)) (ring_1(adele_ring k)):fiba_gl IN
      group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1(adele_ring (k:A ring))) (adele_map k b)
        (ring_0(adele_ring k)) (ring_1(adele_ring k)):fiba_gl =
      ring_matrix_map (adele_map k)
        (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
      USE_THEN "am" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                    MATCH_MP RING_HOMOMORPHISM_1 th]);
      ALL_TAC] THEN
    USE_THEN "inv" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> (f1:Z->complex) x = f2 x)
    ==> measure_integral m f1 = measure_integral m f2`) THEN
  SUBGOAL_THEN
   `adelic_box (k:A ring) wb IN measure_sets (hm:(fiba_ad)measure_space)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [haar_measure]) THEN
    DISCH_THEN(MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `x:fiba_ad` THEN
  REWRITE_TAC[adelic_box; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):fiba_gl->(fiba_gl->bool)->bool`,nx),
     `group_carrier(general_linear_group(adele_ring (k:A ring)))
      :fiba_gl->bool`))
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN AP_TERM_TAC THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  USE_THEN "m" (MP_TAC o SPECL [nx; `gx:fiba_gl`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[sigma_adelic_act; RING_MATRIX_MAP_MAT2] THEN
  USE_THEN "hom" (fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                MATCH_MP RING_HOMOMORPHISM_1 th]));;

(* ========================================================================= *)
(* An automorphism f of a group carries a coset system of the double coset   *)
(* u d u to one of the double coset (f u) (f d) (f u). (The case IMAGE f u = *)
(* u is HECKE_COSET_SYSTEM_AUTOMORPHISM_IMAGE, whose proof this one          *)
(* follows.)                                                                 *)
(* ========================================================================= *)

let HECKE_COSET_SYSTEM_AUTOMORPHISM = prove
 (`!(G:A group) u d (s:K->bool) reps f.
        group_automorphism G f /\ u subgroup_of G /\
        d IN group_carrier G /\ hecke_coset_system G u d s reps
        ==> hecke_coset_system G (IMAGE f u) (f d) s (\i. f(reps i))`,
  let carrier_tac =
    CONJ_TAC THEN USE_THEN "uc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_automorphism; group_isomorphism; group_isomorphisms;
              group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f':A->A` (fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "fc" (el 0 ths) THEN LABEL_TAC "fid" (el 1 ths) THEN
      LABEL_TAC "finv" (el 2 ths) THEN
      LABEL_TAC "fmul" (el 3 ths) THEN LABEL_TAC "ff" (el 8 ths)))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(LABEL_TAC "uc" o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN `(f:A->A) d IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->A) u subgroup_of G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->A) u SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN u ==> (f:A->A) x IN IMAGE f u`
  (LABEL_TAC "fu") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G /\ (f:A->A) z IN IMAGE f u ==> z IN u`
  (LABEL_TAC "fi") THENL
   [GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    SUBGOAL_THEN `z:A = c` (fun th -> ASM_REWRITE_TAC[th]) THEN
    USE_THEN "ff" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "ff" MATCH_MP_TAC THEN
    USE_THEN "uc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN group_carrier G /\ y IN group_carrier G
            ==> (left_coset G (f x) (IMAGE f u) =
                 left_coset G (f y) (IMAGE f u) <=>
                 left_coset G x u = left_coset G y u)`
  (LABEL_TAC "ct") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) x IN group_carrier G /\ f y IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G ((f:A->A) x)) (f y) =
      f(group_mul G (group_inv G x) y)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [USE_THEN "fi" MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "fu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `u:A->bool`; `d:A`]
    IN_GROUP_SETMUL_RIGHT_COSET) THEN
  MP_TAC(ISPECL [`G:A group`; `IMAGE (f:A->A) u`; `IMAGE (f:A->A) u`;
                 `(f:A->A) d`]
    IN_GROUP_SETMUL_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    REWRITE_TAC[hecke_coset_system; th1; th2])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a")
   (CONJUNCTS_THEN2 (LABEL_TAC "b") (LABEL_TAC "c"))) THEN
  SUBGOAL_THEN `!i:K. i IN s ==> (reps i:A) IN group_carrier G`
  (LABEL_TAC "rc") THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL [carrier_tac; ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`(f:A->A) a`; `(f:A->A) b`] THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL [carrier_tac; ASM_SIMP_TAC[GROUP_MUL]];
    X_GEN_TAC `y:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `b':A`
     (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL [carrier_tac; ALL_TAC] THEN
    USE_THEN "b" (MP_TAC o SPEC `group_mul G a (group_mul G d b):A`) THEN
    ANTS_TAC THENL
     [MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:K` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((f:A->A) a) (group_mul G (f d) (f b)) =
      f(group_mul G a (group_mul G d b))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "ct" (MP_TAC o SPECL
     [`group_mul G a (group_mul G d b):A`; `(reps:K->A) i`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL];
        USE_THEN "rc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    USE_THEN "ct" (MP_TAC o SPECL [`(reps:K->A) i`; `(reps:K->A) j`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN USE_THEN "rc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_TAC THEN USE_THEN "c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The Hecke clause of FIB_CONJUGATE. For a nonzero prime P with Q = IMAGE   *)
(* sg P outside the bad set of the level U: a coset system of U gen(Q) U     *)
(* on which v has the eigenvalue aq goes, under the action of the inverse    *)
(* of sg, to a coset system of U' gen(P) U' (U' the preimage of U under sg)  *)
(* on which the transport of v has the eigenvalue aq: the action of sg maps  *)
(* gen(P) to gen(Q) times the embedding of an integral invertible matrix at  *)
(* Q (FLT/twistedcutshift.ml), which lies in U                               *)
(* (GPSD_EMBED_INTEGRAL_IN_LEVEL). (After STF_SIGMA_HECKE.)                  *)
(* ========================================================================= *)

let FIBA_HECKE_CLAUSE = prove
 (`!(k:A ring) sg s (U:fiba_gl->bool) P (v:fiba_gl->complex) (aq:complex).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        cbd_level k s U /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(IMAGE sg P IN s) /\
        (?reps. hecke_coset_system (general_linear_group(adele_ring k)) U
                  (hecke_generator k (IMAGE sg P))
                  (0..ideal_norm (ring_of_integers k) (IMAGE sg P)) reps /\
                !gx. gx IN group_carrier(general_linear_group(adele_ring k))
                     ==> vsum (0..ideal_norm (ring_of_integers k)
                                   (IMAGE sg P))
                              (\i. v(ring_matrix_mul (adele_ring k) gx
                                       (reps i))) =
                         aq * v gx)
        ==> ?reps. hecke_coset_system (general_linear_group(adele_ring k))
                     {gx | gx IN group_carrier
                                   (general_linear_group(adele_ring k)) /\
                           sigma_adelic_act k sg gx IN U}
                     (hecke_generator k P)
                     (0..ideal_norm (ring_of_integers k) P) reps /\
                   !gx. gx IN group_carrier
                                (general_linear_group(adele_ring k))
                        ==> vsum (0..ideal_norm (ring_of_integers k) P)
                              (\i. (\x. if x IN group_carrier
                                               (general_linear_group
                                                 (adele_ring k))
                                        then v(sigma_adelic_act k sg x)
                                        else Cx(&0))
                                   (ring_matrix_mul (adele_ring k) gx
                                      (reps i))) =
                            aq *
                            (\x. if x IN group_carrier
                                           (general_linear_group
                                             (adele_ring k))
                                 then v(sigma_adelic_act k sg x)
                                 else Cx(&0)) gx`,
  let gla = fiba_gla
  and lev = `U:fiba_gl->bool`
  and lev' = `{gx:fiba_gl |
               gx IN group_carrier(general_linear_group(adele_ring (k:A ring)))
               /\ sigma_adelic_act k sg gx IN U}`
  and oo = `ring_of_integers (k:A ring)`
  and pq = `IMAGE (sg:A->A) (P:A->bool)`
  and genq = `hecke_generator (k:A ring) (IMAGE (sg:A->A) P)`
  and ta = `sigma_adelic_act (k:A ring) (inverse sg)`
  and ee =
   `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) (IMAGE (sg:A->A) P)
         (u1:fiba_lf^2^2))` in
  let gen' = mk_comb(ta,genq) and ee' = mk_comb(ta,ee) in
  let gmul (a:term) (b:term) =
    list_mk_comb(`group_mul (general_linear_group(adele_ring (k:A ring)))
                  :fiba_gl->fiba_gl->fiba_gl`,[a;b]) in
  let dcos (d:term) =
    list_mk_comb(`group_setmul (general_linear_group(adele_ring (k:A ring)))
                  :(fiba_gl->bool)->(fiba_gl->bool)->fiba_gl->bool`,
     [list_mk_comb(`right_coset (general_linear_group(adele_ring (k:A ring)))
                    :(fiba_gl->bool)->fiba_gl->fiba_gl->bool`,[lev';d]);
      lev']) in
  let mem (x:term) (t:term) =
    mk_comb(mk_comb(`(IN):fiba_gl->(fiba_gl->bool)->bool`,x),t) in
  let carr = mk_comb(`group_carrier:(fiba_gl)group->fiba_gl->bool`,gla) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "lev" (el 2 ths) THEN ASSUME_TAC(el 3 ths) THEN
    ASSUME_TAC(el 4 ths) THEN ASSUME_TAC(el 5 ths) THEN
    X_CHOOSE_THEN `reps:num->fiba_gl`
     (CONJUNCTS_THEN2 (LABEL_TAC "sys") (LABEL_TAC "eig")) (el 6 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "a" (el 0 ths) THEN LABEL_TAC "m" (el 1 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `inverse (sg:A->A)`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "m'" (el 1 (CONJUNCTS th))) THEN
  (* the image prime and its norm *)
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `P:A->bool`] FIBA_PRIME_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `sg:A->A`; `P:A->bool`]
    NUMBER_FIELD_IDEAL_NORM_GALOIS_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; DISCH_THEN(LABEL_TAC "nm")] THEN
  (* the levels *)
  USE_THEN "lev" (fun th ->
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [cbd_level] th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(LABEL_TAC "uc" o GEN_REWRITE_RULE I [SUBSET]) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `s:(A->bool)->bool`; lev]
    FIBA_CONJUGATE_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [cbd_level])] THEN
  MP_TAC(ISPECL [`k:A ring`; `inverse (sg:A->A)`]
    FIBA_SIGMA_GL2_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `IMAGE (sigma_adelic_act (k:A ring) (inverse sg)) (U:fiba_gl->bool) =
    {gx | gx IN group_carrier(general_linear_group(adele_ring k)) /\
          sigma_adelic_act k sg gx IN U}`
  (LABEL_TAC "im") THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:fiba_gl` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:fiba_gl`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "uc" (MP_TAC o SPEC `y:fiba_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      USE_THEN "a" (MP_TAC o SPEC `y:fiba_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
      STRIP_TAC THEN EXISTS_TAC `sigma_adelic_act (k:A ring) sg x` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "a" (MP_TAC o SPEC `x:fiba_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  (* the two generators and the unit between them *)
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; pq] HECKE_GENERATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `sg:A->A`; `P:A->bool`; pq]
    SIGMA_ADELIC_ACT_LOCAL_EMBED_RANGE_AND_HECKE_GEN_OF_AS_IDEAL_EQ_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:fiba_lf^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgen")) o
    CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN (mem ee lev) ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_EMBED_INTEGRAL_IN_LEVEL THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [oo; pq; `ring_carrier(ring_of_integers (k:A ring))`]
      LOCAL_LEVEL_ONE_COPRIME) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                   RING_IDEAL_CARRIER] THEN
      MP_TAC(ISPECL [oo; pq] PRIME_IMP_PROPER_IDEAL) THEN
      ASM_REWRITE_TAC[PROPER_IDEAL] THEN MESON_TAC[SUBSET; RING_1];
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN (mem ee carr) ASSUME_TAC THENL
   [USE_THEN "uc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (mk_conj(mem gen' carr,mem ee' carr)) STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIBA_AUTOMORPHISM_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mem ee' lev') ASSUME_TAC THENL
   [USE_THEN "im" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(`hecke_generator (k:A ring) P`,gmul gen' ee'))
  (LABEL_TAC "gen") THENL
   [USE_THEN "a" (MP_TAC o SPEC `hecke_generator (k:A ring) P`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC LAND_CONV [SYM(el 2 (CONJUNCTS th))]) THEN
    USE_THEN "sgen" SUBST1_TAC THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    USE_THEN "m'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN 0..ideal_norm (ring_of_integers (k:A ring))
                           (IMAGE (sg:A->A) P)
        ==> (reps:num->fiba_gl) i IN
            group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "rc") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "sys" (MP_TAC o SPEC `i:num` o CONJUNCT1 o
      GEN_REWRITE_RULE I [hecke_coset_system]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [gla; lev; lev; genq; `(reps:num->fiba_gl) i`]
      IN_GROUP_SETMUL_RIGHT_COSET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  EXISTS_TAC
   `\i. sigma_adelic_act (k:A ring) (inverse sg) ((reps:num->fiba_gl) i)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [gla; lev; genq;
                   `0..ideal_norm (ring_of_integers (k:A ring))
                                  (IMAGE (sg:A->A) P)`;
                   `reps:num->fiba_gl`; ta]
      HECKE_COSET_SYSTEM_AUTOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "im" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nm" SUBST1_TAC THEN
    USE_THEN "gen" SUBST1_TAC THEN REWRITE_TAC[hecke_coset_system] THEN
    SUBGOAL_THEN (mk_eq(dcos (gmul gen' ee'),dcos gen'))
    (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [gla; lev'; lev'; gen'; gmul gen' ee']
      GROUP_SETMUL_RIGHT_COSET_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [mk_comb(`group_id:(fiba_gl)group->fiba_gl`,gla); ee'] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; GROUP_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `gx:fiba_gl` THEN DISCH_TAC THEN
  USE_THEN "a" (MP_TAC o SPEC `gx:fiba_gl`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "eig" (MP_TAC o SPEC `sigma_adelic_act (k:A ring) sg gx`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "rc" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "a" (MP_TAC o SPEC `(reps:num->fiba_gl) i`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 3 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:fiba_gl)
      (sigma_adelic_act k (inverse sg) ((reps:num->fiba_gl) i)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  USE_THEN "m" (MP_TAC o SPECL
   [`gx:fiba_gl`;
    `sigma_adelic_act (k:A ring) (inverse sg) ((reps:num->fiba_gl) i)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The central Hecke clause of FIB_CONJUGATE. The determinant of the         *)
(* embedding of a local matrix m at a prime Q is the idele with component    *)
(* det m at Q and 1 elsewhere (FIBA_EMBED_DET; the pattern of lemma_hkdet    *)
(* in HECKE_GENERATOR_INV_SCALAR_LEVEL_ONE_DET of FLT/adelicgl2.ml,          *)
(* whose local lemmas on splices are copied here), and the scalar matrix of  *)
(* that idele is the embedding of the scalar matrix of det m (FIBA_EMBED_    *)
(* SCALAR): for an integral invertible m at a prime outside the bad set it   *)
(* lies in the level (FIBA_LEVEL_SCALAR_DET).                                *)
(* ========================================================================= *)

let FIBA_SPLICE_0 = prove
 (`!(r:A ring) (P:A->bool).
        finite_adele_splice r P (ring_0 (finite_adele_ring r))
          (ring_0 (fraction_ring(adic_completion_ring r P))) =
        ring_0 (finite_adele_ring r)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (SPECL [`r:A ring`; `P:A->bool`]
    ADELICGL2_LGE_1)) THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `\m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2. m$1$2`) THEN
  SIMP_TAC[local_gl_embedding; ring_matrix_1; LAMBDA_BETA; DIMINDEX_2;
           ARITH]);;

let FIBA_SPLICE_MUL = prove
 (`!(r:A ring) (P:A->bool) (a:fiba_fa) (b:fiba_fa) (t:fiba_lf) (u:fiba_lf).
        ring_mul (finite_adele_ring r) (finite_adele_splice r P a t)
          (finite_adele_splice r P b u) =
        finite_adele_splice r P (ring_mul (finite_adele_ring r) a b)
          (ring_mul (fraction_ring(adic_completion_ring r P)) t u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_ADELE_RING; finite_adele_splice] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let FIBA_SPLICE_ADD = prove
 (`!(r:A ring) (P:A->bool) (a:fiba_fa) (b:fiba_fa) (t:fiba_lf) (u:fiba_lf).
        ring_add (finite_adele_ring r) (finite_adele_splice r P a t)
          (finite_adele_splice r P b u) =
        finite_adele_splice r P (ring_add (finite_adele_ring r) a b)
          (ring_add (fraction_ring(adic_completion_ring r P)) t u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_ADELE_RING; finite_adele_splice] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let FIBA_SPLICE_NEG = prove
 (`!(r:A ring) (P:A->bool) (a:fiba_fa) (t:fiba_lf).
        ring_neg (finite_adele_ring r) (finite_adele_splice r P a t) =
        finite_adele_splice r P (ring_neg (finite_adele_ring r) a)
          (ring_neg (fraction_ring(adic_completion_ring r P)) t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_ADELE_RING; finite_adele_splice] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let FIBA_EMBED_SCALAR = prove
 (`!(k:A ring) (P:A->bool) (c:fiba_lf).
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P
           (ring_matrix_scalar
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)) c
            :fiba_lf^N^N)) =
        ring_matrix_scalar (adele_ring k)
         (ring_1 (infinite_adele_ring k),
          finite_adele_splice (ring_of_integers k) P
           (ring_1 (finite_adele_ring (ring_of_integers k))) c)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; finite_gl_embedding; local_gl_embedding;
           ring_matrix_scalar; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[adele_ring; PROD_RING; FIBA_SPLICE_0]);;

let FIBA_EMBED_DET = prove
 (`!(k:A ring) (P:A->bool) (a:fiba_lf) b c d.
        a IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        b IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        c IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        d IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        ==> ring_matrix_det (adele_ring k)
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2 a b c d))) =
            (ring_1 (infinite_adele_ring k),
             finite_adele_splice (ring_of_integers k) P
              (ring_1 (finite_adele_ring (ring_of_integers k)))
              (ring_matrix_det
                (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                (ring_mat2 a b c d)))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[finite_gl_embedding] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[ADELICGL2_LGE_MAT2_ENTRIES; RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN
   `(ring_1 (infinite_adele_ring (k:A ring)),
     finite_adele_splice (ring_of_integers k) (P:A->bool)
      (ring_1 (finite_adele_ring (ring_of_integers k))) (a:fiba_lf))
    IN ring_carrier (adele_ring k) /\
    (ring_0 (infinite_adele_ring (k:A ring)),
     finite_adele_splice (ring_of_integers k) (P:A->bool)
      (ring_0 (finite_adele_ring (ring_of_integers k))) (b:fiba_lf))
    IN ring_carrier (adele_ring k) /\
    (ring_0 (infinite_adele_ring (k:A ring)),
     finite_adele_splice (ring_of_integers k) (P:A->bool)
      (ring_0 (finite_adele_ring (ring_of_integers k))) (c:fiba_lf))
    IN ring_carrier (adele_ring k) /\
    (ring_1 (infinite_adele_ring (k:A ring)),
     finite_adele_splice (ring_of_integers k) (P:A->bool)
      (ring_1 (finite_adele_ring (ring_of_integers k))) (d:fiba_lf))
    IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_1;
                 FINITE_ADELE_SPLICE_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[ring_sub; adele_ring; PROD_RING] THEN
  REWRITE_TAC[FIBA_SPLICE_MUL; FIBA_SPLICE_NEG; FIBA_SPLICE_ADD; PAIR_EQ] THEN
  SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_NEG_0; RING_ADD_RZERO;
           RING_0; RING_1]);;

let FIBA_LEVEL_SCALAR_DET = prove
 (`!(k:A ring) s (U:fiba_gl->bool) Q (u1:fiba_lf^2^2).
        number_field k /\ cbd_level k s U /\
        prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
        ~(Q IN s) /\
        u1 IN IMAGE (ring_matrix_map
                      (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) Q)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) Q)
                              a}))
                    (group_carrier(general_linear_group
                       (adic_completion_ring (ring_of_integers k) Q)))
        ==> ring_matrix_scalar (adele_ring k)
              (ring_matrix_det (adele_ring k)
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) Q u1))):fiba_gl
            IN U`,
  let cq = `adic_completion_ring (ring_of_integers (k:A ring)) Q` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths] THEN
    MP_TAC(el 5 ths)) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:(num->A->bool)^2^2`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (adic_completion_ring (ring_of_integers (k:A ring)) Q,
      fraction_ring(adic_completion_ring (ring_of_integers k) Q))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) Q) a})`
  (LABEL_TAC "fr") THENL
   [MP_TAC(ISPECL [cq; `{a | ring_regular
                              (adic_completion_ring
                                (ring_of_integers (k:A ring)) Q) a}`]
      RING_HOMOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adic_completion_ring (ring_of_integers (k:A ring)) Q)
      (u0:(num->A->bool)^2^2) /\
    ring_unit (adic_completion_ring (ring_of_integers k) Q)
      (ring_matrix_det (adic_completion_ring (ring_of_integers k) Q) u0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "u0m") (LABEL_TAC "u0u")) THENL
   [ASM_REWRITE_TAC[GSYM FIBA_IN_GL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (fraction_ring(adic_completion_ring
                                (ring_of_integers (k:A ring)) Q))
     (ring_matrix_map
       (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
          {a | ring_regular (adic_completion_ring (ring_of_integers k) Q) a})
       (u0:(num->A->bool)^2^2):fiba_lf^2^2)`
  MP_TAC THENL
   [USE_THEN "fr" (MP_TAC o MATCH_MP (INST_TYPE [`:2`,`:N`]
      GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `u0:(num->A->bool)^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[FIBA_IN_GL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC
   (RATOR_CONV o RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
   [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[FIBA_EMBED_DET] THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND; GSYM FIBA_EMBED_SCALAR] THEN
  MATCH_MP_TAC GPSD_EMBED_INTEGRAL_IN_LEVEL THEN
  EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `ring_matrix_scalar (adic_completion_ring (ring_of_integers (k:A ring)) Q)
      (ring_matrix_det (adic_completion_ring (ring_of_integers k) Q)
         (u0:(num->A->bool)^2^2)):(num->A->bool)^2^2` THEN
  CONJ_TAC THENL
   [USE_THEN "fr" (fun th ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MATRIX_DET_MAP THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    USE_THEN "u0u" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The central Hecke clause: v o sg at the scalar matrix of det(gen P).      *)
(* The transport of det(gen P) is det(sg(gen P)) = det(gen Q) * det(ee), ee  *)
(* the embedding of an integral invertible matrix at Q = IMAGE sg P; the     *)
(* scalar matrix of det(ee) is central and lies in the level.                *)
(* ------------------------------------------------------------------------- *)

let FIBA_CENTRAL_CLAUSE = prove
 (`!(k:A ring) sg s (U:fiba_gl->bool) P (v:fiba_gl->complex) (bq:complex).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        cbd_level k s U /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(IMAGE sg P IN s) /\
        (!gx y. gx IN group_carrier(general_linear_group(adele_ring k)) /\
                y IN U
                ==> v(ring_matrix_mul (adele_ring k) gx y) = v gx) /\
        (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
              ==> v(ring_matrix_mul (adele_ring k)
                     (ring_matrix_scalar (adele_ring k)
                        (ring_matrix_det (adele_ring k)
                           (hecke_generator k (IMAGE sg P)))) gx) =
                  inv(Cx(&(ideal_norm (ring_of_integers k) (IMAGE sg P)))) *
                  bq * v gx)
        ==> !gx. gx IN group_carrier(general_linear_group(adele_ring k))
                 ==> v(sigma_adelic_act k sg
                        (ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k)
                             (ring_matrix_det (adele_ring k)
                                (hecke_generator k P))) gx)) =
                     inv(Cx(&(ideal_norm (ring_of_integers k) P))) *
                     bq * v(sigma_adelic_act k sg gx)`,
  let gla = fiba_gla
  and lev = `U:fiba_gl->bool`
  and oo = `ring_of_integers (k:A ring)`
  and pq = `IMAGE (sg:A->A) (P:A->bool)`
  and genp = `hecke_generator (k:A ring) P`
  and genq = `hecke_generator (k:A ring) (IMAGE (sg:A->A) P)`
  and sgx = `sigma_adelic_act (k:A ring) sg (gx:fiba_gl)`
  and ee =
   `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) (IMAGE (sg:A->A) P)
         (u1:fiba_lf^2^2))` in
  let det (m:term) =
    mk_comb(`ring_matrix_det (adele_ring (k:A ring)):fiba_gl->fiba_ad`,m)
  and scal (z:term) =
    mk_comb(`ring_matrix_scalar (adele_ring (k:A ring)):fiba_ad->fiba_gl`,z)
  and rmul (a:term) (b:term) =
    list_mk_comb(`ring_matrix_mul (adele_ring (k:A ring))
                  :fiba_gl->fiba_gl->fiba_gl`,[a;b])
  and mem (x:term) (t:term) =
    mk_comb(mk_comb(`(IN):fiba_gl->(fiba_gl->bool)->bool`,x),t) in
  let carr = mk_comb(`group_carrier:(fiba_gl)group->fiba_gl->bool`,gla) in
  let dp = det genp and dq = det genq and de = det ee in
  let gl_facts (t:term) =
    SUBGOAL_THEN
     (mk_conj(mk_comb(`ring_matrix (adele_ring (k:A ring)):fiba_gl->bool`,t),
              mk_comb(`ring_unit (adele_ring (k:A ring))`,det t)))
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM FIBA_IN_GL]; ALL_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "lev" (el 2 ths) THEN ASSUME_TAC(el 3 ths) THEN
    ASSUME_TAC(el 4 ths) THEN ASSUME_TAC(el 5 ths) THEN
    LABEL_TAC "inv" (el 6 ths) THEN LABEL_TAC "cq" (el 7 ths)) THEN
  X_GEN_TAC `gx:fiba_gl` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "a" (el 0 ths) THEN LABEL_TAC "m" (el 1 ths) THEN
    LABEL_TAC "z" (el 2 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `P:A->bool`] FIBA_PRIME_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `sg:A->A`; `P:A->bool`]
    NUMBER_FIELD_IDEAL_NORM_GALOIS_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; DISCH_THEN(LABEL_TAC "nm")] THEN
  USE_THEN "lev" (fun th ->
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [cbd_level] th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(LABEL_TAC "uc" o GEN_REWRITE_RULE I [SUBSET]) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; pq] HECKE_GENERATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `sg:A->A`; `P:A->bool`; pq]
    SIGMA_ADELIC_ACT_LOCAL_EMBED_RANGE_AND_HECKE_GEN_OF_AS_IDEAL_EQ_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:fiba_lf^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgen")) o
    CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(u1:fiba_lf^2^2) IN
    IMAGE (ring_matrix_map
            (ring_fractionate
              (adic_completion_ring (ring_of_integers (k:A ring))
                 (IMAGE (sg:A->A) P))
              {a | ring_regular
                    (adic_completion_ring (ring_of_integers k) (IMAGE sg P))
                    a}))
          (group_carrier(general_linear_group
             (adic_completion_ring (ring_of_integers k) (IMAGE sg P))))`
  (LABEL_TAC "u1i") THENL
   [MP_TAC(ISPECL [oo; pq; `ring_carrier(ring_of_integers (k:A ring))`]
      LOCAL_LEVEL_ONE_COPRIME) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                   RING_IDEAL_CARRIER] THEN
      MP_TAC(ISPECL [oo; pq] PRIME_IMP_PROPER_IDEAL) THEN
      ASM_REWRITE_TAC[PROPER_IDEAL] THEN MESON_TAC[SUBSET; RING_1];
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN (mem ee lev) ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_EMBED_INTEGRAL_IN_LEVEL THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mem ee carr) ASSUME_TAC THENL
   [USE_THEN "uc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; lev; pq; `u1:fiba_lf^2^2`]
    FIBA_LEVEL_SCALAR_DET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  gl_facts genp THEN gl_facts genq THEN gl_facts ee THEN
  USE_THEN "a" (MP_TAC o SPEC `gx:fiba_gl`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  gl_facts sgx THEN
  SUBGOAL_THEN
   (list_mk_conj [mem (scal dp) carr; mem (scal dq) carr; mem (scal de) carr])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(`adele_transport (k:A ring,k) sg`,dp),
          list_mk_comb(`ring_mul (adele_ring (k:A ring))`,[dq; de])))
  (LABEL_TAC "td") THENL
   [MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; genp] SIGMA_ADELIC_ACT_DET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2)] THEN
    USE_THEN "sgen" SUBST1_TAC THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    MATCH_MP_TAC RING_MATRIX_DET_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "m" (MP_TAC o SPECL [scal dp; `gx:fiba_gl`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "z" (MP_TAC o SPEC dp) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  USE_THEN "td" SUBST1_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; dq; de]
    (INST_TYPE [`:2`,`:N`] RING_MATRIX_SCALAR_MUL)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; scal dq; scal de; sgx] GPSD_GL_MUL_ASSOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN (mem (rmul (scal de) sgx) carr) ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "cq" (MP_TAC o SPEC (rmul (scal de) sgx)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "nm" SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; de; sgx]
    (INST_TYPE [`:2`,`:N`] RING_MATRIX_SCALAR_CENTRAL)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The smoothness clause of FIB_CONJUGATE: if v is right invariant under an  *)
(* open subgroup-like set vo of the elements of GL2 of the adeles with       *)
(* infinite part the identity, the transport of v is so under the preimage   *)
(* of vo (the action is continuous and keeps the infinite part 1).           *)
(* ========================================================================= *)

let FIBA_TRANSPORT_01 = prove
 (`!(k:A ring) sg.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> infinite_adele_transport (k,k) sg
              (ring_0(infinite_adele_ring k)) =
            ring_0(infinite_adele_ring k) /\
            infinite_adele_transport (k,k) sg
              (ring_1(infinite_adele_ring k)) =
            ring_1(infinite_adele_ring k) /\
            finite_adele_transport (ring_of_integers k,ring_of_integers k) sg
              (ring_0(finite_adele_ring(ring_of_integers k))) =
            ring_0(finite_adele_ring(ring_of_integers k)) /\
            finite_adele_transport (ring_of_integers k,ring_of_integers k) sg
              (ring_1(finite_adele_ring(ring_of_integers k))) =
            ring_1(finite_adele_ring(ring_of_integers k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP FIBA_TRANSPORT_BASE) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th)) THEN
  REWRITE_TAC[adele_ring; PROD_RING; adele_transport; PAIR_EQ] THEN
  SIMP_TAC[]);;

let FIBA_SIGMA_FST = prove
 (`!(k:A ring) sg (x:fiba_gl).
        ((lambda i j. FST((sigma_adelic_act k sg x)$i$j)):fiba_ig) =
        ring_matrix_map (infinite_adele_transport (k,k) sg)
          ((lambda i j. FST(x$i$j)):fiba_ig)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[sigma_adelic_act; ring_matrix_map; adele_transport] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; FST]);;

let FIBA_CUT_SMOOTH = prove
 (`!(k:A ring) sg (v:fiba_gl->complex).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        (?vo. open_in
               (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 {gx | gx IN group_carrier
                               (general_linear_group(adele_ring k)) /\
                       ((lambda i j. FST(gx$i$j)):fiba_ig) =
                       ring_mat2 (ring_1(infinite_adele_ring k))
                                 (ring_0(infinite_adele_ring k))
                                 (ring_0(infinite_adele_ring k))
                                 (ring_1(infinite_adele_ring k))}) vo /\
              group_id(general_linear_group(adele_ring k)) IN vo /\
              !gx x. gx IN group_carrier
                             (general_linear_group(adele_ring k)) /\
                     x IN vo
                     ==> v(ring_matrix_mul (adele_ring k) gx x) = v gx)
        ==> ?vo. open_in
                  (subtopology
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k))
                    {gx | gx IN group_carrier
                                  (general_linear_group(adele_ring k)) /\
                          ((lambda i j. FST(gx$i$j)):fiba_ig) =
                          ring_mat2 (ring_1(infinite_adele_ring k))
                                    (ring_0(infinite_adele_ring k))
                                    (ring_0(infinite_adele_ring k))
                                    (ring_1(infinite_adele_ring k))}) vo /\
                 group_id(general_linear_group(adele_ring k)) IN vo /\
                 !gx x. gx IN group_carrier
                                (general_linear_group(adele_ring k)) /\
                        x IN vo
                        ==> (if ring_matrix_mul (adele_ring k) gx x IN
                                group_carrier
                                  (general_linear_group(adele_ring k))
                             then v(sigma_adelic_act k sg
                                     (ring_matrix_mul (adele_ring k) gx x))
                             else Cx(&0)) =
                            (if gx IN group_carrier
                                        (general_linear_group(adele_ring k))
                             then v(sigma_adelic_act k sg gx)
                             else Cx(&0))`,
  let h0 =
   `{gx:fiba_gl |
      gx IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
      ((lambda i j. FST(gx$i$j)):fiba_ig) =
      ring_mat2 (ring_1(infinite_adele_ring k))
                (ring_0(infinite_adele_ring k))
                (ring_0(infinite_adele_ring k))
                (ring_1(infinite_adele_ring k))}`
  and t' =
   `{x:fiba_gl |
      x IN topspace(general_linear_topology (adele_ring (k:A ring))
                                            (adele_topology k)) /\
      sigma_adelic_act k sg x IN t}` in
  let vo' =
    list_mk_comb(`(INTER):(fiba_gl->bool)->(fiba_gl->bool)->fiba_gl->bool`,
                 [t'; h0]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN `vo:fiba_gl->bool` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t:fiba_gl->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "to") (LABEL_TAC "veq")))
   (CONJUNCTS_THEN2 (LABEL_TAC "id") (LABEL_TAC "ri")))) THEN
  REMOVE_THEN "veq" SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> ASSUME_TAC(el 1 (CONJUNCTS th)))] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "a" (el 0 ths) THEN LABEL_TAC "m" (el 1 ths))] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_TRANSPORT_01) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      LABEL_TAC "t0" (el 0 (CONJUNCTS th)) THEN
      LABEL_TAC "t1" (el 1 (CONJUNCTS th)))] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_GL2_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[group_automorphism; group_isomorphism; group_isomorphisms;
              group_homomorphism] THEN
  DISCH_THEN(X_CHOOSE_THEN `si:fiba_gl->fiba_gl`
   (LABEL_TAC "sid" o el 1 o CONJUNCTS)) THEN
  SUBGOAL_THEN
   `!x:fiba_gl.
        x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        ((lambda i j. FST(x$i$j)):fiba_ig) =
        ring_mat2 (ring_1(infinite_adele_ring k))
                  (ring_0(infinite_adele_ring k))
                  (ring_0(infinite_adele_ring k))
                  (ring_1(infinite_adele_ring k))
        ==> sigma_adelic_act k sg x IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ((lambda i j. FST((sigma_adelic_act k sg x)$i$j)):fiba_ig) =
            ring_mat2 (ring_1(infinite_adele_ring k))
                      (ring_0(infinite_adele_ring k))
                      (ring_0(infinite_adele_ring k))
                      (ring_1(infinite_adele_ring k))`
  (LABEL_TAC "sh") THENL
   [X_GEN_TAC `x:fiba_gl` THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "a" (MP_TAC o SPEC `x:fiba_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      REWRITE_TAC[FIBA_SIGMA_FST] THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2]];
    ALL_TAC] THEN
  EXISTS_TAC vo' THEN CONJ_TAC THENL
   [EXISTS_TAC t' THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC fiba_gltop THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_SIGMA_ADELIC_ACT THEN
      ASM_REWRITE_TAC[];
      USE_THEN "to" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "id" (STRIP_ASSUME_TAC o REWRITE_RULE[IN_INTER; IN_ELIM_THM]) THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`gx:fiba_gl`; `x:fiba_gl`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:fiba_gl) x IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "m" (MP_TAC o SPECL [`gx:fiba_gl`; `x:fiba_gl`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ri" MATCH_MP_TAC THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  USE_THEN "sh" (MP_TAC o SPEC `x:fiba_gl`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "a" (MP_TAC o SPEC `gx:fiba_gl`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The K-type clause of FIB_CONJUGATE. The action of sg carries the          *)
(* inclusion of GL2(C) at an infinite place w to the inclusion at the place  *)
(* w' of the embedding e' = (embedding of w) o (inverse sg), or, when the    *)
(* chosen embedding of w' is the conjugate of e' (then w and w' are          *)
(* complex), to the inclusion at w' of the conjugate matrix. The weight      *)
(* type is the same character at all real places and trivial at the complex  *)
(* ones, so the transport of a form has the K-type of the form.              *)
(* ========================================================================= *)

let FIBA_ROW_ISOMETRY_CNJ = prove
 (`!m:complex^2^2.
        complex_row_isometry m /\ ring_matrix_det complex_ring m = Cx(&1)
        ==> complex_row_isometry ((lambda i j. cnj(m$i$j)):complex^2^2) /\
            ring_matrix_det complex_ring
              ((lambda i j. cnj(m$i$j)):complex^2^2) = Cx(&1)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `((lambda i j. cnj((m:complex^2^2)$i$j)):complex^2^2) =
    ring_mat2 (cnj(m$1$1)) (cnj(m$1$2)) (cnj(m$2$1)) (cnj(m$2$2))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "n") (LABEL_TAC "is")) (LABEL_TAC "d")) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; COMPLEX_NORM_CNJ] THEN
    USE_THEN "n" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
    USE_THEN "is" (MP_TAC o SPECL [`cnj x`; `cnj y`]) THEN
    REWRITE_TAC[COMPLEX_NORM_CNJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_NORM_CNJ] THEN
    REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CNJ];
    REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB] THEN
    USE_THEN "d" SUBST1_TAC THEN REWRITE_TAC[CNJ_CX]]);;

let FIBA_EMBEDDING_SHIFT = prove
 (`!(k:A ring) f f' e.
        ring_homomorphism (k,k) f /\ (!x. f'(f x) = x) /\
        e IN complex_embeddings k
        ==> RESTRICTION (ring_carrier k) (e o f) IN complex_embeddings k /\
            RESTRICTION (ring_carrier k)
              (RESTRICTION (ring_carrier k) (e o f') o f) = e /\
            RESTRICTION (ring_carrier k)
              (RESTRICTION (ring_carrier k) (cnj o e) o f) =
            RESTRICTION (ring_carrier k)
              (cnj o RESTRICTION (ring_carrier k) (e o f)) /\
            (e IN real_embeddings k
             ==> RESTRICTION (ring_carrier k) (e o f) IN real_embeddings k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h")
   (CONJUNCTS_THEN2 (LABEL_TAC "i") (LABEL_TAC "e"))) THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> f x IN ring_carrier k`
  (LABEL_TAC "c") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [USE_THEN "e" MP_TAC THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM; IN];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "c" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      ASM_REWRITE_TAC[o_THM; RESTRICTION]];
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "c" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[o_THM; RESTRICTION];
    DISCH_TAC THEN MATCH_MP_TAC REAL_EMBEDDINGS_COMPOSE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]]);;

let FIBA_ARCH_INCL_TRANSPORT = prove
 (`!(k:A ring) sg w.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        w IN infinite_places k
        ==> ?w'. w' IN infinite_places k /\
                 (w' IN real_infinite_places k <=>
                  w IN real_infinite_places k) /\
                 ((!c. sigma_adelic_act k sg (arch_gl_incl_at k w c) =
                       arch_gl_incl_at k w' c) \/
                  ~(w IN real_infinite_places k) /\
                  (!c. sigma_adelic_act k sg (arch_gl_incl_at k w c) =
                       arch_gl_incl_at k w'
                         ((lambda i j. cnj(c$i$j)):complex^2^2)))`,
  let ew = `infinite_place_embedding (k:A ring) w`
  and e' = `RESTRICTION (ring_carrier (k:A ring))
              (infinite_place_embedding k w o inverse (sg:A->A))` in
  let w' = mk_abs(`x:A`,mk_comb(`norm:complex->real`,mk_comb(e',`x:A`))) in
  let ew' = mk_comb(`infinite_place_embedding (k:A ring)`,w') in
  let cb (e:term) =
    mk_comb(`RESTRICTION (ring_carrier (k:A ring)):(A->complex)->A->complex`,
            mk_comb(`(o) cnj:(A->complex)->A->complex`,e)) in
  let rho (e:term) =
    mk_comb(`RESTRICTION (ring_carrier (k:A ring)):(A->complex)->A->complex`,
            mk_comb(mk_comb(`(o):(A->complex)->(A->A)->A->complex`,e),
                    `sg:A->A`)) in
  let gv = `ge:A->complex` in
  let emb = `complex_embeddings (k:A ring)` in
  let inE (e:term) =
    mk_comb(mk_comb(`(IN):(A->complex)->((A->complex)->bool)->bool`,e),emb) in
  let shift (f:term) (f':term) (e:term) =
    MP_TAC(ISPECL [`k:A ring`; f; f'; e] FIBA_EMBEDDING_SHIFT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  let sg = `sg:A->A` and sgi = `inverse (sg:A->A)` in
  let formula =
   `((lambda i j.
        RESTRICTION (complex_embeddings (k:A ring))
          (\ge:A->complex.
             if ge = e1v then (c:complex^2^2)$i$j
             else if ge = e2v then cnj(c$i$j)
             else if i = j then Cx(&1) else Cx(&0)),
        (if i = j then ring_1 (finite_adele_ring (ring_of_integers k))
         else ring_0 (finite_adele_ring (ring_of_integers k)))):fiba_gl)` in
  let key_rhs =
    vsubst [e',`e1v:A->complex`; cb e',`e2v:A->complex`] formula in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 3 ths) THEN ASSUME_TAC(el 4 ths) THEN
    ASSUME_TAC(el 5 ths) THEN ASSUME_TAC(el 6 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_TRANSPORT_01) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "t0" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "t1" (el 3 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wn")) THEN
  MP_TAC(ISPECL [`k:A ring`; ew] COMPLEX_EMBEDDINGS_CNJ) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the facts on the shifts of the embedding of w *)
  shift sgi sg ew THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "e'" (el 0 ths) THEN LABEL_TAC "f5" (el 2 ths) THEN
    LABEL_TAC "f3" (el 3 ths)) THEN
  shift sg sgi ew THEN DISCH_THEN(LABEL_TAC "f2" o el 1 o CONJUNCTS) THEN
  USE_THEN "e'" ASSUME_TAC THEN
  shift sg sgi e' THEN DISCH_THEN(LABEL_TAC "f4" o el 3 o CONJUNCTS) THEN
  shift sg sgi (cb ew) THEN
  DISCH_THEN(LABEL_TAC "f7" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; e'] COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
  ANTS_TAC THENL [USE_THEN "e'" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "cc")] THEN
  (* which embeddings go to the embedding of w and to its conjugate *)
  SUBGOAL_THEN
   (mk_forall(gv,mk_imp(inE gv,list_mk_conj
     [inE (rho gv);
      mk_eq(mk_eq(rho gv,ew),mk_eq(gv,e'));
      mk_eq(mk_eq(rho gv,cb ew),mk_eq(gv,cb e'))])))
  (LABEL_TAC "iff") THENL
   [X_GEN_TAC gv THEN DISCH_TAC THEN
    shift sg sgi gv THEN DISCH_THEN(ASSUME_TAC o el 0 o CONJUNCTS) THEN
    shift sgi sg gv THEN DISCH_THEN(LABEL_TAC "gb" o el 1 o CONJUNCTS) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM
       `\h:A->complex. RESTRICTION (ring_carrier (k:A ring))
                         (h o inverse (sg:A->A))`) THEN
      USE_THEN "gb" (fun th -> REWRITE_TAC[th]);
      DISCH_THEN SUBST1_TAC THEN USE_THEN "f2" ACCEPT_TAC;
      DISCH_THEN(MP_TAC o AP_TERM
       `\h:A->complex. RESTRICTION (ring_carrier (k:A ring))
                         (h o inverse (sg:A->A))`) THEN
      USE_THEN "gb" (fun th1 -> USE_THEN "f5" (fun th2 ->
        REWRITE_TAC[th1; th2]));
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "f5" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "f7" ACCEPT_TAC];
    ALL_TAC] THEN
  (* the transport of the inclusion at w *)
  SUBGOAL_THEN
   (mk_forall(`c:complex^2^2`,
      mk_eq(`sigma_adelic_act (k:A ring) sg (arch_gl_incl_at k w c)`,
            key_rhs)))
  (LABEL_TAC "key") THENL
   [GEN_TAC THEN
    REWRITE_TAC[sigma_adelic_act; arch_gl_incl_at; ring_matrix_map] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[adele_transport; PAIR_EQ] THEN CONJ_TAC THENL
     [REWRITE_TAC[infinite_adele_transport; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC gv THEN DISCH_TAC THEN
      USE_THEN "iff" (MP_TAC o SPEC gv) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[RESTRICTION; th]);
      COND_CASES_TAC THENL
       [USE_THEN "t1" ACCEPT_TAC; USE_THEN "t0" ACCEPT_TAC]];
    ALL_TAC] THEN
  EXISTS_TAC w' THEN
  CONJ_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN EXISTS_TAC e' THEN
    USE_THEN "e'" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(mk_comb(`(IN):(A->real)->((A->real)->bool)->bool`,w'),
                  `real_infinite_places (k:A ring)`),
          `(w:A->real) IN real_infinite_places k`))
  (LABEL_TAC "riff") THENL
   [MP_TAC(ISPECL [`k:A ring`; e'] IN_REAL_INFINITE_PLACES_NORM) THEN
    ANTS_TAC THENL [USE_THEN "e'" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; ew] IN_REAL_INFINITE_PLACES_NORM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "wn" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "f2" (SUBST1_TAC o SYM) THEN
      USE_THEN "f4" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "f3" ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "riff" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; e'] INFINITE_PLACE_EMBEDDING_CASES) THEN
  ANTS_TAC THENL [USE_THEN "e'" ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC (mk_eq(ew',e')) THENL
   [POP_ASSUM(LABEL_TAC "cs") THEN DISCH_THEN(K ALL_TAC) THEN
    DISJ1_TAC THEN GEN_TAC THEN
    USE_THEN "key" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[arch_gl_incl_at] THEN
    USE_THEN "cs" (fun th -> REWRITE_TAC[th]);
    POP_ASSUM(LABEL_TAC "ncs") THEN
    USE_THEN "ncs" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "cs2")] THEN
  SUBGOAL_THEN (mk_neg(mk_eq(e',cb e'))) (LABEL_TAC "ne2") THENL
   [USE_THEN "cs2" (fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    USE_THEN "ncs" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  DISJ2_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; w'] REAL_INFINITE_PLACE_EMBEDDING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN
    USE_THEN "cs2" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ne2" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  GEN_TAC THEN
  USE_THEN "key" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[arch_gl_incl_at] THEN
  USE_THEN "cs2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "cc" (fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[PAIR_EQ; CNJ_CNJ] THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC (mk_eq(gv,e')) THEN ASM_REWRITE_TAC[]);;

let FIBA_CUT_KTYPE = prove
 (`!(k:A ring) sg wt (v:fiba_gl->complex).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        (!w. w IN infinite_places k
             ==> has_arch_character_at0 k w (cbd_weight_type k wt w) v)
        ==> !w. w IN infinite_places k
                ==> has_arch_character_at0 k w (cbd_weight_type k wt w)
                      (\x. if x IN group_carrier
                                     (general_linear_group(adele_ring k))
                           then v(sigma_adelic_act k sg x) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kt"))) THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "a" (el 0 ths) THEN LABEL_TAC "m" (el 1 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `w:A->real`]
    FIBA_ARCH_INCL_TRANSPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':A->real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "riff") (LABEL_TAC "cases")))) THEN
  USE_THEN "kt" (MP_TAC o SPEC `w':A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[has_arch_character_at0; cbd_weight_type] THEN
  USE_THEN "riff" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "kw") THEN
  MAP_EVERY X_GEN_TAC [`m:complex^2^2`; `gx:fiba_gl`] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "mr" (el 0 ths) THEN LABEL_TAC "mi" (el 1 ths) THEN
    LABEL_TAC "md" (el 2 ths) THEN ASSUME_TAC(el 3 ths)) THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) w m IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_AT_IN_GL THEN
    ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:fiba_gl)
      (arch_gl_incl_at k w m) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "a" (MP_TAC o SPEC `gx:fiba_gl`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "m" (MP_TAC o SPECL
   [`gx:fiba_gl`; `arch_gl_incl_at (k:A ring) w m`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "cases" (DISJ_CASES_THEN2
   (fun th -> REWRITE_TAC[th])
   (CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th]))) THENL
   [USE_THEN "kw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    USE_THEN "kw" (MP_TAC o SPECL
     [`(lambda i j. cnj((m:complex^2^2)$i$j)):complex^2^2`;
      `sigma_adelic_act (k:A ring) sg gx`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIBA_ROW_ISOMETRY_CNJ THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* The inclusion of GL2 of the infinite adeles into GL2 of the adeles.       *)
(* Copies, under names of this file, of RSWA_ARCH_EMBEDDING_COMPONENTS and   *)
(* RSWA_ARCH_EMBEDDING_IN_GL (FLT/cbd_rs_whittaker_base.ml, a file           *)
(* outside the needs lines of this file).                                    *)
(* ========================================================================= *)

let FIBA_ARCH_EMBEDDING_COMPONENTS = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
        ring_matrix_map FST (arch_gl_embedding k y) = y /\
        ring_matrix_map SND (arch_gl_embedding k y) =
        ring_matrix_1 (finite_adele_ring(ring_of_integers k))`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; arch_gl_embedding;
           ring_matrix_1]);;

let FIBA_ARCH_EMBEDDING_IN_GL = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_gl_embedding k y IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FIBA_IN_GL] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_matrix (infinite_adele_ring (k:A ring))
                  (y:((A->complex)->complex)^2^2)` THEN
    SIMP_TAC[ring_matrix; arch_gl_embedding; LAMBDA_BETA; adele_ring;
             PROD_RING; IN_CROSS] THEN
    REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1];
    REWRITE_TAC[adele_ring] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_PROD_RING] THEN
    REWRITE_TAC[FIBA_ARCH_EMBEDDING_COMPONENTS; RING_UNIT_PROD_RING;
                RING_MATRIX_DET_1; RING_UNIT_1] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The clause of FIB_CONJUGATE on the archimedean algebra: the convolution   *)
(* of the transport of v with a factor fa is, at gx, the convolution of v    *)
(* with the cut-off of fa o (transport by the inverse of sg), at the image   *)
(* of gx (the action carries the inclusion of y to the inclusion of its      *)
(* transport, and the transport keeps the Haar measure of GL2 of the         *)
(* infinite adeles).                                                         *)
(* ========================================================================= *)

let FIBA_SIGMA_ARCH_EMBEDDING = prove
 (`!(k:A ring) sg (y:fiba_ig).
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> sigma_adelic_act k sg (arch_gl_embedding k y) =
            arch_gl_embedding k
              (ring_matrix_map (infinite_adele_transport (k,k) sg) y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIBA_TRANSPORT_01) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "t0" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "t1" (el 3 (CONJUNCTS th))) THEN
  REWRITE_TAC[sigma_adelic_act; arch_gl_embedding; ring_matrix_map;
              adele_transport] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN COND_CASES_TAC THENL
   [USE_THEN "t1" ACCEPT_TAC; USE_THEN "t0" ACCEPT_TAC]);;

let FIBA_CUT_ARCH_CONV = prove
 (`!(k:A ring) sg (fa:fiba_ig->complex) (v:fiba_gl->complex) gx.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_arch_conv k fa
              (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                   then v(sigma_adelic_act k sg x) else Cx(&0)) gx =
            cbd_arch_conv k
              (\x. if x IN group_carrier
                            (general_linear_group(infinite_adele_ring k))
                   then fa(ring_matrix_map
                            (infinite_adele_transport (k,k) (inverse sg)) x)
                   else Cx(&0))
              v (sigma_adelic_act k sg gx)`,
  let mm = `ring_matrix_map (infinite_adele_transport (k:A ring,k) sg)
            :fiba_ig->fiba_ig`
  and gli =
   `group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))
    :fiba_ig->bool`
  and mu = `arch_haar_gl2 (k:A ring)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "a" (el 0 ths) THEN LABEL_TAC "m" (el 1 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_SIGMA_ARCH_PUSHFORWARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "mg" (MATCH_MP FIBA_AUTOMORPHISM_CARRIER (el 0 ths)) THEN
    LABEL_TAC "pf" (el 1 ths) THEN LABEL_TAC "mc" (el 2 ths) THEN
    LABEL_TAC "mi" (el 3 ths)) THEN
  SUBGOAL_THEN
   `!y:fiba_ig.
        sigma_adelic_act (k:A ring) sg (arch_gl_embedding k y) =
        arch_gl_embedding k
          (ring_matrix_map (infinite_adele_transport (k,k) sg) y)`
  (LABEL_TAC "se") THENL
   [GEN_TAC THEN MATCH_MP_TAC FIBA_SIGMA_ARCH_EMBEDDING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "a" (MP_TAC o SPEC `gx:fiba_gl`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[cbd_arch_conv] THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL [mm; gli; mu; rand(rand w)] FIBA_PUSHFORWARD_INTEGRAL)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "mc" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "mg" ACCEPT_TAC; USE_THEN "pf" ACCEPT_TAC];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL [mu; rand(lhand w); rand(rand w)]
      MEASURE_INTEGRAL_EQ_ON)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
  USE_THEN "mc" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `y:fiba_ig` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `arch_gl_embedding (k:A ring) (y:fiba_ig) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIBA_ARCH_EMBEDDING_IN_GL THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:fiba_gl)
      (arch_gl_embedding k (y:fiba_ig)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "mg" (MP_TAC o SPEC `y:fiba_ig`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  USE_THEN "mi" (MP_TAC o SPEC `y:fiba_ig`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "m" (MP_TAC o SPECL
   [`gx:fiba_gl`; `arch_gl_embedding (k:A ring) (y:fiba_ig)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "se" (fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* The conjugate of a member of a class space by an element of the Galois    *)
(* group. FIBA_MEMBER is the definition of membership unfolded (fifteen      *)
(* clauses: the two on the central character, the bad set, the vanishing     *)
(* off GL2, three for the automorphic function, the constant terms,          *)
(* smoothness, continuity, the level, the Hecke operators and the central    *)
(* elements at the good primes, the K-type, the archimedean algebra); each   *)
(* clause of the conjugate comes from the lemma of its section above.        *)
(* ========================================================================= *)

let FIBA_MEMBER =
  (GEN_REWRITE_CONV RAND_CONV [cbd_class_space] THENC
   REWRITE_CONV[IN_ELIM_THM] THENC
   REWRITE_CONV[production_pins_of; isotypic_cusp_form_at; adelic_cusp_form;
                automorphic_function])
  `(f:fiba_gl->complex) IN
   cbd_class_space (k:A ring) s0 xc U s chis ((N,a,b),chi,ac)`;;

let FIBA_CONJUGATE_GALOIS = prove
 (`!(k:A ring) sg alpha beta s0 xc U s chis N a b a' b' wt ac f.
        number_field k /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        (!fa. fa IN cbd_arch_algebra k chis
              ==> (\x. if x IN group_carrier
                                (general_linear_group(infinite_adele_ring k))
                       then fa(ring_matrix_map
                                (infinite_adele_transport (k,k) (inverse sg))
                                x)
                       else Cx(&0)) IN cbd_arch_algebra k chis) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> a' P = a(IMAGE sg P) /\ b' P = b(IMAGE sg P)) /\
        f IN cbd_class_space k s0 xc U s chis
               ((N,a,b),cbd_weight_type k wt,ac)
        ==> (\gx:fiba_gl.
                if gx IN group_carrier(general_linear_group(adele_ring k))
                then f(sigma_adelic_act k sg gx) else Cx(&0)) IN
            cbd_class_space k s0
              (\u:fiba_ad. xc(adele_transport (k,k) sg u))
              {gx:fiba_gl |
                 gx IN group_carrier(general_linear_group(adele_ring k)) /\
                 sigma_adelic_act k sg gx IN U}
              {P | prime_ideal (ring_of_integers k) P /\ IMAGE sg P IN s}
              chis
              ((N,a',b'),cbd_weight_type k wt,
               (\fa. ac(\x:fiba_ig.
                          if x IN group_carrier
                                   (general_linear_group
                                     (infinite_adele_ring k))
                          then fa(ring_matrix_map
                                   (infinite_adele_transport (k,k)
                                      (inverse sg)) x)
                          else Cx(&0))))`,
  let kk = `k:A ring` and sg = `sg:A->A` and pp0 = `P:A->bool`
  and ff0 = `f:fiba_gl->complex` and gx = `gx:fiba_gl` in
  let gcar =
   `group_carrier(general_linear_group(adele_ring (k:A ring)))
    :fiba_gl->bool` in
  let mem (x:term) =
    mk_comb(mk_comb(`(IN):fiba_gl->(fiba_gl->bool)->bool`,x),gcar) in
  let prime_image_tac =
    MP_TAC(ISPECL [kk; sg; pp0] FIBA_PRIME_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
      ASSUME_TAC(el 1 (CONJUNCTS th))) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "sl" (el 2 ths) THEN LABEL_TAC "hc" (el 3 ths) THEN
    LABEL_TAC "lev" (el 4 ths) THEN LABEL_TAC "stab" (el 5 ths) THEN
    LABEL_TAC "ab" (el 6 ths) THEN LABEL_TAC "mem" (el 7 ths)) THEN
  USE_THEN "mem" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [FIBA_MEMBER] th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i ths))
     ["c1",0; "c2",1; "c3",2; "c4",3; "a1",4; "a2",5; "a3",6; "ct",7;
      "c6",8; "c7",9; "c8",10; "c9",11; "c10",12; "kt",13; "cv",14]) THEN
  MP_TAC(ISPECL [kk; sg] FIBA_GALOIS_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [kk; sg] FIBA_SIGMA_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "a" (el 0 ths) THEN LABEL_TAC "m" (el 1 ths) THEN
    LABEL_TAC "z" (el 2 ths)) THEN
  MP_TAC(ISPECL [kk; sg] FIBA_TRANSPORT_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "th" o CONJUNCT1) THEN
  MP_TAC(ISPECL [kk; sg; `s:(A->bool)->bool`; `U:fiba_gl->bool`]
    FIBA_CONJUGATE_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "lev" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "lev'")] THEN
  GEN_REWRITE_TAC I [FIBA_MEMBER] THEN REPEAT CONJ_TAC THENL
   [(* c1: the character is multiplicative on the ideles *)
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:fiba_ad`; `y:fiba_ad`] THEN STRIP_TAC THEN
    USE_THEN "th" (fun th ->
      MP_TAC(ISPECL [`x:fiba_ad`; `y:fiba_ad`]
        (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "c1" MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "z" (fun th ->
      MP_TAC(SPEC `y:fiba_ad` th) THEN MP_TAC(SPEC `x:fiba_ad` th)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    (* c2: the character does not vanish on the ideles *)
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:fiba_ad` THEN DISCH_TAC THEN
    USE_THEN "c2" MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "z" (MP_TAC o SPEC `x:fiba_ad`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    (* c3: the conjugated bad set is finite *)
    USE_THEN "lev'" (fun th ->
      ACCEPT_TAC(el 3 (CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] th))));
    (* c4: zero off GL2 *)
    GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    (* a1: invariance under the global points *)
    MP_TAC(ISPECL [kk; sg; `xc:fiba_ad->complex`; ff0] FIBA_CUT_LSXI) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[is_ls_xi_function]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [is_ls_xi_function] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    (* a2: the central character *)
    MP_TAC(ISPECL [kk; sg; `xc:fiba_ad->complex`; ff0] FIBA_CUT_LSXI) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[is_ls_xi_function]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [is_ls_xi_function] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    (* a3: square integrable on the slab domain *)
    MP_TAC(ISPECL [kk; sg; `alpha:real`; `beta:real`; `s0:fiba_gl->bool`;
                   ff0] FIBA_CUT_L2) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ISPECL [kk; sg; `alpha:real`; `beta:real`; `s0:fiba_gl->bool`]
      FIBA_SIGMA_DOMAIN_GL2) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [kk; `alpha:real`; `beta:real`; `s0:fiba_gl->bool`;
      `alpha:real`; `beta:real`;
      `IMAGE (sigma_adelic_act (k:A ring) sg) (s0:fiba_gl->bool)`;
      `xc:fiba_ad->complex`; `U:fiba_gl->bool`; `s:(A->bool)->bool`;
      `chis:((A->real)->complex^2^2->complex)->bool`;
      `((N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex),
        cbd_weight_type (k:A ring) wt,
        (ac:(fiba_ig->complex)->complex))`] GPS_DOMAIN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      USE_THEN "mem" (MP_TAC o GEN_REWRITE_RULE RAND_CONV [th])) THEN
    GEN_REWRITE_TAC LAND_CONV [FIBA_MEMBER] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(el 6 (CONJUNCTS th)));
    (* ct: the constant terms *)
    MATCH_MP_TAC FIBA_CUT_CUSPIDAL THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [CONV_TAC SELECT_CONV THEN MATCH_MP_TAC ADELE_RING_HAAR_EXISTS THEN
      FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC SELECT_CONV THEN MATCH_MP_TAC RING_OF_INTEGERS_FREE THEN
      FIRST_ASSUM ACCEPT_TAC];
    (* c6: smoothness *)
    MP_TAC(ISPECL [kk; sg; ff0] FIBA_CUT_SMOOTH) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
    (* c7: continuity *)
    MATCH_MP_TAC FIBA_CUT_CONTINUOUS THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* c8: right invariance under the conjugated level *)
    MAP_EVERY X_GEN_TAC [gx; `y:fiba_gl`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (mem `ring_matrix_mul (adele_ring (k:A ring)) (gx:fiba_gl)
             (y:fiba_gl)`)
    ASSUME_TAC THENL
     [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "m" (MP_TAC o SPECL [gx; `y:fiba_gl`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "c8" MATCH_MP_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC gx) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[];
    (* c9: the Hecke operators at the good primes *)
    X_GEN_TAC pp0 THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "ab" (MP_TAC o SPEC pp0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    prime_image_tac THEN
    MP_TAC(ISPECL
     [kk; sg; `s:(A->bool)->bool`; `U:fiba_gl->bool`; pp0; ff0;
      `(a:(A->bool)->complex) (IMAGE (sg:A->A) P)`] FIBA_HECKE_CLAUSE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[hecke_coset_system; GSYM CONJ_ASSOC] THEN
      USE_THEN "c9" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[hecke_coset_system; GSYM CONJ_ASSOC]];
    (* c10: the central elements at the good primes *)
    MAP_EVERY X_GEN_TAC [pp0; gx] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "ab" (MP_TAC o SPEC pp0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    prime_image_tac THEN
    MP_TAC(ISPECL [kk; pp0] HECKE_GENERATOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN
     (mem `ring_matrix_mul (adele_ring (k:A ring))
             (ring_matrix_scalar (adele_ring k)
                (ring_matrix_det (adele_ring k) (hecke_generator k P)))
             (gx:fiba_gl)`)
    ASSUME_TAC THENL
     [MATCH_MP_TAC GPSD_GL_MUL THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
      UNDISCH_TAC (mem `hecke_generator (k:A ring) P`) THEN
      SIMP_TAC[FIBA_IN_GL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [kk; sg; `s:(A->bool)->bool`; `U:fiba_gl->bool`; pp0; ff0;
      `(b:(A->bool)->complex) (IMAGE (sg:A->A) P)`] FIBA_CENTRAL_CLAUSE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `y:fiba_gl` THEN DISCH_TAC THEN
      USE_THEN "c10" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* kt: the K-type *)
    MATCH_MP_TAC FIBA_CUT_KTYPE THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* cv: the archimedean algebra *)
    X_GEN_TAC `fa:fiba_ig->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC gx THEN
    ASM_CASES_TAC (mem gx) THENL
     [ALL_TAC; ASM_REWRITE_TAC[cbd_arch_conv; COMPLEX_MUL_RZERO]] THEN
    MP_TAC(ISPECL [kk; sg; `fa:fiba_ig->complex`; ff0; gx]
      FIBA_CUT_ARCH_CONV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "stab" (MP_TAC o SPEC `fa:fiba_ig->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th' ->
      USE_THEN "cv" (fun th -> REWRITE_TAC[MATCH_MP th th']))]);;

(* ========================================================================= *)
(* FIB_CONJUGATE. First for a ring automorphism sg with inverse sgi on the   *)
(* field and any family chis of K-types whose archimedean algebra is stable  *)
(* under the transport by sgi (FIBA_CONJUGATE_STABLE): sg agrees on the      *)
(* field with an element sg0 of the Galois group over the prime field, the   *)
(* transports of sg and sg0 are the same maps, and the images of a prime     *)
(* ideal under sg and sg0 are the same set. Then for the family cbd_ktypes   *)
(* k, whose algebra is stable by LS_ARCH_TRANSPORT_CUTOFF (for a general     *)
(* family the conjugate need not have a character on the algebra).           *)
(* ========================================================================= *)

let FIBA_CONJUGATE_STABLE = prove
 (`!(k:A ring) sg sgi alpha beta s0 xc U s chis N a b wt ac f.
        number_field k /\ ring_automorphism k sg /\
        ring_automorphism k sgi /\
        (!x. x IN ring_carrier k ==> sgi(sg x) = x) /\
        is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        (!fa. fa IN cbd_arch_algebra k chis
              ==> (\x. if x IN group_carrier
                                (general_linear_group(infinite_adele_ring k))
                       then fa(ring_matrix_map
                                (infinite_adele_transport (k,k) sgi) x)
                       else Cx(&0)) IN cbd_arch_algebra k chis) /\
        f IN cbd_class_space k s0 xc U s chis
               ((N,a,b),cbd_weight_type k wt,ac)
        ==> cbd_level k
              {P | prime_ideal (ring_of_integers k) P /\ IMAGE sg P IN s}
              {gx:fiba_gl |
                 gx IN group_carrier(general_linear_group(adele_ring k)) /\
                 sigma_adelic_act k sg gx IN U} /\
            (\gx:fiba_gl.
                if gx IN group_carrier(general_linear_group(adele_ring k))
                then f(sigma_adelic_act k sg gx) else Cx(&0)) IN
            cbd_class_space k s0
              (\u:fiba_ad. xc(adele_transport (k,k) sg u))
              {gx:fiba_gl |
                 gx IN group_carrier(general_linear_group(adele_ring k)) /\
                 sigma_adelic_act k sg gx IN U}
              {P | prime_ideal (ring_of_integers k) P /\ IMAGE sg P IN s}
              chis
              ((N,(\P. a(IMAGE sg P)),(\P. b(IMAGE sg P))),
               cbd_weight_type k wt,
               (\fa. ac(\x:fiba_ig.
                          if x IN group_carrier
                                   (general_linear_group
                                     (infinite_adele_ring k))
                          then fa(ring_matrix_map
                                   (infinite_adele_transport (k,k) sgi) x)
                          else Cx(&0))))`,
  let kk = `k:A ring` and sg = `sg:A->A` and sg0 = `sg0:A->A`
  and sgi = `sgi:A->A` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "au" (el 1 ths) THEN
    LABEL_TAC "aui" (el 2 ths) THEN LABEL_TAC "inv" (el 3 ths) THEN
    LABEL_TAC "sl" (el 4 ths) THEN LABEL_TAC "hc" (el 5 ths) THEN
    LABEL_TAC "lev" (el 6 ths) THEN LABEL_TAC "stab" (el 7 ths) THEN
    LABEL_TAC "mem" (el 8 ths)) THEN
  MP_TAC(ISPECL [kk; sg] FIBA_GALOIS_OF_AUTOMORPHISM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN sg0
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  MP_TAC(ISPECL [kk; sg0; sg; sgi] FIBA_GALOIS_INVERSE_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "eqi")] THEN
  MP_TAC(ISPECL [kk; sg; sg0] FIBA_TRANSPORT_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "te" (el 1 ths) THEN LABEL_TAC "se" (el 2 ths)) THEN
  MP_TAC(ISPECL [kk; sgi; `inverse (sg0:A->A)`] FIBA_TRANSPORT_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ie" o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!P:A->bool.
        prime_ideal (ring_of_integers k) P
        ==> IMAGE (sg0:A->A) P = IMAGE (sg:A->A) P`
  (LABEL_TAC "pe") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN
    MP_TAC(ISPEC kk RING_OF_INTEGERS_SUBSET) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o
      MATCH_MP PRIME_IMP_RING_IDEAL) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{P:A->bool | prime_ideal (ring_of_integers k) P /\
                 IMAGE (sg0:A->A) P IN s} =
    {P | prime_ideal (ring_of_integers k) P /\ IMAGE (sg:A->A) P IN s}`
  (LABEL_TAC "s'e") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) P` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "pe" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    REFL_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [kk; sg0; `s:(A->bool)->bool`; `U:fiba_gl->bool`]
      FIBA_CONJUGATE_LEVEL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "se" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "s'e" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [kk; sg0; `alpha:real`; `beta:real`; `s0:fiba_gl->bool`;
    `xc:fiba_ad->complex`; `U:fiba_gl->bool`; `s:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`; `N:A->bool`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `\P:A->bool. (a:(A->bool)->complex) (IMAGE (sg:A->A) P)`;
    `\P:A->bool. (b:(A->bool)->complex) (IMAGE (sg:A->A) P)`;
    `wt:int`; `ac:(fiba_ig->complex)->complex`; `f:fiba_gl->complex`]
   FIBA_CONJUGATE_GALOIS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "ie" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "stab" ACCEPT_TAC;
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      USE_THEN "pe" (fun th ->
        FIRST_ASSUM(fun th' -> REWRITE_TAC[MATCH_MP th th']))];
    USE_THEN "se" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "te" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ie" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "s'e" (fun th -> REWRITE_TAC[th])]);;

(* The archimedean algebra of the K-types cbd_ktypes k is stable under the   *)
(* transport by a ring automorphism (LS_ARCH_TRANSPORT_CUTOFF for the        *)
(* element of the Galois group over the prime field with the same values).   *)

let FIBA_KTYPES_STABLE = prove
 (`!(k:A ring) sgi.
        number_field k /\ ring_automorphism k sgi
        ==> !fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
                 ==> (\x. if x IN group_carrier
                                   (general_linear_group
                                     (infinite_adele_ring k))
                          then fa(ring_matrix_map
                                   (infinite_adele_transport (k,k) sgi) x)
                          else Cx(&0)) IN
                     cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `fa:fiba_ig->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sgi:A->A`] FIBA_GALOIS_OF_AUTOMORPHISM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg0:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sgi:A->A`; `sg0:A->A`] FIBA_TRANSPORT_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `sg0:A->A`;
    `fa:fiba_ig->complex`] LS_ARCH_TRANSPORT_CUTOFF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

let FIB_CONJUGATE = prove
 (`!(k:A ring) sg sgi alpha beta s0 xc U s N a b wt ac f.
        number_field k /\ ring_automorphism k sg /\
        ring_automorphism k sgi /\
        (!x. x IN ring_carrier k ==> sgi(sg x) = x) /\
        is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s (cbd_ktypes k)
               ((N,a,b),cbd_weight_type k wt,ac)
        ==> cbd_level k
              {P | prime_ideal (ring_of_integers k) P /\ IMAGE sg P IN s}
              {gx:fiba_gl |
                 gx IN group_carrier(general_linear_group(adele_ring k)) /\
                 sigma_adelic_act k sg gx IN U} /\
            (\gx:fiba_gl.
                if gx IN group_carrier(general_linear_group(adele_ring k))
                then f(sigma_adelic_act k sg gx) else Cx(&0)) IN
            cbd_class_space k s0
              (\u:fiba_ad. xc(adele_transport (k,k) sg u))
              {gx:fiba_gl |
                 gx IN group_carrier(general_linear_group(adele_ring k)) /\
                 sigma_adelic_act k sg gx IN U}
              {P | prime_ideal (ring_of_integers k) P /\ IMAGE sg P IN s}
              (cbd_ktypes k)
              ((N,(\P. a(IMAGE sg P)),(\P. b(IMAGE sg P))),
               cbd_weight_type k wt,
               (\fa. ac(\x:fiba_ig.
                          if x IN group_carrier
                                   (general_linear_group
                                     (infinite_adele_ring k))
                          then fa(ring_matrix_map
                                   (infinite_adele_transport (k,k) sgi) x)
                          else Cx(&0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sg:A->A`; `sgi:A->A`; `alpha:real`; `beta:real`;
    `s0:fiba_gl->bool`; `xc:fiba_ad->complex`; `U:fiba_gl->bool`;
    `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`; `N:A->bool`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`; `wt:int`;
    `ac:(fiba_ig->complex)->complex`; `f:fiba_gl->complex`]
   FIBA_CONJUGATE_STABLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC FIBA_KTYPES_STABLE THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* FIB_CONJUGATE_CHARACTER: the conjugate of a Hecke character by a ring     *)
(* automorphism is a Hecke character (HECKE_CHARACTER_ADELE_TRANSPORT for    *)
(* the element of the Galois group over the prime field with the same        *)
(* values), with the same modulus (the transport keeps the idele norm), and  *)
(* positive on the ideles with finite part 1 if the character is (the        *)
(* transport keeps the finite part 1).                                       *)
(* ========================================================================= *)

let FIB_CONJUGATE_CHARACTER = prove
 (`!(k:A ring) sg xc.
        number_field k /\ ring_automorphism k sg /\ hecke_character k xc
        ==> hecke_character k (\u:fiba_ad. xc(adele_transport (k,k) sg u)) /\
            (!md. has_modulus k xc md
                  ==> has_modulus k
                        (\u:fiba_ad. xc(adele_transport (k,k) sg u)) md) /\
            (cbd_xi_positive k xc
             ==> cbd_xi_positive k
                   (\u:fiba_ad. xc(adele_transport (k,k) sg u)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_OF_AUTOMORPHISM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg0:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `sg0:A->A`] FIBA_TRANSPORT_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(el 1 (CONJUNCTS th))]) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg0:A->A`] FIBA_SIGMA_ACTION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "z" o el 2 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg0:A->A`] FIBA_TRANSPORT_01) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "t1" o el 3 o CONJUNCTS) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `sg0:A->A`;
      `xc:fiba_ad->complex`] HECKE_CHARACTER_ADELE_TRANSPORT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[o_DEF]];
    X_GEN_TAC `md:real` THEN REWRITE_TAC[has_modulus] THEN
    DISCH_THEN(LABEL_TAC "hm") THEN
    X_GEN_TAC `z:fiba_ad` THEN DISCH_TAC THEN
    USE_THEN "z" (MP_TAC o SPEC `z:fiba_ad`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "hm" (MP_TAC o SPEC `adele_transport (k:A ring,k) sg0 z`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_xi_positive] THEN DISCH_THEN(LABEL_TAC "hp") THEN
    X_GEN_TAC `z:fiba_ad` THEN STRIP_TAC THEN
    USE_THEN "hp" MATCH_MP_TAC THEN
    USE_THEN "z" (MP_TAC o SPEC `z:fiba_ad`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)])] THEN
    ASM_REWRITE_TAC[adele_transport]]);;

(* ========================================================================= *)
(* The conjugate of a table: the cuspidal clause (a nonzero member has a     *)
(* nonzero conjugate, in the class space of the conjugate table by FIB_      *)
(* CONJUGATE) and the spherical clause (the cut-off transport by sg of an    *)
(* accepted factor is accepted, LS_TRANSPORT_ACCEPTED, and its transport by  *)
(* the inverse is the factor itself: an element of the algebra is 0 off GL2  *)
(* of the infinite adeles).                                                  *)
(* ========================================================================= *)

(* The same statement as CBD_ARCH_ALGEBRA_ZERO_OFF of                        *)
(* FLT/cbd_cmp_lower.ml, which is loaded after this one.                     *)

let FIBA_ARCH_ALGEBRA_ZERO_OFF = prove
 (`!(k:A ring) chis fa x.
     fa IN cbd_arch_algebra k chis /\
     ~(x IN group_carrier(general_linear_group(infinite_adele_ring k)))
     ==> fa x = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_type_of_char;
              arch_factor_dual_cut_submodule; arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let FIBA_CONJUGATE_NONZERO = prove
 (`!(k:A ring) sg s0 xc U s chis N a b chi ac (f:fiba_gl->complex).
        number_field k /\ ring_automorphism k sg /\
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        ~(f = (\gx. Cx(&0)))
        ==> ~((\gx. if gx IN group_carrier
                              (general_linear_group(adele_ring k))
                    then f(sigma_adelic_act k sg gx) else Cx(&0)) =
              (\gx. Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "mem" (el 2 ths) THEN MP_TAC(el 3 ths)) THEN
  REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `g0:fiba_gl`) THEN
  SUBGOAL_THEN
   `(g0:fiba_gl) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "mem" (fun th ->
      MP_TAC(SPEC `g0:fiba_gl`
       (el 3 (CONJUNCTS(GEN_REWRITE_RULE I [FIBA_MEMBER] th))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_OF_AUTOMORPHISM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg0:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `sg0:A->A`] FIBA_TRANSPORT_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(el 2 (CONJUNCTS th))]) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg0:A->A`] FIBA_SIGMA_ACTION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `g0:fiba_gl` o CONJUNCT1) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  EXISTS_TAC `sigma_adelic_act (k:A ring) (inverse sg0) g0` THEN
  ASM_REWRITE_TAC[]);;

let FIBA_TABLE_CUSPIDAL = prove
 (`!(k:A ring) sg sgi xc N a b wt ac.
        number_field k /\ ring_automorphism k sg /\
        ring_automorphism k sgi /\
        (!x. x IN ring_carrier k ==> sgi(sg x) = x) /\
        hecke_character k xc /\
        cbd_cuspidal k xc (cbd_ktypes k) ((N,a,b),cbd_weight_type k wt,ac)
        ==> cbd_cuspidal k (\u:fiba_ad. xc(adele_transport (k,k) sg u))
              (cbd_ktypes k)
              ((N,(\P. a(IMAGE sg P)),(\P. b(IMAGE sg P))),
               cbd_weight_type k wt,
               (\fa. ac(\x:fiba_ig.
                          if x IN group_carrier
                                   (general_linear_group
                                     (infinite_adele_ring k))
                          then fa(ring_matrix_map
                                   (infinite_adele_transport (k,k) sgi) x)
                          else Cx(&0))))`,
  let lev' =
   `{gx:fiba_gl |
      gx IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
      sigma_adelic_act k sg gx IN U}`
  and bad' =
   `{P:A->bool | prime_ideal (ring_of_integers k) P /\
                 IMAGE (sg:A->A) P IN s}`
  and fcut =
   `\gx:fiba_gl.
       if gx IN group_carrier(general_linear_group(adele_ring (k:A ring)))
       then (f:fiba_gl->complex)(sigma_adelic_act k sg gx) else Cx(&0)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths] THEN
    MP_TAC(el 5 ths)) THEN
  GEN_REWRITE_TAC LAND_CONV [cbd_cuspidal] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:fiba_gl->bool`
   (X_CHOOSE_THEN `s:(A->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ne")))) THEN
  GEN_REWRITE_TAC I [cbd_cuspidal] THEN
  MAP_EVERY EXISTS_TAC [lev'; bad'] THEN
  MATCH_MP_TAC(MESON[]
   `(?al be d. sl al be d) /\ (!al be d. sl al be d ==> lv /\ nz al be d)
    ==> lv /\ (!al be (d:fiba_gl->bool). sl (al:real) (be:real) d
                                         ==> nz al be d)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EXISTS_IS_SLAB_FUNDAMENTAL_DOMAIN THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`alpha:real`; `beta:real`; `s0:fiba_gl->bool`] THEN
  DISCH_TAC THEN
  USE_THEN "ne" (MP_TAC o SPECL
   [`alpha:real`; `beta:real`; `s0:fiba_gl->bool`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV
   [SET_RULE
     `~(t SUBSET {z}) <=> ?x:fiba_gl->complex. x IN t /\ ~(x = z)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:fiba_gl->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sg:A->A`; `sgi:A->A`; `alpha:real`; `beta:real`;
    `s0:fiba_gl->bool`; `xc:fiba_ad->complex`; `U:fiba_gl->bool`;
    `s:(A->bool)->bool`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`; `wt:int`; `ac:(fiba_ig->complex)->complex`;
    `f:fiba_gl->complex`] FIB_CONJUGATE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC I
   [SET_RULE
     `~(t SUBSET {z}) <=> ?x:fiba_gl->complex. x IN t /\ ~(x = z)`] THEN
  EXISTS_TAC fcut THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sg:A->A`; `s0:fiba_gl->bool`; `xc:fiba_ad->complex`;
    `U:fiba_gl->bool`; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `cbd_weight_type (k:A ring) wt`; `ac:(fiba_ig->complex)->complex`;
    `f:fiba_gl->complex`] FIBA_CONJUGATE_NONZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

let FIBA_TABLE_SPHERICAL = prove
 (`!(k:A ring) sg sgi N a b a' b' wt ac.
        number_field k /\ ring_automorphism k sg /\
        ring_automorphism k sgi /\
        (!x. x IN ring_carrier k ==> sgi(sg x) = x) /\
        cbd_table_spherical k (cbd_ktypes k)
          ((N,a,b),cbd_weight_type k wt,ac)
        ==> cbd_table_spherical k (cbd_ktypes k)
              ((N,a',b'),cbd_weight_type k wt,
               (\fa. ac(\x:fiba_ig.
                          if x IN group_carrier
                                   (general_linear_group
                                     (infinite_adele_ring k))
                          then fa(ring_matrix_map
                                   (infinite_adele_transport (k,k) sgi) x)
                          else Cx(&0))))`,
  let kk = `k:A ring` and sg = `sg:A->A` and sg0 = `sg0:A->A`
  and sgi = `sgi:A->A` and fa = `fa:fiba_ig->complex` in
  let fa' =
   `\x:fiba_ig.
       if x IN group_carrier(general_linear_group(infinite_adele_ring k))
       then (fa:fiba_ig->complex)
              (ring_matrix_map (infinite_adele_transport (k:A ring,k) sg0) x)
       else Cx(&0)` in
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_table_spherical] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths] THEN
    X_CHOOSE_THEN fa (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) (el 4 ths)) THEN
  MP_TAC(ISPECL [kk; sg] FIBA_GALOIS_OF_AUTOMORPHISM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN sg0
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  MP_TAC(ISPECL [kk; sg0; sg; sgi] FIBA_GALOIS_INVERSE_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "eqi")] THEN
  MP_TAC(ISPECL [kk; sgi; `inverse (sg0:A->A)`] FIBA_TRANSPORT_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)])] THEN
  MP_TAC(ISPECL [kk; sg0] FIBA_GALOIS_BASICS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [kk; sg0] FIBA_SIGMA_ARCH_PUSHFORWARD) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mi2" o el 4 o CONJUNCTS) THEN
  MP_TAC(ISPECL [kk; `inverse (sg0:A->A)`] FIBA_SIGMA_ARCH_PUSHFORWARD) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mg" o MATCH_MP FIBA_AUTOMORPHISM_CARRIER o
    CONJUNCT1) THEN
  EXISTS_TAC fa' THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; kk; `I:A->A`; sg0; fa]
     LS_TRANSPORT_ACCEPTED) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED;
                   RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x:fiba_ig.
        if x IN group_carrier(general_linear_group(infinite_adele_ring k))
        then if ring_matrix_map
                  (infinite_adele_transport (k:A ring,k) (inverse sg0)) x IN
                group_carrier(general_linear_group(infinite_adele_ring k))
             then (fa:fiba_ig->complex)
                    (ring_matrix_map (infinite_adele_transport (k,k) sg0)
                       (ring_matrix_map
                          (infinite_adele_transport (k,k) (inverse sg0)) x))
             else Cx(&0)
        else Cx(&0)) = fa`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:fiba_ig` THEN
  COND_CASES_TAC THENL
   [USE_THEN "mg" (MP_TAC o SPEC `x:fiba_ig`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "mi2" (MP_TAC o SPEC `x:fiba_ig`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [kk; `cbd_ktypes (k:A ring)`; fa; `x:fiba_ig`]
      FIBA_ARCH_ALGEBRA_ZERO_OFF) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      UNDISCH_TAC `(fa:fiba_ig->complex) IN cbd_arch_accepted (k:A ring)` THEN
      SIMP_TAC[cbd_arch_accepted; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC]]);;

(* ========================================================================= *)
(* The statement of FIB_CONJUGATE_TABLE with one more hypothesis, the        *)
(* transport identity of the left Casimir operator: for every infinite place *)
(* w and every element fa of the archimedean algebra of cbd_ktypes k there   *)
(* is an infinite place w' such that the cut-off of (cut-off left Casimir at *)
(* w of fa) o (transport by sgi) is the cut-off left Casimir at w' of the    *)
(* cut-off of fa o (transport by sgi). (It holds: w' is the place of the     *)
(* embedding of w composed with sgi; at the complex places where the chosen  *)
(* embedding of w' is the conjugate one the left Casimir operator turns into *)
(* its conjugate, which agrees with it on the algebra by ARCH_LEFT_CASIMIR_  *)
(* BAR_EQ_ALGEBRA. Not proved in this file: FIBC_CASIMIR_TRANSPORT of        *)
(* FLT/cbd_fib_table.ml.) The Casimir clause then is the clause of the       *)
(* table at (w', the transported factor), which is in the algebra by         *)
(* FIBA_KTYPES_STABLE.                                                       *)
(* ========================================================================= *)

let FIBA_TABLE_MODULO_TRANSPORT = prove
 (`!(k:A ring) sg sgi xc N a b wt ac.
        number_field k /\ ring_automorphism k sg /\
        ring_automorphism k sgi /\
        (!x. x IN ring_carrier k ==> sgi(sg x) = x) /\
        hecke_character k xc /\ cbd_weight_type k wt IN (cbd_ktypes k) /\
        cbd_cuspidal k xc (cbd_ktypes k) ((N,a,b),cbd_weight_type k wt,ac) /\
        (!w fa. w IN infinite_places k /\
                fa IN cbd_arch_algebra k (cbd_ktypes k)
                ==> ?w'. w' IN infinite_places k /\
                         (\x:fiba_ig.
                             if x IN group_carrier
                                      (general_linear_group
                                        (infinite_adele_ring k))
                             then if ring_matrix_map
                                       (infinite_adele_transport (k,k) sgi)
                                       x IN
                                     group_carrier
                                      (general_linear_group
                                        (infinite_adele_ring k))
                                  then arch_left_casimir k w fa
                                        (ring_matrix_map
                                          (infinite_adele_transport (k,k)
                                             sgi) x)
                                  else Cx(&0)
                             else Cx(&0)) =
                         (\x:fiba_ig.
                             if x IN group_carrier
                                      (general_linear_group
                                        (infinite_adele_ring k))
                             then arch_left_casimir k w'
                                   (\y:fiba_ig.
                                       if y IN group_carrier
                                                (general_linear_group
                                                  (infinite_adele_ring k))
                                       then fa(ring_matrix_map
                                                (infinite_adele_transport
                                                   (k,k) sgi) y)
                                       else Cx(&0)) x
                             else Cx(&0)))
        ==> cbd_cuspidal k (\u:fiba_ad. xc(adele_transport (k,k) sg u))
              (cbd_ktypes k)
              ((N,(\P. a(IMAGE sg P)),(\P. b(IMAGE sg P))),
               cbd_weight_type k wt,
               (\fa. ac(\x:fiba_ig.
                          if x IN group_carrier
                                   (general_linear_group
                                     (infinite_adele_ring k))
                          then fa(ring_matrix_map
                                   (infinite_adele_transport (k,k) sgi) x)
                          else Cx(&0)))) /\
            (cbd_table_spherical k (cbd_ktypes k)
               ((N,a,b),cbd_weight_type k wt,ac)
             ==> cbd_table_spherical k (cbd_ktypes k)
                   ((N,(\P. a(IMAGE sg P)),(\P. b(IMAGE sg P))),
                    cbd_weight_type k wt,
                    (\fa. ac(\x:fiba_ig.
                               if x IN group_carrier
                                        (general_linear_group
                                          (infinite_adele_ring k))
                               then fa(ring_matrix_map
                                        (infinite_adele_transport (k,k) sgi)
                                        x)
                               else Cx(&0))))) /\
            (!lam. cbd_table_casimir k (cbd_ktypes k)
                     ((N,a,b),cbd_weight_type k wt,ac) lam
                   ==> cbd_table_casimir k (cbd_ktypes k)
                         ((N,(\P. a(IMAGE sg P)),(\P. b(IMAGE sg P))),
                          cbd_weight_type k wt,
                          (\fa. ac(\x:fiba_ig.
                                     if x IN group_carrier
                                              (general_linear_group
                                                (infinite_adele_ring k))
                                     then fa(ring_matrix_map
                                              (infinite_adele_transport
                                                 (k,k) sgi) x)
                                     else Cx(&0)))) lam)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths; el 6 ths] THEN
    LABEL_TAC "tr" (el 7 ths)) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIBA_TABLE_CUSPIDAL THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `sg:A->A`; `sgi:A->A`; `N:A->bool`;
      `a:(A->bool)->complex`; `b:(A->bool)->complex`;
      `\P:A->bool. (a:(A->bool)->complex) (IMAGE (sg:A->A) P)`;
      `\P:A->bool. (b:(A->bool)->complex) (IMAGE (sg:A->A) P)`;
      `wt:int`; `ac:(fiba_ig->complex)->complex`] FIBA_TABLE_SPHERICAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    X_GEN_TAC `lam:complex` THEN REWRITE_TAC[cbd_table_casimir] THEN
    DISCH_THEN(LABEL_TAC "cas") THEN
    MAP_EVERY X_GEN_TAC [`w:A->real`; `fa:fiba_ig->complex`] THEN
    STRIP_TAC THEN
    USE_THEN "tr" (MP_TAC o SPECL [`w:A->real`; `fa:fiba_ig->complex`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w':A->real`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "cas" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `sgi:A->A`] FIBA_KTYPES_STABLE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* End of the file: the type abbreviations of this file are removed, the     *)
(* interface and the flag of the type inventions are restored.               *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "fiba_ad";;
remove_type_abbrev "fiba_gl";;
remove_type_abbrev "fiba_fa";;
remove_type_abbrev "fiba_ia";;
remove_type_abbrev "fiba_ig";;
remove_type_abbrev "fiba_lf";;

the_interface := cbd_fib_conjugate_saved_interface;;
type_invention_error := cbd_fib_conjugate_saved_tie;;
