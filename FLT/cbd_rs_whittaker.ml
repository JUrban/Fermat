(* ========================================================================= *)
(* Whittaker functions of the members of class spaces (Langlands-Tunnell):   *)
(* the laws, the Fourier coefficients along the unipotent group,             *)
(* Parseval's formula, the nonvanishing, and the enlargement of the bad      *)
(* set of a level.                                                           *)
(*                                                                           *)
(* Notation: A = adele_ring k, GA = GL2(A), n(x) = [1 x; 0 1], z(u) =        *)
(* [u 0; 0 u], d(a) = [a 0; 0 1], psi = standard_adelic_character k, BOX =   *)
(* cbd_box_measure k (the Haar measure of A on the adelic box of an integral *)
(* basis, scaled to mass 1), W(f,gx) = cbd_whittaker k f gx = the integral   *)
(* for BOX of f(n(x) gx) * psi(-x). A member f of a class space              *)
(* cbd_class_space k s0 xc U s chis tb is continuous on GA, 0 off GA, left   *)
(* invariant under GL2(k), has the central character xc, is right invariant  *)
(* under U and has constant term 0 for BOX (RSWA_MEMBER_FACTS).              *)
(*                                                                           *)
(*   RS_WHITTAKER_UNIPOTENT    W(f, n(x) gx) = psi x * W(f,gx)               *)
(*   RS_WHITTAKER_CENTRE       W(f, z(u) gx) = xc u * W(f,gx)                *)
(*   RS_WHITTAKER_TRANSLATE    W of the cut-off right translate of ANY f by  *)
(*                             h at gx is W(f, gx h)                         *)
(*   RS_WHITTAKER_INVARIANT    W(f, gx y) = W(f,gx) for y in U               *)
(*   RS_WHITTAKER_CONTINUOUS   gx |-> W(f,gx) is continuous on GA            *)
(*   RS_WHITTAKER_VSUM         the Whittaker coefficient (written out)       *)
(*                             of a finite linear combination                *)
(*                             of members is the combination of theirs       *)
(*   RS_WHITTAKER_FOURIER_COEFFICIENT  the coefficient of x |-> f(n(x) gx)   *)
(*                             at al in k is 0 for al = 0 and W(f, d(al) gx) *)
(*                             otherwise                                     *)
(*   RS_WHITTAKER_PARSEVAL     the sum over al in k, al not 0, of            *)
(*                             W(f1, d(al) gx) * cnj(W(f2, d(al) gx)) is the *)
(*                             integral for BOX of f1(n(x) gx) *             *)
(*                             cnj(f2(n(x) gx)) (unordered sum)              *)
(*   RS_WHITTAKER_NONZERO      a member that is not 0 has a nonzero          *)
(*                             Whittaker coefficient at some gx in GA        *)
(*   RS_LEVEL_ENLARGE          a level for the bad set s is a level for      *)
(*                             every finite set of nonzero primes s' that    *)
(*                             contains s                                    *)
(*   RS_MEMBER_ENLARGE         a member at (U,s) is a member at (U,s')       *)
(*   RS_STANDARD_CHARACTER_RATIONAL  no nonzero prime of the rationals       *)
(*                             contains the different (it is the unit ideal) *)
(*                                                                           *)
(* Route. The measure BOX is the measure n of the box lemmas of FLT/         *)
(* thetawhittaker.ml at the Haar measure and the integral basis chosen by    *)
(* the choice operator (RSWA_BOX_CHOICE): it is carried by the box, a subset *)
(* of a compact set, with mass 1, and continuous functions are integrable.   *)
(* An integral depends on the values on the carrier only (MEASURE_INTEGRAL_  *)
(* EQ_ON), which gives TRANSLATE, INVARIANT and CENTRE from the properties   *)
(* of a member. The integral for BOX of a continuous function that is        *)
(* periodic under k does not change under translation (RSWA_BOX_INTEGRAL_    *)
(* TRANSLATE: the box is a fundamental domain of k in A, THAV_FUNDAMENTAL_   *)
(* DOMAIN_INTEGRAL_TRANSLATE) nor under multiplication by a nonzero element  *)
(* of k (ADELIC_BOX_COND_INTEGRAL_MUL_ADELE_MAP, FLT/adelicpoisson.ml):      *)
(* these give UNIPOTENT and FOURIER_COEFFICIENT (d(al) n(x) = n(al x) d(al)  *)
(* and the left invariance under d(al)). CONTINUOUS and VSUM are CONTINUOUS_ *)
(* MAP_WHITTAKER_COEFFICIENT and WHITTAKER_COEFFICIENT_VSUM_CONTINUOUS       *)
(* (FLT/automorphic.ml) at BOX. The function x |-> f(n(x) gx) is             *)
(* continuous, periodic under k and invariant under translation by a         *)
(* neighbourhood of 0 in the finite adeles (RSWA_UNIPOTENT_FINITE_LEVEL: the *)
(* conjugates gx^-1 n((0,y)) gx lie in U for y near 0, because U is open in  *)
(* the finite subgroup), so that PARSEVAL and NONZERO follow from the two    *)
(* statements ADELIC_BOX_PARSEVAL_FINITE_LEVEL and                           *)
(* ADELIC_BOX_FOURIER_UNIQUE_FINITE_LEVEL (FLT/cbd_rs_parseval.ml),          *)
(* whose coefficients are the ones of FOURIER_COEFFICIENT. LEVEL_ENLARGE is  *)
(* logic on cbd_level (at the new primes any local set serves);              *)
(* MEMBER_ENLARGE follows from it and GPS_SHRINK                             *)
(* (FLT/cbd_gps_domain.ml).                                                  *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is           *)
(* restored at the end; type_invention_error is on for the text.             *)
(*                                                                           *)
(* RS_STANDARD_CHARACTER_RATIONAL uses NUMBER_FIELD_DISCRIMINANT_DEGREE_1    *)
(* and NUMBER_FIELD_DIFFERENT_EQ_CARRIER of the tree. The first section      *)
(* holds the general lemmas; the other lemmas have the prefix RSWA_.         *)
(*                                                                           *)
(* FLT/cbd_rs_whittaker_base.ml has RS_WHITTAKER_NONZERO_BASE (it needs      *)
(* FLT/cbd_rs_unramified.ml).                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 41 theorems of this file are kept.  *)

let cbd_rs_whittaker_saved_tie = !type_invention_error;;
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
(* RSO_INTEGRAL_EQ_ON.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_rs_orthtranslates.ml";;
(* GPS_SHRINK, for RS_MEMBER_ENLARGE.                                        *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* ADELIC_BOX_PARSEVAL_FINITE_LEVEL, ADELIC_BOX_FOURIER_UNIQUE_FINITE_LEVEL. *)
type_invention_error := false;;
needs "FLT/cbd_rs_parseval.ml";;
type_invention_error := true;;

let cbd_rs_whittaker_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviations of three types, for this file only (removed at its end):    *)
(* the adeles of k, the finite adeles, and the elements of the fraction      *)
(* field of the completion of the integers of k at a prime.                  *)

new_type_abbrev("rswa_ad",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rswa_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("rswa_lf",`:(num->A->bool)#(num->A->bool)->bool`);;

(* Witnesses for existential quantifiers by the names of free variables of   *)
(* the goal (after MATCH_MP_TAC with a lemma on members of class spaces).    *)

let RSWA_EXISTS_TAC (names:string list) : tactic =
  fun (asl,w as gl) ->
    let fvs = freesl (w :: map (concl o snd) asl) in
    let v n = find (fun x -> fst(dest_var x) = n) fvs in
    MAP_EVERY (fun n -> EXISTS_TAC (v n)) names gl;;

(* Identities of rings, with the conditions on the carrier discharged from   *)
(* the assumptions (after the local function RR of WHITTAKER_COEFFICIENT_    *)
(* UNIPOTENT_MUL, FLT/automorphic.ml).                                       *)

let RSWA_RING_TAC (tm:term) : tactic =
  let th = RING_RULE tm in
  MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);;

(* A theorem specialized to free variables of the goal, given by their       *)
(* names, passed to a theorem tactic.                                        *)

let RSWA_INST_TAC (names:string list) (th:thm) (ttac:thm_tactic) : tactic =
  fun (asl,w as gl) ->
    let fvs = freesl (w :: map (concl o snd) asl) in
    let v n = find (fun x -> fst(dest_var x) = n) fvs in
    ttac (ISPECL (map v names) th) gl;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two unipotent matrices in front of a matrix: n(a) (n(b) g) = n(a + b)     *)
(* g.                                                                        *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_UNIPOTENT_UNIPOTENT = prove
 (`!(r:B ring) a b (m:B^2^2).
        a IN ring_carrier r /\ b IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_mul r
              (ring_mat2 (ring_1 r) a (ring_0 r) (ring_1 r))
              (ring_matrix_mul r
                (ring_mat2 (ring_1 r) b (ring_0 r) (ring_1 r)) m) =
            ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_add r a b) (ring_0 r) (ring_1 r))
              m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MAT2; RING_0; RING_1] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `a:B`; `b:B`]
    GENERAL_LINEAR_GROUP_UNIPOTENT_MUL) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The image of a number field in its adeles is a subgroup of the            *)
(* additive group.                                                           *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_OF_IMAGE_ADELE_MAP = prove
 (`!k:A ring.
        number_field k
        ==> IMAGE (adele_map k) (ring_carrier k) subgroup_of
            ring_additive_group(adele_ring k)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `ring_additive_group (k:A ring)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP];
    REWRITE_TAC[GSYM(CONJUNCT1 RING_ADDITIVE_GROUP); CARRIER_SUBGROUP_OF]]);;

(* ------------------------------------------------------------------------- *)
(* The integral over the adelic box, for the conditional measure of a Haar   *)
(* measure, of a measurable function that is periodic under k does not       *)
(* change under a translation by an adele (the box is a fundamental domain   *)
(* of k in the adeles).                                                      *)
(* ------------------------------------------------------------------------- *)

let ADELIC_BOX_COND_INTEGRAL_ADD = prove
 (`!(k:A ring) hm wb (f:rswa_ad->complex) y.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        measure_measurable hm f /\
        (!q x. q IN ring_carrier k /\ x IN ring_carrier(adele_ring k)
               ==> f(ring_add (adele_ring k) (adele_map k q) x) = f x) /\
        y IN ring_carrier(adele_ring k)
        ==> measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\x. f(ring_add (adele_ring k) x y)) =
            measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb))) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rswa_ad measure_space`; `wb:num->A`;
    `measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                   (restrict_measure hm (adelic_box k wb))`]
   THWH_ADELIC_BOX_MEASURE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `adelic_box (k:A ring) wb IN measure_sets hm` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (restrict_measure hm (adelic_box (k:A ring) wb))
      (\x. (f:rswa_ad->complex)(ring_add (adele_ring k) y x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RSO_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
    X_GEN_TAC `x:rswa_ad` THEN
    REWRITE_TAC[adelic_box; IN_ELIM_THM] THEN STRIP_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group(adele_ring (k:A ring))`;
    `hm:rswa_ad measure_space`;
    `IMAGE (adele_map (k:A ring)) (ring_carrier k)`;
    `adelic_box (k:A ring) wb`;
    `f:rswa_ad->complex`; `y:rswa_ad`]
   THAV_FUNDAMENTAL_DOMAIN_INTEGRAL_TRANSLATE) THEN
  REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMAGE_ADELE_MAP; COUNTABLE_IMAGE;
               NUMBER_FIELD_CARRIER_COUNTABLE; FORALL_IN_IMAGE;
               IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC ADELIC_BOX_FUNDAMENTAL_DOMAIN) THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* The finite adelic subgroup of GL_N of the adeles is the kernel of the     *)
(* projection to GL_N of the infinite adeles, so it is stable under          *)
(* conjugation.                                                              *)
(* ------------------------------------------------------------------------- *)

let IN_FINITE_ADELIC_GL_SUBGROUP = prove
 (`!(k:A ring) (c:rswa_ad^N^N).
        c IN finite_adelic_gl_subgroup k <=>
        c IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_matrix_map FST c = ring_matrix_1 (infinite_adele_ring k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `(c:rswa_ad^N^N) IN group_carrier(general_linear_group(adele_ring k))` THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; ring_matrix_1; LAMBDA_BETA] THEN
  MESON_TAC[]);;

let FINITE_ADELIC_GL_SUBGROUP_CONJUGATE = prove
 (`!(k:A ring) (gx:rswa_ad^N^N) c.
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        c IN finite_adelic_gl_subgroup k
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_inv (adele_ring k) gx)
              (ring_matrix_mul (adele_ring k) c gx) IN
            finite_adelic_gl_subgroup k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_FINITE_ADELIC_GL_SUBGROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring(k:A ring)`;
    `finite_adele_ring(ring_of_integers(k:A ring))`]
   RING_HOMOMORPHISM_FST) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
  REWRITE_TAC[GSYM adele_ring; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  MP_TAC(ISPEC
   `general_linear_group(adele_ring (k:A ring)):(rswa_ad^N^N)group`
   GROUP_INV) THEN
  MP_TAC(ISPEC
   `general_linear_group(adele_ring (k:A ring)):(rswa_ad^N^N)group`
   GROUP_MUL) THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):
     (((A->complex)->complex)^N^N)group`;
    `ring_matrix_map FST (gx:rswa_ad^N^N):((A->complex)->complex)^N^N`]
   GROUP_MUL_LID) THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):
     (((A->complex)->complex)^N^N)group`;
    `ring_matrix_map FST (gx:rswa_ad^N^N):((A->complex)->complex)^N^N`]
   GROUP_MUL_LINV) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP);
              CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_matrix_inv (adele_ring (k:A ring)) (gx:rswa_ad^N^N) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k) (c:rswa_ad^N^N) gx IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_map FST (gx:rswa_ad^N^N) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* The measure of the box, cbd_box_measure k.                                *)
(* ========================================================================= *)

(* The Haar measure and the integral basis in its definition, chosen by the  *)
(* choice operator, exist.                                                   *)

let RSWA_BOX_CHOICE = prove
 (`!k:A ring.
        number_field k
        ==> haar_measure (ring_additive_group(adele_ring k))
              (adele_topology k)
              (@m. haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology k) m) /\
            free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
              (extension_degree (subfield_generated k {},k) I)
              (@w. free_basis (integer_ring,ring_of_integers k)
                     (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN CONV_TAC SELECT_CONV THENL
   [MATCH_MP_TAC ADELE_RING_HAAR_EXISTS;
    MATCH_MP_TAC RING_OF_INTEGERS_FREE] THEN
  ASM_REWRITE_TAC[]);;

let rswa_hm =
 `@m:rswa_ad measure_space.
     haar_measure (ring_additive_group(adele_ring (k:A ring)))
                  (adele_topology k) m`;;

let rswa_wb =
 `@w:num->A.
     free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int k)
                (extension_degree (subfield_generated k {},k) I) w`;;

(* Open sets meet the box in measurable sets (any Haar measure, any basis).  *)

let RSWA_BOX_TRACE = prove
 (`!(k:A ring) hm wb (u:rswa_ad->bool).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        open_in (adele_topology k) u
        ==> {x | x IN adelic_box k wb /\ x IN u} IN
            measure_sets
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`; `hm:rswa_ad measure_space`]
    THWH_ADELIC_BOX_HAAR_MEASURE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `adelic_box (k:A ring) wb IN measure_sets hm` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; REAL_LT_INV_EQ; RESTRICT_MEASURE;
               IN_ELIM_THM] THEN
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  SUBGOAL_THEN
   `{x:rswa_ad | x IN adelic_box (k:A ring) wb /\ x IN u} =
    adelic_box k wb INTER u`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC BOREL_IN_INTER THEN
  ASM_SIMP_TAC[OPEN_IMP_BOREL_IN; BOREL_IN_ADELIC_BOX]);;

(* The measure is carried by the box, a subset of the adeles and of a        *)
(* compact set, has finite total mass, and open sets meet its carrier in     *)
(* measurable sets: the hypotheses on the measure of the two theorems of     *)
(* FLT/automorphic.ml on Whittaker coefficients.                             *)

let RSWA_BOX_MEASURE = prove
 (`!k:A ring.
        number_field k
        ==> measure_carrier(cbd_box_measure k) SUBSET
            ring_carrier(adele_ring k) /\
            measure_carrier(cbd_box_measure k) IN
            measure_finite(cbd_box_measure k) /\
            (?c. compact_in (adele_topology k) c /\
                 measure_carrier(cbd_box_measure k) SUBSET c) /\
            (!u. open_in (adele_topology k) u
                 ==> {x | x IN measure_carrier(cbd_box_measure k) /\ x IN u} IN
                     measure_sets(cbd_box_measure k))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_BOX_CHOICE) THEN
  MP_TAC(ISPECL [`k:A ring`; rswa_hm; rswa_wb; `cbd_box_measure (k:A ring)`]
    THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[cbd_box_measure]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC THWH_ADELIC_BOX_COMPACT_SUBSET THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `u:rswa_ad->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[cbd_box_measure] THEN MATCH_MP_TAC RSWA_BOX_TRACE THEN
    ASM_REWRITE_TAC[]]);;

let RSWA_BOX_CARRIER = prove
 (`!(k:A ring) x.
        number_field k /\ x IN measure_carrier(cbd_box_measure k)
        ==> x IN ring_carrier(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RSWA_BOX_MEASURE) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

(* Continuous functions are integrable.                                      *)

let RSWA_BOX_INTEGRABLE_CONTINUOUS = prove
 (`!(k:A ring) (G:rswa_ad->complex).
        number_field k /\ continuous_map (adele_topology k,euclidean) G
        ==> measure_integrable (cbd_box_measure k) G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_BOX_CHOICE) THEN
  MATCH_MP_TAC THWH_ADELIC_BOX_INTEGRABLE_CONTINUOUS THEN
  REPEAT(FIRST(map EXISTS_TAC [`k:A ring`; rswa_hm; rswa_wb])) THEN
  ASM_REWRITE_TAC[cbd_box_measure]);;

(* The integral of a continuous function that is periodic under k does not   *)
(* change under translation; the integral of a function that is periodic     *)
(* under k does not change under multiplication by a nonzero element of k.   *)

let RSWA_BOX_INTEGRAL_TRANSLATE = prove
 (`!(k:A ring) (G:rswa_ad->complex) y.
        number_field k /\ continuous_map (adele_topology k,euclidean) G /\
        (!q x. q IN ring_carrier k /\ x IN ring_carrier(adele_ring k)
               ==> G(ring_add (adele_ring k) (adele_map k q) x) = G x) /\
        y IN ring_carrier(adele_ring k)
        ==> measure_integral (cbd_box_measure k)
              (\x. G(ring_add (adele_ring k) x y)) =
            measure_integral (cbd_box_measure k) G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_BOX_CHOICE) THEN
  REWRITE_TAC[cbd_box_measure] THEN
  MATCH_MP_TAC ADELIC_BOX_COND_INTEGRAL_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC THAV_RADON_MEASURE_MEASURABLE_CONTINUOUS THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SIMP_TAC[]);;

let RSWA_BOX_INTEGRAL_DILATE = prove
 (`!(k:A ring) (G:rswa_ad->complex) a.
        number_field k /\
        (!q x. q IN ring_carrier k /\ x IN ring_carrier(adele_ring k)
               ==> G(ring_add (adele_ring k) (adele_map k q) x) = G x) /\
        a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> measure_integral (cbd_box_measure k)
              (\x. G(ring_mul (adele_ring k) (adele_map k a) x)) =
            measure_integral (cbd_box_measure k) G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_BOX_CHOICE) THEN
  REWRITE_TAC[cbd_box_measure] THEN
  MATCH_MP_TAC ADELIC_BOX_COND_INTEGRAL_MUL_ADELE_MAP THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Members of class spaces and levels: what the definitions give.            *)
(* ========================================================================= *)

(* The measure of the pins of the class spaces is cbd_box_measure k.         *)

let RSWA_PINS_BOX = prove
 (`!(k:A ring) d u hg.
        production_pins_of k d u hg
          (adelic_box k
             (@w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                    (extension_degree (subfield_generated k {},k) I) w)) =
        ((@m. haar_measure (general_linear_group(adele_ring k))
                (general_linear_topology (adele_ring k) (adele_topology k))
                m),
         d,{x | ring_unit (adele_ring k) x},u,hg,cbd_box_measure k)`,
  REWRITE_TAC[production_pins_of; cbd_box_measure]);;

(* A member is 0 off GL2 of the adeles, continuous, right invariant under    *)
(* the level, has constant term 0 for the measure of the box, is left        *)
(* invariant under GL2(k) and has the central character.                     *)

let RSWA_MEMBER_FACTS = prove
 (`!(k:A ring) s0 xc U s chis tb (f:rswa_ad^2^2->complex).
        f IN cbd_class_space k s0 xc U s chis tb
        ==> (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
                  ==> f gx = Cx(&0)) /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) f /\
            (!gx y. gx IN group_carrier(general_linear_group(adele_ring k)) /\
                    y IN U
                    ==> f(ring_matrix_mul (adele_ring k) gx y) = f gx) /\
            (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
                  ==> measure_integral (cbd_box_measure k)
                        (\x. f(ring_matrix_mul (adele_ring k)
                                 (ring_mat2 (ring_1(adele_ring k)) x
                                    (ring_0(adele_ring k))
                                    (ring_1(adele_ring k))) gx)) =
                      Cx(&0)) /\
            (!c gx. c IN group_carrier(general_linear_group k) /\
                    gx IN group_carrier(general_linear_group(adele_ring k))
                    ==> f(ring_matrix_mul (adele_ring k)
                           (ring_matrix_map (adele_map k) c) gx) = f gx) /\
            (!u gx. ring_unit (adele_ring k) u /\
                    gx IN group_carrier(general_linear_group(adele_ring k))
                    ==> f(ring_matrix_mul (adele_ring k)
                           (ring_matrix_scalar (adele_ring k) u) gx) =
                        xc u * f gx)`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_class_space; IN_ELIM_THM; RSWA_PINS_BOX;
              isotypic_cusp_form_at; adelic_cusp_form; automorphic_function;
              constant_term;
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The facts of a member ftm as labelled assumptions (prefix pre): off,      *)
(* cont, rinv, cterm, linv, cent.                                            *)

let RSWA_MEMBER_TAC (pre:string) (ftm:term) : tactic =
  FIRST_ASSUM(fun th ->
    if rand(rator(concl th)) = ftm then
      let mth = MATCH_MP RSWA_MEMBER_FACTS th in
      MAP_EVERY (fun (n,t) -> LABEL_TAC (pre^n) t)
        (zip ["off"; "cont"; "rinv"; "cterm"; "linv"; "cent"]
             (CONJUNCTS mth))
    else failwith "RSWA_MEMBER_TAC");;

(* A level is a subgroup of GL2 of the adeles inside the finite adelic       *)
(* subgroup, open in it.                                                     *)

let RSWA_LEVEL_FACTS = prove
 (`!(k:A ring) s (U:rswa_ad^2^2->bool).
        cbd_level k s U
        ==> U subgroup_of general_linear_group(adele_ring k) /\
            U SUBSET group_carrier(general_linear_group(adele_ring k)) /\
            open_in (subtopology
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k))
                      (finite_adelic_gl_subgroup k)) U`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
  ASM_REWRITE_TAC[]);;

(* The standard character: additive, 1 at 0 and on k, continuous, as         *)
(* labelled assumptions padd, pzero, pk, pcont (number_field k must be an    *)
(* assumption).                                                              *)

let RSWA_PSI_TAC : tactic =
  FIRST_ASSUM(fun th ->
    let pth = CONJUNCT1(MATCH_MP ADELIC_ADDITIVE_CHARACTER_STANDARD th) in
    let pth' = GEN_REWRITE_RULE I [adelic_additive_character] pth in
    MAP_EVERY (fun (n,t) -> LABEL_TAC n t)
      (zip ["padd"; "pzero"; "pk"; "pcont"] (CONJUNCTS pth')));;

(* The embedding of k in the adeles as a ring homomorphism, as the           *)
(* assumption "ahom".                                                        *)

let RSWA_AHOM_TAC : tactic =
  FIRST_ASSUM(fun th ->
    let mth = MATCH_MP RING_MONOMORPHISM_ADELE_MAP th in
    LABEL_TAC "ahom" (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM mth));;

(* ========================================================================= *)
(* The integrand of a Whittaker coefficient: continuity and periodicity.     *)
(* ========================================================================= *)

let RSWA_INTEGRAND_CONTINUOUS = prove
 (`!(k:A ring) (f:rswa_ad^2^2->complex) z gx.
        number_field k /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f /\
        z IN ring_carrier(adele_ring k) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> continuous_map (adele_topology k,euclidean)
              (\x. f(ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) gx) *
                   standard_adelic_character k
                     (ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) z x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  ASM_SIMP_TAC[THWH_CONTINUOUS_MAP_UNIPOTENT_TRANSLATE;
               THWH_CONTINUOUS_MAP_CHARACTER_NEG_MUL]);;

(* f(n(q + v) gx) = f(n(v) gx) for q in k: n(q) is a global point.           *)

let RSWA_MEMBER_PERIODIC = prove
 (`!(k:A ring) s0 xc U s chis tb (f:rswa_ad^2^2->complex) gx q v.
        number_field k /\ f IN cbd_class_space k s0 xc U s chis tb /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        q IN ring_carrier k /\ v IN ring_carrier(adele_ring k)
        ==> f(ring_matrix_mul (adele_ring k)
               (ring_mat2 (ring_1(adele_ring k))
                  (ring_add (adele_ring k) (adele_map k q) v)
                  (ring_0(adele_ring k)) (ring_1(adele_ring k))) gx) =
            f(ring_matrix_mul (adele_ring k)
               (ring_mat2 (ring_1(adele_ring k)) v
                  (ring_0(adele_ring k)) (ring_1(adele_ring k))) gx)`,
  REPEAT STRIP_TAC THEN
  RSWA_MEMBER_TAC "" `f:rswa_ad^2^2->complex` THEN RSWA_AHOM_TAC THEN
  SUBGOAL_THEN `adele_map (k:A ring) q IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring)) (gx:rswa_ad^2^2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map (k:A ring) q`; `v:rswa_ad`;
    `gx:rswa_ad^2^2`] RING_MATRIX_MUL_UNIPOTENT_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1(adele_ring k)) (adele_map (k:A ring) q)
              (ring_0(adele_ring k)) (ring_1(adele_ring k)) =
    ring_matrix_map (adele_map k)
      (ring_mat2 (ring_1 k) q (ring_0 k) (ring_1 k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    USE_THEN "ahom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                  MATCH_MP RING_HOMOMORPHISM_1 th]);
    ALL_TAC] THEN
  USE_THEN "linv" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[THWH_RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP;
               THWH_UNIPOTENT_FACTS]);;

(* psi(-(q + v)) = psi(-v) for q in k.                                       *)

let RSWA_PSI_NEG_ADD_FIELD = prove
 (`!(k:A ring) q v.
        number_field k /\ q IN ring_carrier k /\
        v IN ring_carrier(adele_ring k)
        ==> standard_adelic_character k
              (ring_neg (adele_ring k)
                 (ring_add (adele_ring k) (adele_map k q) v)) =
            standard_adelic_character k (ring_neg (adele_ring k) v)`,
  REPEAT STRIP_TAC THEN RSWA_PSI_TAC THEN RSWA_AHOM_TAC THEN
  SUBGOAL_THEN `adele_map (k:A ring) q IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_NEG_ADD] THEN
  USE_THEN "ahom" (fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_NEG th)]) THEN
  ASM_SIMP_TAC[RING_NEG; APSB_ADELE_MAP_CARRIER; COMPLEX_MUL_LID]);;

(* ========================================================================= *)
(* The laws of the Whittaker function.                                       *)
(* ========================================================================= *)

let RSWA_LEVEL_IN_GL = prove
 (`!(k:A ring) s (U:rswa_ad^2^2->bool) y.
        cbd_level k s U /\ y IN U
        ==> y IN group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP RSWA_LEVEL_FACTS) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Goals "integral = integral" for the measure of the box: the integrands    *)
(* agree at the points x of the carrier, which are adeles.                   *)

let RSWA_EQ_ON_TAC : tactic =
  MATCH_MP_TAC RSO_INTEGRAL_EQ_ON THEN X_GEN_TAC `x:rswa_ad` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:rswa_ad) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSWA_BOX_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* W of the cut-off right translate of any function.                         *)

let RS_WHITTAKER_TRANSLATE = prove
 (`!(k:A ring) (f:rswa_ad^2^2->complex) (gx:rswa_ad^2^2) (h:rswa_ad^2^2).
        number_field k /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_whittaker k
              (\gy. if gy IN group_carrier(general_linear_group(adele_ring k))
                    then f(ring_matrix_mul (adele_ring k) gy h)
                    else Cx(&0)) gx =
            cbd_whittaker k f (ring_matrix_mul (adele_ring k) gx h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_whittaker; whittaker_coefficient] THEN
  RSWA_EQ_ON_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:rswa_ad`; `gx:rswa_ad^2^2`]
    THWH_UNIPOTENT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1;
               GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]);;

(* Right invariance under the level.                                         *)

let RS_WHITTAKER_INVARIANT = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f (gx:rswa_ad^2^2)
    (y:rswa_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\ y IN U
        ==> cbd_whittaker k f (ring_matrix_mul (adele_ring k) gx y) =
            cbd_whittaker k f gx`,
  REPEAT STRIP_TAC THEN
  RSWA_MEMBER_TAC "" `f:rswa_ad^2^2->complex` THEN
  SUBGOAL_THEN
   `(y:rswa_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSWA_LEVEL_IN_GL THEN RSWA_EXISTS_TAC ["s"; "U"] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_whittaker; whittaker_coefficient] THEN
  RSWA_EQ_ON_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:rswa_ad`; `gx:rswa_ad^2^2`]
    THWH_UNIPOTENT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (ring_matrix_mul (adele_ring k) (gx:rswa_ad^2^2) (y:rswa_ad^2^2)) =
    ring_matrix_mul (adele_ring k)
      (ring_matrix_mul (adele_ring k)
        (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                   (ring_1(adele_ring k))) gx) y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1;
                 GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    USE_THEN "rinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The central character.                                                    *)

let RS_WHITTAKER_CENTRE = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f u (gx:rswa_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        ring_unit (adele_ring k) u /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_whittaker k f
              (ring_matrix_mul (adele_ring k)
                (ring_mat2 u (ring_0(adele_ring k)) (ring_0(adele_ring k)) u)
                gx) =
            xc u * cbd_whittaker k f gx`,
  REPEAT STRIP_TAC THEN
  RSWA_MEMBER_TAC "" `f:rswa_ad^2^2->complex` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  REWRITE_TAC[cbd_whittaker; whittaker_coefficient] THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  RSWA_EQ_ON_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (ring_matrix_mul (adele_ring k)
        (ring_mat2 u (ring_0(adele_ring k)) (ring_0(adele_ring k)) u)
        (gx:rswa_ad^2^2)) =
    ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) u)
      (ring_matrix_mul (adele_ring k)
        (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                   (ring_1(adele_ring k))) gx)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_MATRIX_SCALAR_EQ_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MAT2; RING_0; RING_1;
                 RING_MATRIX_SCALAR] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1];
    USE_THEN "cent" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[THWH_UNIPOTENT_FACTS]]);;

(* The left unipotent law. The integrand G of W(f,gx) is continuous and      *)
(* periodic under k, and the integrand of W(f,n(x) gx) at u is psi x *       *)
(* G(u + x).                                                                 *)

let RS_WHITTAKER_UNIPOTENT = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f x (gx:rswa_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        x IN ring_carrier(adele_ring k) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_whittaker k f
              (ring_matrix_mul (adele_ring k)
                (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                           (ring_1(adele_ring k))) gx) =
            standard_adelic_character k x * cbd_whittaker k f gx`,
  REPEAT STRIP_TAC THEN
  RSWA_MEMBER_TAC "" `f:rswa_ad^2^2->complex` THEN RSWA_PSI_TAC THEN
  RSWA_AHOM_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  REWRITE_TAC[cbd_whittaker; whittaker_coefficient] THEN
  ABBREV_TAC
   `G = \v. (f:rswa_ad^2^2->complex)
              (ring_matrix_mul (adele_ring (k:A ring))
                (ring_mat2 (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                           (ring_1(adele_ring k))) gx) *
            standard_adelic_character k
              (ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) (ring_1(adele_ring k)) v))` THEN
  SUBGOAL_THEN
   `continuous_map (adele_topology (k:A ring),euclidean)
                   (G:rswa_ad->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC RSWA_INTEGRAND_CONTINUOUS THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q v. q IN ring_carrier k /\ v IN ring_carrier(adele_ring k)
          ==> (G:rswa_ad->complex)
                (ring_add (adele_ring k) (adele_map (k:A ring) q) v) = G v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `adele_map (k:A ring) q IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_ADD] THEN BINOP_TAC THENL
     [MATCH_MP_TAC RSWA_MEMBER_PERIODIC THEN
      RSWA_EXISTS_TAC ["s0"; "xc"; "U"; "s"; "chis"; "tb"] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RSWA_PSI_NEG_ADD_FIELD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (cbd_box_measure (k:A ring))
      (\u. standard_adelic_character k x *
           (G:rswa_ad->complex)(ring_add (adele_ring k) u x))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RSWA_BOX_INTEGRAL_TRANSLATE THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC RSO_INTEGRAL_EQ_ON THEN X_GEN_TAC `u:rswa_ad` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(u:rswa_ad) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSWA_BOX_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "G" THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_UNIPOTENT_UNIPOTENT; RING_MUL_LID;
               RING_ADD] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(p:complex) = c * q ==> a * p = c * a * q`) THEN
  SUBGOAL_THEN
   `ring_neg (adele_ring (k:A ring)) u =
    ring_add (adele_ring k) x
      (ring_neg (adele_ring k) (ring_add (adele_ring k) u x))`
  SUBST1_TAC THENL
   [RSWA_RING_TAC
     `ring_neg r u =
      ring_add r x (ring_neg r (ring_add r u (x:B)))`;
    USE_THEN "padd" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_ADD]]);;

(* ========================================================================= *)
(* Continuity and linearity: the two theorems of FLT/automorphic.ml at       *)
(* the measure of the box.                                                   *)
(* ========================================================================= *)

let RS_WHITTAKER_CONTINUOUS = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb
        ==> continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) (cbd_whittaker k f)`,
  REPEAT STRIP_TAC THEN
  RSWA_MEMBER_TAC "" `f:rswa_ad^2^2->complex` THEN RSWA_PSI_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_BOX_MEASURE) THEN
  SUBGOAL_THEN
   `cbd_whittaker (k:A ring) f =
    whittaker_coefficient (adele_ring k) (cbd_box_measure k)
      (standard_adelic_character k) f (ring_1(adele_ring k))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; cbd_whittaker]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_WHITTAKER_COEFFICIENT THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING];
    EXISTS_TAC `c:rswa_ad->bool` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[RING_1]]);;

(* Linearity, first with the measure of the box by its name, then in the     *)
(* written-out form.                                                         *)

let RSWA_WHITTAKER_VSUM = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb (n:num) fj cf gx.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        (!j. j < n ==> fj j IN cbd_class_space k s0 xc U s chis tb) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> whittaker_coefficient (adele_ring k) (cbd_box_measure k)
              (standard_adelic_character k)
              (\x. vsum {j | j < n} (\j. cf j * fj j x))
              (ring_1(adele_ring k)) gx =
            vsum {j | j < n}
              (\j. cf j *
                   whittaker_coefficient (adele_ring k) (cbd_box_measure k)
                     (standard_adelic_character k) (fj j)
                     (ring_1(adele_ring k)) gx)`,
  REPEAT STRIP_TAC THEN RSWA_PSI_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_BOX_MEASURE) THEN
  MATCH_MP_TAC WHITTAKER_COEFFICIENT_VSUM_CONTINUOUS THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING];
    EXISTS_TAC `c:rswa_ad->bool` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FINITE_NUMSEG_LT];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RSWA_MEMBER_FACTS) THEN SIMP_TAC[];
    REWRITE_TAC[RING_1];
    ASM_REWRITE_TAC[]]);;

let RS_WHITTAKER_VSUM = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb (n:num) fj cf gx.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        (!j. j < n ==> fj j IN cbd_class_space k s0 xc U s chis tb) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> whittaker_coefficient (adele_ring k)
              (measure_scale
                (inv(measure_value
                      (@m. haar_measure (ring_additive_group(adele_ring k))
                             (adele_topology k) m)
                      (adelic_box k
                        (@w. free_basis (integer_ring,ring_of_integers k)
                               (ring_of_int k)
                               (extension_degree (subfield_generated k {},k)
                                                 I) w))))
                (restrict_measure
                  (@m. haar_measure (ring_additive_group(adele_ring k))
                         (adele_topology k) m)
                  (adelic_box k
                    (@w. free_basis (integer_ring,ring_of_integers k)
                           (ring_of_int k)
                           (extension_degree (subfield_generated k {},k) I)
                           w))))
              (standard_adelic_character k)
              (\x. vsum {j | j < n} (\j. cf j * fj j x))
              (ring_1(adele_ring k)) gx =
            vsum {j | j < n}
              (\j. cf j *
                   whittaker_coefficient (adele_ring k)
                     (measure_scale
                       (inv(measure_value
                             (@m. haar_measure
                                    (ring_additive_group(adele_ring k))
                                    (adele_topology k) m)
                             (adelic_box k
                               (@w. free_basis
                                      (integer_ring,ring_of_integers k)
                                      (ring_of_int k)
                                      (extension_degree
                                        (subfield_generated k {},k) I) w))))
                       (restrict_measure
                         (@m. haar_measure
                                (ring_additive_group(adele_ring k))
                                (adele_topology k) m)
                         (adelic_box k
                           (@w. free_basis (integer_ring,ring_of_integers k)
                                  (ring_of_int k)
                                  (extension_degree
                                    (subfield_generated k {},k) I) w))))
                     (standard_adelic_character k) (fj j)
                     (ring_1(adele_ring k)) gx)`,
  REWRITE_TAC[GSYM cbd_box_measure; RSWA_WHITTAKER_VSUM]);;

(* ========================================================================= *)
(* The Fourier coefficients of x |-> f(n(x) gx) along k.                     *)
(* ========================================================================= *)

(* The diagonal matrix d(al) of a nonzero element al of k: a global point.   *)

let RSWA_DIAG_FIELD = prove
 (`!(k:A ring) al.
        number_field k /\ al IN ring_carrier k /\ ~(al = ring_0 k)
        ==> ring_mat2 al (ring_0 k) (ring_0 k) (ring_1 k) IN
            group_carrier(general_linear_group k) /\
            ring_matrix_map (adele_map k)
              (ring_mat2 al (ring_0 k) (ring_0 k) (ring_1 k)) =
            ring_mat2 (adele_map k al) (ring_0(adele_ring k))
                      (ring_0(adele_ring k)) (ring_1(adele_ring k)) /\
            ring_mat2 (adele_map k al) (ring_0(adele_ring k))
                      (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RSWA_AHOM_TAC THEN
  SUBGOAL_THEN `ring_unit (k:A ring) al` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_1];
    REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    USE_THEN "ahom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                  MATCH_MP RING_HOMOMORPHISM_1 th]);
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_1] THEN
    MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_REWRITE_TAC[]]);;

let RS_WHITTAKER_FOURIER_COEFFICIENT = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f al (gx:rswa_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        al IN ring_carrier k /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> whittaker_coefficient (adele_ring k) (cbd_box_measure k)
              (standard_adelic_character k) f (adele_map k al) gx =
            if al = ring_0 k then Cx(&0)
            else cbd_whittaker k f
                   (ring_matrix_mul (adele_ring k)
                     (ring_mat2 (adele_map k al) (ring_0(adele_ring k))
                                (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                     gx)`,
  REPEAT STRIP_TAC THEN
  RSWA_MEMBER_TAC "" `f:rswa_ad^2^2->complex` THEN RSWA_PSI_TAC THEN
  RSWA_AHOM_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  SUBGOAL_THEN `adele_map (k:A ring) al IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[whittaker_coefficient] THEN
    USE_THEN "ahom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    TRANS_TAC EQ_TRANS
     `measure_integral (cbd_box_measure (k:A ring))
        (\x. (f:rswa_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                            (ring_1(adele_ring k))) gx))` THEN
    CONJ_TAC THENL
     [RSWA_EQ_ON_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_NEG_0; COMPLEX_MUL_RID];
      USE_THEN "cterm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `al:A`] RSWA_DIAG_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dmap") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (adele_map k al) (ring_0(adele_ring k))
                 (ring_0(adele_ring k)) (ring_1(adele_ring k)))
      (gx:rswa_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[THWH_GL2_FACTS]; ALL_TAC] THEN
  REWRITE_TAC[cbd_whittaker; whittaker_coefficient] THEN
  ABBREV_TAC
   `H = \v. (f:rswa_ad^2^2->complex)
              (ring_matrix_mul (adele_ring (k:A ring))
                (ring_mat2 (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                           (ring_1(adele_ring k)))
                (ring_matrix_mul (adele_ring k)
                  (ring_mat2 (adele_map k al) (ring_0(adele_ring k))
                             (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                  gx)) *
            standard_adelic_character k
              (ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) (ring_1(adele_ring k)) v))` THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (cbd_box_measure (k:A ring))
      (\x. (H:rswa_ad->complex)
             (ring_mul (adele_ring k) (adele_map k al) x))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RSWA_BOX_INTEGRAL_DILATE THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`q:A`; `v:rswa_ad`] THEN STRIP_TAC THEN
    EXPAND_TAC "H" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `adele_map (k:A ring) q IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_ADD] THEN BINOP_TAC THENL
     [MATCH_MP_TAC RSWA_MEMBER_PERIODIC THEN
      RSWA_EXISTS_TAC ["s0"; "xc"; "U"; "s"; "chis"; "tb"] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RSWA_PSI_NEG_ADD_FIELD THEN ASM_REWRITE_TAC[]]] THEN
  RSWA_EQ_ON_TAC THEN EXPAND_TAC "H" THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map (k:A ring) al`; `x:rswa_ad`;
    `gx:rswa_ad^2^2`] THWH_DIAG_UNIPOTENT_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  USE_THEN "dmap" (SUBST1_TAC o SYM) THEN
  USE_THEN "linv" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[THWH_UNIPOTENT_FACTS]);;

(* ========================================================================= *)
(* The finite level of x |-> f(n(x) gx): for y in a neighbourhood of 0 in    *)
(* the finite adeles the conjugate gx^-1 n((0,y)) gx lies in the level.      *)
(* ========================================================================= *)

(* The unipotent matrix of a finite adele (0 at the infinite places).        *)

let RSWA_FINITE_UNIPOTENT = prove
 (`!(k:A ring) (y:rswa_fa).
        y IN ring_carrier(finite_adele_ring(ring_of_integers k))
        ==> (ring_0(infinite_adele_ring k),y) IN ring_carrier(adele_ring k) /\
            ring_mat2 (ring_1(adele_ring k)) (ring_0(infinite_adele_ring k),y)
                      (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
            finite_adelic_gl_subgroup k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; DISCH_TAC] THEN
  ASM_SIMP_TAC[IN_FINITE_ADELIC_GL_SUBGROUP;
               THWH_RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_1_MAT2; adele_ring;
              PROD_RING]);;

(* In GL_N: a m = (a x) (x^-1 m).                                            *)

let RSWA_GL_MUL_INSERT = prove
 (`!(r:B ring) (a:B^N^N) x m.
        a IN group_carrier(general_linear_group r) /\
        x IN group_carrier(general_linear_group r) /\
        m IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r a m =
            ring_matrix_mul r (ring_matrix_mul r a x)
              (ring_matrix_mul r (ring_matrix_inv r x) m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
              GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul (G:C group) a m =
    group_mul G (group_mul G a x) (group_mul G (group_inv G x) m)`) THEN
  ASM_REWRITE_TAC[]);;

(* y |-> gx^-1 n((0,y)) gx is continuous from the finite adeles to GL2 of    *)
(* the adeles.                                                               *)

let RSWA_CONJUGATE_CONTINUOUS = prove
 (`!(k:A ring) (gx:rswa_ad^2^2).
        number_field k /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> continuous_map
              (finite_adele_topology(ring_of_integers k),
               general_linear_topology (adele_ring k) (adele_topology k))
              (\y. ring_matrix_mul (adele_ring k)
                     (ring_matrix_inv (adele_ring k) gx)
                     (ring_matrix_mul (adele_ring k)
                        (ring_mat2 (ring_1(adele_ring k))
                           (ring_0(infinite_adele_ring k),y)
                           (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                        gx))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (finite_adele_topology(ring_of_integers (k:A ring)),
      general_linear_topology (adele_ring k) (adele_topology k))
     (\y:rswa_fa. ring_mat2 (ring_1(adele_ring k))
                    (ring_0(infinite_adele_ring k),y)
                    (ring_0(adele_ring k)) (ring_1(adele_ring k)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\y:rswa_fa. ring_mat2 (ring_1(adele_ring (k:A ring)))
                    (ring_0(infinite_adele_ring k),y)
                    (ring_0(adele_ring k)) (ring_1(adele_ring k))) =
      (\x. ring_mat2 (ring_1(adele_ring k)) x
                     (ring_0(adele_ring k)) (ring_1(adele_ring k))) o
      (\y. (ring_0(infinite_adele_ring k),y))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    ASM_SIMP_TAC[THWH_CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2] THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                CONTINUOUS_MAP_CONST] THEN
    DISJ2_TAC THEN
    MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    SIMP_TAC[topological_ring; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv (adele_ring (k:A ring)) (gx:rswa_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(rswa_ad^2^2)group`;
      `gx:rswa_ad^2^2`] GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(rswa_ad^2^2)group`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
     (rswa_ad^2^2)topology`;
    `finite_adele_topology(ring_of_integers (k:A ring))`;
    `\y:rswa_fa. ring_mat2 (ring_1(adele_ring (k:A ring)))
                   (ring_0(infinite_adele_ring k),y)
                   (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
    `\y:rswa_fa. (gx:rswa_ad^2^2)`] CONTINUOUS_MAP_GROUP_MUL) THEN
  ASM_SIMP_TAC[THWH_TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_CONST;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
               CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(rswa_ad^2^2)group`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
     (rswa_ad^2^2)topology`;
    `finite_adele_topology(ring_of_integers (k:A ring))`;
    `\y:rswa_fa. ring_matrix_inv (adele_ring (k:A ring)) (gx:rswa_ad^2^2)`;
    `\y:rswa_fa. ring_matrix_mul (adele_ring (k:A ring))
                   (ring_mat2 (ring_1(adele_ring k))
                      (ring_0(infinite_adele_ring k),y)
                      (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                   (gx:rswa_ad^2^2)`] CONTINUOUS_MAP_GROUP_MUL) THEN
  ASM_SIMP_TAC[THWH_TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_CONST;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
               CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))]);;

let RSWA_UNIPOTENT_FINITE_LEVEL = prove
 (`!(k:A ring) s U (gx:rswa_ad^2^2).
        number_field k /\ cbd_level k s U /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> ?v. open_in (finite_adele_topology(ring_of_integers k)) v /\
                ring_0(finite_adele_ring(ring_of_integers k)) IN v /\
                !y. y IN v
                    ==> y IN ring_carrier
                              (finite_adele_ring(ring_of_integers k)) /\
                        ring_matrix_mul (adele_ring k)
                          (ring_matrix_inv (adele_ring k) gx)
                          (ring_matrix_mul (adele_ring k)
                             (ring_mat2 (ring_1(adele_ring k))
                                (ring_0(infinite_adele_ring k),y)
                                (ring_0(adele_ring k))
                                (ring_1(adele_ring k)))
                             gx) IN U`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_LEVEL_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  ABBREV_TAC
   `cj = \y:rswa_fa.
           ring_matrix_mul (adele_ring (k:A ring))
             (ring_matrix_inv (adele_ring k) (gx:rswa_ad^2^2))
             (ring_matrix_mul (adele_ring k)
                (ring_mat2 (ring_1(adele_ring k))
                   (ring_0(infinite_adele_ring k),y)
                   (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                gx)` THEN
  SUBGOAL_THEN
   `continuous_map
     (finite_adele_topology(ring_of_integers (k:A ring)),
      subtopology (general_linear_topology (adele_ring k) (adele_topology k))
                  (finite_adelic_gl_subgroup k))
     (cj:rswa_fa->rswa_ad^2^2)`
  MP_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [EXPAND_TAC "cj" THEN MATCH_MP_TAC RSWA_CONJUGATE_CONTINUOUS THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE;
                   TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN
      X_GEN_TAC `y:rswa_fa` THEN DISCH_TAC THEN EXPAND_TAC "cj" THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_ADELIC_GL_SUBGROUP_CONJUGATE THEN
      ASM_SIMP_TAC[RSWA_FINITE_UNIPOTENT]];
    ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_MAP] THEN
  DISCH_THEN(MP_TAC o SPEC `U:rswa_ad^2^2->bool` o CONJUNCT2) THEN
  ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN DISCH_TAC THEN
  EXISTS_TAC
   `{y | y IN ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
         (cj:rswa_fa->rswa_ad^2^2) y IN U}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_0] THEN
  CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "cj" THEN SIMP_TAC[]] THEN
  EXPAND_TAC "cj" THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ring_0(infinite_adele_ring (k:A ring)),
     ring_0(finite_adele_ring(ring_of_integers k))) =
    ring_0(adele_ring k)`
  SUBST1_TAC THENL [REWRITE_TAC[adele_ring; PROD_RING]; ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LID] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(rswa_ad^2^2)group`;
    `gx:rswa_ad^2^2`] GROUP_MUL_LINV) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP);
                  CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));
                  CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(rswa_ad^2^2)group`;
    `U:rswa_ad^2^2->bool`] IN_SUBGROUP_ID) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)]);;

(* The function x |-> f(n(x) gx) of a member f: continuous, periodic under   *)
(* k, of finite level (the hypotheses of the statements of                   *)
(* FLT/cbd_rs_parseval.ml on Fourier coefficients on the box).               *)

let RSWA_UNIPOTENT_FUNCTION = prove
 (`!(k:A ring) s0 xc U s chis tb (f:rswa_ad^2^2->complex) gx.
        number_field k /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> continuous_map (adele_topology k,euclidean)
              (\x. f(ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) gx)) /\
            (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
                   ==> f(ring_matrix_mul (adele_ring k)
                          (ring_mat2 (ring_1(adele_ring k))
                             (ring_add (adele_ring k) x (adele_map k b))
                             (ring_0(adele_ring k))
                             (ring_1(adele_ring k))) gx) =
                       f(ring_matrix_mul (adele_ring k)
                          (ring_mat2 (ring_1(adele_ring k)) x
                             (ring_0(adele_ring k))
                             (ring_1(adele_ring k))) gx)) /\
            (?v. open_in (finite_adele_topology(ring_of_integers k)) v /\
                 ring_0(finite_adele_ring(ring_of_integers k)) IN v /\
                 !x y. x IN ring_carrier(adele_ring k) /\ y IN v
                       ==> f(ring_matrix_mul (adele_ring k)
                              (ring_mat2 (ring_1(adele_ring k))
                                 (ring_add (adele_ring k) x
                                    (ring_0(infinite_adele_ring k),y))
                                 (ring_0(adele_ring k))
                                 (ring_1(adele_ring k))) gx) =
                           f(ring_matrix_mul (adele_ring k)
                              (ring_mat2 (ring_1(adele_ring k)) x
                                 (ring_0(adele_ring k))
                                 (ring_1(adele_ring k))) gx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RSWA_MEMBER_TAC "" `f:rswa_ad^2^2->complex` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC THWH_CONTINUOUS_MAP_UNIPOTENT_TRANSLATE THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:rswa_ad`; `b:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add (adele_ring (k:A ring)) x (adele_map k b) =
      ring_add (adele_ring k) (adele_map k b) x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN
      ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC RSWA_MEMBER_PERIODIC THEN
    RSWA_EXISTS_TAC ["s0"; "xc"; "U"; "s"; "chis"; "tb"] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:rswa_ad^2^2->bool`;
    `gx:rswa_ad^2^2`] RSWA_UNIPOTENT_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `v:rswa_fa->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:rswa_ad`; `y:rswa_fa`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:rswa_fa`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:rswa_fa`] RSWA_FINITE_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `x:rswa_ad`;
    `(ring_0(infinite_adele_ring (k:A ring)),(y:rswa_fa))`;
    `gx:rswa_ad^2^2`] RING_MATRIX_MUL_UNIPOTENT_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `ring_mat2 (ring_1(adele_ring (k:A ring))) (x:rswa_ad)
               (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
    `gx:rswa_ad^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_mat2 (ring_1(adele_ring k))
          (ring_0(infinite_adele_ring k),(y:rswa_fa))
          (ring_0(adele_ring k)) (ring_1(adele_ring k)))
       (gx:rswa_ad^2^2)`] RSWA_GL_MUL_INSERT) THEN
  ASM_SIMP_TAC[THWH_RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP;
               THWH_UNIPOTENT_FACTS] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "rinv" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[THWH_UNIPOTENT_FACTS]);;

(* ========================================================================= *)
(* Parseval's formula and the nonvanishing.                                  *)
(* ========================================================================= *)

(* RS_WHITTAKER_FOURIER_COEFFICIENT with the coefficient written as an       *)
(* integral (the form of the statements of FLT/cbd_rs_parseval.ml).          *)

let RSWA_FOURIER_INTEGRAL =
  REWRITE_RULE[whittaker_coefficient] RS_WHITTAKER_FOURIER_COEFFICIENT;;

(* An unordered sum of products c1 b * cnj(c2 b) over s whose factors vanish *)
(* at a and are w1 b, w2 b elsewhere, as a sum over s DELETE a.              *)

let RSWA_FAMILY_SUMS_DELETE = prove
 (`!(s:A->bool) (c1:A->complex) c2 l.
        ((\b. c1 b * cnj(c2 b)) family_sums l) s
        ==> !a w1 w2.
              a IN s /\
              (!b. b IN s ==> c1 b = if b = a then Cx(&0) else w1 b) /\
              (!b. b IN s ==> c2 b = if b = a then Cx(&0) else w2 b)
              ==> ((\b. w1 b * cnj(w2 b)) family_sums l) (s DELETE a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC `\b:A. (c1:A->complex) b * cnj(c2 b)` THEN CONJ_TAC THENL
   [X_GEN_TAC `b:A` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:A->bool`; `s DELETE (a:A)`;
    `\b:A. (c1:A->complex) b * cnj(c2 b)`; `l:complex`]
   FAMILY_SUMS_SUPERSET) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `b:A` THEN
    REWRITE_TAC[IN_DELETE; TAUT `p /\ ~(p /\ ~q) <=> p /\ q`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[GSYM th])]);;

let RS_WHITTAKER_PARSEVAL = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 s1 U2 s2 chis tb1 tb2 f1 f2
    (gx:rswa_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc1 /\ hecke_character k xc2 /\
        cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
        f1 IN cbd_class_space k s0 xc1 U1 s1 chis tb1 /\
        f2 IN cbd_class_space k s0 xc2 U2 s2 chis tb2 /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> ((\al. cbd_whittaker k f1
                     (ring_matrix_mul (adele_ring k)
                       (ring_mat2 (adele_map k al) (ring_0(adele_ring k))
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) gx) *
                   cnj(cbd_whittaker k f2
                         (ring_matrix_mul (adele_ring k)
                           (ring_mat2 (adele_map k al) (ring_0(adele_ring k))
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k))) gx)))
             family_sums
             measure_integral (cbd_box_measure k)
               (\x. f1(ring_matrix_mul (adele_ring k)
                        (ring_mat2 (ring_1(adele_ring k)) x
                                   (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))) gx) *
                    cnj(f2(ring_matrix_mul (adele_ring k)
                            (ring_mat2 (ring_1(adele_ring k)) x
                                       (ring_0(adele_ring k))
                                       (ring_1(adele_ring k))) gx))))
            (ring_carrier k DELETE ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_BOX_CHOICE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; rswa_hm; rswa_wb;
    `\x. (f1:rswa_ad^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring))
             (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) gx)`;
    `\x. (f2:rswa_ad^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring))
             (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) gx)`]
   ADELIC_BOX_PARSEVAL_FINITE_LEVEL) THEN
  REWRITE_TAC[GSYM cbd_box_measure] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT
     `(p1 /\ p2 /\ p3) /\ (q1 /\ q2 /\ q3)
      ==> p1 /\ p2 /\ p3 /\ q1 /\ q2 /\ q3`) THEN
    CONJ_TAC THEN MATCH_MP_TAC RSWA_UNIPOTENT_FUNCTION THENL
     [RSWA_EXISTS_TAC ["s0"; "xc1"; "U1"; "s1"; "chis"; "tb1"];
      RSWA_EXISTS_TAC ["s0"; "xc2"; "U2"; "s2"; "chis"; "tb2"]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RSWA_FAMILY_SUMS_DELETE) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[RING_0] THEN
  CONJ_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC RSWA_FOURIER_INTEGRAL THENL
   [RSWA_EXISTS_TAC
     ["alpha"; "beta"; "s0"; "xc1"; "U1"; "s1"; "chis"; "tb1"];
    RSWA_EXISTS_TAC
     ["alpha"; "beta"; "s0"; "xc2"; "U2"; "s2"; "chis"; "tb2"]] THEN
  ASM_REWRITE_TAC[]);;

let RS_WHITTAKER_NONZERO = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        ~(f = (\gx. Cx(&0)))
        ==> ?gx:rswa_ad^2^2.
              gx IN group_carrier(general_linear_group(adele_ring k)) /\
              ~(whittaker_coefficient (adele_ring k)
                  (measure_scale
                    (inv(measure_value
                          (@m. haar_measure
                                 (ring_additive_group(adele_ring k))
                                 (adele_topology k) m)
                          (adelic_box k
                            (@w. free_basis
                                   (integer_ring,ring_of_integers k)
                                   (ring_of_int k)
                                   (extension_degree
                                     (subfield_generated k {},k) I) w))))
                    (restrict_measure
                      (@m. haar_measure (ring_additive_group(adele_ring k))
                             (adele_topology k) m)
                      (adelic_box k
                        (@w. free_basis (integer_ring,ring_of_integers k)
                               (ring_of_int k)
                               (extension_degree
                                 (subfield_generated k {},k) I) w))))
                  (standard_adelic_character k) f (ring_1(adele_ring k)) gx =
                Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM cbd_box_measure; GSYM cbd_whittaker] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
  UNDISCH_TAC `~(f = (\gx:rswa_ad^2^2. Cx(&0)))` THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gy:rswa_ad^2^2` THEN
  RSWA_MEMBER_TAC "" `f:rswa_ad^2^2->complex` THEN
  ASM_CASES_TAC
   `(gy:rswa_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_BOX_CHOICE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; rswa_hm; rswa_wb;
    `\x. (f:rswa_ad^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring))
             (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) gy)`]
   ADELIC_BOX_FOURIER_UNIQUE_FINITE_LEVEL) THEN
  REWRITE_TAC[GSYM cbd_box_measure] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT
     `(p1 /\ p2 /\ p3) /\ q ==> p1 /\ p2 /\ p3 /\ q`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RSWA_UNIPOTENT_FUNCTION THEN
      RSWA_EXISTS_TAC ["s0"; "xc"; "U"; "s"; "chis"; "tb"] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    RSWA_INST_TAC
     ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"; "b";
      "gy"] RSWA_FOURIER_INTEGRAL MP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `b:A`] RSWA_DIAG_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[THWH_GL2_FACTS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_0(adele_ring (k:A ring))`) THEN
  REWRITE_TAC[RING_0; GSYM RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LID; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]);;

(* ========================================================================= *)
(* Enlarging the bad set of a level and of a member.                         *)
(* ========================================================================= *)

(* At the new primes any local set serves in the product clause of           *)
(* cbd_level: take everything.                                               *)

let RS_LEVEL_ENLARGE = prove
 (`!(k:A ring) s U s'.
        number_field k /\ cbd_level k s U /\ FINITE s' /\ s SUBSET s' /\
        (!P. P IN s'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}))
        ==> cbd_level k s' U`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["sub"; "int"; "opn"; "fs"; "ps"; "c6"; "c7"] (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `gy:rswa_ad^2^2` THEN STRIP_TAC THEN
    USE_THEN "c6" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(s:(A->bool)->bool) SUBSET s'` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "c7" (X_CHOOSE_TAC `Up:(A->bool)->rswa_lf^2^2->bool`) THEN
  EXISTS_TAC
   `\p:A->bool. if p IN s then (Up:(A->bool)->rswa_lf^2^2->bool) p
                else (:rswa_lf^2^2)` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `gy:rswa_ad^2^2` THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[IN_UNIV];
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(s:(A->bool)->bool) SUBSET s'` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* A member at the level (U,s) is a member at (U,s'): by RS_LEVEL_ENLARGE    *)
(* and GPS_SHRINK (FLT/cbd_gps_domain.ml).                                   *)

let RS_MEMBER_ENLARGE = prove
 (`!(k:A ring) alpha beta s0 xc U s s' chis tb f.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        FINITE s' /\ s SUBSET s' /\
        (!P. P IN s'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}))
        ==> f IN cbd_class_space k s0 xc U s' chis tb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cbd_level (k:A ring) s' (U:rswa_ad^2^2->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RS_LEVEL_ENLARGE THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RSWA_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "U"; "s'"; "chis"; "tb"]
   GPS_SHRINK MP_TAC THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The different of the rational field is the unit ideal: no nonzero prime   *)
(* contains it (the standard character of the adeles of the rationals is     *)
(* unramified at every prime).                                               *)
(* ========================================================================= *)

let RS_STANDARD_CHARACTER_RATIONAL = prove
 (`number_field (subfield_generated real_ring {}) /\
   !p. prime_ideal (ring_of_integers (subfield_generated real_ring {})) p /\
       ~(p = {ring_0 (subfield_generated real_ring {})})
       ==> ~(number_field_different
              (subfield_generated (subfield_generated real_ring {}) {},
               subfield_generated real_ring {}) I SUBSET p)`,
  REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD] THEN
  X_GEN_TAC `p:real->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPEC `subfield_generated real_ring {}`
    NUMBER_FIELD_DIFFERENT_EQ_CARRIER) THEN
  MP_TAC(ISPEC `subfield_generated real_ring {}`
    NUMBER_FIELD_DISCRIMINANT_DEGREE_1) THEN
  REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD;
              PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  SIMP_TAC[EXTENSION_DEGREE_REFL; FIELD_SUBFIELD_GENERATED;
           FIELD_REAL_RING] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_ABS_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
  REWRITE_TAC[proper_ideal; PSUBSET] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations of this file are removed; the interface and the    *)
(* flag for invented type variables are restored.                            *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "rswa_ad";;
remove_type_abbrev "rswa_fa";;
remove_type_abbrev "rswa_lf";;

the_interface := cbd_rs_whittaker_saved_interface;;
type_invention_error := cbd_rs_whittaker_saved_tie;;
