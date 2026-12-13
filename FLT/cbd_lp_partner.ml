(* ========================================================================= *)
(* cbd_lp_partner.ml -- the designated partners at unramified primes: the    *)
(* ASSEMBLY (Langlands-Tunnell).                                             *)
(*                                                                           *)
(* Setting: cbd_cyclic_extension (k,l) h sg, v a nonzero prime of k          *)
(* unramified in l. cbd_local_partner (k,l) h sg v x y: x is spherical for   *)
(* the fibre ring above v, y is spherical at v, and x, y are matching        *)
(* (are_matching_local). The fibre is one prime ("inert") or has as many     *)
(* primes as the degree ("split").                                           *)
(*                                                                           *)
(* PROVED HERE:                                                              *)
(*  LP_PARTNER_UNIT    the units are partners: the fibre tensor of the units *)
(*    is the unit of the fibre ring (SEMILOCAL_INTEGRAL_SET_PRODUCT);        *)
(*    matching: INERT_UNIT_MATCHING or LS_SPLIT_UNIT.                        *)
(*  LP_PARTNER_HECKE   if y is the                                           *)
(*    partner of the fibre tensor of x, the tensor with the component at Q0  *)
(*    convolved with the power sum cbd_hecke_power_sum l Q0 n has the        *)
(*    partner y convolved with cbd_hecke_power_sum k v (f n), f the residue  *)
(*    degree of Q0.                                                          *)
(*  ANN_LOWER_PARTNER_FIN  the same for the finite pieces                    *)
(*    cbd_comp_fin of the companion at all primes above v at once.           *)
(*  LP_PARTNER_EXISTS  every spherical function of the                       *)
(*    fibre ring has a partner.                                              *)
(* TOWARDS LP_PARTNER_CONV (proved in FLT/cbd_lp_conv.ml):                   *)
(* CBDLP2_PARTNER_CONV_INERT (the statement at an inert prime: the given     *)
(* partners are b of the functions, and b is multiplicative) and             *)
(* CBDLP2_PARTNER_CONV_SPLIT_TENSOR (at a split prime for two fibre          *)
(* tensors); the split case for sums of fibre tensors is in that file.       *)
(* NOT HERE: LP_PARTNER_UNIQUE (FLT/cbd_lp_unique.ml).                       *)
(*                                                                           *)
(* HOW. Split primes: LS_SPLIT_SPHERICAL gives the partner of a fibre        *)
(* tensor as the convolution, over a list of the fibre, of the pullbacks of  *)
(* the components along the completion homomorphisms; the pullback is a      *)
(* homomorphism of the spherical Hecke algebras that maps power sums to      *)
(* power sums (CBDLP2_SPLIT_PULLBACK: LP_SPLIT_TRANSPORT and the pullback    *)
(* lemmas of cbd_lp_pullback.ml); LP_PARTNER_UNIQUE identifies the given     *)
(* partner with that convolution; the rest is regrouping in the commutative  *)
(* monoid of spherical functions at v (CBDLP2_SPHERICAL_MONOID and the list  *)
(* lemmas of cbd_lp_pullback.ml). Inert primes: the map b of                 *)
(* cbd_inert_matching.ml for the power sums of the definitions               *)
(* (CBDLP2_INERT_BASE_CHANGE: INERT_HECKE_BASE_CHANGE_MATCHING with          *)
(* ANN_POWER_SUM_CLAUSES, and LP_INERT_POWER_SUM_BASE_CHANGE) is             *)
(* multiplicative and b f is the partner of f; the given partner is b of     *)
(* the tensor (LP_PARTNER_UNIQUE); the fibre tensor is multiplicative        *)
(* (LP_FIBRE_TENSOR_CONVOLUTION). ANN_LOWER_PARTNER_FIN: the valuations of   *)
(* h a at the primes above v are that of a at v (CBDLP2_FIBRE_VALUATION),    *)
(* the pieces are products over the j-th composition, and                    *)
(* CBDLP2_PARTNER_FIN_SPLIT, _INERT treat any list.                          *)
(* LP_PARTNER_EXISTS: inert b x; split: a finite sum of fibre tensors        *)
(* (LP_SEMILOCAL_SPHERICAL_SUM) and LS_SPLIT_PARTNER_ADD.                    *)
(*                                                                           *)
(* THEOREMS OF OTHER FILES (needs lines below):                              *)
(* LS_SPLIT_SPHERICAL, LS_SPLIT_UNIT (cbd_split_corollaries.ml), with its    *)
(* lemma S2B_SEMILOCAL_INTEGRAL_SET_SUBGROUP;                                *)
(* LS_SPLIT_PARTNER_ADD (cbd_split_section.ml); LP_SPLIT_TRANSPORT,          *)
(* LP_INERT_POWER_SUM_BASE_CHANGE, LP_FIBRE_TENSOR_CONVOLUTION,              *)
(* LP_SEMILOCAL_SPHERICAL_SUM (cbd_lp_transport.ml); LP_PARTNER_UNIQUE       *)
(* (cbd_lp_unique.ml), with its lemma CBDLP2U_CYCLIC_EXTENSION_NOT_ID; and   *)
(* the files splitfibre.ml, cbd_ann_finite.ml, cbd_inert_matching.ml,        *)
(* cbd_lp_pullback.ml (the general lemmas).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 30 theorems of this file are kept.  *)

let cbd_lp_partner_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_finite.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_matching.ml";;
type_invention_error := false;;
needs "FLT/cbd_lp_pullback.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_corollaries.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_section.ml";;
type_invention_error := false;;
needs "FLT/cbd_lp_transport.ml";;
type_invention_error := false;;
needs "FLT/cbd_lp_unique.ml";;
type_invention_error := true;;

let cbd_lp_partner_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The place: the integral points as a subgroup, the unit functions.         *)
(* ------------------------------------------------------------------------- *)

let CBDLP2_LOCAL_INTEGRAL_SUBGROUP = prove
 (`!(k:A ring) (v:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0 k})
     ==> local_integral_set k v subgroup_of
         general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] ANN_PLACE_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) v`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) v)
       {a | ring_regular
              (adic_completion_ring (ring_of_integers (k:A ring)) v) a}`;
    `@wq. ring_irreducible
            (adic_completion_ring (ring_of_integers (k:A ring)) v) wq`]
   CBDH_GL2_SETUP) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CBDLP2_UNIT_SPHERICAL = prove
 (`!(k:A ring) (v:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0 k})
     ==> (\x. if x IN local_integral_set k v then Cx(&1) else Cx(&0)) IN
         cbd_local_spherical k v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_local_spherical] THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `local_integral_set (k:A ring) v`] CBDM_HECKE_INDICATOR_ID) THEN
  ASM_SIMP_TAC[CBDLP2_LOCAL_INTEGRAL_SUBGROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ACCEPT_TAC));;

let CBDLP2_SEMILOCAL_UNIT_SPHERICAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})
     ==> (\g. if g IN semilocal_integral_set (k,l) h v
              then Cx(&1) else Cx(&0)) IN
         cbd_semilocal_spherical (k,l) h v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_semilocal_spherical] THEN
  MP_TAC(ISPECL
   [`general_linear_group (completion_fibre (k:A ring,l:B ring) h v)
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group`;
    `semilocal_integral_set (k:A ring,l:B ring) h v`]
   CBDM_HECKE_INDICATOR_ID) THEN
  ASM_SIMP_TAC[S2B_SEMILOCAL_INTEGRAL_SET_SUBGROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ACCEPT_TAC));;

let CBDLP2_FIBRE_TENSOR_UNIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})
     ==> cbd_fibre_tensor (k,l) h v
           (\Q x. if x IN local_integral_set l Q then Cx(&1) else Cx(&0)) =
         (\g. if g IN semilocal_integral_set (k,l) h v
              then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_fibre_tensor; FUN_EQ_THM] THEN
  X_GEN_TAC `g:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  ASM_SIMP_TAC[SEMILOCAL_INTEGRAL_SET_PRODUCT; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
   `\Q:B->bool.
      (ring_matrix_map (\y:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
                           y Q) g
       :((num->B->bool)#(num->B->bool)->bool)^2^2) IN
      local_integral_set (l:B ring) Q` CPRODUCT_INDICATOR)) THEN
  MATCH_MP_TAC FINITE_RESTRICT THEN
  MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* LP_PARTNER_UNIT: the units are partners.                                  *)
(* ------------------------------------------------------------------------- *)

let LP_PARTNER_UNIT = prove
 (`!(k:A ring) (l:B ring) h sg v.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     (!Q. Q IN prime_fibre (k,l) h v
          ==> ramification_index
                (ring_of_integers k,ring_of_integers l) h Q = 1)
     ==> (!Q. Q IN prime_fibre (k,l) h v
              ==> (\x. if x IN local_integral_set l Q
                       then Cx(&1) else Cx(&0)) IN
                  cbd_local_spherical l Q) /\
         cbd_local_partner (k,l) h sg v
           (cbd_fibre_tensor (k,l) h v
              (\Q x. if x IN local_integral_set l Q
                     then Cx(&1) else Cx(&0)))
           (\x. if x IN local_integral_set k v then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDLP2U_CYCLIC_EXTENSION_NOT_ID) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  CONJ_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDLP2_UNIT_SPHERICAL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `Q:B->bool`] PRIME_FIBRE_NONZERO) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_local_partner] THEN
  ASM_SIMP_TAC[CBDLP2_FIBRE_TENSOR_UNIT; CBDLP2_UNIT_SPHERICAL;
               CBDLP2_SEMILOCAL_UNIT_SPHERICAL] THEN
  ASM_CASES_TAC `?w:B->bool. prime_fibre (k:A ring,l:B ring) h v = {w}` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool`) THEN
    MATCH_MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                        `v:A->bool`; `w:B->bool`] INERT_UNIT_MATCHING) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[IN_SING; RING_OF_INTEGERS] THEN SIMP_TAC[];
    MATCH_MP_TAC LS_SPLIT_UNIT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The spherical Hecke algebra at a nonzero prime as a commutative monoid    *)
(* under the convolution (unit: the indicator of the integral points).       *)
(* ------------------------------------------------------------------------- *)

let CBDLP2_SPHERICAL_MONOID = prove
 (`!(k:A ring) (v:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0 k})
     ==> (!x y. x IN cbd_local_spherical (k:A ring) v /\ y IN
         cbd_local_spherical (k:A ring) v
                ==> hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring x y IN
            cbd_local_spherical (k:A ring) v) /\
         (!x y z. x IN cbd_local_spherical (k:A ring) v /\ y IN
            cbd_local_spherical (k:A ring) v /\ z IN cbd_local_spherical (k:A
            ring) v
                  ==> hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring x
            (hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring y z) =
                      hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring
            (hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring x y) z) /\
         (!x y. x IN cbd_local_spherical (k:A ring) v /\ y IN
            cbd_local_spherical (k:A ring) v
                ==> hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring x y =
            hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring y x) /\
         hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v)))) IN cbd_local_spherical (k:A
            ring) v /\
         (!x. x IN cbd_local_spherical (k:A ring) v ==> hecke_convolution
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))) (local_integral_set (k:A ring)
            v) complex_ring (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))))) x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_local_spherical] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP2_LOCAL_INTEGRAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS; HECKE_CONVOLUTION_ASSOC;
               HECKE_CONVOLUTION_LID; CBDM_HECKE_INDICATOR_ID] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] ANN_PLACE_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GL2_LOCAL_HECKE_MUL_COMM THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let CBDLP2_SPHERICAL_RID = prove
 (`!(k:A ring) (v:A->bool) x.
     number_field k /\ prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0 k}) /\ x IN cbd_local_spherical (k:A ring) v
     ==> hecke_convolution (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)))
            (local_integral_set (k:A ring) v) complex_ring x (hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))) (local_integral_set (k:A ring)
            v) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))))) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_local_spherical] THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_CONVOLUTION_RID THEN
  ASM_SIMP_TAC[CBDLP2_LOCAL_INTEGRAL_SUBGROUP]);;

let CBDLP2_UNIT_EQ_INDICATOR = prove
 (`!(k:A ring) (v:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0 k})
     ==> (\g. if g IN local_integral_set k v then Cx(&1) else Cx(&0)) =
         hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`general_linear_group (fraction_ring(adic_completion_ring (ring_of_integers
       (k:A ring)) v)):((((num->A->bool)#(num->A->bool)->bool)^2^2)group)`;
           `local_integral_set (k:A ring) v`]
   CBDM_HECKE_INDICATOR_ID) THEN
  ASM_SIMP_TAC[CBDLP2_LOCAL_INTEGRAL_SUBGROUP]);;

let CBDLP2_FIBRE_PRIME = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (Q:B->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     Q IN prime_fibre (k,l) h v
     ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC PRIME_FIBRE_NONZERO THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let CBDLP2_CONVOLUTION_POWER_SUM_SPHERICAL = prove
 (`!(k:A ring) (v:A->bool) f n.
     number_field k /\ prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0 k}) /\ f IN cbd_local_spherical (k:A ring) v
     ==> hecke_convolution (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)))
            (local_integral_set (k:A ring) v) complex_ring f
            (cbd_hecke_power_sum (k:A ring) v n) IN cbd_local_spherical (k:A
            ring) v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP2_SPHERICAL_MONOID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL]);;

let CBDLP2_CONVOLUTION_SPHERICAL = prove
 (`!(k:A ring) (v:A->bool) f1 f2.
     number_field k /\ prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0 k}) /\ f1 IN cbd_local_spherical (k:A ring) v /\ f2 IN
         cbd_local_spherical (k:A ring) v
     ==> hecke_convolution (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)))
            (local_integral_set (k:A ring) v) complex_ring f1 f2 IN
            cbd_local_spherical (k:A ring) v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP2_SPHERICAL_MONOID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Split primes: the pullback along the completion homomorphism at a prime   *)
(* Q above v (the transported component of LS_SPLIT_SPHERICAL) is a          *)
(* homomorphism of the spherical Hecke algebras that maps the power sums to  *)
(* the power sums (from LP_SPLIT_TRANSPORT and the general pullback lemmas). *)
(* ------------------------------------------------------------------------- *)

let CBDLP2_SPLIT_PULLBACK = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (Q:B->bool).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\ Q IN prime_fibre (k,l) h v
     ==> (!f. f IN cbd_local_spherical (l:B ring) Q ==> (\g. if g IN
         group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then (f) (ring_matrix_map (adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
            v Q) g) else Cx(&0)) IN cbd_local_spherical (k:A ring) v) /\
         (!f1 f2. f1 IN cbd_local_spherical (l:B ring) Q /\ f2 IN
            cbd_local_spherical (l:B ring) Q
                  ==> (\g. if g IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then (hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring f1 f2)
            (ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v Q) g) else Cx(&0)) =
                      hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring ((\g. if g IN
            group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then (f1) (ring_matrix_map (adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
            v Q) g) else Cx(&0))) ((\g. if g IN group_carrier
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))) then (f2) (ring_matrix_map
            (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v Q) g) else Cx(&0))))
            /\
         (!m. (\g. if g IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then (cbd_hecke_power_sum (l:B ring) Q m) (ring_matrix_map
            (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v Q) g) else Cx(&0)) =
            cbd_hecke_power_sum (k:A ring) v m) /\
         (\g. if g IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q))))) (ring_matrix_map
            (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v Q) g) else Cx(&0)) =
            hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                `Q:B->bool`] LP_SPLIT_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP2_LOCAL_INTEGRAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[cbd_local_spherical] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring))
            v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
            `general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring))
            Q)):(((num->B->bool)#(num->B->bool)->bool)^2^2)group`;
            `(ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v
            Q):((num->A->bool)#(num->A->bool)->bool)^2^2->((num->B->
            bool)#(num->B->bool)->bool)^2^2)`;
      `local_integral_set (k:A ring) v`; `complex_ring`;
      `f:((num->B->bool)#(num->B->bool)->bool)^2^2->complex`]
          HECKE_FUNCTIONS_PULLBACK) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring))
            v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
            `general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring))
            Q)):(((num->B->bool)#(num->B->bool)->bool)^2^2)group`;
            `(ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v
            Q):((num->A->bool)#(num->A->bool)->bool)^2^2->((num->B->
            bool)#(num->B->bool)->bool)^2^2)`;
      `local_integral_set (k:A ring) v`; `complex_ring`;
      `f1:((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `f2:((num->B->bool)#(num->B->bool)->bool)^2^2->complex`]
     HECKE_CONVOLUTION_PULLBACK) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    MP_TAC(ISPECL
     [`general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring))
            v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
            `general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring))
            Q)):(((num->B->bool)#(num->B->bool)->bool)^2^2)group`;
            `(ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v
            Q):((num->A->bool)#(num->A->bool)->bool)^2^2->((num->B->
            bool)#(num->B->bool)->bool)^2^2)`;
      `local_integral_set (k:A ring) v`; `complex_ring`;
      `group_id (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring))
            v))):((num->A->bool)#(num->A->bool)->bool)^2^2`]
            HECKE_INDICATOR_PULLBACK) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; GROUP_ID] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let CBDLP2_SPLIT_PULLBACK_COMP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (Q:B->bool)
    (m:num) (L:num list).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\ Q IN prime_fibre (k,l) h v
     ==> ITLIST (\i y. hecke_convolution (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q)))
            (local_integral_set (l:B ring) Q) complex_ring (cbd_hecke_power_sum
            (l:B ring) Q (i * m)) y) L (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q))))) IN
         cbd_local_spherical (l:B ring) Q /\
         (\g. if g IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then (ITLIST (\i y. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
            (cbd_hecke_power_sum (l:B ring) Q (i * m)) y) L (hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q))) (local_integral_set (l:B ring)
            Q) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q)))))) (ring_matrix_map (adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
            v Q) g) else Cx(&0)) =
         ITLIST (\i z. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring
            (cbd_hecke_power_sum (k:A ring) v (i * m)) z) L (hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))) (local_integral_set (k:A ring)
            v) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                `Q:B->bool`] CBDLP2_SPLIT_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `Q:B->bool`] CBDLP2_FIBRE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`] CBDLP2_SPHERICAL_MONOID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun mth -> ASSUME_TAC(CONJUNCT1 mth) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 mth))))) THEN
  SPEC_TAC(`L:num list`,`L:num list`) THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL]);;

(* ------------------------------------------------------------------------- *)
(* LP_PARTNER_HECKE at a split prime.                                        *)
(* ------------------------------------------------------------------------- *)

let CBDLP2_PARTNER_HECKE_SPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (Q0:B->bool)
    (n:num) (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
        (y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     (!Q. Q IN prime_fibre (k,l) h v ==> x Q IN cbd_local_spherical (l:B ring)
         Q) /\
     Q0 IN prime_fibre (k,l) h v /\
     cbd_local_partner (k,l) h sg v (cbd_fibre_tensor (k:A ring,l:B ring)
         (h:A->B) v x) y
     ==> cbd_local_partner (k,l) h sg v
           (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q. if Q = Q0 then
            hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (x Q)
            (cbd_hecke_power_sum (l:B ring) Q n) else x Q))
           (hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring y
            (cbd_hecke_power_sum (k:A ring) v n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  SUBGOAL_THEN
   `(!Q. Q IN prime_fibre (k:A ring,l:B ring) h v
         ==> ramification_index (ring_of_integers k,ring_of_integers l) h Q =
             1) /\
    (!Q. Q IN prime_fibre (k:A ring,l:B ring) h v
         ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                     `v:A->bool`; `Q:B->bool`]
        PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC CBDLP2_FIBRE_PRIME THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `prime_fibre (k:A ring,l:B ring) h v DELETE (Q0:B->bool)`
    FINITE_SET_OF_DISTINCT_LIST) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_DELETE] THEN MATCH_MP_TAC FINITE_PRIME_FIBRE THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    DISCH_THEN(X_CHOOSE_THEN `qs:(B->bool)list` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(!Q:B->bool. MEM Q qs
                 ==> Q IN prime_fibre (k:A ring,l:B ring) h v /\ ~(Q = Q0)) /\
    set_of_list (CONS Q0 qs) = prime_fibre (k:A ring,l:B ring) h v /\
    PAIRWISE (\Q Q':B->bool. ~(Q = Q')) (CONS Q0 qs)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[set_of_list; PAIRWISE; GSYM ALL_MEM] THEN
    REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN ASM_REWRITE_TAC[IN_DELETE] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                `Q0:B->bool`] CBDLP2_SPLIT_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP2_SPHERICAL_MONOID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun mth ->
    ASSUME_TAC(CONJUNCT1 mth) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                   `x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
            complex`; `CONS (Q0:B->bool) qs`]
      LS_SPLIT_SPHERICAL) THEN
    ASM_REWRITE_TAC[ITLIST] THEN
    DISCH_THEN(fun lsth ->
      MP_TAC(ISPECL [`cbd_fibre_tensor (k:A ring,l:B ring) h v
                       (x:(B->bool)->((num->B->bool)#(num->B->bool)->
            bool)^2^2->complex)`;
                     `y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
            rand(concl lsth)]
       (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
         LP_PARTNER_UNIQUE)) THEN
      ASM_REWRITE_TAC[lsth] THEN DISCH_THEN SUBST_ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                   `\Q:B->bool. if Q = Q0
                                then hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (x Q)
            (cbd_hecke_power_sum (l:B ring) Q n)
                                else
            (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
            Q`;
                   `CONS (Q0:B->bool) qs`]
      LS_SPLIT_SPHERICAL) THEN
    ASM_REWRITE_TAC[ITLIST] THEN ANTS_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[CBDLP2_CONVOLUTION_POWER_SUM_SPHERICAL];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    W(fun (_,w) ->
      let it1 = rand(lhand w) and it = rand(lhand(rand w)) in
      SUBGOAL_THEN (mk_eq(it1,it)) SUBST1_TAC) THENL
     [MATCH_MP_TAC ITLIST_EQ_MEM THEN REWRITE_TAC[] THEN
      X_GEN_TAC `Q:B->bool` THEN GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool` o check
       (fun th -> can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "MEM")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL] THEN
    MATCH_MP_TAC(MATCH_MP COMMUTATIVE_MONOID_RIGHT_COMM
      (CONJ (CONJUNCT1 mth)
            (CONJ (CONJUNCT1(CONJUNCT2 mth))
                  (CONJUNCT1(CONJUNCT2(CONJUNCT2 mth)))))) THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        let vs,b = strip_forall(concl th) in
        length vs = 1 && fst(dest_var(hd vs)) = "f")) THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC ITLIST_IN_MONOID THEN
    ASM_SIMP_TAC[CBDLP2_UNIT_SPHERICAL] THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC
     (MATCH_MP th (ASSUME `MEM (Q:B->bool) qs`))) THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                  `Q:B->bool`] CBDLP2_SPLIT_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* Inert primes: the fibre tensor over a one-point fibre, the map b of       *)
(* cbd_inert_matching.ml for the power sums of the definitions, and          *)
(* LP_PARTNER_HECKE there.                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDLP2_FIBRE_TENSOR_SING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool)
    (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex).
     prime_fibre (k,l) h v = {w}
     ==> cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v x =
         (\g. if g IN group_carrier (general_linear_group (completion_fibre
            (k:A ring,l:B ring) (h:A->B) v))
              then x w (ring_matrix_map (\y. y w) g) else Cx(&0))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_fibre_tensor; CPRODUCT_SING]);;

let CBDLP2_INERT_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     prime_fibre (k,l) h v = {w} /\
     ramification_index (ring_of_integers k,ring_of_integers l) h w = 1
     ==> ?b. (!f. f IN cbd_semilocal_spherical (k:A ring,l:B ring) (h:A->B) v
         ==> b f IN cbd_local_spherical (k:A ring) v) /\
             (!f1 f2. f1 IN cbd_semilocal_spherical (k:A ring,l:B ring)
            (h:A->B) v /\ f2 IN cbd_semilocal_spherical (k:A ring,l:B ring)
            (h:A->B) v
                      ==> b (hecke_convolution (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v))
            (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v)
            complex_ring f1 f2) = hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring (b f1) (b f2))
            /\
             b (hecke_indicator (general_linear_group (completion_fibre (k:A
            ring,l:B ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B
            ring) (h:A->B) v) complex_ring (group_id (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v)))) =
            hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v)))) /\
             (!m. b (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q m)) =
                  cbd_hecke_power_sum (k:A ring) v (extension_degree (k,l) h *
            m)) /\
             (!f. f IN cbd_semilocal_spherical (k:A ring,l:B ring) (h:A->B) v
            ==> cbd_local_partner (k,l) h sg v f (b f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDLP2U_CYCLIC_EXTENSION_NOT_ID) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] ANN_PLACE_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `w:B->bool`;
    `@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A ring))
        v) wq`; `cbd_hecke_power_sum (k:A ring) v`]
   INERT_HECKE_BASE_CHANGE_MATCHING) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; ANN_POWER_SUM_CLAUSES] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC
      `b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)->
          ((num->A->bool)#(num->A->bool)->bool)^2^2->complex` THEN STRIP_TAC
            THEN
  REWRITE_TAC[cbd_local_partner; cbd_semilocal_spherical;
              cbd_local_spherical] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `w:B->bool`;
    `@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A ring))
        v) wq`;
    `b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)->((num->
        A->bool)#(num->A->bool)->bool)^2^2->complex`]
   (REWRITE_RULE[cbd_semilocal_spherical; cbd_local_spherical]
      LP_INERT_POWER_SUM_BASE_CHANGE)) THEN
  ASM_SIMP_TAC[]);;

let CBDLP2_PARTNER_HECKE_INERT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool)
    (n:num) (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
        (y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     prime_fibre (k,l) h v = {w} /\
     ramification_index (ring_of_integers k,ring_of_integers l) h w = 1 /\
     x w IN cbd_local_spherical (l:B ring) w /\
     cbd_local_partner (k,l) h sg v (cbd_fibre_tensor (k:A ring,l:B ring)
         (h:A->B) v x) y
     ==> cbd_local_partner (k,l) h sg v
           (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q. if Q = w then
            hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (x Q)
            (cbd_hecke_power_sum (l:B ring) Q n) else x Q))
           (hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring y
            (cbd_hecke_power_sum (k:A ring) v (extension_degree (k,l) h *
            n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                `w:B->bool`] CBDLP2_INERT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)->
          ((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(prime_ideal (ring_of_integers l) (w:B->bool) /\ ~(w = {ring_0 l})) /\
    (!Q. Q IN prime_fibre (k:A ring,l:B ring) h v
         ==> ramification_index (ring_of_integers k,ring_of_integers l) h Q =
             1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CBDLP2_FIBRE_PRIME THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[IN_SING];
      ASM_SIMP_TAC[IN_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
      (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) IN
          cbd_semilocal_spherical (k:A ring,l:B ring) (h:A->B) v`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `cbd_local_partner (k:A ring,l:B ring) h sg v
        (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
            (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex))
            y` THEN
    REWRITE_TAC[cbd_local_partner] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y =
       (b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)->
           ((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
          (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
            (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex))`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
      `cbd_fibre_tensor (k:A ring,l:B ring) h v
         (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)`]
            LP_PARTNER_UNIQUE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `\Q:B->bool. cbd_hecke_power_sum (l:B ring) Q n`;
    `\Q:B->bool. cbd_hecke_power_sum (l:B ring) Q n`]
        LP_FIBRE_TENSOR_CONVOLUTION) THEN
  ASM_REWRITE_TAC[IN_SING] THEN ANTS_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
    `\Q:B->bool. cbd_hecke_power_sum (l:B ring) Q n`]
        LP_FIBRE_TENSOR_CONVOLUTION) THEN
  ASM_REWRITE_TAC[IN_SING] THEN ANTS_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL];
    DISCH_THEN(ASSUME_TAC o SYM o last o CONJUNCTS)] THEN
  SUBGOAL_THEN
   `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q. if Q = w then
       hecke_convolution (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (x Q)
            (cbd_hecke_power_sum (l:B ring) Q n) else x Q) =
    hecke_convolution (general_linear_group (completion_fibre (k:A ring,l:B
        ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B ring) (h:A->B)
            v) complex_ring (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
            (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex))
            (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q n))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[MATCH_MP CBDLP2_FIBRE_TENSOR_SING
     (ASSUME `prime_fibre (k:A ring,l:B ring) h v = {w}`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_convolution (general_linear_group (completion_fibre (k:A ring,l:B
       ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B ring) (h:A->B)
           v) complex_ring (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
            (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex))
            (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q n)) IN cbd_semilocal_spherical
            (k:A ring,l:B ring) (h:A->B) v`
  ASSUME_TAC THENL
   [REWRITE_TAC[cbd_semilocal_spherical] THEN
    MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
    ASM_SIMP_TAC[S2B_SEMILOCAL_INTEGRAL_SET_SUBGROUP;
                 GSYM cbd_semilocal_spherical];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC
     `hecke_convolution (general_linear_group (completion_fibre (k:A ring,l:B
         ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B ring)
            (h:A->B) v) complex_ring (cbd_fibre_tensor (k:A ring,l:B ring)
            (h:A->B) v
            (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex))
              (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q n))` th) THEN
    if can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "cbd_local_partner")) (concl th)
    then ALL_TAC else failwith "next") THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LP_PARTNER_HECKE: the partner of one Hecke operator above an unramified   *)
(* prime.                                                                    *)
(* ------------------------------------------------------------------------- *)

let LP_PARTNER_HECKE = prove
 (`!(k:A ring) (l:B ring) h sg v Q0 (n:num) x y.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     (!Q. Q IN prime_fibre (k,l) h v
          ==> ramification_index
                (ring_of_integers k,ring_of_integers l) h Q = 1 /\
              x Q IN cbd_local_spherical l Q) /\
     Q0 IN prime_fibre (k,l) h v /\
     cbd_local_partner (k,l) h sg v (cbd_fibre_tensor (k,l) h v x) y
     ==> hecke_convolution
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q0)))
           (local_integral_set l Q0) complex_ring
           (x Q0) (cbd_hecke_power_sum l Q0 n) IN
         cbd_local_spherical l Q0 /\
         cbd_local_partner (k,l) h sg v
           (cbd_fibre_tensor (k,l) h v
              (\Q. if Q = Q0
                   then hecke_convolution
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers l) Q)))
                          (local_integral_set l Q) complex_ring
                          (x Q) (cbd_hecke_power_sum l Q n)
                   else x Q))
           (hecke_convolution
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
              (local_integral_set k v) complex_ring
              y
              (cbd_hecke_power_sum k v
                 (residue_degree (ring_of_integers k,ring_of_integers l) h Q0 *
                  n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `Q0:B->bool`] CBDLP2_FIBRE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDLP2_CONVOLUTION_POWER_SUM_SPHERICAL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `?w:B->bool. prime_fibre (k:A ring,l:B ring) h v = {w}` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool`) THEN
    SUBGOAL_THEN `Q0:B->bool = w` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[IN_SING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `residue_degree (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
        h w = extension_degree (k,l) h`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `w:B->bool`]
        NUMBER_FIELD_RESIDUE_DEGREE_EQ_EXTENSION_DEGREE) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM prime_fibre; IN_SING] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
      REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CBDLP2_PARTNER_HECKE_INERT THEN
    ASM_SIMP_TAC[IN_SING];
    SUBGOAL_THEN
     `residue_degree (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
        h Q0 = 1`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                     `v:A->bool`; `Q0:B->bool`]
        PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN
    MATCH_MP_TAC CBDLP2_PARTNER_HECKE_SPLIT THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ANN_LOWER_PARTNER_FIN at a split prime, for any list L of parts and any   *)
(* exponent m.                                                               *)
(* ------------------------------------------------------------------------- *)

let CBDLP2_PARTNER_FIN_SPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (m:num)
    (L:num list)
        (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
            (y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     (!Q. Q IN prime_fibre (k,l) h v ==> psl Q IN cbd_local_spherical (l:B
         ring) Q) /\
     cbd_local_partner (k,l) h sg v (cbd_fibre_tensor (k:A ring,l:B ring)
         (h:A->B) v psl) y
     ==> cbd_local_partner (k,l) h sg v
           (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
              (\Q. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (psl Q)
                     (ITLIST (\i y. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
            (cbd_hecke_power_sum (l:B ring) Q (i * m)) y) L
                             (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q))))))))
           (hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring y
              (ITLIST
                 (\i z. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring
                          (ITER (CARD(prime_fibre (k,l) h v))
                                (hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring
            (cbd_hecke_power_sum (k:A ring) v (i * m))) (hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))) (local_integral_set (k:A ring)
            v) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))))))
                          z)
                 L (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  SUBGOAL_THEN
   `(!Q. Q IN prime_fibre (k:A ring,l:B ring) h v
         ==> ramification_index (ring_of_integers k,ring_of_integers l) h Q =
             1) /\
    (!Q. Q IN prime_fibre (k:A ring,l:B ring) h v
         ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                     `v:A->bool`; `Q:B->bool`]
        PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC CBDLP2_FIBRE_PRIME THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `prime_fibre (k:A ring,l:B ring) h v`
    FINITE_SET_OF_DISTINCT_LIST) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    DISCH_THEN(X_CHOOSE_THEN `qs:(B->bool)list` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!Q:B->bool. MEM Q qs ==> Q IN prime_fibre (k:A ring,l:B ring) h v`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q:B->bool.
        Q IN prime_fibre (k:A ring,l:B ring) h v
        ==> ITLIST (\i y. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
            (cbd_hecke_power_sum (l:B ring) Q (i * m)) y) L (hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q))) (local_integral_set (l:B ring)
            Q) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))))) IN
            cbd_local_spherical (l:B ring) Q /\
            (\g. if g IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then (ITLIST (\i y. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
            (cbd_hecke_power_sum (l:B ring) Q (i * m)) y) L (hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q))) (local_integral_set (l:B ring)
            Q) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q)))))) (ring_matrix_map (adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
            v Q) g) else Cx(&0)) =
            ITLIST (\i z. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring
            (cbd_hecke_power_sum (k:A ring) v (i * m)) z) L (hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))) (local_integral_set (k:A ring)
            v) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))))) /\
            (!f. f IN cbd_local_spherical (l:B ring) Q ==> (\g. if g IN
            group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then (f) (ring_matrix_map (adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
            v Q) g) else Cx(&0)) IN cbd_local_spherical (k:A ring) v) /\
            (!f1 f2. f1 IN cbd_local_spherical (l:B ring) Q /\ f2 IN
            cbd_local_spherical (l:B ring) Q
                     ==> (\g. if g IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then (hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring f1 f2)
            (ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v Q) g) else Cx(&0)) =
                         hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring ((\g. if g IN
            group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then (f1) (ring_matrix_map (adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
            v Q) g) else Cx(&0))) ((\g. if g IN group_carrier
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))) then (f2) (ring_matrix_map
            (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v Q) g) else Cx(&0))))`
  (LABEL_TAC "pb") THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                  `Q:B->bool`] CBDLP2_SPLIT_PULLBACK) THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                  `Q:B->bool`; `m:num`; `L:num list`]
      CBDLP2_SPLIT_PULLBACK_COMP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP2_SPHERICAL_MONOID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun mth ->
    ASSUME_TAC(CONJUNCT1 mth) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 mth)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                   `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
            complex`; `qs:(B->bool)list`]
      LS_SPLIT_SPHERICAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun lsth ->
      MP_TAC(ISPECL [`cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
          (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)`;
                     `y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
            rand(concl lsth)]
       (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
         LP_PARTNER_UNIQUE)) THEN
      ASM_REWRITE_TAC[lsth] THEN DISCH_THEN SUBST_ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                   `\Q:B->bool.
                      hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
            ((psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
            complex) Q)
                        (ITLIST (\i y. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
            (cbd_hecke_power_sum (l:B ring) Q (i * m)) y) L
                                (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q))))))`;
                   `qs:(B->bool)list`]
      LS_SPLIT_SPHERICAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC CBDLP2_CONVOLUTION_SPHERICAL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    W(fun (_,w) -> SUBGOAL_THEN (mk_eq(lhand w,
      `ITLIST (\Q acc. hecke_convolution (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring
                 (hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring ((\g. if g IN
            group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) then
            ((psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
            complex) Q) (ring_matrix_map (adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
            v Q) g) else Cx(&0)))
                    (ITLIST (\i z. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring
            (cbd_hecke_power_sum (k:A ring) v (i * m)) z) L
                            (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v)))))))
                 acc)
              qs
              (\g. if g IN local_integral_set (k:A ring) v
                   then Cx(&1) else Cx(&0))`)) SUBST1_TAC) THENL
     [MATCH_MP_TAC ITLIST_EQ_MEM THEN REWRITE_TAC[] THEN
      X_GEN_TAC `Q:B->bool` THEN GEN_TAC THEN DISCH_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REMOVE_THEN "pb" (MP_TAC o SPEC `Q:B->bool`) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CBDLP2_UNIT_EQ_INDICATOR] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\Q:B->bool. (\g. if g IN group_carrier (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)))
            then
            ((psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
            complex) Q) (ring_matrix_map (adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
            v Q) g) else Cx(&0))`;
      `ITLIST (\i z. hecke_convolution (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring
            (cbd_hecke_power_sum (k:A ring) v (i * m)) z) L (hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v))) (local_integral_set (k:A ring)
            v) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v)))))`;
      `qs:(B->bool)list`] (MATCH_MP ITLIST_MONOID_MUL_CONST mth))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC ITLIST_IN_MONOID THEN
        ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL];
        X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
        REMOVE_THEN "pb" (MP_TAC o SPEC `Q:B->bool`) THEN
        ASM_SIMP_TAC[] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
        REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\i:num. cbd_hecke_power_sum (k:A ring) v (i * m)`;
      `CARD(prime_fibre (k:A ring,l:B ring) h v)`; `L:num list`]
     (MATCH_MP ITER_MONOID_ITLIST mth))) THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL]));;

(* ------------------------------------------------------------------------- *)
(* The fibre tensor of the composition pieces (any fibre), and               *)
(* ANN_LOWER_PARTNER_FIN at an inert prime, for any list L of parts and any  *)
(* exponent m.                                                               *)
(* ------------------------------------------------------------------------- *)

let CBDLP2_FIBRE_TENSOR_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (f:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) g.
     (!Q. Q IN prime_fibre (k,l) h v ==> f Q = g Q)
     ==> cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v f = cbd_fibre_tensor
         (k:A ring,l:B ring) (h:A->B) v g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_fibre_tensor; FUN_EQ_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]);;

let CBDLP2_FIBRE_TENSOR_COMP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (m:num) (L:num list).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})
     ==> ITLIST (\i acc. hecke_convolution (general_linear_group
         (completion_fibre (k:A ring,l:B ring) (h:A->B) v))
            (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v)
            complex_ring (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q (i * m))) acc) L
                (hecke_indicator (general_linear_group (completion_fibre (k:A
            ring,l:B ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B
            ring) (h:A->B) v) complex_ring (group_id (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v)))) IN
            cbd_semilocal_spherical (k:A ring,l:B ring) (h:A->B) v /\
         cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q. ITLIST (\i y.
            hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
            (cbd_hecke_power_sum (l:B ring) Q (i * m)) y) L
                           (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q)))))) =
         ITLIST (\i acc. hecke_convolution (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v))
            (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v)
            complex_ring (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q (i * m))) acc) L
                (hecke_indicator (general_linear_group (completion_fibre (k:A
            ring,l:B ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B
            ring) (h:A->B) v) complex_ring (group_id (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,l:B ring) h v
        ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `Q:B->bool`] CBDLP2_FIBRE_PRIME) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    S2B_SEMILOCAL_INTEGRAL_SET_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (completion_fibre (k:A ring,l:B ring) (h:A->B)
       v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group`;
           `semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v`]
            CBDM_HECKE_INDICATOR_ID) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`L:num list`,`L:num list`) THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[ITLIST] THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[cbd_semilocal_spherical] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    TRANS_TAC EQ_TRANS
     `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q x. if x IN
         local_integral_set (l:B ring) Q
                   then Cx(&1) else Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CBDLP2_FIBRE_TENSOR_EQ THEN
      X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDLP2_UNIT_EQ_INDICATOR THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[CBDLP2_FIBRE_TENSOR_UNIT]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i0:num`; `t:num list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN
   `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q. ITLIST (\i y.
       hecke_convolution (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
            (cbd_hecke_power_sum (l:B ring) Q (i * m)) y) t
                      (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q)))))) IN cbd_semilocal_spherical
            (k:A ring,l:B ring) (h:A->B) v`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `\Q:B->bool. cbd_hecke_power_sum (l:B ring) Q (i0 * m)`;
    `\Q:B->bool. ITLIST (\i y. hecke_convolution (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q)))
            (local_integral_set (l:B ring) Q) complex_ring (cbd_hecke_power_sum
            (l:B ring) Q (i * m)) y) t
                        (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q)))))`] LP_FIBRE_TENSOR_CONVOLUTION)
            THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL] THEN
    MATCH_MP_TAC ITLIST_IN_MONOID THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL; CBDLP2_SPHERICAL_MONOID;
                 CBDLP2_CONVOLUTION_SPHERICAL];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cbd_semilocal_spherical] THEN
  MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
  ASM_REWRITE_TAC[GSYM cbd_semilocal_spherical]);;

let CBDLP2_PARTNER_FIN_INERT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool)
    (m:num) (L:num list)
        (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
    (y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     prime_fibre (k,l) h v = {w} /\
     ramification_index (ring_of_integers k,ring_of_integers l) h w = 1 /\
     psl w IN cbd_local_spherical (l:B ring) w /\
     cbd_local_partner (k,l) h sg v (cbd_fibre_tensor (k:A ring,l:B ring)
         (h:A->B) v psl) y
     ==> cbd_local_partner (k,l) h sg v
           (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
              (\Q. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (psl Q)
                     (ITLIST (\i y. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
            (cbd_hecke_power_sum (l:B ring) Q (i * m)) y) L
                             (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q))))))))
           (hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring y
              (ITLIST
                 (\i z. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring
                          (cbd_hecke_power_sum (k:A ring) v (extension_degree
            (k,l) h * i * m)) z)
                 L (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                `w:B->bool`] CBDLP2_INERT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)->
          ((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(prime_ideal (ring_of_integers l) (w:B->bool) /\ ~(w = {ring_0 l})) /\
    (!Q. Q IN prime_fibre (k:A ring,l:B ring) h v
         ==> ramification_index (ring_of_integers k,ring_of_integers l) h Q =
             1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CBDLP2_FIBRE_PRIME THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[IN_SING];
      ASM_SIMP_TAC[IN_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
      (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) IN
          cbd_semilocal_spherical (k:A ring,l:B ring) (h:A->B) v`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `cbd_local_partner (k:A ring,l:B ring) h sg v
        (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
            (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
            complex)) y` THEN
    REWRITE_TAC[cbd_local_partner] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y =
       (b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)->
           ((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
          (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
            (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
            complex))`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
      `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
          (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)`]
            LP_PARTNER_UNIQUE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L. ITLIST (\i acc. hecke_convolution (general_linear_group
       (completion_fibre (k:A ring,l:B ring) (h:A->B) v))
           (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v) complex_ring
            (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q (i * m))) acc) L
               (hecke_indicator (general_linear_group (completion_fibre (k:A
            ring,l:B ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B
            ring) (h:A->B) v) complex_ring (group_id (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v)))) IN
            cbd_semilocal_spherical (k:A ring,l:B ring) (h:A->B) v /\
        cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q. ITLIST (\i y.
            hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
            (cbd_hecke_power_sum (l:B ring) Q (i * m)) y) L
                          (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q)))))) =
        ITLIST (\i acc. hecke_convolution (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v))
            (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v)
            complex_ring (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q (i * m))) acc) L
               (hecke_indicator (general_linear_group (completion_fibre (k:A
            ring,l:B ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B
            ring) (h:A->B) v) complex_ring (group_id (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v))))`
  (LABEL_TAC "comp") THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDLP2_FIBRE_TENSOR_COMP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
       cbd_hecke_power_sum (l:B ring) Q (i * m)) IN cbd_semilocal_spherical
           (k:A ring,l:B ring) (h:A->B) v`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `\Q:B->bool. cbd_hecke_power_sum (l:B ring) Q (i * m)`;
      `\Q:B->bool. cbd_hecke_power_sum (l:B ring) Q (i * m)`]
     LP_FIBRE_TENSOR_CONVOLUTION) THEN
    ASM_REWRITE_TAC[IN_SING] THEN ANTS_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L.
       (b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)->
           ((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
          (ITLIST (\i acc. hecke_convolution (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v))
            (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v)
            complex_ring (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q (i * m))) acc) L
                  (hecke_indicator (general_linear_group (completion_fibre (k:A
            ring,l:B ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B
            ring) (h:A->B) v) complex_ring (group_id (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v))))) =
        ITLIST (\i z. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring
                        (cbd_hecke_power_sum (k:A ring) v (extension_degree
            (k,l) h * i * m)) z)
               L (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v))) (local_integral_set (k:A ring) v) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC list_INDUCT THEN ASM_REWRITE_TAC[ITLIST] THEN
    MAP_EVERY X_GEN_TAC [`i0:num`; `t:num list`] THEN DISCH_TAC THEN
    REMOVE_THEN "comp" (MP_TAC o SPEC `t:num list`) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ITLIST (\i y. hecke_convolution (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w)))
           (local_integral_set (l:B ring) w) complex_ring (cbd_hecke_power_sum
            (l:B ring) w (i * m)) y) L (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            w))) (local_integral_set (l:B ring) w) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) w))))) IN cbd_local_spherical (l:B
            ring) w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ITLIST_IN_MONOID THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL; CBDLP2_SPHERICAL_MONOID;
                 CBDLP2_CONVOLUTION_SPHERICAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
    `\Q:B->bool. ITLIST (\i y. hecke_convolution (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q)))
            (local_integral_set (l:B ring) Q) complex_ring (cbd_hecke_power_sum
            (l:B ring) Q (i * m)) y) L
                        (hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q)))))`] LP_FIBRE_TENSOR_CONVOLUTION)
            THEN
  ASM_REWRITE_TAC[IN_SING] THEN ANTS_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS)] THEN
  REMOVE_THEN "comp" (MP_TAC o SPEC `L:num list`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `hecke_convolution (general_linear_group (completion_fibre (k:A ring,l:B
       ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B ring) (h:A->B)
           v) complex_ring (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v
            (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
            complex))
            (ITLIST (\i acc. hecke_convolution (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v))
            (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v)
            complex_ring (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q (i * m))) acc) L
                    (hecke_indicator (general_linear_group (completion_fibre
            (k:A ring,l:B ring) (h:A->B) v)) (semilocal_integral_set (k:A
            ring,l:B ring) (h:A->B) v) complex_ring (group_id
            (general_linear_group (completion_fibre (k:A ring,l:B ring)
            (h:A->B) v))))) IN cbd_semilocal_spherical (k:A ring,l:B ring)
            (h:A->B) v`
  ASSUME_TAC THENL
   [REWRITE_TAC[cbd_semilocal_spherical] THEN
    MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
    ASM_SIMP_TAC[S2B_SEMILOCAL_INTEGRAL_SET_SUBGROUP;
                 GSYM cbd_semilocal_spherical];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC
     `hecke_convolution (general_linear_group (completion_fibre (k:A ring,l:B
         ring) (h:A->B) v)) (semilocal_integral_set (k:A ring,l:B ring)
            (h:A->B) v) complex_ring (cbd_fibre_tensor (k:A ring,l:B ring)
            (h:A->B) v
            (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
            complex))
              (ITLIST (\i acc. hecke_convolution (general_linear_group
            (completion_fibre (k:A ring,l:B ring) (h:A->B) v))
            (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v)
            complex_ring (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) v (\Q.
            cbd_hecke_power_sum (l:B ring) Q (i * m))) acc) L
                      (hecke_indicator (general_linear_group (completion_fibre
            (k:A ring,l:B ring) (h:A->B) v)) (semilocal_integral_set (k:A
            ring,l:B ring) (h:A->B) v) complex_ring (group_id
            (general_linear_group (completion_fibre (k:A ring,l:B ring)
            (h:A->B) v)))))` th) THEN
    if can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "cbd_local_partner")) (concl th)
    then ALL_TAC else failwith "next") THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ANN_LOWER_PARTNER_FIN: the designated partner of the finite piece j of    *)
(* the companion at an unramified prime of a.                                *)
(* ------------------------------------------------------------------------- *)

let CBDLP2_FIBRE_VALUATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool) (Q:B->bool) a.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     Q IN prime_fibre (k,l) h p /\
     ramification_index (ring_of_integers k,ring_of_integers l) h Q = 1 /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
     ==> dedekind_valuation (ring_of_integers l,l) I Q (h a) =
         dedekind_valuation (ring_of_integers k,k) I p a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `a:A`]
    NUMBER_FIELD_VALUATION_RAMIFICATION_INDEX) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; INT_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

let ANN_LOWER_PARTNER_FIN = prove
 (`!(k:A ring) (l:B ring) h sg a p j psl y.
   cbd_cyclic_extension (k,l) h sg /\
   a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
   prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ a IN p /\
   (!Q. Q IN prime_fibre (k,l) h p
        ==> ramification_index (ring_of_integers k,ring_of_integers l) h Q = 1
            /\
            psl Q IN cbd_local_spherical l Q) /\
   j < cbd_comp_card l (h a) /\
   cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p psl) y
   ==> cbd_local_partner (k,l) h sg p
         (cbd_fibre_tensor (k,l) h p
            (\Q. hecke_convolution (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers l) Q)))
                (local_integral_set l Q) complex_ring (psl Q) (cbd_comp_fin l
                (h a) j Q)))
         (hecke_convolution (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
             (local_integral_set k p) complex_ring y
            (ITLIST
               (\i z. hecke_convolution (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers k)
                   p))) (local_integral_set k p) complex_ring
                        (ITER (CARD(prime_fibre (k,l) h p))
                           (hecke_convolution (general_linear_group
                               (fraction_ring(adic_completion_ring
                               (ring_of_integers k) p))) (local_integral_set k
                               p) complex_ring
                              (cbd_hecke_power_sum k p
                                 ((extension_degree (k,l) h DIV
                                   CARD(prime_fibre (k,l) h p)) *
                                  i * (num_of_int(dedekind_valuation
                                      (ring_of_integers k,k) I (p) (a))))))
                           (hecke_indicator (general_linear_group
                               (fraction_ring(adic_completion_ring
                               (ring_of_integers k) p))) (local_integral_set k
                               p) complex_ring
                              (group_id (general_linear_group
                                  (fraction_ring(adic_completion_ring
                                  (ring_of_integers k) p))))))
                        z)
               (EL j (cbd_comp_list l (h a)))
               (hecke_indicator (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers k)
                   p))) (local_integral_set k p) complex_ring
                  (group_id (general_linear_group
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                      p)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  SUBGOAL_THEN
   `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) p (\Q. hecke_convolution
       (general_linear_group (fraction_ring(adic_completion_ring
           (ring_of_integers (l:B ring)) Q))) (local_integral_set (l:B ring) Q)
            complex_ring
            ((psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
            complex) Q)
                      (cbd_comp_fin l ((h:A->B) a) j Q)) =
    cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) p (\Q. hecke_convolution
        (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q))) (local_integral_set (l:B ring)
            Q) complex_ring (psl Q)
                  (ITLIST
                    (\i y. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q))) (local_integral_set (l:B ring) Q) complex_ring
                             (cbd_hecke_power_sum (l:B ring) Q
                                (i * num_of_int
                                       (dedekind_valuation
                                          (ring_of_integers k,k) I p a))) y)
                    (EL j (cbd_comp_list l (h a))) (hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q))) (local_integral_set (l:B ring)
            Q) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            Q)))))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CBDLP2_FIBRE_TENSOR_EQ THEN X_GEN_TAC `Q:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[cbd_comp_fin] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`; `a:A`] CBDLP2_FIBRE_VALUATION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `?w:B->bool. prime_fibre (k:A ring,l:B ring) h p = {w}` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool`) THEN
    ASM_REWRITE_TAC[CARD_SING; DIV_1; ITER_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDLP2_SPHERICAL_RID) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> SIMP_TAC[th; ANN_POWER_SUM_SPHERICAL]) THEN
    ASM_SIMP_TAC[ANN_POWER_SUM_SPHERICAL; CBDLP2_SPHERICAL_RID] THEN
    MATCH_MP_TAC CBDLP2_PARTNER_FIN_INERT THEN
    EXISTS_TAC `w:B->bool` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check
     (fun th -> is_forall(concl th))) THEN
    ASM_REWRITE_TAC[IN_SING] THEN SIMP_TAC[];
    SUBGOAL_THEN
     `extension_degree (k:A ring,l:B ring) h DIV
      CARD(prime_fibre (k,l) h p) = 1`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                     `p:A->bool`] PRIME_FIBRE_SPLIT_HAS_SIZE) THEN
      ASM_REWRITE_TAC[HAS_SIZE] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN MATCH_MP_TAC DIV_REFL THEN
      ASM_MESON_TAC[PRIME_0];
      ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN
    MATCH_MP_TAC CBDLP2_PARTNER_FIN_SPLIT THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Towards LP_PARTNER_CONV: the partner of a convolution at an inert prime,  *)
(* and of a convolution of two fibre tensors at a split prime.               *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_lp_partner_saved_interface;;
type_invention_error := cbd_lp_partner_saved_tie;;
