(* ========================================================================= *)
(* The named partner of a pure tensor at the split complex places            *)
(* (Langlands-Tunnell): the statements that use the scale of the fibre       *)
(* integral (LS_K3_SCALE of FLT/cbd_split_arch.ml).                          *)
(*                                                                           *)
(*   LS_K3_TENSOR: for a cyclic extension                                    *)
(*     l of k of prime degree, k without real places, and a Haar measure mu  *)
(*     of GL2(C), the named partner cbd_split_arch_partner of a pure tensor  *)
(*     over l is a positive constant times the pure tensor over k of the     *)
(*     iterated convolutions for mu of the components at the places above    *)
(*     each place of k, in the order of any list that enumerates them        *)
(*     (LSKT_K3_TENSOR_SCALE of FLT/cbd_split_tensors.ml and the positivity  *)
(*     of the chosen scale).                                                 *)
(*                                                                           *)
(* The file uses LS_K3_SCALE (FLT/cbd_split_arch.ml). The file sets the      *)
(* numeral priorities after its needs lines and restores the interface at    *)
(* the end.                                                                  *)
(* ========================================================================= *)

let cbd_split_arch_partner_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;

(* LS_K3_SCALE.                                                              *)
type_invention_error := false;;
needs "FLT/cbd_split_arch.ml";;
type_invention_error := true;;

let cbd_split_arch_partner_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* LS_K3_TENSOR.                                                             *)
(* ------------------------------------------------------------------------- *)

let LS_K3_TENSOR = prove
 (`!(k:A ring) (l:B ring) h sg mu.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) mu
     ==> ?c. &0 < c /\
             !f ws.
                (!w. w IN infinite_places l
                     ==> smooth_compact_gl2c (f w) /\
                         cbd_real_u2_bi_invariant (f w)) /\
                (!v. v IN infinite_places k
                     ==> set_of_list (ws v) = places_above (k,l) h v /\
                         PAIRWISE (\w w'. ~(w = w')) (ws v))
                ==> cbd_split_arch_partner (k,l) h sg
                      (cbd_arch_pure_tensor l f) =
                    (\x. Cx c *
                         cbd_arch_pure_tensor k
                           (\v. ITLIST
                                  (\w acc. cbd_real_gl2c_conv mu (f w) acc)
                                  (TL (ws v)) (f (HD (ws v))))
                           x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LSKT_K3_TENSOR_SCALE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `@iota:B->(A->complex)->complex.
        arch_algebra_embedding (k:A ring,l:B ring) h iota`] LS_K3_SCALE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let sth = SELECT_RULE th in
    let stm = rand(lhand(concl sth)) in
    SUBGOAL_THEN
     (mk_eq(`cbd_split_arch_scale (k:A ring,l:B ring) (h:A->B) (sg:B->B)
               (@iota. arch_algebra_embedding (k,l) h iota)`,stm))
     SUBST1_TAC THENL
     [REWRITE_TAC[cbd_split_arch_scale]; ACCEPT_TAC(CONJUNCT1 sth)]));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_split_arch_partner_saved_interface;;
type_invention_error := cbd_split_arch_partner_saved_tie;;
