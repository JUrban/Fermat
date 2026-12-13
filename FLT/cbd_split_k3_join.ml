(* ========================================================================= *)
(* Langlands-Tunnell at 3, the split complex places: THE NAMED PARTNER IS    *)
(* THE DESIGNATED PARTNER. The statements LS_K3 (where the infinite places   *)
(* split, the named partner cbd_split_arch_partner of a factor that the      *)
(* companion accepts is its designated partner cbd_arch_partner, lies in the *)
(* algebra and is bi-invariant) and LS_K3_CONV (it commutes with the         *)
(* convolution of accepted factors) are derived from LS_K3_SCALE: a constant *)
(* with these properties exists, so the constant cbd_split_arch_scale,       *)
(* chosen by the choice operator in FLT/cbd_defs.ml, has them                *)
(* (CBDK3_SPLIT_ARCH_SCALE_CHOSEN, CBDK3_LS_K3_BASE).                        *)
(*                                                                           *)
(* Loading: LS_K3_SCALE is a theorem of FLT/cbd_split_arch.ml, which this    *)
(* file needs. This file must be loaded BEFORE the files that use LS_K3 or   *)
(* LS_K3_CONV (the annihilator family, the comparison, the descent).         *)
(* ========================================================================= *)

let cbd_split_k3_join_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
(* LS_K3_SCALE.                                                              *)
type_invention_error := false;;
needs "FLT/cbd_split_arch.ml";;
type_invention_error := true;;

let cbd_split_k3_join_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The free variable of a goal with a given name.                            *)

let cbdk3_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("cbdk3_fv: no free variable "^name);;

(* If a constant with the properties of LS_K3_SCALE exists, the chosen       *)
(* constant has them.                                                        *)

let CBDK3_SPLIT_ARCH_SCALE_CHOSEN = prove
 (`!(k:A ring) (l:B ring) h sg (iota:B->(A->complex)->complex).
     (?a. &0 < a /\
         (!phia. phia IN cbd_arch_accepted l
                 ==> cbd_split_arch_bc (k,l) h sg iota a phia IN
                     cbd_arch_algebra k (cbd_ktypes k) /\
                     arch_bi_invariant k
                       (cbd_split_arch_bc (k,l) h sg iota a phia) /\
                     are_matching_arch (k,l) h sg phia
                       (cbd_split_arch_bc (k,l) h sg iota a phia)) /\
         (!phia psia c1 c2.
             phia IN cbd_arch_accepted l /\ psia IN cbd_arch_accepted l
             ==> cbd_split_arch_bc (k,l) h sg iota a
                   (\x. c1 * phia x + c2 * psia x) =
                 (\x. c1 * cbd_split_arch_bc (k,l) h sg iota a phia x +
                      c2 * cbd_split_arch_bc (k,l) h sg iota a psia x)) /\
         (!phia psia.
             phia IN cbd_arch_accepted l /\ psia IN cbd_arch_accepted l
             ==> cbd_arch_convolution l phia psia IN
                 cbd_arch_algebra l (cbd_ktypes l) /\
                 arch_bi_invariant l (cbd_arch_convolution l phia psia) /\
                 cbd_split_arch_bc (k,l) h sg iota a
                   (cbd_arch_convolution l phia psia) =
                 cbd_arch_convolution k
                   (cbd_split_arch_bc (k,l) h sg iota a phia)
                   (cbd_split_arch_bc (k,l) h sg iota a psia)))
     ==> &0 < (cbd_split_arch_scale (k,l) h sg iota) /\
         (!phia. phia IN cbd_arch_accepted l
                 ==> cbd_split_arch_bc (k,l) h sg iota (cbd_split_arch_scale
                     (k,l) h sg iota) phia IN
                     cbd_arch_algebra k (cbd_ktypes k) /\
                     arch_bi_invariant k
                       (cbd_split_arch_bc (k,l) h sg iota
                           (cbd_split_arch_scale (k,l) h sg iota) phia) /\
                     are_matching_arch (k,l) h sg phia
                       (cbd_split_arch_bc (k,l) h sg iota
                           (cbd_split_arch_scale (k,l) h sg iota) phia)) /\
         (!phia psia c1 c2.
             phia IN cbd_arch_accepted l /\ psia IN cbd_arch_accepted l
             ==> cbd_split_arch_bc (k,l) h sg iota (cbd_split_arch_scale (k,l)
                 h sg iota)
                   (\x. c1 * phia x + c2 * psia x) =
                 (\x. c1 * cbd_split_arch_bc (k,l) h sg iota
                     (cbd_split_arch_scale (k,l) h sg iota) phia x +
                      c2 * cbd_split_arch_bc (k,l) h sg iota
                          (cbd_split_arch_scale (k,l) h sg iota) psia x)) /\
         (!phia psia.
             phia IN cbd_arch_accepted l /\ psia IN cbd_arch_accepted l
             ==> cbd_arch_convolution l phia psia IN
                 cbd_arch_algebra l (cbd_ktypes l) /\
                 arch_bi_invariant l (cbd_arch_convolution l phia psia) /\
                 cbd_split_arch_bc (k,l) h sg iota (cbd_split_arch_scale (k,l)
                     h sg iota)
                   (cbd_arch_convolution l phia psia) =
                 cbd_arch_convolution k
                   (cbd_split_arch_bc (k,l) h sg iota (cbd_split_arch_scale
                       (k,l) h sg iota) phia)
                   (cbd_split_arch_bc (k,l) h sg iota (cbd_split_arch_scale
                       (k,l) h sg iota) psia))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  PURE_REWRITE_TAC[cbd_split_arch_scale] THEN CONV_TAC SELECT_CONV THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* The properties of the named partner (linearity included).                 *)

let CBDK3_LS_K3_BASE = prove
 (`!(k:A ring) (l:B ring) h sg.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota)
     ==> (!phia. phia IN cbd_arch_accepted l
                 ==> cbd_split_arch_partner (k,l) h sg phia IN
                     cbd_arch_algebra k (cbd_ktypes k) /\
                     arch_bi_invariant k
                       (cbd_split_arch_partner (k,l) h sg phia) /\
                     are_matching_arch (k,l) h sg phia
                       (cbd_split_arch_partner (k,l) h sg phia)) /\
         (!phia psia c1 c2.
             phia IN cbd_arch_accepted l /\ psia IN cbd_arch_accepted l
             ==> cbd_split_arch_partner (k,l) h sg
                   (\x. c1 * phia x + c2 * psia x) =
                 (\x. c1 * cbd_split_arch_partner (k,l) h sg phia x +
                      c2 * cbd_split_arch_partner (k,l) h sg psia x)) /\
         (!phia psia.
             phia IN cbd_arch_accepted l /\ psia IN cbd_arch_accepted l
             ==> cbd_arch_convolution l phia psia IN
                 cbd_arch_algebra l (cbd_ktypes l) /\
                 arch_bi_invariant l (cbd_arch_convolution l phia psia) /\
                 cbd_split_arch_partner (k,l) h sg
                   (cbd_arch_convolution l phia psia) =
                 cbd_arch_convolution k
                   (cbd_split_arch_partner (k,l) h sg phia)
                   (cbd_split_arch_partner (k,l) h sg psia))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SELECT_RULE))) THEN
  PURE_REWRITE_TAC[cbd_split_arch_partner] THEN
  ABBREV_TAC
   `io = @iota. arch_algebra_embedding (k:A ring,l:B ring) (h:A->B) iota` THEN
  W(fun gl ->
      let v = cbdk3_fv gl in
      let th = SPECL [v "k"; v "l"; v "h"; v "sg"; v "io"] LS_K3_SCALE in
      SUBGOAL_THEN (rand(concl th))
        (MP_TAC o MATCH_MP CBDK3_SPLIT_ARCH_SCALE_CHOSEN) THENL
       [MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* LS_K3 and LS_K3_CONV.                                                     *)

let LS_K3 = prove
 (`!(k:A ring) (l:B ring) h sg pa.
        cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
        (?iota. arch_algebra_embedding (k,l) h iota) /\
        pa IN cbd_arch_accepted l
        ==> cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa
              (cbd_split_arch_partner (k,l) h sg pa) /\
            cbd_split_arch_partner (k,l) h sg pa IN
            cbd_arch_algebra k (cbd_ktypes k) /\
            arch_bi_invariant k (cbd_split_arch_partner (k,l) h sg pa)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDK3_LS_K3_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `pa:((B->complex)->complex)^2^2->complex` o
    CONJUNCT1) THEN
  ASM_REWRITE_TAC[cbd_arch_partner] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let LS_K3_CONV = prove
 (`!(k:A ring) (l:B ring) h sg pa1 pa2.
        cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
        (?iota. arch_algebra_embedding (k,l) h iota) /\
        pa1 IN cbd_arch_accepted l /\ pa2 IN cbd_arch_accepted l
        ==> cbd_arch_convolution l pa1 pa2 IN
            cbd_arch_algebra l (cbd_ktypes l) /\
            arch_bi_invariant l (cbd_arch_convolution l pa1 pa2) /\
            cbd_split_arch_partner (k,l) h sg (cbd_arch_convolution l pa1
                pa2) =
            cbd_arch_convolution k (cbd_split_arch_partner (k,l) h sg pa1)
              (cbd_split_arch_partner (k,l) h sg pa2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDK3_LS_K3_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o
    SPECL [`pa1:((B->complex)->complex)^2^2->complex`;
           `pa2:((B->complex)->complex)^2^2->complex`] o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN TRY(DISCH_THEN ACCEPT_TAC));;

the_interface := cbd_split_k3_join_saved_interface;;
type_invention_error := cbd_split_k3_join_saved_tie;;
