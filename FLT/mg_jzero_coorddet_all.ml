(* ========================================================================= *)
(* The determinant of a Frobenius element on the rational Tate module of     *)
(* J_0(N), at every prime other than p (also the primes dividing the level). *)
(*                                                                           *)
(* Let k be an algebraically closed field, algebraic over the rationals, p a *)
(* prime, {b0,b1} a basis of the rational Tate module of J_0(N) at p over    *)
(* its rational Hecke algebra, and sg a Frobenius element at a place over a  *)
(* prime l other than p, with sg b0 = a b0 + c b1 and sg b1 = b b0 + d b1.   *)
(* Then a d - b c = l in the algebra                                         *)
(* (FROBENIUS_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JZERO_OF_NE).       *)
(*                                                                           *)
(* For l not dividing N this is the determinant twisted by the diamond       *)
(* operator on J_H(N) (FLT/mg_pair_det_end.ml) at the subgroup H of all      *)
(* units, where the diamond operators are the identity                       *)
(* (FLT/mg_bridge_hecke.ml). That theorem rests on a pairing bf on the       *)
(* rational Tate module of J_H(M) with bf (<l> (sg x)) (sg y) = l * bf x y   *)
(* for a Frobenius element sg at l (FLT/mg_pair_simil.ml), and there         *)
(* the prime l must not divide M for one reason only: the Fricke             *)
(* automorphism wf satisfies wf o sg = sg o <u> o wf for every automorphism  *)
(* sg of k that raises the M-th roots of unity to the power u (FRICKE_AUT_XH *)
(* of FLT/mg_pair_fricke_aut.ml), and a Frobenius element at l raises        *)
(* them to the power l when l does not divide M. Here the theorems of that   *)
(* chain are proved in the general form, with the index u of the diamond     *)
(* operator separated from the multiplier l:                                 *)
(*                                                                           *)
(*   FRICKE_PIC0_GALOIS                 Wf (Sg x) = Sg (<u> (Wf x)) on the   *)
(*                                      Jacobian, for every sg, u as above   *)
(*   EXISTS_FRICKE_ALGEQUIV_XH_GALOIS   the Fricke automorphism with its     *)
(*                                      laws on the Jacobian and this one    *)
(*   EXISTS_DIAMOND_GALOIS_SIMILITUDE_PAIRING_RATIONAL_TATE_MODULE_JH        *)
(*                                      the pairing bf with                  *)
(*                                      bf (<u> (sg x)) (sg y) = l * bf x y  *)
(*                                      for a Frobenius element sg at ANY    *)
(*                                      prime l other than p                 *)
(*   DIAMOND_MUL_COORD_DET_OF_SIMILITUDE_PAIRING_GEN                         *)
(*                                      <u> (a d - b c) = l from such a      *)
(*                                      pairing                              *)
(*   DIAMOND_MUL_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JH_GEN           *)
(*                                      the same for a Frobenius element at  *)
(*                                      any prime l other than p             *)
(*                                                                           *)
(* The theorems FRICKE_PIC0_FROBENIUS,                                       *)
(* EXISTS_FRICKE_ALGEQUIV_XH_FUNCTION_FIELD_BAR,                             *)
(* EXISTS_DIAMOND_FROBENIUS_SIMILITUDE_PAIRING_RATIONAL_TATE_MODULE_JH,      *)
(* DIAMOND_MUL_COORD_DET_OF_SIMILITUDE_PAIRING and                           *)
(* DIAMOND_MUL_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JH are the cases   *)
(* u = l, l not dividing M, and the proofs here are theirs, with the index u *)
(* in the place of l where the diamond operator is meant. An exponent u      *)
(* exists for every sg and is prime to M                                     *)
(* (GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT_COPRIME), and for H = all units the *)
(* diamond operator <u> is the identity of the algebra                       *)
(* (RATIONAL_HECKE_ALGEBRA_H_RING_1, DIAMOND_H_BAR_UNITS): so the            *)
(* determinant of a Frobenius element at l is l on J_0(N) also when l        *)
(* divides N.                                                                *)
(*                                                                           *)
(* General lemmas: GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT_COPRIME and          *)
(* RATIONAL_HECKE_ALGEBRA_H_RING_1.                                          *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let mg_jzero_coorddet_all_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_bridge_algebra.ml";;
type_invention_error := false;;
needs "FLT/mg_pair_det_end.ml";;

let mg_jzero_coorddet_all_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element t of a Galois group raises the n-th roots of unity to one      *)
(* power a, and a is prime to n (the exponent of the inverse of t is an      *)
(* inverse of a modulo n).                                                   *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT_COPRIME = prove
 (`!(k:A ring) (l:B ring) h t zeta n.
        integral_domain l /\ t IN group_carrier(galois_group(k,l) h) /\
        zeta IN ring_carrier l /\ ring_order l zeta = n /\ ~(n = 0)
        ==> ?a. coprime(a,n) /\
                !z. z IN ring_carrier l /\ ring_pow l z n = ring_1 l
                    ==> t z = ring_pow l z a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `inverse (t:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `t:B->B`]
      GROUP_INV) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[GALOIS_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. inverse (t:B->B) (t x) = x` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t:B->B`; `ring_carrier(l:B ring)`]
      PERMUTES_INVERSES) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[IN_GALOIS_GROUP]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `inverse (t:B->B)`; `zeta:B`; `n:num`]
   GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B->B`; `zeta:B`; `n:num`]
   GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (LABEL_TAC "A")) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (LABEL_TAC "B")) THEN
  EXISTS_TAC `a:num` THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "A" ACCEPT_TAC] THEN
  SUBGOAL_THEN `ring_pow l (zeta:B) n = ring_1 l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `(a * b == 1) (mod n)` MP_TAC THENL
   [ALL_TAC; CONV_TAC NUMBER_RULE] THEN
  MP_TAC(ISPECL [`l:B ring`; `zeta:B`; `a * b`; `1`] RING_POW_EQ_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW_1; RING_POW_MUL] THEN
  USE_THEN "A" (MP_TAC o SPEC `zeta:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "B" (MP_TAC o SPEC `(t:B->B) zeta`) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th])]);;

(* ------------------------------------------------------------------------- *)
(* The identity of the algebra of the operators of J_H(M) on the rational    *)
(* Tate module is the identity map of the module.                            *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_ALGEBRA_H_RING_1 = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p (sp:num->bool).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ prime p
     ==> ring_1 (rational_hecke_algebra_h k h M H p sp) =
         RESTRICTION
          (group_carrier
            (FST(rational_tate_module
                  (curve_pic0
                    (k,laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
                    (laurent_const k)) p)))
          (\y. y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
                 `sp:num->bool`] RATIONAL_TATE_MODULE_GEN_OP_H) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `FST(rational_tate_module
          (curve_pic0
            (k:B ring,
             laurent_base_change (rational_field,k) (h:real->B)
               (xh_function_field M H))
            (laurent_const k)) p)`;
    `SND(rational_tate_module
          (curve_pic0
            (k:B ring,
             laurent_base_change (rational_field,k) (h:real->B)
               (xh_function_field M H))
            (laurent_const k)) p)`;
    `cohcarrier_gens M sp`;
    `\gn y (n:num). gen_op_h (k:B ring) (h:real->B) M H gn (y n)`]
   OPERATOR_SUBALGEBRA_FACTS) THEN
  REWRITE_TAC[PAIR; GSYM rational_hecke_algebra_h] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o el 2 o CONJUNCTS));;

(* ========================================================================= *)
(* The Fricke automorphism and the Galois group: the law on the Jacobian for *)
(* every automorphism of k.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let wf satisfy the Galois law of the Fricke automorphism (FRICKE_AUT_XH   *)
(* of FLT/mg_pair_fricke_aut.ml) and let sg be an element of the Galois      *)
(* group of k that raises the M-th roots of unity to the power u, u prime to *)
(* M. Then on the Jacobian Wf o Sg = Sg o <u> o Wf. (FRICKE_PIC0_FROBENIUS   *)
(* of FLT/mg_pair_fricke_pic0.ml is the case of a Frobenius element at       *)
(* a prime l that does not divide M, with u = l; the proof is the same       *)
(* without its last step.)                                                   *)
(* ------------------------------------------------------------------------- *)

let FRICKE_PIC0_GALOIS = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) wf u sg x.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     (!sg c x.
        (?s. s IN group_carrier
                   (galois_group
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) /\
             is_diamond_aut_h_bar k h M H c s) /\
        sg IN group_carrier(galois_group (rational_field,k) h) /\
        (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
             ==> sg z = ring_pow k z c) /\
        x IN ring_carrier
              (laurent_base_change (rational_field,k) h
                 (xh_function_field M H))
        ==> wf (laurent_coeffmap (k,k) sg x) =
            laurent_coeffmap (k,k) sg
             (diamond_aut_h_bar k h M H c (wf x))) /\
     coprime(u,M) /\
     sg IN group_carrier(galois_group (rational_field,k) h) /\
     (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
          ==> sg z = ring_pow k z u) /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> IMAGE (frag_extend (frag_of o IMAGE wf))
          (IMAGE (frag_extend
            (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
         IMAGE (frag_extend
           (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
          (diamond_h_bar k h M H u
            (IMAGE (frag_extend (frag_of o IMAGE wf)) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[diamond_h_bar; IMAGE_FRAG_EXTEND_IMAGE_COMPOSE] THEN
  MATCH_MP_TAC XH_PIC0_IMAGE_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`] THEN
  ASM_REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EXISTS_IS_DIAMOND_AUT_H_BAR THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke automorphism of the function field of X_H(M) over k with its   *)
(* laws on the Jacobian: the Hecke correspondences, the diamond operators,   *)
(* the involution, and the law for every element of the Galois group of k.   *)
(* (EXISTS_FRICKE_ALGEQUIV_XH_FUNCTION_FIELD_BAR of                          *)
(* FLT/mg_pair_fricke_card.ml has the last law for the Frobenius             *)
(* elements at the primes that do not divide M only.)                        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_FRICKE_ALGEQUIV_XH_GALOIS = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H}
     ==> ?wf.
          wf IN group_carrier
                 (galois_group
                   (k,laurent_base_change (rational_field,k) h
                        (xh_function_field M H))
                   (laurent_const k)) /\
          (!l x.
             prime l /\ hecke_inputs_h_along k h M H l /\
             finite_extension
              (laurent_base_change (rational_field,k) h
                 (xh_function_field M H),
               laurent_base_change (rational_field,k) h
                 (xh_top_function_field_c rational_field M H (M * l)))
              (hecke_alpha_h_bar k M H l) /\
             x IN group_carrier
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k))
             ==> hecke_pic0_h_bar_transpose k h M H l
                  (IMAGE (frag_extend (frag_of o IMAGE wf)) x) =
                 IMAGE (frag_extend (frag_of o IMAGE wf))
                  (hecke_pic0_h_bar k h M H l x)) /\
          (!d x.
             coprime(d,M) /\
             x IN group_carrier
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k))
             ==> diamond_h_bar k h M H d
                  (IMAGE (frag_extend (frag_of o IMAGE wf))
                    (diamond_h_bar k h M H d x)) =
                 IMAGE (frag_extend (frag_of o IMAGE wf)) x) /\
          (!x. x IN group_carrier
                     (curve_pic0
                       (k,laurent_base_change (rational_field,k) h
                            (xh_function_field M H))
                       (laurent_const k))
               ==> IMAGE (frag_extend (frag_of o IMAGE wf))
                    (IMAGE (frag_extend (frag_of o IMAGE wf)) x) = x) /\
          (!u sg x.
             coprime(u,M) /\
             sg IN group_carrier(galois_group (rational_field,k) h) /\
             (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
                  ==> sg z = ring_pow k z u) /\
             x IN group_carrier
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k))
             ==> IMAGE (frag_extend (frag_of o IMAGE wf))
                  (IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
                 IMAGE (frag_extend
                   (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                  (diamond_h_bar k h M H u
                    (IMAGE (frag_extend (frag_of o IMAGE wf)) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
    ALGEBRAIC_CLOSURE_RATIONAL_COMPLEX_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `iota:B->complex`
   (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `iota:B->complex`; `M:num`;
                 `H:int->bool`] FRICKE_AUT_XH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `wf:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     (CONJUNCTS_THEN2 (LABEL_TAC "spec") (LABEL_TAC "gal"))))) THEN
  EXISTS_TAC
   `wf:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_PIC0_HECKE THEN
    EXISTS_TAC `iota:B->complex` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_PIC0_DIAMOND THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC FRICKE_DIAMOND_FIELD THEN
    EXISTS_TAC `iota:B->complex` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_PIC0_INVOLUTION THEN
    MAP_EVERY EXISTS_TAC
     [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_PIC0_GALOIS THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The similitude pairing on the rational Tate module of the Jacobian of     *)
(* X_H(M), with the law for the Frobenius elements at every prime other than *)
(* p: with the Weil form ef and the Fricke automorphism wf, the form         *)
(* bf x y = ef x (Wf y) is bilinear over the p-adic numbers, alternating,    *)
(* with trivial left kernel, the Hecke operators at all primes and the       *)
(* diamond operators are self-adjoint for it, and                            *)
(*                                                                           *)
(*     bf (<u> (sg x)) (sg y) = l * bf x y                                   *)
(*                                                                           *)
(* for a Frobenius element sg at a prime l other than p that raises the M-th *)
(* roots of unity to the power u, u prime to M: sg multiplies the Weil form  *)
(* by l (XH_TATE_PAIRING_FROBENIUS of FLT/mg_pair_simil.ml, for every        *)
(* prime l other than p) and Wf o Sg = Sg o <u> o Wf. The theorem            *)
(* EXISTS_DIAMOND_FROBENIUS_SIMILITUDE_PAIRING_RATIONAL_TATE_MODULE_JH of    *)
(* that file is the case u = l of a prime l that does not divide M, and the  *)
(* proof is the one given there: its first six clauses word for word, its    *)
(* last clause with the index u of the diamond operator in the place of l    *)
(* (the multiplier stays l). The inputs of the Hecke and diamond operators   *)
(* are a theorem (HECKE_DIAMOND_INPUTS_H_ALL) and are not assumed.           *)
(* ========================================================================= *)

let EXISTS_DIAMOND_GALOIS_SIMILITUDE_PAIRING_RATIONAL_TATE_MODULE_JH = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     prime p
     ==> ?bf.
          (!y. y IN group_carrier
                     (FST(rational_tate_module
                           (curve_pic0
                             (k,laurent_base_change (rational_field,k) h
                                  (xh_function_field M H))
                             (laurent_const k)) p))
               ==> module_homomorphism (padic_number_field p)
                    (rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p,
                     ring_module(padic_number_field p))
                    (\x. bf x y)) /\
          (!x. x IN group_carrier
                     (FST(rational_tate_module
                           (curve_pic0
                             (k,laurent_base_change (rational_field,k) h
                                  (xh_function_field M H))
                             (laurent_const k)) p))
               ==> module_homomorphism (padic_number_field p)
                    (rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p,
                     ring_module(padic_number_field p))
                    (bf x)) /\
          (!q x y.
             prime q /\
             x IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p)) /\
             y IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p))
             ==> bf (\n. hecke_operator_h_along k h M H q (x n)) y =
                 bf x (\n. hecke_operator_h_along k h M H q (y n))) /\
          (!e x y.
             coprime(e,M) /\
             x IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p)) /\
             y IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p))
             ==> bf (\n. diamond_h_bar k h M H e (x n)) y =
                 bf x (\n. diamond_h_bar k h M H e (y n))) /\
          (!x. x IN group_carrier
                     (FST(rational_tate_module
                           (curve_pic0
                             (k,laurent_base_change (rational_field,k) h
                                  (xh_function_field M H))
                             (laurent_const k)) p))
               ==> bf x x = ring_0(padic_number_field p)) /\
          (!x. x IN group_carrier
                     (FST(rational_tate_module
                           (curve_pic0
                             (k,laurent_base_change (rational_field,k) h
                                  (xh_function_field M H))
                             (laurent_const k)) p)) /\
               (!y. y IN group_carrier
                          (FST(rational_tate_module
                                (curve_pic0
                                  (k,laurent_base_change (rational_field,k) h
                                       (xh_function_field M H))
                                  (laurent_const k)) p))
                    ==> bf x y = ring_0(padic_number_field p))
               ==> x = group_id
                        (FST(rational_tate_module
                              (curve_pic0
                                (k,laurent_base_change (rational_field,k) h
                                     (xh_function_field M H))
                                (laurent_const k)) p))) /\
          (!l v m sg u x y.
             prime l /\ ~(l = p) /\
             valuation_lies_over k (v,m) l /\
             sg IN group_carrier(galois_group (rational_field,k) h) /\
             is_frobenius_at (rational_field,k) h (v,m) l sg /\
             coprime(u,M) /\
             (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
                  ==> sg z = ring_pow k z u) /\
             x IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p)) /\
             y IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p))
             ==> bf (\n. diamond_h_bar k h M H u
                         (rational_galois_rep
                           (\s. IMAGE (frag_extend (frag_of o
                                         IMAGE (laurent_coeffmap (k,k) s)))) sg
                           x n))
                    (rational_galois_rep
                      (\s. IMAGE (frag_extend (frag_of o
                                    IMAGE (laurent_coeffmap (k,k) s)))) sg
                      y) =
                 ring_mul (padic_number_field p)
                   (ring_of_num (padic_number_field p) l) (bf x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    HECKE_DIAMOND_INPUTS_H_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
      QBAR_SETTING_ALGEBRAIC_CLOSURE_RATIONAL) THEN
    ASM_REWRITE_TAC[QBAR_SETTING_ALGEBRAIC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_FUNCTION_FIELD_BAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_PIC0_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "Hin") (LABEL_TAC "Din") o
    GEN_REWRITE_RULE I [hecke_diamond_inputs_h_all]) THEN
  MP_TAC(ISPECL [`k:B ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_CHAR_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zeta:num->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "zeta") ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_function_field M (H:int->bool))`;
    `laurent_const (k:B ring)`; `p:num`; `zeta:num->B`]
   CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS_CURVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      num->int->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "al")
   (CONJUNCTS_THEN2 (LABEL_TAC "ar") (CONJUNCTS_THEN2 (LABEL_TAC "sl")
   (CONJUNCTS_THEN2 (LABEL_TAC "sr") (CONJUNCTS_THEN2 (LABEL_TAC "lev")
   (CONJUNCTS_THEN2 (LABEL_TAC "anti") (LABEL_TAC "nd"))))))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    EXISTS_FRICKE_ALGEQUIV_XH_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `wf:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "L1")
   (CONJUNCTS_THEN2 (LABEL_TAC "L2") (CONJUNCTS_THEN2 (LABEL_TAC "L3")
     (LABEL_TAC "L4")))))) THEN
  MP_TAC(ISPECL
   [`laurent_const (k:B ring)`;
    `wf:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `k:B ring`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_function_field M (H:int->bool))`]
   IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (curve_pic0
       (k:B ring,
        laurent_base_change (rational_field,k) (h:real->B)
          (xh_function_field M H))
       (laurent_const k),
      curve_pic0
       (k,laurent_base_change (rational_field,k) h
            (xh_function_field M H))
       (laurent_const k))
     (IMAGE (frag_extend (frag_of o
        IMAGE (wf:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->B)#((1->num)->B)->bool)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `I:B->B` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `wj = IMAGE (frag_extend (frag_of o
           IMAGE (wf:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->B)#((1->num)->B)->bool))))` THEN
  SUBGOAL_THEN
   `!a n. a IN group_carrier
                (tate_module
                  (curve_pic0
                    (k:B ring,
                     laurent_base_change (rational_field,k) (h:real->B)
                       (xh_function_field M H))
                    (laurent_const k)) p)
          ==> a n IN group_carrier
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k))`
  (LABEL_TAC "comp") THENL
   [ASM_SIMP_TAC[IN_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)) a.
        group_homomorphism
         (curve_pic0
           (k:B ring,
            laurent_base_change (rational_field,k) (h:real->B)
              (xh_function_field M H))
           (laurent_const k),
          curve_pic0
           (k,laurent_base_change (rational_field,k) h
                (xh_function_field M H))
           (laurent_const k)) f /\
        a IN group_carrier
              (tate_module
                (curve_pic0
                  (k,laurent_base_change (rational_field,k) h
                       (xh_function_field M H))
                  (laurent_const k)) p)
        ==> (\n. f (a n)) IN
            group_carrier
             (tate_module
               (curve_pic0
                 (k,laurent_base_change (rational_field,k) h
                      (xh_function_field M H))
                 (laurent_const k)) p)`
  (LABEL_TAC "tin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TATE_MODULE_MAP_IN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`curve_pic0
      (k:B ring,
       laurent_base_change (rational_field,k) (h:real->B)
         (xh_function_field M H))
      (laurent_const k)`;
    `p:num`;
    `wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)`]
   TATE_MODULE_MAP_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Wmul") (LABEL_TAC "Wsmul")) THEN
  MP_TAC(ISPECL
   [`curve_pic0
      (k:B ring,
       laurent_base_change (rational_field,k) (h:real->B)
         (xh_function_field M H))
      (laurent_const k)`;
    `p:num`;
    `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
      (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
        (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           num->int->bool)
        a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                   (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
               (b n))`]
   TATE_MODULE_PAIRING_RATIONAL_FORM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THENL
     [USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "al" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "Wmul" (MP_TAC o SPECL
       [`b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `b':num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "sl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "Wsmul" (MP_TAC o SPECL
       [`a:num->int->bool`;
        `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "sr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->int->bool)#(num->int->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bl") (CONJUNCTS_THEN2 (LABEL_TAC "br")
     (LABEL_TAC "pres")))) THEN
  EXISTS_TAC
   `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->int->bool)#(num->int->bool)->bool` THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier
                (tate_module
                  (curve_pic0
                    (k:B ring,
                     laurent_base_change (rational_field,k) (h:real->B)
                       (xh_function_field M H))
                    (laurent_const k)) p) /\
          b IN group_carrier
                (tate_module
                  (curve_pic0
                    (k,laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
                    (laurent_const k)) p)
          ==> (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 num->int->bool)
               a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool)->
                          (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                            bool)) (b n)) IN
              ring_carrier(padic_integer_ring p)`
  (LABEL_TAC "bval") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "val" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "tin" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier
              (tate_module
                (curve_pic0
                  (k:B ring,
                   laurent_base_change (rational_field,k) (h:real->B)
                     (xh_function_field M H))
                  (laurent_const k)) p)
        ==> (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                       bool)) (wj (a n))) = a`
  (LABEL_TAC "Winv") THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN BETA_TAC THEN USE_THEN "L3" MATCH_MP_TAC THEN
    USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier
                (tate_module
                  (curve_pic0
                    (k:B ring,
                     laurent_base_change (rational_field,k) (h:real->B)
                       (xh_function_field M H))
                    (laurent_const k)) p) /\
          b IN group_carrier
                (tate_module
                  (curve_pic0
                    (k,laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
                    (laurent_const k)) p)
          ==> (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 num->int->bool)
               (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool)->
                        (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                          bool)) (a n)) (\n. wj (b n)) =
              e a b`
  (LABEL_TAC "Wpair") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
      `zeta:num->B`;
      `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         num->int->bool`;
      `wf:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)`;
      `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
     XH_TATE_PAIRING_AUT_INVARIANT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier
                (tate_module
                  (curve_pic0
                    (k:B ring,
                     laurent_base_change (rational_field,k) (h:real->B)
                       (xh_function_field M H))
                    (laurent_const k)) p) /\
          b IN group_carrier
                (tate_module
                  (curve_pic0
                    (k,laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
                    (laurent_const k)) p)
          ==> (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 num->int->bool)
               b (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool)->
                          (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                            bool)) (a n)) =
              ring_neg (padic_integer_ring p) (e a (\n. wj (b n)))`
  (LABEL_TAC "banti") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "Wpair" (MP_TAC o SPECL
     [`b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
               (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
           ((a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
             bool) n)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "tin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    USE_THEN "Winv" (MP_TAC o SPEC
     `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "anti" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier
              (tate_module
                (curve_pic0
                  (k:B ring,
                   laurent_base_change (rational_field,k) (h:real->B)
                     (xh_function_field M H))
                  (laurent_const k)) p) /\
        (!b. b IN group_carrier
                   (tate_module
                     (curve_pic0
                       (k,laurent_base_change (rational_field,k) h
                            (xh_function_field M H))
                       (laurent_const k)) p)
             ==> (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool)->
                    (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                      bool)->
                    num->int->bool)
                  a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                    bool)->
                             (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                               bool)) (b n)) =
                 ring_0 (padic_integer_ring p))
        ==> a = group_id
                 (tate_module
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) p)`
  (LABEL_TAC "bnd") THENL
   [X_GEN_TAC `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
     bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z")) THEN
    USE_THEN "nd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
      bool` THEN DISCH_TAC THEN
    USE_THEN "Winv" (MP_TAC o SPEC
     `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th])] THEN
    USE_THEN "z" (MP_TAC o SPEC
     `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
              (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
          ((y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
            bool) n)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "bl" ACCEPT_TAC;
    USE_THEN "br" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC
     [`q:num`; `x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "Hin" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_OPERATOR_H_ALONG_EQ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_PIC0_H_BAR_HOMOMORPHISM) THEN
    ASSUME_TAC(MATCH_MP PRIME_IMP_NZ (ASSUME `prime q`)) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `q:num`]
      XH_HECKE_MAPS_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`;
      `hecke_pic0_h_bar (k:B ring) h M H q`;
      `hecke_pic0_h_bar (k:B ring) h M H q`]
     TATE_MODULE_FORM_ADJOINT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC
       [`a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(\n. hecke_pic0_h_bar (k:B ring) h M H q
              ((a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p) /\
        (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p) /\
        (\n. hecke_pic0_h_bar (k:B ring) h M H q
              ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN USE_THEN "tin" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             (hecke_pic0_h_bar (k:B ring) h M H q
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n))) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      ASSUME_TAC THENL
       [USE_THEN "tin" (MP_TAC o SPECL
         [`(wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
               (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
          `\n. hecke_pic0_h_bar (k:B ring) h M H q
                ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                  bool) n)`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
        ALL_TAC] THEN
      USE_THEN "anti" (MP_TAC o SPECL
       [`\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)`;
        `\n. hecke_pic0_h_bar (k:B ring) h M H q
              ((a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
        `zeta:num->B`;
        `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           num->int->bool`;
        `q:num`;
        `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)`;
        `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
       XH_TATE_PAIRING_HECKE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `(\n. hecke_pic0_h_bar_transpose (k:B ring) h M H q
              ((wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                   (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n))) =
        (\n. wj (hecke_pic0_h_bar k h M H q (b n)))`
      SUBST1_TAC THENL
       [ABS_TAC THEN USE_THEN "L1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "anti" (MP_TAC o SPECL
       [`a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             (hecke_pic0_h_bar (k:B ring) h M H q
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_NEG_NEG THEN USE_THEN "val" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPECL
       [`x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC
     [`d:num`; `x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "Din" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `d:num`]
      DIAMOND_H_BAR_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`;
      `diamond_h_bar (k:B ring) h M H d`;
      `diamond_h_bar (k:B ring) h M H d`]
     TATE_MODULE_FORM_ADJOINT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC
       [`a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(\n. diamond_h_bar (k:B ring) h M H d
              ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      ASSUME_TAC THENL
       [USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             (diamond_h_bar (k:B ring) h M H d
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n))) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      ASSUME_TAC THENL
       [USE_THEN "tin" (MP_TAC o SPECL
         [`(wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
               (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
          `\n. diamond_h_bar (k:B ring) h M H d
                ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                  bool) n)`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)) =
        (\n. diamond_h_bar (k:B ring) h M H d
              (wj (diamond_h_bar k h M H d (b n))))`
      SUBST1_TAC THENL
       [ABS_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "L2" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "comp" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
        `zeta:num->B`;
        `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           num->int->bool`;
        `diamond_aut_h_bar (k:B ring) h M H d`;
        `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             (diamond_h_bar (k:B ring) h M H d
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n))`]
       XH_TATE_PAIRING_AUT_INVARIANT) THEN
      ASM_REWRITE_TAC[GSYM diamond_h_bar];
      DISCH_THEN(MP_TAC o SPECL
       [`x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`]
     TATE_MODULE_FORM_ANTISYM) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "Banti")] THEN
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`]
     TATE_MODULE_FORM_IN_CARRIER) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "Bcar")] THEN
    X_GEN_TAC `x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
      bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC FIELD_ADD_SELF_EQ_0 THEN
    MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool)
      x x IN ring_carrier(padic_number_field p)`
    ASSUME_TAC THENL
     [USE_THEN "Bcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "Banti" (MP_TAC o SPECL
     [`x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    MATCH_MP_TAC RING_ADD_RNEG THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`]
     TATE_MODULE_FORM_NONDEGENERATE) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC
     [`l:num`; `v:B->bool`; `m:B->bool`; `sg:B->B`; `u:num`;
      `x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
    STRIP_TAC THEN REWRITE_TAC[rational_galois_rep] THEN
    MP_TAC(ISPECL [`h:real->B`; `sg:B->B`; `rational_field`; `k:B ring`]
      IN_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "Din" (MP_TAC o SPEC `u:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `u:num`]
      DIAMOND_H_BAR_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                   `sg:B->B`] XH_PIC0_GALOIS_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC
     `sj = IMAGE (frag_extend (frag_of o
             IMAGE (laurent_coeffmap (k:B ring,k) sg)))` THEN
    SUBGOAL_THEN
     `group_homomorphism
       (curve_pic0
         (k:B ring,
          laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H))
         (laurent_const k),
        curve_pic0
         (k,laurent_base_change (rational_field,k) h
              (xh_function_field M H))
         (laurent_const k))
       (diamond_h_bar k h M H u o
        (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
            (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `curve_pic0
         (k:B ring,
          laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H))
         (laurent_const k)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_INCLUSION_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`;
      `diamond_h_bar (k:B ring) h M H u o
       (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
      `(sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
      `ring_of_num (padic_integer_ring p) l`]
     TATE_MODULE_FORM_SIMILITUDE) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM] THEN
      MAP_EVERY X_GEN_TAC
       [`a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(\n. (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p) /\
        (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\n. (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                  (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
              ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n))) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      ASSUME_TAC THENL
       [USE_THEN "tin" (MP_TAC o SPECL
         [`(sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
               (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
          `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                   (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n)`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                  (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
              ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n))) =
        (\n. diamond_h_bar (k:B ring) h M H u (sj (wj (b n))))`
      SUBST1_TAC THENL
       [ABS_TAC THEN
        SUBGOAL_THEN
         `(b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) n IN
          group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) /\
          (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
              (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)) (b n) IN
          group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            USE_THEN "comp" (MP_TAC o SPECL
             [`\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool)->
                       (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                   ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                     bool) n)`;
              `n:num`]) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]];
          ALL_TAC] THEN
        USE_THEN "L4" (MP_TAC o SPECL
         [`u:num`; `sg:B->B`;
          `(b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
            bool) n`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `u:num`;
          `sg:B->B`;
          `(wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
               (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
           ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) n)`]
         DIAMOND_H_BAR_COEFFMAP_COMM) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
        `zeta:num->B`;
        `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           num->int->bool`;
        `diamond_aut_h_bar (k:B ring) h M H u`;
        `\n. (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)`;
        `\n. (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                  (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
              ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n))`]
       XH_TATE_PAIRING_AUT_INVARIANT) THEN
      ASM_REWRITE_TAC[GSYM diamond_h_bar] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
        `zeta:num->B`;
        `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           num->int->bool`;
        `l:num`; `v:B->bool`; `m:B->bool`; `sg:B->B`;
        `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)`]
       XH_TATE_PAIRING_FROBENIUS) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPECL
       [`x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ASM_REWRITE_TAC[]]]);;


(* ========================================================================= *)
(* The determinant from a similitude pairing, with the index u of the        *)
(* diamond operator and the multiplier l separated: for a bilinear form bf   *)
(* on the rational Tate module, alternating, nondegenerate, with the Hecke   *)
(* and diamond operators self-adjoint, and an element sg of the Galois group *)
(* with bf (<u> (sg x)) (sg y) = l * bf x y, the matrix (a b; c d) of sg in  *)
(* a basis b0, b1 over the algebra of the operators has                      *)
(* <u> * (a * d - b * c) = l. (DIAMOND_MUL_COORD_DET_OF_SIMILITUDE_PAIRING   *)
(* of FLT/mg_pair_det_jh.ml is the case u = l; the proof is the same:        *)
(* OPERATOR_SUBALGEBRA_SIMILITUDE_DET_BASIS of FLT/mg_pair_det_alg.ml        *)
(* is stated for any element dr of the algebra and any number l.)            *)
(* ========================================================================= *)

let DIAMOND_MUL_COORD_DET_OF_SIMILITUDE_PAIRING_GEN = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p (sp:num->bool) bf b0 b1 l u
    sg a b c d.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     prime p /\ coprime(u,M) /\
     sg IN group_carrier(galois_group (rational_field,k) h) /\
     (!y. y IN group_carrier
                (FST(rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p))
          ==> module_homomorphism (padic_number_field p)
               (rational_tate_module
                 (curve_pic0
                   (k,laurent_base_change (rational_field,k) h
                        (xh_function_field M H))
                   (laurent_const k)) p,
                ring_module(padic_number_field p))
               (\x. bf x y)) /\
     (!x. x IN group_carrier
                (FST(rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p))
          ==> module_homomorphism (padic_number_field p)
               (rational_tate_module
                 (curve_pic0
                   (k,laurent_base_change (rational_field,k) h
                        (xh_function_field M H))
                   (laurent_const k)) p,
                ring_module(padic_number_field p))
               (bf x)) /\
     (!x. x IN group_carrier
                (FST(rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p))
          ==> bf x x = ring_0(padic_number_field p)) /\
     (!x. x IN group_carrier
                (FST(rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p)) /\
          (!y. y IN group_carrier
                     (FST(rational_tate_module
                           (curve_pic0
                             (k,laurent_base_change (rational_field,k) h
                                  (xh_function_field M H))
                             (laurent_const k)) p))
               ==> bf x y = ring_0(padic_number_field p))
          ==> x = group_id
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p))) /\
     (!q x y.
        prime q /\
        x IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p)) /\
        y IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p))
        ==> bf (\n. hecke_operator_h_along k h M H q (x n)) y =
            bf x (\n. hecke_operator_h_along k h M H q (y n))) /\
     (!e x y.
        coprime(e,M) /\
        x IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p)) /\
        y IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p))
        ==> bf (\n. diamond_h_bar k h M H e (x n)) y =
            bf x (\n. diamond_h_bar k h M H e (y n))) /\
     (!x y.
        x IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p)) /\
        y IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p))
        ==> bf (\n. diamond_h_bar k h M H u
                     (rational_galois_rep
                       (\s. IMAGE (frag_extend (frag_of o
                                     IMAGE (laurent_coeffmap (k,k) s)))) sg
                       x n))
               (rational_galois_rep
                 (\s. IMAGE (frag_extend (frag_of o
                               IMAGE (laurent_coeffmap (k,k) s)))) sg y) =
            ring_mul (padic_number_field p)
              (ring_of_num (padic_number_field p) l) (bf x y)) /\
     module_basis (rational_hecke_algebra_h k h M H p sp)
       (FST(rational_tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p),
        (\t y. t y)) {b0,b1} /\
     a IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     b IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     c IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     d IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     rational_galois_rep
      (\s. IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) s)))) sg b0 =
     group_mul
       (FST(rational_tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p))
       (a b0) (c b1) /\
     rational_galois_rep
      (\s. IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) s)))) sg b1 =
     group_mul
       (FST(rational_tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p))
       (b b0) (d b1)
     ==> ring_mul (rational_hecke_algebra_h k h M H p sp)
           (RESTRICTION
             (group_carrier
               (FST(rational_tate_module
                     (curve_pic0
                       (k,laurent_base_change (rational_field,k) h
                            (xh_function_field M H))
                       (laurent_const k)) p)))
             (\y (n:num). gen_op_h k h M H (INR (&u)) (y n)))
           (ring_sub (rational_hecke_algebra_h k h M H p sp)
              (ring_mul (rational_hecke_algebra_h k h M H p sp) a d)
              (ring_mul (rational_hecke_algebra_h k h M H p sp) b c)) =
         ring_of_num (rational_hecke_algebra_h k h M H p sp) l`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
                 `sp:num->bool`; `u:num`]
    RATIONAL_HECKE_ALGEBRA_H_DIAMOND) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
                 `sp:num->bool`; `sg:B->B`]
    RATIONAL_TATE_MODULE_XH_GALOIS) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
                 `sp:num->bool`] RATIONAL_TATE_MODULE_GEN_OP_H) THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun fq -> DISCH_THEN(fun fo -> DISCH_THEN(fun fg ->
   DISCH_THEN(fun fd -> DISCH_THEN(fun hyp ->
    let hs = CONJUNCTS hyp in
    let frv = MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (CONJUNCT1 fg) in
    MP_TAC(REWRITE_RULE[PAIR; GSYM rational_hecke_algebra_h] (ISPECL
     [`padic_number_field p`;
      `FST(rational_tate_module
            (curve_pic0
              (k:B ring,
               laurent_base_change (rational_field,k) (h:real->B)
                 (xh_function_field M H))
              (laurent_const k)) p)`;
      `SND(rational_tate_module
            (curve_pic0
              (k:B ring,
               laurent_base_change (rational_field,k) (h:real->B)
                 (xh_function_field M H))
              (laurent_const k)) p)`;
      `cohcarrier_gens M sp`;
      `\gn y (n:num). gen_op_h (k:B ring) (h:real->B) M H gn (y n)`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`;
      `rational_galois_rep
        (\s. IMAGE (frag_extend (frag_of o
                      IMAGE (laurent_coeffmap (k:B ring,k) s)))) (sg:B->B)`;
      `RESTRICTION
        (group_carrier
          (FST(rational_tate_module
                (curve_pic0
                  (k:B ring,
                   laurent_base_change (rational_field,k) (h:real->B)
                     (xh_function_field M H))
                  (laurent_const k)) p)))
        (\y (n:num). gen_op_h (k:B ring) (h:real->B) M H (INR (&u)) (y n))`;
      `l:num`;
      `b0:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `b1:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `a:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `b:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `c:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `d:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
     OPERATOR_SUBALGEBRA_SIMILITUDE_DET_BASIS)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[fq; fo; fg; fd] THEN REWRITE_TAC hs THEN CONJ_TAC THENL
       [REWRITE_TAC[FORALL_SUM_THM; gen_op_h; COHCARRIER_GENS_CLAUSES] THEN
        CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC(el 4 hs) THEN
          ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN MATCH_MP_TAC(el 5 hs) THEN
          ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC COHCARRIER_GENS_DIAMOND_COPRIME THEN
          EXISTS_TAC `sp:num->bool` THEN
          ASM_REWRITE_TAC[COHCARRIER_GENS_CLAUSES]];
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[frv; RESTRICTION_DEFINED] THEN
        REWRITE_TAC[gen_op_h; NUM_OF_INT_OF_NUM] THEN
        MATCH_MP_TAC(el 6 hs) THEN ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]))))));;

(* ========================================================================= *)
(* The determinant of a Frobenius element at ANY prime l other than p on the *)
(* rational Tate module of J_H(M): if sg raises the M-th roots of unity to   *)
(* the power u, u prime to M, then <u> * (a * d - b * c) = l in the algebra  *)
(* of the operators. (DIAMOND_MUL_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_       *)
(* MODULE_JH of FLT/mg_pair_det_end.ml is the case u = l of a prime l        *)
(* that does not divide M.)                                                  *)
(* ========================================================================= *)

let DIAMOND_MUL_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JH_GEN = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p (sp:num->bool) b0 b1 l v m sg u
  a b c d.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     prime p /\
     module_basis (rational_hecke_algebra_h k h M H p sp)
       (FST(rational_tate_module
              (curve_pic0
                (k,laurent_base_change (rational_field,k) h
                     (xh_function_field M H))
                (laurent_const k)) p),
        (\t y. t y)) {b0,b1} /\
     prime l /\ ~(l = p) /\
     valuation_lies_over k (v,m) l /\
     sg IN group_carrier(galois_group (rational_field,k) h) /\
     is_frobenius_at (rational_field,k) h (v,m) l sg /\
     coprime(u,M) /\
     (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
          ==> sg z = ring_pow k z u) /\
     a IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     b IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     c IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     d IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     rational_galois_rep
       (\s. IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) s)))) sg b0 =
     group_mul
       (FST(rational_tate_module
              (curve_pic0
                (k,laurent_base_change (rational_field,k) h
                     (xh_function_field M H))
                (laurent_const k)) p))
       (a b0) (c b1) /\
     rational_galois_rep
       (\s. IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) s)))) sg b1 =
     group_mul
       (FST(rational_tate_module
              (curve_pic0
                (k,laurent_base_change (rational_field,k) h
                     (xh_function_field M H))
                (laurent_const k)) p))
       (b b0) (d b1)
     ==> ring_mul (rational_hecke_algebra_h k h M H p sp)
           (RESTRICTION
             (group_carrier
               (FST(rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p)))
             (\y (n:num). gen_op_h k h M H (INR (&u)) (y n)))
           (ring_sub (rational_hecke_algebra_h k h M H p sp)
              (ring_mul (rational_hecke_algebra_h k h M H p sp) a d)
              (ring_mul (rational_hecke_algebra_h k h M H p sp) b c)) =
         ring_of_num (rational_hecke_algebra_h k h M H p sp) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`]
    EXISTS_DIAMOND_GALOIS_SIMILITUDE_PAIRING_RATIONAL_TATE_MODULE_JH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->int->bool)#(num->int->bool)->bool`
   (fun th ->
    let cls = CONJUNCTS th in
    MATCH_MP_TAC DIAMOND_MUL_COORD_DET_OF_SIMILITUDE_PAIRING_GEN THEN
    MAP_EVERY EXISTS_TAC
     [`bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`;
      `b0:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `b1:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `sg:B->B`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC(butlast cls) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(last cls) THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN
    ASM_REWRITE_TAC[])));;

(* ========================================================================= *)
(* The determinant of a Frobenius element on the rational Tate module of     *)
(* J_0(N), at every prime l other than p. J_0(N) is the Jacobian of the      *)
(* curve of level Gamma_H(N) for the subgroup H of all units modulo N, its   *)
(* rational Hecke algebra is the algebra of the operators of that level, and *)
(* the diamond operators of that level are the identity                      *)
(* (FLT/mg_bridge_hecke.ml, FLT/mg_bridge_algebra.ml); a Frobenius           *)
(* element lies in the Galois group and has an exponent u on the N-th roots  *)
(* of unity. So the statement is the case H = all units of the theorem       *)
(* before, with <u> = 1.                                                     *)
(* ========================================================================= *)

let FROBENIUS_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JZERO_OF_NE = prove
 (`!(k:B ring) (h:real->B) (N:num) (p:num) b0 b1 (l:num) v m sg a b c d.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    (!q. prime q ==> hecke_inputs_along k h N q) /\
    hecke_operators_commute_bar k h N /\
    ~(b0 = b1) /\
    module_basis
     (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
     (FST(rational_tate_module (jzero k h N) p),(\t y. t y)) {b0,b1} /\
    prime l /\ ~(l = p) /\ valuation_lies_over k (v,m) l /\
    is_frobenius_at (rational_field,k) h (v,m) l sg /\
    a IN ring_carrier
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N)) /\
    b IN ring_carrier
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N)) /\
    c IN ring_carrier
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N)) /\
    d IN ring_carrier
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N)) /\
    rational_galois_rep
      (\s. IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) s)))) sg b0 =
    group_mul (FST(rational_tate_module (jzero k h N) p)) (a b0) (c b1) /\
    rational_galois_rep
      (\s. IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) s)))) sg b1 =
    group_mul (FST(rational_tate_module (jzero k h N) p)) (b b0) (d b1)
    ==> ring_sub
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
          (ring_mul
            (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
            a d)
          (ring_mul
            (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
            b c) =
        ring_of_num
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
          l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sg IN group_carrier(galois_group (rational_field,k) (h:real->B))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [is_frobenius_at]) THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
      QBAR_SETTING_ALGEBRAIC_CLOSURE_RATIONAL) THEN
    ASM_REWRITE_TAC[QBAR_SETTING_ALGEBRAIC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u. coprime(u,N) /\
        !z. z IN ring_carrier k /\ ring_pow k z N = ring_1 k
            ==> (sg:B->B) z = ring_pow k z u`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `N:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
    DISCH_THEN(X_CHOOSE_THEN `zt:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`rational_field`; `k:B ring`; `h:real->B`; `sg:B->B`; `zt:B`; `N:num`]
     GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT_COPRIME) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `{x:int | coprime(x,&N)}`; `p:num`;
    `{}:num->bool`] RATIONAL_HECKE_ALGEBRA_H_RING_1) THEN
  ASM_SIMP_TAC[CB1_PIC0_UNITS; CB1_ALGEBRA_UNITS; CB1_UNITS] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `{x:int | coprime(x,&N)}`; `p:num`;
    `{}:num->bool`]
   DIAMOND_MUL_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JH_GEN)) THEN
  ASM_SIMP_TAC[CB1_PIC0_UNITS; CB1_ALGEBRA_UNITS; CB1_UNITS] THEN
  ASM_SIMP_TAC[gen_op_h; DIAMOND_H_BAR_UNITS; ETA_AX] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_SUB; RING_MUL]);;

the_interface := mg_jzero_coorddet_all_saved_interface;;
type_invention_error := mg_jzero_coorddet_all_saved_tie;;
