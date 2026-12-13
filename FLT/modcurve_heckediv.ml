(* ========================================================================= *)
(* Hecke correspondences on the divisors and on the degree-zero Picard group *)
(* of the base changes of the full modular function field.                   *)
(* Let l be a field with a ring homomorphism h from the                      *)
(* rationals and write F n for laurent_base_change (rational_field,l) h      *)
(* (x0_function_field_full rational_field n); places of F n are over l via   *)
(* laurent_const l. The Hecke correspondence from level n to level n * m     *)
(* pulls a divisor back along the degeneracy map hecke_beta_bar and pushes   *)
(* it forward along hecke_alpha_bar (modcurve_heckebar.ml), as in            *)
(* curvecorrespondence.ml; on degree-zero divisor classes it is the coset    *)
(* map of CURVE_PIC0_CORRESPONDENCE. The push forward by sp is frag_extend   *)
(* (frag_of o sp) here, and the Galois action of a ring automorphism sg of l *)
(* on divisor classes is the image under frag_extend (frag_of o IMAGE        *)
(* (laurent_coeffmap (l,l) sg)).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_heckebar.ml";;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence on divisors of F n: the pushforward along        *)
(* hecke_alpha_bar of the pullback along hecke_beta_bar.                     *)
(* ------------------------------------------------------------------------- *)

let hecke_div_bar = new_definition
 `hecke_div_bar (l:B ring) (h:real->B) (n:num) (m:num)
    (d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) =
  curve_divisor_pushforward
   (laurent_base_change (rational_field,l) h
     (x0_function_field_full rational_field n),
    laurent_base_change (rational_field,l) h
     (x0_function_field_full rational_field (n * m)))
   (hecke_alpha_bar l n m)
   (curve_divisor_pullback
     (l,laurent_base_change (rational_field,l) h
          (x0_function_field_full rational_field n),
      laurent_base_change (rational_field,l) h
       (x0_function_field_full rational_field (n * m)))
     (laurent_const l) (hecke_beta_bar l n m) d)`;;

(* ------------------------------------------------------------------------- *)
(* The induced map on degree-zero divisor classes: the class of              *)
(* hecke_div_bar of a representative (the coset map of                       *)
(* CURVE_PIC0_CORRESPONDENCE).                                               *)
(* ------------------------------------------------------------------------- *)

let hecke_pic0_bar = new_definition
 `hecke_pic0_bar (l:B ring) (h:real->B) (n:num) (m:num)
    (c:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) =
  right_coset
   (free_abelian_group
     {v | curve_place
           (l,laurent_base_change (rational_field,l) h
                (x0_function_field_full rational_field n))
           (laurent_const l) v})
   (curve_principal_divisors
     (l,laurent_base_change (rational_field,l) h
          (x0_function_field_full rational_field n))
     (laurent_const l) INTER
    {e | curve_divisor_degree
          (l,laurent_base_change (rational_field,l) h
               (x0_function_field_full rational_field n))
          (laurent_const l) e = &0})
   (hecke_div_bar l h n m (@d. d IN c))`;;

(* ------------------------------------------------------------------------- *)
(* F (n * m) is integral over F n along hecke_alpha_bar.                     *)
(* ------------------------------------------------------------------------- *)

let hecke_alpha_bar_integral = new_definition
 `hecke_alpha_bar_integral (l:B ring) (h:real->B) (n:num) (m:num) <=>
  integral_extension
   (laurent_base_change (rational_field,l) h
     (x0_function_field_full rational_field n),
    laurent_base_change (rational_field,l) h
     (x0_function_field_full rational_field (n * m)))
   (hecke_alpha_bar l n m)`;;

(* ------------------------------------------------------------------------- *)
(* F (n * m) is integral over F n along hecke_beta_bar.                      *)
(* ------------------------------------------------------------------------- *)

let hecke_beta_bar_integral = new_definition
 `hecke_beta_bar_integral (l:B ring) (h:real->B) (n:num) (m:num) <=>
  integral_extension
   (laurent_base_change (rational_field,l) h
     (x0_function_field_full rational_field n),
    laurent_base_change (rational_field,l) h
     (x0_function_field_full rational_field (n * m)))
   (hecke_beta_bar l n m)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_pic0_bar commutes with the Galois action of a ring automorphism sg  *)
(* of l. The two facts that laurent_coeffmap (l,l) sg is a ring automorphism *)
(* of F n and of F (n * m) are antecedents, as are the fundamental identity  *)
(* and the principal pushforward, as in CURVE_PIC0_CORRESPONDENCE.           *)
(* ------------------------------------------------------------------------- *)

let HECKE_PIC0_BAR_SMUL = prove
 (`!(l:B ring) (h:real->B) n m (sg:B->B)
    (cl:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
        field_extension
         (l,laurent_base_change (rational_field,l) h
              (x0_function_field_full rational_field n))
         (laurent_const l) /\
        finite_extension
         (laurent_base_change (rational_field,l) h
           (x0_function_field_full rational_field n),
          laurent_base_change (rational_field,l) h
           (x0_function_field_full rational_field (n * m)))
         (hecke_beta_bar l n m) /\
        algebraic_extension
         (laurent_base_change (rational_field,l) h
           (x0_function_field_full rational_field n),
          laurent_base_change (rational_field,l) h
           (x0_function_field_full rational_field (n * m)))
         (hecke_alpha_bar l n m) /\
        ring_homomorphism(rational_field,l) h /\ ~(m = 0) /\
        ring_automorphism l sg /\
        ring_automorphism
         (laurent_base_change (rational_field,l) h
           (x0_function_field_full rational_field n))
         (laurent_coeffmap (l,l) sg) /\
        ring_automorphism
         (laurent_base_change (rational_field,l) h
           (x0_function_field_full rational_field (n * m)))
         (laurent_coeffmap (l,l) sg) /\
        (!v. curve_place
              (l,laurent_base_change (rational_field,l) h
                   (x0_function_field_full rational_field n))
              (laurent_const l) v
             ==> nsum
                  {w | curve_place
                        (l,laurent_base_change (rational_field,l) h
                             (x0_function_field_full rational_field (n * m)))
                        (hecke_beta_bar l n m o laurent_const l) w /\
                       !x. x IN ring_carrier
                                 (laurent_base_change (rational_field,l) h
                                   (x0_function_field_full rational_field n))
                           ==> (hecke_beta_bar l n m x IN w <=> x IN v)}
                  (\w. ramification_index
                        (subring_generated
                          (laurent_base_change (rational_field,l) h
                            (x0_function_field_full rational_field n)) v,
                         subring_generated
                          (laurent_base_change (rational_field,l) h
                            (x0_function_field_full rational_field (n * m)))
                          w)
                        (hecke_beta_bar l n m)
                        {y | y IN w /\
                             (y = ring_0
                                   (laurent_base_change (rational_field,l) h
                                     (x0_function_field_full rational_field
                                       (n * m))) \/
                              ~(ring_inv
                                 (laurent_base_change (rational_field,l) h
                                   (x0_function_field_full rational_field
                                     (n * m))) y IN w))} *
                       curve_place_degree
                        (l,laurent_base_change (rational_field,l) h
                             (x0_function_field_full rational_field (n * m)))
                        (hecke_beta_bar l n m o laurent_const l) w) =
                 extension_degree
                  (laurent_base_change (rational_field,l) h
                    (x0_function_field_full rational_field n),
                   laurent_base_change (rational_field,l) h
                    (x0_function_field_full rational_field (n * m)))
                  (hecke_beta_bar l n m) *
                 curve_place_degree
                  (l,laurent_base_change (rational_field,l) h
                       (x0_function_field_full rational_field n))
                  (laurent_const l) v) /\
        (!d. d IN curve_principal_divisors
                   (l,laurent_base_change (rational_field,l) h
                        (x0_function_field_full rational_field (n * m)))
                   (hecke_alpha_bar l n m o laurent_const l)
             ==> curve_divisor_pushforward
                  (laurent_base_change (rational_field,l) h
                    (x0_function_field_full rational_field n),
                   laurent_base_change (rational_field,l) h
                    (x0_function_field_full rational_field (n * m)))
                  (hecke_alpha_bar l n m) d IN
                 curve_principal_divisors
                  (l,laurent_base_change (rational_field,l) h
                       (x0_function_field_full rational_field n))
                  (laurent_const l)) /\
        cl IN group_carrier
               (curve_pic0
                 (l,laurent_base_change (rational_field,l) h
                      (x0_function_field_full rational_field n))
                 (laurent_const l))
        ==> hecke_pic0_bar l h n m
             (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (l,l) sg)))
                    cl) =
            IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (l,l) sg)))
             (hecke_pic0_bar l h n m cl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l:B ring,l) sg` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `laurent_base_change (rational_field,l) (h:real->B)
      (x0_function_field_full rational_field n)`;
    `laurent_base_change (rational_field,l) (h:real->B)
      (x0_function_field_full rational_field (n * m))`;
    `laurent_const (l:B ring)`;
    `hecke_beta_bar (l:B ring) n m`; `hecke_alpha_bar (l:B ring) n m`;
    `hecke_beta_bar (l:B ring) n m`; `hecke_alpha_bar (l:B ring) n m`;
    `laurent_coeffmap (l:B ring,l) sg`; `sg:B->B`;
    `laurent_coeffmap (l:B ring,l) sg`;
    `cl:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   CURVE_PIC0_CORRESPONDENCE_IMAGE) THEN
  REWRITE_TAC[hecke_pic0_bar; hecke_div_bar] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ARITHMETIC_GALOIS_SMUL_HECKE_BETA_BAR THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ARITHMETIC_GALOIS_SMUL_HECKE_ALPHA_BAR]]);;
