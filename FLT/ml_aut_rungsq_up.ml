(* ========================================================================= *)
(* Modularity lifting: THE INSERT RUNG ON CORNER REALIZATIONS, WITH ITS TWO  *)
(* MAPS NAMED ON H^1 (level N to N q^2 at a prime q that does not divide N). *)
(*                                                                           *)
(* MLRSQ_RUNG_MAPS (FLT/ml_aut_rungsq.ml) asserts maps im : Mo               *)
(* -> Mo' and jm : Mo' -> Mo between the localized modules of two corner     *)
(* realizations (eT,bT,n,es,ms,i0,pik,e) of the level N and (eT',..,e') of   *)
(* the level N q^2 with the nine clauses of the rung. Its proof takes im and *)
(* jm from MLRSQ_CORNER_TRANSPORT, where they are the raising combination    *)
(* and its adjoint carried along e and e':                                   *)
(*                                                                           *)
(*      e' (im x) = mlrsq_up O N q (ring_module O) (e x)                     *)
(*      e (jm y)  = es i0 (mlrsq_down O N q (ring_module O) (e' y))          *)
(*                                                                           *)
(* (up = q i_1 - i_q o T_q + i_(q^2), down = q j_(q^2) - T_q o j_q + j_1).   *)
(* The statement of the rung does not keep these two equations.              *)
(*                                                                           *)
(* MAIN STATEMENT                                                            *)
(*  MLRSQ_RUNG_MAPS_UP: the statement of MLRSQ_RUNG_MAPS with                *)
(*    the two equations as a tenth and an eleventh clause under "?im jm".    *)
(*    With them an operator on H^1 that passes mlrsq_up and mlrsq_down (as   *)
(*    the operator of a central element of the group ring of GL2(Z/m) does)  *)
(*    can be followed through im and jm: a submodule of Mo that is cut out   *)
(*    by such an operator goes into the submodule of Mo' that the operator   *)
(*    of the level N q^2 cuts out.                                           *)
(*                                                                           *)
(* HOW THE PROOF GOES. It is the proof of MLRSQ_RUNG_MAPS, tactic for        *)
(* tactic: that proof opens the existential of MLRSQ_CORNER_TRANSPORT, keeps *)
(* its four clauses as assumptions and proves the nine clauses for the same  *)
(* two maps; here the two equations are among the assumptions and close the  *)
(* two new clauses in the same rewriting step.                               *)
(*                                                                           *)
(* The file defines no constant. It pins the numeral priorities after its    *)
(* needs line and restores the interface at its end; the two type            *)
(* abbreviations of FLT/ml_aut_rungsq.ml (mlrsq_xt, mlrsq_th: the types      *)
(* of the elements of the localized modules and of the local Hecke algebras) *)
(* are set again for the quotations of the proof and removed at the end.     *)
(* ========================================================================= *)

let ml_aut_rungsq_up_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MLRSQ_CORNER_TRANSPORT, MLRSQ_RUNG_MAPS and every lemma of their
   proofs; the needs block of that file loads its closure under the
   priorities of a fresh load *)
needs "FLT/ml_aut_rungsq.ml";;
type_invention_error := true;;

let ml_aut_rungsq_up_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

new_type_abbrev("mlrsq_xt",
  hd(snd(dest_type(type_of
   `FST(cohcarrier_ml_at (O:R ring) N
         (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
         thetabar)`))));;
new_type_abbrev("mlrsq_th",
  hd(snd(dest_type(type_of
   `hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring)
      pl theta`))));;

(* ------------------------------------------------------------------------- *)
(* The rung with its maps: the nine clauses of MLRSQ_RUNG_MAPS, then         *)
(* "im is the raising combination" and "jm is the corner projection of the   *)
(* lowering combination".                                                    *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_RUNG_MAPS_UP = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
 (theta:((complex->complex)->complex->complex)->K)
 (thetabar:num+int->K) l0 p q
 (theta':((complex->complex)->complex->complex)->K)
 (thetabar':num+int->K) eT bT n es ms i0 pik e
   eT' bT' n' es' ms' i0' pik' e'.
    ~(N = 0) /\ (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
adically_complete O (ring_kernel (O,k) pl) /\
ring_homomorphism ((gamma0_hecke_algebra N sp),k) theta /\
(!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
(!l. prime l /\ ~(l IN sp)
     ==> theta(heckerest N (hecke l 2)) = thetabar(INL l)) /\
prime l0 /\ ~(l0 IN sp) /\
(!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
ia_modular_level O N sp k pl thetabar /\
prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
prime q /\ ~(q divides N) /\ q IN sp /\ ~(q = p) /\
(!i. i IN cohcarrier_gens (N * q EXP 2) sp
     ==> thetabar' i IN ring_carrier k) /\
(!l. prime l /\ ~(l IN sp) ==> thetabar'(INL l) = thetabar(INL l)) /\
(!l. prime l /\ l divides N ==> thetabar'(INL l) = thetabar(INL l)) /\
thetabar'(INL q) = ring_0 k /\
(!d. d IN (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) ==>
  thetabar'(INR d) = ring_1 k) /\
(!t. (t * t) divides N * q EXP 2 ==> (l0 == 1) (mod t)) /\
ring_homomorphism ((gamma0_hecke_algebra (N * q EXP 2) sp),k) theta' /\
(!l. prime l /\ ~(l IN sp)
     ==> theta'(heckerest (N * q EXP 2) (hecke l 2)) = thetabar'(INL l)) /\
    module (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta) (FST
      (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp
      k pl thetabar),eT) /\
(?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
  (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) x)) s) /\
(!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> eT ((hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
         theta) c) x = SND (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
         ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_const O c)) x) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
         theta) (heckerest N (hecke l 2))) x =
           SND (cohcarrier_ml_at O N
             (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
             ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O (INL
             l))) x) /\
ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es ms /\
i0 < n /\
ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es i0),k)
  pik /\
(!c. c IN ring_carrier O
     ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
       (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
       i0)
               (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                 O)))) (SND (cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                 O)) c))) = pl c) /\
(!gn. gn IN cohcarrier_gens N sp
      ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
        (cohcarrier_gens N sp) (cohcarrier_op_family N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
        i0)
                (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  O)))) ((cohcarrier_op_family N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  O)) gn))) = thetabar gn) /\
IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) SUBSET
  (period_parabolic_homs (cohcarrier_gamma_h N
  (group_carrier(unit_group(integer_mod_ring N)))) (ring_module O)) /\
module_isomorphism O
 ((FST (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N)))
   sp k pl thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
   N sp) k pl theta c) x)),
  (subgroup_generated (FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (IMAGE
    (es i0) (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))),SND
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)))) e /\
(!gn x. gn IN cohcarrier_gens N sp /\ x IN (group_carrier(FST
  (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
  pl thetabar)))
        ==> e (SND (cohcarrier_ml_at O N
          (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
          ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O gn)) x) =
          (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
          N))) (ring_module O)) gn (e x)) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> e (eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
         theta) (heckerest N (hecke l 2))) x) =
           cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
             N))) l (ring_module O) (e x)) /\
(!x y. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
  (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> bT x y = cusp_form_bfam0 O N (e x) (e y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
       x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
       c) x)),ring_module O) (bT x)) /\
(!y. y IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
       x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
       c) x)),ring_module O) (\x. bT x y)) /\
(!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
  k pl theta) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
  (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT (eT a x) y = bT x (eT a y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ (!y.
  y IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==> bT x
  y = ring_0 O)
     ==> x = group_id (FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
(!h. module_homomorphism O ((FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
  (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c)
  x)),ring_module O) h
     ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
       !y. y IN (group_carrier(FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==>
       bT x y = h y) /\
    module (hecke_local_algebra O (gamma0_hecke_algebra (N * q EXP 2) sp) k pl
      theta') (FST (cohcarrier_ml_at O (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
      thetabar'),eT') /\
(?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta' c) x)) s) /\
(!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N *
  q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
       ==> eT' ((hecke_local_structure O (gamma0_hecke_algebra (N * q EXP 2)
         sp) k pl theta') c) x = SND (cohcarrier_ml_at O (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
         thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl thetabar')
         (poly_const O c)) x) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N
  * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
  pl thetabar')))
       ==> eT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP 2)
         sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) x =
           SND (cohcarrier_ml_at O (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
             pl thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl
             thetabar') (poly_var O (INL l))) x) /\
ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N *
  q EXP 2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
  (cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
  O))) n' es' ms' /\
i0' < n' /\
ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N *
  q EXP 2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
  (cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
  O))) (es' i0'),k) pik' /\
(!c. c IN ring_carrier O
     ==> pik' (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
       (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
       2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
       (cohcarrier_op_family (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (ring_module O))) (es' i0')
               (RESTRICTION (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                 (ring_module O)))) (SND (cohcarrier_h1 (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                 (ring_module O)) c))) = pl c) /\
(!gn. gn IN cohcarrier_gens (N * q EXP 2) sp
      ==> pik' (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
        (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
        2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
        (cohcarrier_op_family (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (ring_module O))) (es' i0')
                (RESTRICTION (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  (ring_module O)))) ((cohcarrier_op_family (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  (ring_module O)) gn))) = thetabar' gn) /\
IMAGE (es' i0') (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
  O)))) SUBSET (period_parabolic_homs (cohcarrier_gamma_h (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))) (ring_module
  O)) /\
module_isomorphism O
 ((FST (cohcarrier_ml_at O (N * q EXP 2)
   (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
   thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
   EXP 2) sp) k pl theta' c) x)),
  (subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O))) (IMAGE (es' i0') (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O))))),SND (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O)))) e' /\
(!gn x. gn IN cohcarrier_gens (N * q EXP 2) sp /\ x IN (group_carrier(FST
  (cohcarrier_ml_at O (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
  (N * q EXP 2)))) sp k pl thetabar')))
        ==> e' (SND (cohcarrier_ml_at O (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
          thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl
          thetabar') (poly_var O gn)) x) = (cohcarrier_op_family (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module O)) gn (e' x)) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N
  * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
  pl thetabar')))
       ==> e' (eT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP
         2) sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) x) =
           cohcarrier_hecke_t (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) l
             (ring_module O) (e' x)) /\
(!x y. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
       ==> bT' x y = cusp_form_bfam0 O (N * q EXP 2) (e' x) (e' y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N
       * q EXP 2) sp) k pl theta' c) x)),ring_module O) (bT' x)) /\
(!y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N
       * q EXP 2) sp) k pl theta' c) x)),ring_module O) (\x. bT' x y)) /\
(!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta') /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N *
  q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
         ==> bT' (eT' a x) y = bT' x (eT' a y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ (!y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP
  2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) ==> bT' x y = ring_0 O)
     ==> x = group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'))) /\
(!h. module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta' c) x)),ring_module O) h
     ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'))) /\ !y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q
       EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
       pl thetabar'))) ==> bT' x y = h y)
    ==> ?im jm.
          module_homomorphism O ((FST (cohcarrier_ml_at O N
            (group_carrier(unit_group(integer_mod_ring N))) sp k pl
            thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
            N sp) k pl theta c) x)),(FST (cohcarrier_ml_at O (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
            pl thetabar'),(\c x. eT' (hecke_local_structure O
            (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta' c) x))) im /\
module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta' c) x)),(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
  (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) x))) jm /\
(!y x. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==> bT
  (jm y) x = bT' y (im x)) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> im (eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
         theta) (heckerest N (hecke l 2))) x) = eT' ((hecke_local_projection O
         (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta') (heckerest (N *
         q EXP 2) (hecke l 2))) (im x)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
     ==> e (jm (im x)) =
         SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
           (ring_module O)) (ring_sub O (ring_of_num O q) (ring_1 O))
          (group_div (FST (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
            (SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
              N))) (ring_module O)) (ring_pow O (ring_add O (ring_of_num O q)
              (ring_1 O))
                        2) (e x))
            (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
              N))) q (ring_module O)
              (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                N))) q (ring_module O) (e x))))) /\
(!tq. tq IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp) k
  pl theta) /\
      (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
           ==> e (eT tq x) =
               cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                 N))) q (ring_module O) (e x))
      ==> !x. x IN (group_carrier(FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
              ==> jm (im x) =
                  eT (ring_mul (hecke_local_algebra O (gamma0_hecke_algebra N
                    sp) k pl theta)
                       ((hecke_local_structure O (gamma0_hecke_algebra N sp) k
                         pl theta) (ring_sub O (ring_of_num O q) (ring_1 O)))
                       (ring_sub (hecke_local_algebra O (gamma0_hecke_algebra
                         N sp) k pl theta)
                         ((hecke_local_structure O (gamma0_hecke_algebra N sp)
                           k pl theta) (ring_pow O
                                 (ring_add O (ring_of_num O q) (ring_1 O))
                                 2))
                         (ring_mul (hecke_local_algebra O
                           (gamma0_hecke_algebra N sp) k pl theta) tq tq))) x)
                           /\
(!w x y. w IN ring_carrier O /\ maximal_ideal O (ideal_generated O {w}) /\
         x IN (group_carrier(FST (cohcarrier_ml_at O N
           (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
           /\ y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
           thetabar'))) /\ im x = eT' ((hecke_local_structure O
           (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta') w) y
         ==> ?x1. x1 IN (group_carrier(FST (cohcarrier_ml_at O N
           (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
           /\ x = eT ((hecke_local_structure O (gamma0_hecke_algebra N sp) k
           pl theta) w) x1) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ im x
  = group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))
     ==> x = group_id (FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
(!piT piT'.
    ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
      theta),O) piT /\ ring_homomorphism ((hecke_local_algebra O
      (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta'),O) piT' /\
    (!c. c IN ring_carrier O ==> piT ((hecke_local_structure O
      (gamma0_hecke_algebra N sp) k pl theta) c) = c) /\
    (!c. c IN ring_carrier O ==> piT' ((hecke_local_structure O
      (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta') c) = c) /\
    (!l. prime l /\ ~(l IN sp)
         ==> piT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP
           2) sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) = piT
           ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl theta)
           (heckerest N (hecke l 2)))) /\
    module_dimension O
     (subgroup_generated (FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar')) {x | x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP
       2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'))) /\ (!a. a IN ring_kernel ((hecke_local_algebra O
       (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta'),O) piT' ==> eT' a
       x = group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar')))},(\c x. eT' ((hecke_local_structure O
       (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta') c) x)) <=
    module_dimension O
     (subgroup_generated (FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)) {x |
       x IN (group_carrier(FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
       (!a. a IN ring_kernel ((hecke_local_algebra O (gamma0_hecke_algebra N
       sp) k pl theta),O) piT ==> eT a x = group_id (FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl
       thetabar)))},(\c x. eT ((hecke_local_structure O (gamma0_hecke_algebra
       N sp) k pl theta) c) x))
    ==> IMAGE im {x | x IN (group_carrier(FST (cohcarrier_ml_at O N
      (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
      (!a. a IN ring_kernel ((hecke_local_algebra O (gamma0_hecke_algebra N
      sp) k pl theta),O) piT ==> eT a x = group_id (FST (cohcarrier_ml_at O N
      (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))} =
      {x | x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
      thetabar'))) /\ (!a. a IN ring_kernel ((hecke_local_algebra O
      (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta'),O) piT' ==> eT' a x
      = group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
      thetabar')))}) /\
          (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
            (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
               ==> e' (im x) = mlrsq_up O N q (ring_module O) (e x)) /\
          (!y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
            pl thetabar')))
               ==> e (jm y) =
                   es i0 (mlrsq_down O N q (ring_module O) (e' y)))`,
  let homfacts = REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; FST; SND;
    group_homomorphism; SUBSET; FORALL_IN_IMAGE] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    MP_TAC(MATCH_MP MLRSQ_CORNER_TRANSPORT th) THEN
    MAP_EVERY ASSUME_TAC cj THEN
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cj))
     ["par0",38; "iso0",39; "t0",41; "b0",42;
      "par1",57; "iso1",58; "t1",60; "b1",61]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cj; el 1 cj] THEN
    LABEL_TAC "eq1" (el 2 cj) THEN LABEL_TAC "eq2" (el 3 cj) THEN
    STRIP_ASSUME_TAC(homfacts (el 0 cj)) THEN
    STRIP_ASSUME_TAC(homfacts (el 1 cj))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
                 `l0:num`; `p:num`; `q:num`] MLRSQ_BASIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`] MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
                 `theta:((complex->complex)->complex->complex)->K`]
    MLRSQ_HECKE_LOCAL_FACTS) THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N * q EXP 2`;
                 `sp:num->bool`;
                 `theta':((complex->complex)->complex->complex)->K`]
    MLRSQ_HECKE_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    [CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN

  MP_TAC(ISPECL [`O:R ring`; `N * q EXP 2`; `sp:num->bool`]
    MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "app1" o el 10 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 (N * q EXP
     2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
     (ring_module (O:R ring))) (cohcarrier_gens (N * q EXP 2) sp)
     (cohcarrier_op_family (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
     (O:R ring))))`; `n':num`; `es':num->(int^2^2->R)->int^2^2->R`;
    `ms':num->((int^2^2->R)->int^2^2->R)->bool`; `i0':num`; `k:K ring`;
    `pik':((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!v. v IN IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0')
     (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
     (O:R ring))))) ==> v IN (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
     (O:R ring)))))`
  (LABEL_TAC "sub1") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    USE_THEN "app1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (O:R ring)))))
        ==> v IN (group_carrier(FST (cohcarrier_h1 N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
          ring))))) /\ es i0 v = v`
  (LABEL_TAC "fix") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `v:int^2^2->R` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ASSUME `ring_mul (cohcarrier_heckedata_op_subalgebra (O:R ring)
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring))) (cohcarrier_gens N sp) (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring)))) ((es:num->(int^2^2->R)->int^2^2->R) i0) (es i0) = es i0`) THEN
    DISCH_THEN(MP_TAC o C AP_THM `v:int^2^2->R`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "iso0" (fun th -> MP_TAC(BETA_RULE(MATCH_MP MLRSQ_ISO_FACTS
   (CONJ th (ASSUME
     `group_carrier (subgroup_generated (FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))))
        (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
          (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module (O:R ring))))))) = IMAGE (es i0) (group_carrier(FST
          (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module (O:R ring)))))`))))) THEN
  USE_THEN "iso1" (fun th -> MP_TAC(BETA_RULE(MATCH_MP MLRSQ_ISO_FACTS
   (CONJ th (ASSUME
     `group_carrier (subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (ring_module (O:R ring))))
        (IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0') (group_carrier(FST
          (cohcarrier_h1 (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module (O:R ring))))))) = IMAGE (es' i0') (group_carrier(FST
          (cohcarrier_h1 (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module (O:R ring)))))`))))) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
    LABEL_TAC s (el i (CONJUNCTS th)))
    ["e1in",0; "e1inj",1; "e1sur",2; "e1lin",3; "e1id",4; "e1div",5]) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
    LABEL_TAC s (el i (CONJUNCTS th)))
    ["e0in",0; "e0inj",1; "e0sur",2; "e0lin",3; "e0id",4; "e0div",5]) THEN
  MP_TAC(ISPECL [`O:R ring`; `p:num`; `N:num`; `q:num`] MLRSQ_CARD_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cj))
      ["c2",1; "c3",2; "c4",3; "c5",4] THEN
    LABEL_TAC "c6" (ISPEC `sp:num->bool` (el 5 cj))) THEN
  SUBGOAL_THEN
   `submodule O (FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))),SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
     N))) (ring_module (O:R ring)))) (IMAGE
     ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST (cohcarrier_h1
     N (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))))`
  (LABEL_TAC "crsub") THENL
   [MATCH_MP_TAC MLRSQ_IMAGE_SUBMODULE THEN ASM_SIMP_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (O:R ring)))))
        ==> (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
          N))) q (ring_module(O:R ring))) v IN IMAGE (es i0)
          (group_carrier(FST (cohcarrier_h1 N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
          ring)))))`
  (LABEL_TAC "tqcr") THENL
   [X_GEN_TAC `v:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "fix" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
     `(v:int^2^2->R) IN IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0)
       (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))))`))) THEN
    SUBGOAL_THEN `(cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) q (ring_module(O:R
      ring))) (v:int^2^2->R) IN (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring)))))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`O:R ring`; `N:num`;
       `(group_carrier(unit_group(integer_mod_ring N)))`; `q:num`;
                     `FST(ring_module (O:R ring))`;
                     `SND(ring_module (O:R ring))`; `v:int^2^2->R`]
        COHCARRIER_HECKE_T_IN_H1) THEN
      REWRITE_TAC[PAIR; CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) q (ring_module(O:R
      ring))) (v:int^2^2->R)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`; `q:num`;
                   `(es:num->(int^2^2->R)->int^2^2->R) i0`]
                     MLRSQ_HECKE_T_COMMUTES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `v:int^2^2->R`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier O ==> (hecke_local_structure (O:R ring)
     (gamma0_hecke_algebra N sp) (k:K ring) pl theta) c IN ring_carrier
     (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring) pl
     theta)) /\
    (!c. c IN ring_carrier O ==> (hecke_local_structure (O:R ring)
      (gamma0_hecke_algebra (N * q EXP 2) sp) (k:K ring) pl theta') c IN
      ring_carrier (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra (N *
      q EXP 2) sp) (k:K ring) pl theta'))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MLRSQ_RING_HOMOMORPHISM_IN THEN EXISTS_TAC `O:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp)
        ==> (hecke_local_projection (O:R ring) (gamma0_hecke_algebra N sp)
          (k:K ring) pl theta) (heckerest N (hecke l 2)) IN ring_carrier
          (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K
          ring) pl theta) /\
            (hecke_local_projection (O:R ring) (gamma0_hecke_algebra (N * q
              EXP 2) sp) (k:K ring) pl theta') (heckerest (N * q EXP 2) (hecke
              l 2)) IN
            ring_carrier (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra
              (N * q EXP 2) sp) (k:K ring) pl theta')`
  (LABEL_TAC "prin") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC MLRSQ_RING_HOMOMORPHISM_IN THENL
     [EXISTS_TAC `gamma0_hecke_algebra N sp`;
      EXISTS_TAC `gamma0_hecke_algebra (N * q EXP 2) sp`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [UNDISCH_TAC `!r1. prime r1 /\ r1 divides N ==> r1 IN (sp:num->bool)`;
      UNDISCH_TAC
       `!r1. prime r1 /\ r1 divides N * q EXP 2 ==> r1 IN (sp:num->bool)`]
    THEN DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`tb = (cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`;
    `cr = IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring)))))`;
    `cr' = IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0') (group_carrier(FST
      (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
      (N * q EXP 2)))) (ring_module (O:R ring)))))`;
    `P1 = (period_parabolic_homs (cohcarrier_gamma_h N
      (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R
      ring)))`; `P2 = (period_parabolic_homs (cohcarrier_gamma_h (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))))
      (ring_module (O:R ring)))`;
    `ur = mlrsq_up (O:R ring) N q (ring_module O)`;
    `dn = mlrsq_down (O:R ring) N q (ring_module O)`;
    `Tq = (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
      N))) q (ring_module(O:R ring)))`;
    `th = (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K
      ring) pl theta)`; `th' = (hecke_local_algebra (O:R ring)
      (gamma0_hecke_algebra (N * q EXP 2) sp) (k:K ring) pl theta')`; `hT =
      (hecke_local_structure (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring)
      pl theta)`; `hT' = (hecke_local_structure (O:R ring)
      (gamma0_hecke_algebra (N * q EXP 2) sp) (k:K ring) pl theta')`;
    `pr = (hecke_local_projection (O:R ring) (gamma0_hecke_algebra N sp) (k:K
      ring) pl theta)`; `pr' = (hecke_local_projection (O:R ring)
      (gamma0_hecke_algebra (N * q EXP 2) sp) (k:K ring) pl theta')`;
    `Mo = FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar)`; `Mo' = FST (cohcarrier_ml_at (O:R ring) (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp (k:K
      ring) pl thetabar')`;
    `h1 = (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring)))`; `h2 = (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      (O:R ring)))`] THEN

  (* ---- clause 3: jm is adjoint to im ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:mlrsq_xt`; `x:mlrsq_xt`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(jm:mlrsq_xt->mlrsq_xt) y IN group_carrier Mo /\ (im:mlrsq_xt->mlrsq_xt)
       x IN group_carrier Mo'`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:mlrsq_xt->int^2^2->R) x IN cr /\
      (e':mlrsq_xt->int^2^2->R) y IN cr'` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "e0in" MATCH_MP_TAC; USE_THEN "e1in" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:mlrsq_xt->int^2^2->R) x IN P1 /\
      (e':mlrsq_xt->int^2^2->R) y IN P2` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "par0" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]);
        USE_THEN "par1" (MATCH_MP_TAC o REWRITE_RULE[SUBSET])] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(dn:(int^2^2->R)->int^2^2->R) ((e':mlrsq_xt->int^2^2->R) y)
      IN P1` ASSUME_TAC THENL
     [USE_THEN "c2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "b0" (fun th -> SUBST1_TAC(MATCH_MP th (CONJ
      (ASSUME `(jm:mlrsq_xt->mlrsq_xt) y IN group_carrier Mo`)
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`)))) THEN
    USE_THEN "b1" (fun th -> SUBST1_TAC(MATCH_MP th (CONJ
      (ASSUME `(y:mlrsq_xt) IN group_carrier Mo'`)
      (ASSUME `(im:mlrsq_xt->mlrsq_xt) x IN group_carrier Mo'`)))) THEN
    USE_THEN "eq2" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(y:mlrsq_xt) IN group_carrier Mo'`))) THEN
    USE_THEN "eq1" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`))) THEN
    USE_THEN "c3" (fun th -> SUBST1_TAC(SYM(MATCH_MP th (CONJ
      (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN P1`) (ASSUME
        `(e':mlrsq_xt->int^2^2->R) y IN P2`))))) THEN
    USE_THEN "c6" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
      (ASSUME `(es:num->(int^2^2->R)->int^2^2->R) i0 IN ring_carrier tb`))))
        THEN
    DISCH_THEN(fun th -> SUBST1_TAC(MATCH_MP th (CONJ
      (ASSUME `(dn:(int^2^2->R)->int^2^2->R) ((e':mlrsq_xt->int^2^2->R) y) IN
        P1`) (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN P1`)))) THEN
    USE_THEN "fix" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN cr`)]);
    DISCH_THEN(LABEL_TAC "r3")] THEN
  (* ---- clause 4: im commutes with the T_l ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `x:mlrsq_xt`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l:num = q)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(l IN (sp:num->bool))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "prin" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (CONJ
      (ASSUME `prime l`) (ASSUME `~(l IN (sp:num->bool))`)))) THEN
    SUBGOAL_THEN
     `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt)
       ((pr:((complex->complex)->complex->complex)->mlrsq_th) (heckerest N
       (hecke l 2))) x IN group_carrier Mo /\
      (im:mlrsq_xt->mlrsq_xt) x IN group_carrier Mo' /\
      (eT':mlrsq_th->mlrsq_xt->mlrsq_xt)
        ((pr':((complex->complex)->complex->complex)->mlrsq_th) (heckerest (N
        * q EXP 2) (hecke l 2))) (im x) IN
      group_carrier Mo' /\ (e:mlrsq_xt->int^2^2->R) x IN cr`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[
        MATCH_MP MODULE_SMUL (ASSUME `module th ((Mo:mlrsq_xt
          group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`);
        MATCH_MP MODULE_SMUL (ASSUME `module th' ((Mo':mlrsq_xt
          group),(eT':mlrsq_th->mlrsq_xt->mlrsq_xt))`)];
      ALL_TAC] THEN
    USE_THEN "e1inj" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "eq1" (fun th -> SUBST1_TAC(MATCH_MP th (ASSUME
     `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt)
       ((pr:((complex->complex)->complex->complex)->mlrsq_th) (heckerest N
       (hecke l 2))) x IN group_carrier Mo`))) THEN
    USE_THEN "t0" (fun th -> SUBST1_TAC(MATCH_MP th (CONJ
      (ASSUME `prime l`) (CONJ (ASSUME `~(l IN (sp:num->bool))`)
        (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`))))) THEN
    USE_THEN "t1" (fun th -> SUBST1_TAC(MATCH_MP th (CONJ
      (ASSUME `prime l`) (CONJ (ASSUME `~(l IN (sp:num->bool))`)
        (ASSUME `(im:mlrsq_xt->mlrsq_xt) x IN group_carrier Mo'`))))) THEN
    USE_THEN "eq1" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`))) THEN
    USE_THEN "c5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "fix" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN cr`)]);
    DISCH_THEN(LABEL_TAC "r4")] THEN

  (* ---- clause 5: jm o im on the corner ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:mlrsq_xt` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(im:mlrsq_xt->mlrsq_xt) x IN group_carrier Mo' /\
      (e:mlrsq_xt->int^2^2->R) x IN cr`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "fix" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN cr`))) THEN
    USE_THEN "eq2" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(im:mlrsq_xt->mlrsq_xt) x IN group_carrier Mo'`))) THEN
    USE_THEN "eq1" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`))) THEN
    USE_THEN "c4" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN group_carrier (FST
        (h1:(int^2^2->R)group#(R->(int^2^2->R)->int^2^2->R)))`))) THEN
    USE_THEN "fix" (fun th -> MATCH_MP_TAC(MATCH_MP (MESON[]
     `(!v:A. v IN s ==> P v /\ f v = v) ==> !z. z IN s ==> f z = z`)
     th)) THEN
    USE_THEN "crsub" (fun th ->
      STRIP_ASSUME_TAC(REWRITE_RULE[submodule] th)) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    SIMP_TAC[RING_SUB; RING_OF_NUM; RING_1] THEN
    MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_POW; RING_ADD; RING_OF_NUM; RING_1];
      USE_THEN "tqcr" MATCH_MP_TAC THEN USE_THEN "tqcr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "r5")] THEN
  (* ---- clause 6: jm o im = eT dl for an element tq acting as T_q ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `tq:mlrsq_th` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tqe")) THEN
    X_GEN_TAC `x:mlrsq_xt` THEN DISCH_TAC THEN
    ABBREV_TAC `ca = ring_sub (O:R ring) (ring_of_num O q) (ring_1 O)` THEN
    ABBREV_TAC
     `cb = ring_pow (O:R ring) (ring_add O (ring_of_num O q) (ring_1 O))
                    2` THEN
    SUBGOAL_THEN `(ca:R) IN ring_carrier O /\ (cb:R) IN ring_carrier O`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["ca"; "cb"] THEN
      SIMP_TAC[RING_SUB; RING_POW; RING_ADD; RING_OF_NUM; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hT:R->mlrsq_th) ca IN ring_carrier th /\ hT cb IN
      ring_carrier th`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(ASSUME
       `!c. c IN ring_carrier O ==> (hT:R->mlrsq_th) c IN ring_carrier th`)
         THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt) tq x IN group_carrier Mo /\
      eT tq (eT tq x) IN group_carrier Mo /\
      eT ((hT:R->mlrsq_th) cb) x IN group_carrier Mo /\
      (jm:mlrsq_xt->mlrsq_xt) ((im:mlrsq_xt->mlrsq_xt) x) IN group_carrier Mo`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[
        MATCH_MP MODULE_SMUL (ASSUME `module th ((Mo:mlrsq_xt
          group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div Mo ((eT:mlrsq_th->mlrsq_xt->mlrsq_xt) ((hT:R->mlrsq_th) cb) x)
       (eT tq (eT tq x)) IN
      group_carrier Mo`
    ASSUME_TAC THENL [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
    SUBGOAL_THEN
     `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt) (ring_mul th ((hT:R->mlrsq_th) ca)
               (ring_sub th (hT cb) (ring_mul th tq tq))) x =
      eT (hT ca) (group_div Mo (eT (hT cb) x) (eT tq (eT tq x)))`
    SUBST1_TAC THENL
     [SIMP_TAC[RING_MUL; RING_SUB; ASSUME `(tq:mlrsq_th) IN ring_carrier th`;
        ASSUME `(hT:R->mlrsq_th) ca IN ring_carrier th`;
        ASSUME `(hT:R->mlrsq_th) cb IN ring_carrier th`;
        ASSUME `(x:mlrsq_xt) IN group_carrier Mo`;
        MATCH_MP MODULE_MUL_SMUL (ASSUME `module th ((Mo:mlrsq_xt
          group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`);
        MATCH_MP MODULE_SUB_SMUL (ASSUME `module th ((Mo:mlrsq_xt
          group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`)];
      ALL_TAC] THEN
    USE_THEN "e0inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL
        (ASSUME `module th ((Mo:mlrsq_xt
          group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "r5" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`))) THEN
    USE_THEN "e0lin" (fun lin -> USE_THEN "e0div" (fun dv ->
     USE_THEN "tqe" (fun tqe -> REWRITE_TAC[
      MATCH_MP lin (CONJ (ASSUME `(ca:R) IN ring_carrier O`) (ASSUME
       `group_div Mo ((eT:mlrsq_th->mlrsq_xt->mlrsq_xt) ((hT:R->mlrsq_th) cb)
         x) (eT tq (eT tq x)) IN
        group_carrier Mo`));
      MATCH_MP lin (CONJ (ASSUME `(cb:R) IN ring_carrier O`)
        (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`));
      MATCH_MP dv (CONJ
        (ASSUME `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt) ((hT:R->mlrsq_th) cb) x IN
          group_carrier Mo`)
        (ASSUME `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt) tq (eT tq x) IN
          group_carrier Mo`));
      MATCH_MP tqe (ASSUME `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt) tq x IN
        group_carrier Mo`);
      MATCH_MP tqe (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`)])));
    DISCH_THEN(LABEL_TAC "r6")] THEN

  (* ---- clause 7: im is saturated at a generator of the maximal ideal ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:R`; `x:mlrsq_xt`; `y:mlrsq_xt`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(e:mlrsq_xt->int^2^2->R) x IN cr /\
      (e':mlrsq_xt->int^2^2->R) y IN cr'` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "sub1" (fun th -> ASSUME_TAC(MATCH_MP th
      (ASSUME `(e':mlrsq_xt->int^2^2->R) y IN cr'`))) THEN
    SUBGOAL_THEN `(ur:(int^2^2->R)->int^2^2->R) ((e:mlrsq_xt->int^2^2->R) x) =
      SND (h2:(int^2^2->R)group#(R->(int^2^2->R)->int^2^2->R)) w
      ((e':mlrsq_xt->int^2^2->R) y)`
    ASSUME_TAC THENL
     [USE_THEN "eq1" (fun th -> SUBST1_TAC(SYM(MATCH_MP th
        (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`)))) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "e1lin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
      `thetabar:num+int->K`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
      `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
      `pik:((int^2^2->R)->int^2^2->R)->K`; `l0:num`; `q:num`; `w:R`;
      `(e:mlrsq_xt->int^2^2->R) x`; `(e':mlrsq_xt->int^2^2->R) y`]
        MLRSQ_UP_SATURATED_CORNER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v1:int^2^2->R` STRIP_ASSUME_TAC) THEN
    USE_THEN "e0sur" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(v1:int^2^2->R) IN cr`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:mlrsq_xt` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x1:mlrsq_xt` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "e0inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME `module th ((Mo:mlrsq_xt
      group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`)];
    DISCH_THEN(LABEL_TAC "r7")] THEN
  (* ---- clause 8: im is injective ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:mlrsq_xt` THEN STRIP_TAC THEN
    USE_THEN "e0inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
    USE_THEN "e0id" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
      `thetabar:num+int->K`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
      `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
      `pik:((int^2^2->R)->int^2^2->R)->K`; `l0:num`; `q:num`;
        `(e:mlrsq_xt->int^2^2->R) x`]
     MLRSQ_UP_INJECTIVE_CORNER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "e0in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "eq1" (fun th -> SUBST1_TAC(SYM(MATCH_MP th
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`)))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "r8")] THEN

  (* ---- clause 9: the eigenspaces of two compatible points ---- *)
  MAP_EVERY X_GEN_TAC [`piT:mlrsq_th->R`; `piT':mlrsq_th->R`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS th) THEN
    LABEL_TAC "pts" (el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`]
    DVR_RESIDUE_MAP_UNIFORMIZER_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:R` (fun th ->
    MAP_EVERY ASSUME_TAC [el 0 (CONJUNCTS th); el 3 (CONJUNCTS th)])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  MP_TAC(ISPECL
   [`O:R ring`; `(th:mlrsq_th ring)`; `(hT:R->mlrsq_th)`; `(Mo:mlrsq_xt
     group)`; `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt)`; `(th':mlrsq_th ring)`;
    `(hT':R->mlrsq_th)`; `(Mo':mlrsq_xt group)`;
      `(eT':mlrsq_th->mlrsq_xt->mlrsq_xt)`; `(im:mlrsq_xt->mlrsq_xt)`;
      `piT:mlrsq_th->R`;
    `piT':mlrsq_th->R`; `w:R`;
    `IMAGE (pr':((complex->complex)->complex->complex)->mlrsq_th)
       {heckerest (N * q EXP 2) (hecke l 2) | l |
        prime l /\ ~(l IN (sp:num->bool))}`;
    `\a:mlrsq_th.
        (pr:((complex->complex)->complex->complex)->mlrsq_th) (heckerest N
          (hecke
          (@l. prime l /\ ~(l IN (sp:num->bool)) /\
               a = (pr':((complex->complex)->complex->complex)->mlrsq_th)
                 (heckerest (N * q EXP 2) (hecke l 2))) 2))`]
   MLRSQ_EIGENSPACE_IMAGE) THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:mlrsq_xt`; `x:mlrsq_xt`] THEN STRIP_TAC THEN
    USE_THEN "r7" MATCH_MP_TAC THEN EXISTS_TAC `x:mlrsq_xt` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ABBREV_TAC
   `m = @l'. prime l' /\ ~(l' IN (sp:num->bool)) /\
             (pr':((complex->complex)->complex->complex)->mlrsq_th) (heckerest
               (N * q EXP 2) (hecke l 2)) =
             pr' (heckerest (N * q EXP 2) (hecke l' 2))` THEN
  SUBGOAL_THEN
   `prime m /\ ~(m IN (sp:num->bool)) /\
    (pr':((complex->complex)->complex->complex)->mlrsq_th) (heckerest (N * q
      EXP 2) (hecke l 2)) =
    pr' (heckerest (N * q EXP 2) (hecke m 2))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "prin" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (CONJ
    (ASSUME `prime m`) (ASSUME `~(m IN (sp:num->bool))`)))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "pts" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "r4" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

remove_type_abbrev "mlrsq_xt";;
remove_type_abbrev "mlrsq_th";;
the_interface := ml_aut_rungsq_up_saved_interface;;
type_invention_error := ml_aut_rungsq_up_saved_tie;;
