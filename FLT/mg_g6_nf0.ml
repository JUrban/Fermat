(* ========================================================================= *)
(* The statement (NF0) of the geometry of the theorem ML_G6: a finite        *)
(* independent subset of the norm-free part of the rational Tate module of   *)
(* J_1(M), at a prime q that divides M once, has at most 2 g(X_1(M)) - 2     *)
(* g(X_D) elements, X_D the curve of gamma1 (M / q) INTER gamma0 M (G6_NF0). *)
(*                                                                           *)
(* The proof is JONE_NORM_FREE_TATE_DIMENSION of FLT/mg_g6_nf0_base.ml       *)
(* with the Galois theory of the function field of X_1(M) over that of X_D   *)
(* (G6_FD of FLT/mg_ig_fd.ml).                                               *)
(* ========================================================================= *)

let mg_g6_nf0_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_igdeg.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_nf0_base.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ig_fd.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;

let mg_g6_nf0_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

let G6_NF0 = prove
 (`!(k:B ring) (h:real->B) (M:num) (q:num) (p:num) bs.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
     ~(q EXP 2 divides M) /\ 5 <= M DIV q /\ ~(p = q)
     ==> let vm = rational_tate_module (jone k h M) p
         and qp = padic_number_field p in
         let nf = {y | y IN group_carrier(FST vm) /\
                       !n. y n IN norm_free_part_at k h M q} in
         FINITE bs /\ bs SUBSET nf /\ module_independent qp vm bs
         ==> CARD bs +
             2 * curve_genus
                  (k,laurent_base_change (rational_field,k) h
                       (x1x0_function_field_c rational_field (M DIV q) M))
                  (laurent_const k) <=
             2 * curve_genus (k,x1_function_field_bar k h M)
                             (laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y (n:num). y IN bs ==> y n IN norm_free_part_at (k:B ring) h M q`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k:B ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`] G6_FD) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MATCH_MP_TAC JONE_NORM_FREE_TATE_DIMENSION THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]);;

the_interface := mg_g6_nf0_saved_interface;;
type_invention_error := mg_g6_nf0_saved_tie;;
