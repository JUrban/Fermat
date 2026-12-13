(* ========================================================================= *)
(* The function field of X_1(M) over the field of the group Gamma_1(M / q)   *)
(* INTER Gamma_0(M), for a prime q that divides M exactly once and 5 <= M /  *)
(* q, over a field k with a homomorphism from the rationals:                 *)
(*                                                                           *)
(*   G6_FD   the extension is Galois of degree q - 1, and its Galois group   *)
(*           consists of the diamond automorphisms <d>, d < M prime to M     *)
(*           with d = 1 (mod M / q), which are distinct.                     *)
(*                                                                           *)
(* The proof joins the two halves: the extension is finite of degree at most *)
(* q - 1 (X1X0_DEGREE_LE of FLT/mg_ig_fd_deg.ml, by the indices of the two   *)
(* groups and the degree of the full function field of level N over k(j)),   *)
(* and a finite extension of degree at most q - 1 with the q - 1 distinct    *)
(* diamond automorphisms is Galois with these as its group                   *)
(* (X1X0_GALOIS_OF_DEGREE_LE of FLT/mg_ig_fd_diam.ml).                       *)
(* ========================================================================= *)

let mg_ig_fd_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_fd_deg.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_fd_diam.ml";;

let mg_ig_fd_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let G6_FD = prove
 (`!(k:B ring) (h:real->B) M q.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q
     ==> let fd = laurent_base_change (rational_field,k) h
                   (x1x0_function_field_c rational_field (M DIV q) M)
         and fm = x1_function_field_bar k h M in
         ring_carrier fd SUBSET ring_carrier fm /\
         galois_extension (fd,fm) I /\
         extension_degree (fd,fm) I = q - 1 /\
         group_carrier(galois_group (fd,fm) I) =
         IMAGE (diamond_aut_bar k h M) (norm_free_reps_at M q) /\
         (!d d'. d IN norm_free_reps_at M q /\
                 d' IN norm_free_reps_at M q /\
                 diamond_aut_bar k h M d = diamond_aut_bar k h M d'
                 ==> d = d')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ring_carrier
     (laurent_base_change (rational_field,k) (h:real->B)
        (x1x0_function_field_c rational_field (M DIV q) M)) SUBSET
    ring_carrier (x1_function_field_bar k h M) /\
    finite_extension
     (laurent_base_change (rational_field,k) h
        (x1x0_function_field_c rational_field (M DIV q) M),
      x1_function_field_bar k h M) I /\
    extension_degree
     (laurent_base_change (rational_field,k) h
        (x1x0_function_field_c rational_field (M DIV q) M),
      x1_function_field_bar k h M) I <= q - 1`
  STRIP_ASSUME_TAC THENL
   [ABBREV_TAC `N = M DIV q` THEN
    SUBGOAL_THEN `M = N * q` SUBST_ALL_TAC THENL
     [EXPAND_TAC "N" THEN UNDISCH_TAC `q divides M` THEN
      REWRITE_TAC[DIVIDES_DIV_MULT] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `5 <= N` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `coprime(N,q)` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
      DISCH_TAC THEN UNDISCH_TAC `~(q EXP 2 divides N * q)` THEN
      REWRITE_TAC[EXP_2] THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `q:num`]
      X1X0_DEGREE_LE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[x1x0_function_field_c; x1_function_field_bar;
                x1_function_field; x1_function_field_c] THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X1X0_GALOIS_OF_DEGREE_LE THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `5 <= M DIV q` THEN
  SPEC_TAC(`M DIV q`,`n:num`) THEN ARITH_TAC);;

the_interface := mg_ig_fd_saved_interface;;
type_invention_error := mg_ig_fd_saved_tie;;
