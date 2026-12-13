(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE PUSH FORWARD OF THE TORIC    *)
(* PART OF THE TORSION OF J_0(N p) TO THE LEVEL N, ALONG A COVERING MAP.     *)
(*                                                                           *)
(* k is algebraically closed and algebraic over the rational field through   *)
(* h, N and p are not 0, (v,m) is a pair of subsets of k;                    *)
(* mg_ip_fin k h N p (v,m) n and mg_ip_toric k h N p (v,m) n are the finite  *)
(* and the toric part of the classes of jzero k h (N * p) killed by n        *)
(* (FLT/mg_ip_defs.ml). Let j be a map of the function field of the          *)
(* level N into that of the level N p over the constants that makes the      *)
(* upper field a finite extension, with the fundamental identity and with    *)
(* principal divisors pushed forward to principal divisors, and let the pull *)
(* back along j of every class of jzero k h N be good (in mg_ip_fin .. 0).   *)
(* Then the push forward along j of every class of the toric part is the     *)
(* class 0 of jzero k h N (MG_IP_TORIC_PUSHFORWARD_ALONG): the toric part is *)
(* orthogonal to the finite part, which holds the pull backs of the classes  *)
(* killed by n, and CURVE_WEIL_ORTHOGONAL_PUSHFORWARD of FLT/                *)
(* mg_weil_push.ml applies.                                                  *)
(*                                                                           *)
(* The two degeneracy maps of FLT/modcurve_heckebar.ml are maps over         *)
(* the constants (HECKE_ALPHA_BAR_CONST, HECKE_BETA_BAR_CONST); the first is *)
(* the identity map and the second the substitution of the p-th power of the *)
(* variable (HECKE_ALPHA_BAR_EQ_I, HECKE_BETA_BAR_EQ_QEXPAND).               *)
(* IN_CURVE_COVER_FIN_GEN and IN_CURVE_COVER_TORIC_GEN unfold the finite and *)
(* the toric part of a covering for charts that are not written as pairs.    *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_push_along_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_base.ml";;
type_invention_error := false;;
needs "FLT/mg_weil_push.ml";;
type_invention_error := true;;

let mg_ip_push_along_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Membership in the finite and in the toric part of a covering, for chart   *)
(* domains with their place maps that are not written as pairs.              *)
(* ------------------------------------------------------------------------- *)

let IN_CURVE_COVER_FIN_GEN = prove
 (`!k l (h:A->B) v (fb:C ring) s d1 d2 n x.
        x IN curve_cover_fin (k,l) h v (fb,s) d1 d2 n <=>
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        curve_cover_good_class (k,l) h v (fb,s) d1 d2 x`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_CURVE_COVER_FIN]);;

let IN_CURVE_COVER_TORIC_GEN = prove
 (`!k l (h:A->B) v (fb:C ring) s d1 d2 n u.
        u IN curve_cover_toric (k,l) h v (fb,s) d1 d2 n <=>
        u IN curve_cover_fin (k,l) h v (fb,s) d1 d2 n /\ ~(n = 0) /\
        ?e. curve_divisorial_weil_pairing (k,l) h n e /\
            !x. x IN curve_cover_fin (k,l) h v (fb,s) d1 d2 n
                ==> e u x = ring_1 k`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_CURVE_COVER_TORIC]);;

(* ------------------------------------------------------------------------- *)
(* The two degeneracy maps.                                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_ALPHA_BAR_EQ_I = prove
 (`!(k:A ring) N p. hecke_alpha_bar k N p = I`,
  REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; I_THM]);;

let HECKE_BETA_BAR_EQ_QEXPAND = prove
 (`!(k:A ring) N p. hecke_beta_bar k N p = laurent_qexpand k p`,
  REWRITE_TAC[FUN_EQ_THM; hecke_beta_bar]);;

let HECKE_ALPHA_BAR_CONST = prove
 (`!(k:A ring) N p c.
        c IN ring_carrier k
        ==> laurent_const k c = hecke_alpha_bar k N p (laurent_const k c)`,
  REWRITE_TAC[hecke_alpha_bar]);;

let HECKE_BETA_BAR_CONST = prove
 (`!(k:A ring) N p.
        field k /\ ~(p = 0)
        ==> !c. c IN ring_carrier k
                ==> laurent_const k c =
                    hecke_beta_bar k N p (laurent_const k c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_beta_bar] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The push forward of the toric part along j.                               *)
(* ------------------------------------------------------------------------- *)

let mg_ip_push_cls_ty =
  `:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`;;

let MG_IP_TORIC_PUSHFORWARD_ALONG = prove
 (`!(k:A ring) (h:real->A) N p v m n u j.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ ~(p = 0) /\
        finite_extension
         (modular_function_field_bar k h N,
          modular_function_field_bar k h (N * p)) j /\
        (!c. c IN ring_carrier k
             ==> laurent_const k c = j (laurent_const k c)) /\
        (!w. curve_place (k,modular_function_field_bar k h N)
                         (laurent_const k) w
             ==> nsum
                  {w' | curve_place
                         (k,modular_function_field_bar k h (N * p))
                         (j o laurent_const k) w' /\
                        !x. x IN ring_carrier
                                  (modular_function_field_bar k h N)
                            ==> (j x IN w' <=> x IN w)}
                  (\w'. ramification_index
                         (subring_generated
                           (modular_function_field_bar k h N) w,
                          subring_generated
                           (modular_function_field_bar k h (N * p)) w')
                         j
                         {y | y IN w' /\
                              (y = ring_0
                                    (modular_function_field_bar k h (N * p)) \/
                               ~(ring_inv
                                  (modular_function_field_bar k h (N * p)) y
                                 IN w'))} *
                        curve_place_degree
                         (k,modular_function_field_bar k h (N * p))
                         (j o laurent_const k) w') =
                 extension_degree
                  (modular_function_field_bar k h N,
                   modular_function_field_bar k h (N * p)) j *
                 curve_place_degree (k,modular_function_field_bar k h N)
                  (laurent_const k) w) /\
        (!d. d IN curve_principal_divisors
                   (k,modular_function_field_bar k h (N * p))
                   (j o laurent_const k)
             ==> curve_divisor_pushforward
                  (modular_function_field_bar k h N,
                   modular_function_field_bar k h (N * p)) j d IN
                 curve_principal_divisors
                  (k,modular_function_field_bar k h N) (laurent_const k)) /\
        (!y. y IN group_carrier(jzero k h N)
             ==> right_coset
                  (free_abelian_group
                    {P | curve_place
                          (k,modular_function_field_bar k h (N * p))
                          (laurent_const k) P})
                  (curve_principal_divisors
                    (k,modular_function_field_bar k h (N * p))
                    (laurent_const k) INTER
                   {c | curve_divisor_degree
                         (k,modular_function_field_bar k h (N * p))
                         (laurent_const k) c = &0})
                  (curve_divisor_pullback
                    (k,modular_function_field_bar k h N,
                     modular_function_field_bar k h (N * p))
                    (laurent_const k) j (@d. d IN y)) IN
                 mg_ip_fin k h N p (v,m) 0) /\
        u IN mg_ip_toric k h N p (v,m) n
        ==> right_coset
             (free_abelian_group
               {w | curve_place (k,modular_function_field_bar k h N)
                                (laurent_const k) w})
             (curve_principal_divisors (k,modular_function_field_bar k h N)
                                       (laurent_const k) INTER
              {c | curve_divisor_degree (k,modular_function_field_bar k h N)
                                        (laurent_const k) c = &0})
             (curve_divisor_pushforward
               (modular_function_field_bar k h N,
                modular_function_field_bar k h (N * p)) j (@d. d IN u)) =
            group_id(jzero k h N)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pz fj gj fid ppf pb0 ut" THEN
  (* the curve facts of the levels N and N p *)
  SUBGOAL_THEN `~(N * p = 0)` (LABEL_TAC "npz") THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  USE_THEN "ac" (fun ac -> USE_THEN "al" (fun al -> USE_THEN "nz" (fun nz ->
   USE_THEN "npz" (fun npz ->
    let c = CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
              (CONJ ac (CONJ al nz)))
    and c' = CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
               (CONJ ac (CONJ al npz))) in
    LABEL_TAC "cz" (el 2 c) THEN LABEL_TAC "fe" (el 3 c) THEN
    LABEL_TAC "ex" (el 4 c) THEN LABEL_TAC "co" (el 5 c) THEN
    LABEL_TAC "co'" (el 5 c'))))) THEN
  (* the toric part: u is good, killed by n and orthogonal to the finite *)
  (* part for a pairing e' of the level n                                *)
  USE_THEN "ut" (fun ut ->
    let th = REWRITE_RULE[mg_ip_toric; IN_CURVE_COVER_TORIC_GEN] ut in
    let uf = CONJUNCT1 th in
    let c = CONJUNCTS(GEN_REWRITE_RULE I [IN_CURVE_COVER_FIN_GEN] uf) in
    LABEL_TAC "uf" uf THEN LABEL_TAC "uc" (el 0 c) THEN
    LABEL_TAC "un" (el 1 c) THEN
    LABEL_TAC "n0" (CONJUNCT1(CONJUNCT2 th)) THEN
    X_CHOOSE_THEN
     (mk_var("e'",mk_fun_ty mg_ip_push_cls_ty
                     (mk_fun_ty mg_ip_push_cls_ty `:A`)))
     (CONJUNCTS_THEN2 (LABEL_TAC "pe'") (LABEL_TAC "uo"))
     (CONJUNCT2(CONJUNCT2 th))) THEN
  (* a pairing e of the level n for the level N *)
  USE_THEN "ac" (fun ac -> USE_THEN "al" (fun al -> USE_THEN "nz" (fun nz ->
   USE_THEN "n0" (fun n0 ->
    X_CHOOSE_THEN
     (mk_var("e",mk_fun_ty mg_ip_push_cls_ty
                    (mk_fun_ty mg_ip_push_cls_ty `:A`)))
     (LABEL_TAC "pe")
     (MATCH_MP MODULAR_FUNCTION_FIELD_BAR_WEIL_PAIRING_EXISTS
       (end_itlist CONJ [ac; al; nz; n0])))))) THEN
  (* the push forward of the orthogonal complement of the pull backs *)
  REWRITE_TAC[jzero] THEN
  USE_THEN "uf" (fun uf -> MP_TAC(ISPECL
   [`k:A ring`; `modular_function_field_bar (k:A ring) h N`;
    `modular_function_field_bar (k:A ring) h (N * p)`;
    `laurent_const (k:A ring)`;
    `j:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `laurent_const (k:A ring)`; `n:num`;
    mk_var("e",mk_fun_ty mg_ip_push_cls_ty
                 (mk_fun_ty mg_ip_push_cls_ty `:A`));
    mk_var("e'",mk_fun_ty mg_ip_push_cls_ty
                  (mk_fun_ty mg_ip_push_cls_ty `:A`));
    rand(concl uf); mk_var("u",mg_ip_push_cls_ty)]
   CURVE_WEIL_ORTHOGONAL_PUSHFORWARD)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the pull back of a class killed by n lies in the finite part *)
  X_GEN_TAC (mk_var("x",mg_ip_push_cls_ty)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "xt")) THEN
  REWRITE_TAC[IN_CURVE_COVER_FIN_GEN] THEN
  USE_THEN "fe" (fun fe -> USE_THEN "fj" (fun fj -> USE_THEN "gj" (fun gj ->
   USE_THEN "fid" (fun fid -> USE_THEN "xc" (fun xc -> USE_THEN "xt" (fun xt ->
    REWRITE_TAC[MATCH_MP (ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h N`;
      `modular_function_field_bar (k:A ring) h (N * p)`;
      `laurent_const (k:A ring)`;
      `j:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `laurent_const (k:A ring)`] CURVE_PIC0_PULLBACK_TORSION)
     (end_itlist CONJ [fe; fj; gj; fid; xc; xt])])))))) THEN
  USE_THEN "pb0" (fun pb0 -> USE_THEN "xc" (fun xc ->
    ACCEPT_TAC(CONJUNCT2(CONJUNCT2
     (REWRITE_RULE[mg_ip_fin; IN_CURVE_COVER_FIN_GEN]
       (MATCH_MP (REWRITE_RULE[jzero] pb0) xc)))))));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_push_along_saved_interface;;
type_invention_error := mg_ip_push_along_saved_tie;;
