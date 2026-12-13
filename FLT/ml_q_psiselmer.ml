(* ========================================================================= *)
(* Modularity lifting at the primes q = 1 mod p: THE FRAME OF THE COUNT OF   *)
(* GENERATORS AT A TAYLOR-WILES LEVEL, THE LOCAL CONDITIONS AND THE POINTS   *)
(* (the Selmer side of the representation over the Hecke ring of a           *)
(* Taylor-Wiles level). The count itself (the Taylor-Wiles sets with the     *)
(* inequality of Greenberg and Wiles, the data at Q-bar, the generators) is  *)
(* in FLT/ml_q_psigen.ml, which reads the texts and the lemmas of this       *)
(* file.                                                                     *)
(*                                                                           *)
(* THE FRAME. rb a residual representation of the Galois group GQ of Q-bar   *)
(* over a finite field k of characteristic p > 2, absolutely irreducible     *)
(* (also on the subgroups of index 2), unramified outside N p; at the primes *)
(* v of a set Tp (v exactly dividing N, v = 1 mod p) unramified with scalar  *)
(* Frobenius, at the other primes of N away from p ramified and exactly      *)
(* dividing N; at each v of Tp a place (Vq v,Mq v), a tame generator sgv v   *)
(* of the inertia group and a Frobenius frv v that generate the              *)
(* decomposition group topologically.                                        *)
(*                                                                           *)
(*  MLXD_THROUGH   the representation r' = rb at a chosen automorphism with  *)
(*      the same restriction to the extension unramified outside a set S     *)
(*      (r' = rb on GQ; the theorems on the Taylor-Wiles primes ask a        *)
(*      function of all maps): it factors through the restriction and has    *)
(*      the properties of rb                                                 *)
(*  MLXD_PLACE_FLAT, _STRICT, _UNIP, _CONST   the conditions at the primes   *)
(*      of N p (flat or strictly ordinary at p, unipotent at the ramified    *)
(*      primes, "the identity at sgv v, a scalar at frv v" at Tp), each      *)
(*      with an open kernel, and their local packages                        *)
(*  MLXD_FAMILY_POINTS, MLXD_POINT_INJ   for a complete Noetherian local     *)
(*      ring a with residue field k, a complete local lb with a map          *)
(*      kap : lb -> a over k and a representation rhoA over a of the type:   *)
(*      a point of a in the dual numbers over kap defines a lift of r' with  *)
(*      the conditions, and the points inject into the classes of such       *)
(*      lifts when the traces of rhoA separate them                          *)
(*  MLXD_SMIN, MLXD_OUTSIDE, MLXD_RES_ODD, MLXD_PLACES, MLXD_CHI, MLXD_DISC, *)
(*  MLXD_TP_SCALAR   the lemmas of the setting: the primes of N p and their  *)
(*      ideals, the primes outside the level, the parity of r', places over  *)
(*      all primes, the cyclotomic character with values in lb               *)
(*                                                                           *)
(* HOW THE PROOFS GO. (1) MLXD_THROUGH: r' has the properties of rb, since   *)
(* rb factors through the restriction on GQ. (2) The conditions at the       *)
(* primes of N p: flat or strictly ordinary at p, unipotent at the ramified  *)
(* primes, "the identity at sgv v, a scalar at frv v" at Tp, each with an    *)
(* open kernel; their packages (MLXD_PLACE_FLAT, _STRICT, _UNIP, _CONST)     *)
(* from the local theorems and from the residual representation of rhoA;     *)
(* at Tp the tangent space is 0 and H^0 of the trace zero endomorphisms      *)
(* has dimension 3. (3) The injection: a point of a in the dual numbers      *)
(* over kap kills the square of the maximal ideal; the pushforward of the    *)
(* lift of rb over a/m^2 along it is a lift with the conditions (the         *)
(* axioms of the conditions; at Tp by the entries in the image of kap);      *)
(* equal classes have equal traces (MLXD_POINT_INJ).                         *)
(*                                                                           *)
(* NEEDS LINES. FLT/ml_frame_resdata.ml (LADIC_CYCLOTOMIC_CHARACTER_         *)
(* COMPLETE_RING and the lemmas on representations that agree on GQ),        *)
(* FLT/iaavoid.ml (the constants ia_theta_frob, ia_modular_level,            *)
(* ia2_ca_hyp of the frame), FLT/ml_aut_defs.ml (the constant                *)
(* ml_non_eisenstein of the frame), FLT/ml_q_psiselmer_local.ml (the         *)
(* local packages; with it the type bridge ml_rt_type.ml), FLT/              *)
(* ml_rt_ladder.ml (ML_RT_ARTINIAN_QUOTIENT_POW, ML_RT_REDUCTION_LIFT),      *)
(* FLT/unipotentflat.ml (FLAT_TANGENT_BOUND_QBAR; with it                    *)
(* twpresentationflat.ml). The text below reads no name of the last three    *)
(* lines (FLT/powsertangent.ml, twtangentzero.ml, twbloc.ml: the             *)
(* counting theorems on the sequence of Poitou and Tate). The files do not   *)
(* pin their numeral priorities: the lines stand in an order, and with       *)
(* calls of prioritize_<type> between them, such that a fresh load of this   *)
(* file reads every file of its closure under the priorities of a fresh      *)
(* load of the needs line that brings it (where that load has not yet met    *)
(* the complex numbers: the same order with complex last). The file pins     *)
(* the numeral priorities after its needs lines and restores the interface   *)
(* at its end. No new constant.                                              *)
(* ========================================================================= *)

let ml_q_psiselmer_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* LADIC_CYCLOTOMIC_CHARACTER_COMPLETE_RING, RESIDUAL_GALOIS_REP_AGREE *)
needs "FLT/ml_frame_resdata.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* ia_theta_frob, ia_modular_level, ia2_ca_hyp *)
needs "FLT/iaavoid.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* ml_non_eisenstein *)
needs "FLT/ml_aut_defs.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* MLXD_LOCAL_CONST, MLXD_RES_FLAT and the other local lemmas *)
needs "FLT/ml_q_psiselmer_local.ml";;
(* priorities for the next line: num, complex, real, int *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
(* ML_RT_ARTINIAN_QUOTIENT_POW, ML_RT_REDUCTION_LIFT *)
needs "FLT/ml_rt_small.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* FLAT_TANGENT_BOUND_QBAR *)
needs "FLT/unipotentflat.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of FLT/twbloc.ml *)
needs "FLT/powsertangent.ml";;
needs "FLT/qbarunram_reps.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* the counting theorem on the tangent space: not read below *)
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* the counting theorem on the generators: not read below *)
type_invention_error := true;;

let ml_q_psiselmer_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE TEXTS OF THE STATEMENTS. The statements of the count (FLT/            *)
(* ml_q_psigen.ml) are assembled from these pieces, letter for letter: the   *)
(* frame (the residual representation rb over the finite field k with its    *)
(* Hecke data at the level N, the sets Tp and sp), "rb is unramified         *)
(* outside N p", the clause on the primes of N (scalar at Tp, ramified       *)
(* elsewhere), the tame data at Tp, and the clauses of a representation      *)
(* rhoA over a ring a. mlxd_core is the part of the frame that the proofs    *)
(* use (no Hecke data).                                                      *)
(* ========================================================================= *)

let mlxd_q0 = "(subfield_generated (qb:A ring) {},qb)";;
let mlxd_gq = "(galois_group (subfield_generated (qb:A ring) {},qb) I)";;
let mlxd_lv = "(cohcarrier_tw_level N Q)";;
let mlxd_setting gn =
  "prime p /\\ ~(p = 2) /\\ field (k:K ring) /\\ FINITE(ring_carrier k) /\\ " ^
  "ring_char k = p /\\ ring_homomorphism ((r:R ring),k) (alg:R->K) /\\ " ^
  "IMAGE alg (ring_carrier r) = ring_carrier k /\\ " ^
  "ia2_ca_hyp r /\\ DVR r /\\ ring_char r = 0 /\\ " ^
  "~ring_unit r (ring_of_num r p) /\\ " ^
  "(!t. (thetabar:num+int->K) t IN ring_carrier k) /\\ " ^
  "(!d. thetabar (INR d) = ring_1 k) /\\ " ^
  "qbar_setting (qb:A ring) /\\ FINITE (Sg:(A->bool)->bool) /\\ " ^
  "FINITE (sp:num->bool) /\\ " ^
  "residual_galois_rep " ^ mlxd_q0 ^ " I k (rb:(A->A)->K^2^2) /\\ " ^
  "galois_rep_absolutely_irreducible " ^ mlxd_q0 ^ " I k rb /\\ " ^
  "(!s. s IN group_carrier " ^ mlxd_gq ^ " " ^
  "==> ?x y. x IN ring_carrier k /\\ y IN ring_carrier k /\\ " ^
  "ring_matrix_trace k (rb s) = ring_add k x y /\\ " ^
  "ring_matrix_det k (rb s) = ring_mul k x y) /\\ " ^
  "(!u. u subgroup_of " ^ mlxd_gq ^ " /\\ " ^
  "{left_coset " ^ mlxd_gq ^ " s u | s | s IN group_carrier " ^ mlxd_gq ^
  "} HAS_SIZE 2 " ^
  "==> absolutely_irreducible_group_module k (subgroup_generated " ^
  mlxd_gq ^ " u) (free_module k {i | i < dimindex(:2)}) " ^
  "(matrix_action k rb)) /\\ " ^
  "~(N = 0) /\\ " ^
  (if gn then "(!v. v IN (Tp:num->bool) ==> prime v /\\ v divides N /\\ " ^
              "~((v * v) divides N)) /\\ " else "") ^
  "(!l. prime l /\\ l divides N * p " ^
  "==> ideal_generated (ring_of_integers (subfield_generated qb {})) " ^
  "{ring_of_num qb l} IN Sg) /\\ " ^
  "ia_theta_frob qb rb k sp thetabar /\\ " ^
  "(!l. prime l /\\ l IN sp " ^
  "==> ideal_generated (ring_of_integers (subfield_generated qb {})) " ^
  "{ring_of_num qb l} IN Sg) /\\ " ^
  "1 <= n /\\ tw_set qb k rb Sg p n Q /\\ " ^
  "ia_tw_alpha k thetabar Q (al:num->K) /\\ " ^
  "ia_modular_level r N sp k alg thetabar /\\ " ^
  "ml_non_eisenstein k sp thetabar /\\ " ^
  "p IN sp /\\ (!q. prime q /\\ q divides N ==> q IN sp)" ^
  (if gn then " /\\ ~(p IN Tp)" else "");;
let mlxd_unip gn rg rho =
  "(!q. prime q /\\ q divides N /\\ ~(q EXP 2 divides N) /\\ ~(q = p)" ^
  (if gn then " /\\ ~(q IN Tp)" else "") ^
  " ==> galois_rep_unipotent_on_inertia_at " ^ mlxd_q0 ^ " I " ^ rg ^ " " ^
  rho ^ " q)";;
let mlxd_unram rg rho = "(!l. prime l /\\ ~(l divides " ^ mlxd_lv ^
  ") /\\ ~(l = p) ==> galois_rep_unramified_at " ^ mlxd_q0 ^
  " I (general_linear_group " ^ rg ^ ") " ^ rho ^ " l)";;
let mlxd_remove (sub:string) (s:string) =
  let n = String.length sub and m = String.length s in
  let rec find i = if i + n > m then failwith "mlxd_remove"
                   else if String.sub s i n = sub then i else find (i + 1) in
  let i = find 0 in String.sub s 0 i ^ String.sub s (i + n) (m - i - n);;
let mlxd_frame = mlxd_remove
  ("1 <= n /\\ tw_set qb k rb Sg p n Q /\\ " ^
   "ia_tw_alpha k thetabar Q (al:num->K) /\\ ") (mlxd_setting true);;
let mlxd_fb =
  "(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N " ^
  "(Tp:num->bool) (sp:num->bool) (k:K ring) (alg:R->K) " ^
  "(thetabar:num+int->K)";;
let mlxd_a2u = "(!l. prime l /\\ ~(l divides N * p) ==> " ^
  "galois_rep_unramified_at " ^ mlxd_q0 ^ " I (general_linear_group k) rb l)";;
let mlxd_a3 =
  "(!v. v IN Tp ==> (v == 1) (mod p) /\\ galois_rep_unramified_at " ^
  mlxd_q0 ^ " I (general_linear_group k) rb v /\\ " ^
  "(!(vv:A->bool) (m:A->bool) (f:A->A). valuation_lies_over qb (vv,m) v /\\ " ^
  "is_frobenius_at " ^ mlxd_q0 ^ " I (vv,m) v f " ^
  "==> ?c. c IN ring_carrier k /\\ rb f = ring_matrix_scalar k c)) /\\ " ^
  "(!w. prime w /\\ w divides N /\\ ~(w = p) /\\ ~(w IN Tp) " ^
  "==> ~(w EXP 2 divides N) /\\ ~galois_rep_unramified_at " ^ mlxd_q0 ^
  " I (general_linear_group k) rb w)";;
let mlxd_iv = "(group_carrier(inertia_group " ^ mlxd_q0 ^
  " I (subring_generated qb ((Vq:num->A->bool) v)) ((Mq:num->A->bool) v)))";;
let mlxd_dv = "(decomposition_group " ^ mlxd_q0 ^
  " I ((Mq:num->A->bool) v INTER ring_carrier(ring_of_integers qb)))";;
let mlxd_tame =
  "(!v. v IN Tp ==> valuation_lies_over qb ((Vq:num->A->bool) v,Mq v) v /\\ " ^
  "(sgv:num->A->A) v IN " ^ mlxd_iv ^ " /\\ " ^
  "is_frobenius_at " ^ mlxd_q0 ^ " I (Vq v,Mq v) v ((frv:num->A->A) v) /\\ " ^
  "(!t. t IN " ^ mlxd_iv ^ " ==> ?(j:num) x w. x IN " ^ mlxd_iv ^
  " /\\ w IN " ^
  mlxd_iv ^ " /\\ t = group_mul " ^ mlxd_gq ^ " (group_mul " ^ mlxd_gq ^
  " (group_pow " ^ mlxd_gq ^ " (sgv v) j) (group_pow " ^ mlxd_gq ^
  " x p)) (group_pow " ^ mlxd_gq ^ " w p)) /\\ " ^
  "group_carrier " ^ mlxd_dv ^ " SUBSET " ^
  "(subtopology (krull_topology " ^ mlxd_q0 ^ " I) (group_carrier " ^ mlxd_dv ^
  ")) closure_of group_carrier(subgroup_generated " ^ mlxd_dv ^
  " (frv v INSERT " ^ mlxd_iv ^ ")))";;
let mlxd_tbinders = "(Vq:num->A->bool) (Mq:num->A->bool) (sgv:num->A->A) " ^
  "(frv:num->A->A)";;
let mlxd_beta (t:term) = rand(concl(DEPTH_CONV BETA_CONV t));;
let mlxd_close (names:string list) (body:term) =
  let fs = frees body in
  list_mk_forall
   (map (fun n -> find (fun v -> fst(dest_var v) = n) fs) names, body);;
let mlxd_ker rg pm = "(ring_kernel (" ^ rg ^ ",k) " ^ pm ^ ")";;
let mlxd_rep_clauses rg pm =
  "galois_rep_adic " ^ mlxd_q0 ^ " I " ^ rg ^ " " ^ mlxd_ker rg pm ^
  " rhoA /\\ (!s. s IN group_carrier " ^ mlxd_gq ^
  " ==> ring_matrix_map " ^ pm ^ " (rhoA s) = rb s) /\\ " ^
  mlxd_unram rg "rhoA" ^ " /\\ " ^
  "galois_rep_det_cyclotomic " ^ mlxd_q0 ^ " I " ^ rg ^ " " ^
  mlxd_ker rg pm ^ " rhoA p /\\ " ^ mlxd_unip true rg "rhoA";;
let mlxd_atp_rep at_p rg pm = at_p ^ " " ^ mlxd_q0 ^ " I " ^ rg ^ " " ^
  mlxd_ker rg pm ^ " rhoA p";;
let mlxd_htr rg agree =
  "(!g g'. g IN EXTENSIONAL (ring_carrier " ^ rg ^ ") /\\ " ^
  "g' IN EXTENSIONAL (ring_carrier " ^ rg ^ ") /\\ " ^
  "ring_homomorphism (" ^ rg ^ ",dual_numbers_ring k) g /\\ " ^
  "ring_homomorphism (" ^ rg ^ ",dual_numbers_ring k) g' /\\ " ^ agree ^
  " /\\ (!s. s IN group_carrier " ^ mlxd_gq ^ " ==> " ^
  "g (ring_matrix_trace " ^ rg ^ " (rhoA s)) = " ^
  "g' (ring_matrix_trace " ^ rg ^ " (rhoA s))) ==> g = g')";;
let mlxd_entries f lbs = "(!v i j. v IN Tp /\\ 1 <= i /\\ i <= 2 /\\ 1 <= j " ^
  "/\\ j <= 2 ==> (rhoA ((sgv:num->A->A) v))$i$j IN IMAGE " ^ f ^
  " (ring_carrier " ^ lbs ^ ") /\\ (rhoA ((frv:num->A->A) v))$i$j IN IMAGE " ^
  f ^ " (ring_carrier " ^ lbs ^ "))";;
let mlxd_ka = "(ring_kernel ((a:B ring),k) (pa:B->K))";;

(* the part of the frame that is used: the residual data and the level *)
let mlxd_core =
  "prime p /\\ ~(p = 2) /\\ field (k:K ring) /\\ FINITE(ring_carrier k) /\\ " ^
  "ring_char k = p /\\ " ^
  "qbar_setting (qb:A ring) /\\ FINITE (Sg:(A->bool)->bool) /\\ " ^
  "FINITE (sp:num->bool) /\\ " ^
  "residual_galois_rep " ^ mlxd_q0 ^ " I k (rb:(A->A)->K^2^2) /\\ " ^
  "galois_rep_absolutely_irreducible " ^ mlxd_q0 ^ " I k rb /\\ " ^
  "(!s. s IN group_carrier " ^ mlxd_gq ^ " " ^
  "==> ?x y. x IN ring_carrier k /\\ y IN ring_carrier k /\\ " ^
  "ring_matrix_trace k (rb s) = ring_add k x y /\\ " ^
  "ring_matrix_det k (rb s) = ring_mul k x y) /\\ " ^
  "(!u. u subgroup_of " ^ mlxd_gq ^ " /\\ " ^
  "{left_coset " ^ mlxd_gq ^ " s u | s | s IN group_carrier " ^ mlxd_gq ^
  "} HAS_SIZE 2 " ^
  "==> absolutely_irreducible_group_module k (subgroup_generated " ^
  mlxd_gq ^ " u) (free_module k {i | i < dimindex(:2)}) " ^
  "(matrix_action k rb)) /\\ " ^
  "~(N = 0) /\\ " ^
  "(!v. v IN (Tp:num->bool) ==> prime v /\\ v divides N /\\ " ^
  "~((v * v) divides N)) /\\ ~(p IN Tp)";;
let mlxd_cb =
  "(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) p N " ^
  "(Tp:num->bool) (sp:num->bool) (k:K ring)";;
let mlxd_cvars = ["qb";"rb";"Sg";"p";"N";"Tp";"sp";"k"];;

(* ------------------------------------------------------------------------- *)
(* The set S1 of the ideals of the primes of N p, the representation rs =    *)
(* rb at a chosen automorphism with the same restriction to the maximal      *)
(* extension unramified outside S1, and the avoided set (sp and the primes   *)
(* whose ideal is in Sg): mlxd_twset_parts gives S1, rs, the avoided set     *)
(* and rs with a variable S1 in the place of the set.                        *)
(* ------------------------------------------------------------------------- *)

let mlxd_zz = "ring_of_integers (subfield_generated (qb:A ring) {})";;
let mlxd_twset_parts () =
  let s1 = parse_term ("{ideal_generated (" ^ mlxd_zz ^
    ") {ring_of_num qb l} | l | prime l /\\ l divides N * p}") in
  let rsS = parse_term
   ("\\(g:A->A). (rb:(A->A)->K^2^2) (@h. h IN group_carrier " ^ mlxd_gq ^
    " /\\ (\\x. if x IN maximal_unramified_outside " ^ mlxd_q0 ^
    " I (S1:(A->bool)->bool) then h x else x) = " ^
    "(\\x. if x IN maximal_unramified_outside " ^ mlxd_q0 ^
    " I S1 then (g:A->A) x else x))") in
  let rs = vsubst [s1,`S1:(A->bool)->bool`] rsS in
  let tav = parse_term ("(sp:num->bool) UNION {q | prime q /\\ " ^
    "ideal_generated (" ^ mlxd_zz ^ ") {ring_of_num qb q} IN " ^
    "(Sg:(A->bool)->bool)}") in
  s1,rs,tav,rsS;;

(* ========================================================================= *)
(* A REPRESENTATION MADE TO FACTOR THROUGH THE RESTRICTION. The theorems on  *)
(* the Taylor-Wiles primes ask r g = r (res g) for ALL maps g, where res g   *)
(* is g on the maximal extension unramified outside S and the identity       *)
(* elsewhere. res g is not an automorphism, and a representation is known    *)
(* on the Galois group only: so r is taken as rb at a chosen automorphism    *)
(* with the same restriction (the map in the proof of twtower.ml's           *)
(* GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS_THROUGH).                           *)
(* ========================================================================= *)

let MLXD_COND_COND = prove
 (`!b (x:A) y z.
        (if b then (if b then x else y) else z) = (if b then x else z)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A representation of finite level that is unramified outside S has the     *)
(* same value at an automorphism g and at any chosen automorphism with the   *)
(* restriction of g.                                                         *)
(* ------------------------------------------------------------------------- *)

let MLXD_THROUGH_AGREE = prove
 (`!(qb:A ring) (Sx:(A->bool)->bool) (H:X group) (r:(A->A)->X).
        algebraically_closed_field qb /\ ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        group_homomorphism
          (galois_group(subfield_generated qb {},qb) I,H) r /\
        galois_rep_finite_level (subfield_generated qb {},qb) I H r /\
        (!q. prime q /\
             ~(ideal_generated (ring_of_integers(subfield_generated qb {}))
                               {ring_of_num qb q} IN Sx)
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   H r q)
        ==> !gx. gx IN group_carrier
                      (galois_group(subfield_generated qb {},qb) I)
                ==> r (@h. h IN group_carrier
                                  (galois_group(subfield_generated qb {},qb)
                                     I) /\
                           (\x. if x IN maximal_unramified_outside
                                          (subfield_generated qb {},qb) I Sx
                                then h x else x) =
                           (\x. if x IN maximal_unramified_outside
                                          (subfield_generated qb {},qb) I Sx
                                then gx x else x)) = r gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `q:num` (ISPECL [`qb:A ring`; `q:num`] MLXD_PLACE_EXISTS)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Vp:num->A->bool`
    (X_CHOOSE_TAC `M:num->A->bool`)) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sx:(A->bool)->bool`; `Vp:num->A->bool`; `M:num->A->bool`;
    `H:X group`; `r:(A->A)->X`] GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SELECT_CONV THEN EXISTS_TAC `gx:A->A` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The representation r' = rb at a chosen automorphism with the same         *)
(* restriction: it agrees with rb on the Galois group, factors through the   *)
(* restriction, is residual, a homomorphism and a discrete module of the     *)
(* Galois group of the extension unramified outside S, unramified where rb   *)
(* is, absolutely irreducible (with scalar endomorphisms) when rb is, also   *)
(* on the subgroups of index 2. (The lemmas _AGREE and GALOIS_REP_           *)
(* UNRAMIFIED_OUTSIDE_.. of FLT/ml_frame_resdata.ml.)                        *)
(* ------------------------------------------------------------------------- *)

let MLXD_THROUGH = prove
 (`!(qb:A ring) (Sx:(A->bool)->bool) (k:K ring) (rb:(A->A)->K^2^2) r'.
        qbar_setting qb /\ field k /\
        residual_galois_rep (subfield_generated qb {},qb) I k rb /\
        (!q. prime q /\
             ~(ideal_generated (ring_of_integers(subfield_generated qb {}))
                               {ring_of_num qb q} IN Sx)
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group k) rb q) /\
        r' = (\gx. rb (@h. h IN group_carrier
                                 (galois_group(subfield_generated qb {},qb)
                                    I) /\
                          (\x. if x IN maximal_unramified_outside
                                         (subfield_generated qb {},qb) I Sx
                               then h x else x) =
                          (\x. if x IN maximal_unramified_outside
                                         (subfield_generated qb {},qb) I Sx
                               then gx x else x)))
        ==> (!gx. gx IN group_carrier
                       (galois_group(subfield_generated qb {},qb) I)
                 ==> r' gx = rb gx) /\
            (!gx. r' gx =
                 r' (\x. if x IN maximal_unramified_outside
                                   (subfield_generated qb {},qb) I Sx
                         then gx x else x)) /\
            residual_galois_rep (subfield_generated qb {},qb) I k r' /\
            group_homomorphism
             (galois_group
               (subfield_generated qb {},
                subfield_generated qb
                 (maximal_unramified_outside
                   (subfield_generated qb {},qb) I Sx)) I,
              general_linear_group k) r' /\
            discrete_group_module k
             (galois_group
               (subfield_generated qb {},
                subfield_generated qb
                 (maximal_unramified_outside
                   (subfield_generated qb {},qb) I Sx)) I)
             (krull_topology
               (subfield_generated qb {},
                subfield_generated qb
                 (maximal_unramified_outside
                   (subfield_generated qb {},qb) I Sx)) I)
             (free_module k {i:num | i < 2}) (matrix_action k r') /\
            (!q. galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group k) r' q <=>
                 galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group k) rb q) /\
            (galois_rep_absolutely_irreducible
               (subfield_generated qb {},qb) I k rb
             ==> galois_rep_absolutely_irreducible
                   (subfield_generated qb {},qb) I k r' /\
                 (!f. group_module_homomorphism k
                       (galois_group
                         (subfield_generated qb {},
                          subfield_generated qb
                           (maximal_unramified_outside
                             (subfield_generated qb {},qb) I Sx)) I)
                       (free_module k {i:num | i < 2},
                        free_module k {i:num | i < 2})
                       (matrix_action k r',matrix_action k r') f
                      ==> ?lam. lam IN ring_carrier k /\
                                !y. y IN group_carrier
                                          (FST(free_module k {i:num | i < 2}))
                                    ==> f y =
                                        SND(free_module k {i:num | i < 2})
                                           lam y)) /\
            ((!u. u subgroup_of
                  galois_group(subfield_generated qb {},qb) I /\
                  {left_coset (galois_group(subfield_generated qb {},qb) I)
                     s u |
                   s | s IN group_carrier
                             (galois_group(subfield_generated qb {},qb) I)}
                  HAS_SIZE 2
                  ==> absolutely_irreducible_group_module k
                        (subgroup_generated
                          (galois_group(subfield_generated qb {},qb) I) u)
                        (free_module k {i | i < dimindex(:2)})
                        (matrix_action k rb))
             ==> (!u. u subgroup_of
                      galois_group(subfield_generated qb {},qb) I /\
                      {left_coset (galois_group(subfield_generated qb {},qb)
                         I) s u |
                       s | s IN group_carrier
                                 (galois_group(subfield_generated qb {},qb)
                                    I)}
                      HAS_SIZE 2
                      ==> absolutely_irreducible_group_module k
                            (subgroup_generated
                              (galois_group(subfield_generated qb {},qb) I)
                              u)
                            (free_module k {i | i < dimindex(:2)})
                            (matrix_action k r')))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  SUBGOAL_THEN
   `(!gx. gx IN group_carrier
               (galois_group(subfield_generated (qb:A ring) {},qb) I)
         ==> (r':(A->A)->K^2^2) gx = rb gx) /\
    (!gx. r' gx =
         r' (\x. if x IN maximal_unramified_outside
                           (subfield_generated qb {},qb) I
                           (Sx:(A->bool)->bool)
                 then gx x else x))`
  (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o GSYM)) THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "r'")) THEN
    REWRITE_TAC[MLXD_COND_COND] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `Sx:(A->bool)->bool`;
      `general_linear_group (k:K ring):(K^2^2)group`;
      `rb:(A->A)->K^2^2`] MLXD_THROUGH_AGREE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "r'")) THEN
  SUBGOAL_THEN
   `residual_galois_rep (subfield_generated (qb:A ring) {},qb) I (k:K ring)
      (r':(A->A)->K^2^2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RESIDUAL_GALOIS_REP_AGREE THEN
    EXISTS_TAC `rb:(A->A)->K^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep] o
    check (fun th -> rand(concl th) = `r':(A->A)->K^2^2`)) THEN
  MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
   [`qb:A ring`; `Sx:(A->bool)->bool`; `k:K ring`; `r':(A->A)->K^2^2`]
   GALOIS_REP_UNRAMIFIED_OUTSIDE_DISCRETE_MATRIX_ACTION)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:num` THEN MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_AGREE THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN
     `galois_rep_absolutely_irreducible
        (subfield_generated (qb:A ring) {},qb) I (k:K ring)
        (r':(A->A)->K^2^2)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        GEN_REWRITE_RULE I [galois_rep_absolutely_irreducible]) THEN
      REWRITE_TAC[galois_rep_absolutely_irreducible] THEN DISCH_TAC THEN
      MATCH_MP_TAC ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_AGREE THEN
      EXISTS_TAC `rb:(A->A)->K^2^2` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
     [`qb:A ring`; `Sx:(A->bool)->bool`; `k:K ring`; `r':(A->A)->K^2^2`]
     GALOIS_REP_UNRAMIFIED_OUTSIDE_SCALAR_ENDOMORPHISMS)) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN X_GEN_TAC `u:(A->A)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_AGREE THEN
    EXISTS_TAC `rb:(A->A)->K^2^2` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED] THEN
    X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (qb:A ring) {},qb) I`;
      `u:(A->A)->bool`] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE POINTS. A point is a homomorphism g of a to the dual numbers of k     *)
(* over the residue map that is (pb,0) on the image of kap. It kills the     *)
(* square of the maximal ideal m of a, so it factors through a/m^2; the      *)
(* lift of the residual representation that it defines is the pushforward    *)
(* of the lift over a/m^2 along the factor map. The classes of these lifts   *)
(* give the injection that the count of generators asks for.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The factor map g2 of a point through a/m^2.                               *)
(* ------------------------------------------------------------------------- *)

let MLXD_POINT_BASE =
  let lemma = prove
   (`!(s:K->bool) (t:K->bool) z.
        z IN s CROSS t ==> FST z IN s /\ SND z IN t`,
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS]) in
  prove
 (`!(a:B ring) (k:K ring) (pa:B->K) (lb:C ring) (pb:C->K) (kap:C->B)
    (gp:B->K#K).
        residue_map (a,k) pa /\ ring_homomorphism (lb,a) kap /\
        ring_homomorphism (a,dual_numbers_ring k) gp /\
        (!x. x IN ring_carrier a ==> FST(gp x) = pa x) /\
        (!x. x IN ring_carrier lb ==> gp(kap x) = (pb x,ring_0 k))
        ==> ring_homomorphism
              (quotient_ring a (ideal_pow a (ring_kernel (a,k) pa) (SUC 1)),
               dual_numbers_ring k)
              (ring_quotient_lift a
                 (ideal_pow a (ring_kernel (a,k) pa) (SUC 1)) gp) /\
            (!x. x IN ring_carrier a
                 ==> ring_quotient_lift a
                       (ideal_pow a (ring_kernel (a,k) pa) (SUC 1)) gp
                       (ring_coset a
                          (ideal_pow a (ring_kernel (a,k) pa) (SUC 1)) x) =
                     gp x) /\
            (!y. y IN ring_carrier
                        (quotient_ring a
                           (ideal_pow a (ring_kernel (a,k) pa) (SUC 1)))
                 ==> FST(ring_quotient_lift a
                           (ideal_pow a (ring_kernel (a,k) pa) (SUC 1)) gp y) =
                     ring_quotient_lift a
                       (ideal_pow a (ring_kernel (a,k) pa) (SUC 1)) pa y) /\
            (!x. x IN ring_carrier lb
                 ==> ring_quotient_lift a
                       (ideal_pow a (ring_kernel (a,k) pa) (SUC 1)) gp
                       ((ring_coset a
                           (ideal_pow a (ring_kernel (a,k) pa) (SUC 1)) o
                         kap) x) =
                     (pb x,ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ML_TYPE_LOCAL) THEN
  SUBGOAL_THEN
   `ideal_pow (a:B ring) (ring_kernel (a,k:K ring) pa) (SUC 1) SUBSET
    ring_kernel (a,dual_numbers_ring k) (gp:B->K#K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IDEAL_POW_SUC] THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
    MATCH_MP_TAC IDEAL_PROD_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`a:B ring`; `dual_numbers_ring (k:K ring)`; `gp:B->K#K`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`a:B ring`; `dual_numbers_ring (k:K ring)`; `gp:B->K#K`;
                   `x:B`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    MP_TAC(ISPECL [`a:B ring`; `dual_numbers_ring (k:K ring)`; `gp:B->K#K`;
                   `y:B`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[DUAL_NUMBERS_RING] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o MATCH_MP lemma) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o MATCH_MP lemma) THEN
    SUBGOAL_THEN `(gp:B->K#K) x = (ring_0 k,SND(gp x))` SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN ASM_SIMP_TAC[PAIR_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(gp:B->K#K) y = (ring_0 k,SND(gp y))` SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN ASM_SIMP_TAC[PAIR_EQ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DUAL_NUMBERS_RING; RING_MUL_LZERO; RING_0; RING_ADD_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:B ring`; `dual_numbers_ring (k:K ring)`;
    `ideal_pow (a:B ring) (ring_kernel (a,k:K ring) pa) (SUC 1)`;
    `gp:B->K#K`] RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) && is_comb(rator(concl th)) &&
      rator(rator(concl th)) = `(SUBSET):(B->bool)->(B->bool)->bool`)) THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN MESON_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `1`] ML_TYPE_LEVEL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B` o el 4 o CONJUNCTS) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(kap:C->B) x IN ring_carrier a` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `lb:C ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A point is constant on a matrix with entries in the image of kap: its     *)
(* value is the residual matrix, read in the dual numbers.                   *)
(* ------------------------------------------------------------------------- *)

let MLXD_POINT_CONST = prove
 (`!(k:K ring) (pa:B->K) (lb:C ring) (pb:C->K) (kap:C->B) (gp:B->K#K)
    (m:B^2^2).
        (!y. y IN ring_carrier lb ==> pa (kap y) = pb y) /\
        (!y. y IN ring_carrier lb ==> gp (kap y) = (pb y,ring_0 k)) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> m$i$j IN IMAGE kap (ring_carrier lb))
        ==> ring_matrix_map gp m =
            ring_matrix_map (\x. x,ring_0 k) (ring_matrix_map pa m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* THE LOCAL CONDITIONS. At the primes v of N p the lifts are asked to be    *)
(*   flat at p (when p does not divide N), strictly ordinary at p (when p    *)
(*   divides N), unipotent on inertia at the ramified primes w, and          *)
(*   "the identity at sgv v and the scalar of al v at frv v" at v in Tp,     *)
(* each with an open kernel. For each kind: the package that the count of    *)
(* generators asks (the local theorems, MLXD_LOCAL_CONST), and the passage   *)
(* of the condition from the lift over a/m^2 to its pushforward to the       *)
(* dual numbers (the axioms of the condition, MLXD_PUSH).                    *)
(* ========================================================================= *)

(* the texts of the conditions at a place (vl,m) of Q-bar; the test ring has *)
(* the type Z                                                                *)

let mlxd_sdg = "(decomposition_group (subfield_generated (qb:A ring) {},qb) " ^
  "I ((m:A->bool) INTER ring_carrier (ring_of_integers qb)))";;
let mlxd_stg = "(subtopology (krull_topology (subfield_generated " ^
  "(qb:A ring) {},qb) I) (group_carrier " ^ mlxd_sdg ^ "))";;
let mlxd_sig = "(group_carrier (inertia_group (subfield_generated " ^
  "(qb:A ring) {},qb) I (subring_generated qb (vl:A->bool)) (m:A->bool)))";;
let mlxd_sker = "kernel_condition " ^ mlxd_sdg ^ " 2 {h | h subgroup_of " ^
  mlxd_sdg ^ " /\\ open_in " ^ mlxd_stg ^ " h}";;
let mlxd_sbind =
  "\\(x:Z ring#(C->Z)#(Z->K)) (rho:(A->A)->(num->Z)->num->Z). ";;
let mlxd_sflat = mlxd_sbind ^ "flat_condition (subring_generated qb " ^
  "((vl:A->bool) INTER fixed_field qb (group_carrier " ^ mlxd_sdg ^
  ")),qb) I 2 x rho /\\ " ^ mlxd_sker ^ " x rho";;
let mlxd_sstrict = mlxd_sbind ^ "strict_ordinary_condition (group_carrier " ^
  mlxd_sdg ^ ") " ^ mlxd_sig ^ " (chi:(A->A)->C) x rho /\\ " ^ mlxd_sker ^
  " x rho";;
let mlxd_sunip = mlxd_sbind ^ "unipotent_condition 2 " ^ mlxd_sig ^
  " x rho /\\ " ^ mlxd_sker ^ " x rho";;
let mlxd_sconst = mlxd_sbind ^ mlxd_sker ^ " x rho /\\ " ^
  "!w. w IN group_carrier(FST(free_module (FST x) {i:num | i < 2})) " ^
  "==> rho (sg:A->A) w = w /\\ rho (fz:A->A) w = " ^
  "SND(free_module (FST x) {i:num | i < 2}) (FST(SND x) (ay:C)) w";;
let mlxd_cond (s:string) (ty:hol_type) = inst [ty,`:Z`] (parse_term s);;

(* the family: the conditions at the places (Vx v,Mx v), with sgv v, frv v   *)
(* and al v at the primes of Tp                                              *)

let mlxd_at_v (tm:term) = vsubst
 [`(Vx:num->A->bool) v`,`vl:A->bool`; `(Mx:num->A->bool) v`,`m:A->bool`;
  `(sgv:num->A->A) v`,`sg:A->A`; `(frv:num->A->A) v`,`fz:A->A`;
  `(al:num->C) v`,`ay:C`] tm;;
let mlxd_family (ty:hol_type) =
  let f s = mlxd_at_v (mlxd_cond s ty) in
  mk_abs(`v:num`,
    mk_cond(`v:num = p`,
      mk_cond(`p divides N`,f mlxd_sstrict,f mlxd_sflat),
      mk_cond(`(v:num) IN Tp`,f mlxd_sconst,f mlxd_sunip)));;

(* the lift over a/m^2 (the level 1 of the type bridge) and its restriction, *)
(* the dual numbers with their structure map                                 *)

let mlxd_lvl1 () =
  let a1 = `quotient_ring (a:B ring)
              (ideal_pow a (ring_kernel (a,(k:K ring)) (pa:B->K)) (SUC 1))`
  and h1 = `ring_coset (a:B ring)
              (ideal_pow a (ring_kernel (a,(k:K ring)) (pa:B->K)) (SUC 1)) o
            (kap:C->B)`
  and ql = `ring_quotient_lift (a:B ring)
              (ideal_pow a (ring_kernel (a,(k:K ring)) pa) (SUC 1))
              (pa:B->K)`
  and rho1 = `matrix_action
     (quotient_ring (a:B ring)
       (ideal_pow a (ring_kernel (a,(k:K ring)) (pa:B->K)) (SUC 1)))
     (\f:A->A. ring_matrix_map
        (ring_coset a (ideal_pow a (ring_kernel (a,k) pa) (SUC 1)))
        ((rhoS:(A->A)->B^2^2) f))` in
  let rho1r = mk_abs(`f:A->A`,mk_comb(rho1,`(res:(A->A)->A->A) f`)) in
  a1,h1,ql,rho1,rho1r;;
let mlxd_dn = `dual_numbers_ring (k:K ring)`;;
let mlxd_hd = `(\x. (pb:C->K) x,ring_0 (k:K ring))`;;
let mlxd_g2 = `ring_quotient_lift (a:B ring)
   (ideal_pow a (ring_kernel (a,(k:K ring)) (pa:B->K)) (SUC 1))
   (gp:B->K#K)`;;

(* MLXD_PUSH at the lift over a/m^2 restricted to the decomposition group at *)
(* m, for the conditions qa (over a/m^2) and qb (over the dual numbers)      *)

let mlxd_push_inst (qa:term) (qb:term) =
  let a1,h1,ql,rho1,rho1r = mlxd_lvl1 () in
  BETA_RULE(ISPECL
   [parse_term mlxd_sdg; `k:K ring`;
    `matrix_action (k:K ring) (r':(A->A)->K^2^2)`; `lb:C ring`; `pb:C->K`;
    a1; h1; ql; rho1r; qa; qb] MLXD_PUSH);;

(* the hypotheses shared by the lemmas on the places (the setting of the     *)
(* type bridge: G', top', res at the set Sp; the residual representation r'  *)
(* through res; the representation rhoA over a and its factor rhoS; the      *)
(* coefficients lb, pb, kap; the character chi), by name                     *)

let mlxd_ctx =
  let q0 = "(subfield_generated (qb:A ring) {},qb)" in
  let gq = "(galois_group " ^ q0 ^ " I)" in
  let muo = "(maximal_unramified_outside " ^ q0 ^
            " I (Sp:(A->bool)->bool))" in
  let ker = "(ring_kernel ((a:B ring),(k:K ring)) (pa:B->K))" in
  let ing = "!f. f IN group_carrier" ^ gq ^ " ==> " in
  map (fun (nm,s) -> nm,parse_term s)
   ["char0","ring_char (qb:A ring) = 0";
    "acf","algebraically_closed_field (qb:A ring)";
    "gal","galois_extension" ^ q0 ^ " I";
    "gdef","(G':(A->A)group) = galois_group (subfield_generated " ^
           "(qb:A ring) {},subfield_generated qb " ^ muo ^ ") I";
    "tdef","(top':(A->A)topology) = krull_topology (subfield_generated " ^
           "(qb:A ring) {},subfield_generated qb " ^ muo ^ ") I";
    "rdef","(res:(A->A)->A->A) = (\\f x. if x IN " ^ muo ^
           " then f x else x)";
    "prime","prime p"; "p2","~(p = 2)";
    "field","field (k:K ring)"; "fin","FINITE(ring_carrier (k:K ring))";
    "chark","ring_char (k:K ring) = p";
    "char2","~(ring_char (k:K ring) divides 2)";
    "fac","!f. (r':(A->A)->K^2^2) ((res:(A->A)->A->A) f) = r' f";
    "disc","discrete_group_module (k:K ring) (G':(A->A)group) " ^
           "(top':(A->A)topology) (free_module k {i:num | i < 2}) " ^
           "(matrix_action k (r':(A->A)->K^2^2))";
    "resa","residue_map ((a:B ring),(k:K ring)) (pa:B->K)";
    "noeth","noetherian_ring (a:B ring)";
    "adic","galois_rep_adic " ^ q0 ^ " I (a:B ring) " ^ ker ^
           " (rhoA:(A->A)->B^2^2)";
    "agree",ing ^ "ring_matrix_map (pa:B->K) ((rhoA:(A->A)->B^2^2) f) = " ^
            "(r':(A->A)->K^2^2) f";
    "rhos",ing ^ "(rhoS:(A->A)->B^2^2) ((res:(A->A)->A->A) f) = " ^
           "(rhoA:(A->A)->B^2^2) f";
    "detc","galois_rep_det_cyclotomic " ^ q0 ^ " I (a:B ring) " ^ ker ^
           " (rhoA:(A->A)->B^2^2) p";
    "resb","residue_map ((lb:C ring),(k:K ring)) (pb:C->K)";
    "kap","ring_homomorphism ((lb:C ring),(a:B ring)) (kap:C->B)";
    "comp","!y. y IN ring_carrier (lb:C ring) ==> " ^
           "(pa:B->K) ((kap:C->B) y) = (pb:C->K) y";
    "homa","ring_homomorphism ((a:B ring),(k:K ring)) (pa:B->K)";
    "homb","ring_homomorphism ((lb:C ring),(k:K ring)) (pb:C->K)";
    "homA","group_homomorphism (" ^ gq ^ ",general_linear_group " ^
           "(a:B ring)) (rhoA:(A->A)->B^2^2)";
    "homr","group_homomorphism (" ^ gq ^ ",general_linear_group " ^
           "(k:K ring)) (r':(A->A)->K^2^2)";
    "chic",ing ^ "(chi:(A->A)->C) f IN ring_carrier (lb:C ring)";
    "chig","!f e c. f IN group_carrier" ^ gq ^ " /\\ " ^
           "(!z. z IN ring_carrier (qb:A ring) /\\ " ^
           "ring_pow qb z (p EXP e) = ring_1 qb ==> f z = ring_pow qb z c) " ^
           "==> ring_sub (lb:C ring) ((chi:(A->A)->C) f) (ring_of_num lb c) " ^
           "IN ideal_generated lb {ring_of_num lb (p EXP e)}";
    "resin",ing ^ "(res:(A->A)->A->A) f IN group_carrier (G':(A->A)group)"];;
let mlxd_c (nm:string) = assoc nm mlxd_ctx;;
let mlxd_stmt (vars:term list) (hyps:term list) (concl:term) =
  list_mk_forall(vars,mk_imp(list_mk_conj hyps,concl));;
let mlxd_bvars =
 [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
  `top':(A->A)topology`; `res:(A->A)->A->A`; `k:K ring`;
  `r':(A->A)->K^2^2`; `a:B ring`; `pa:B->K`; `rhoA:(A->A)->B^2^2`;
  `rhoS:(A->A)->B^2^2`; `lb:C ring`; `pb:C->K`; `kap:C->B`];;

(* an antecedent that is an assumption, perhaps the other way round          *)

let MLXD_ASM_TAC =
  FIRST_ASSUM ACCEPT_TAC ORELSE
  (CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
  (GEN_TAC THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_ACCEPT_TAC) ORELSE
  REFL_TAC;;
let MLXD_HYP_TAC = REPEAT CONJ_TAC THEN TRY MLXD_ASM_TAC;;

(* the passage to the pushforward: MLXD_PUSH with its five antecedents (the  *)
(* axiom of the condition by axtac, the condition over a/m^2 by lvtac)       *)

let MLXD_PUSH_TAC (pushi:thm) (axtac:tactic) (lvtac:tactic) =
  MATCH_MP_TAC pushi THEN
  CONJ_TAC THENL [axtac; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`lb:C ring`; `k:K ring`; `pb:C->K`; `a:B ring`; `kap:C->B`;
      `pa:B->K`; `1`] ML_RT_ARTINIAN_QUOTIENT_POW) THEN
    ANTS_TAC THENL
     [MLXD_HYP_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL (fst(chop_list 11 mlxd_bvars) @ [`m:A->bool`; `1`])
      MLXD_LEVEL_RESTRICT) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN ACCEPT_TAC];
    lvtac];;

(* ------------------------------------------------------------------------- *)
(* The place p, flat.                                                        *)
(* ------------------------------------------------------------------------- *)

let MLXD_PLACE_FLAT =
  let dg = parse_term mlxd_sdg and tg = parse_term mlxd_stg in
  let rbv = `matrix_action (k:K ring) (r':(A->A)->K^2^2)` in
  let b5,rest = chop_list 5 mlxd_bvars in
  let b6 = fst(chop_list 6 rest) in
  let hyps = map mlxd_c
   ["char0"; "acf"; "gal"; "gdef"; "tdef"; "rdef"; "prime"; "p2"; "field";
    "fin"; "chark"; "fac"; "disc"; "resa"; "noeth"; "adic"; "agree"; "rhos";
    "detc"; "resb"; "kap"; "comp"; "homa"; "homA"] @
   [`valuation_lies_over (qb:A ring) (vl,m) p`;
    `galois_rep_flat_at (subfield_generated (qb:A ring) {},qb) I (a:B ring)
       (ring_kernel (a,(k:K ring)) (pa:B->K)) (rhoA:(A->A)->B^2^2) p`] in
  let loc = [`qb:A ring`; `p:num`; `vl:A->bool`; `m:A->bool`; `k:K ring`;
             dg; tg; rbv; `lb:C ring`; `pb:C->K`] in
  let pk = ISPECL loc FLAT_LOCAL_CONDITION_QBAR in
  let tb = ISPECL loc FLAT_TANGENT_BOUND_QBAR in
  let disc = el 8 (conjuncts(lhand(concl pk)))
  and flatm = el 10 (conjuncts(lhand(concl pk)))
  and detm = last(conjuncts(lhand(concl tb))) in
  let pushi = mlxd_push_inst (mlxd_cond mlxd_sflat `:B->bool`)
                             (mlxd_cond mlxd_sflat `:K#K`) in
  let vars = mlxd_bvars @ [`p:num`; `vl:A->bool`; `m:A->bool`] in
  prove
   (mlxd_stmt vars hyps (mk_conj(rand(concl pk),rand(concl pushi))),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN disc ASSUME_TAC THENL
     [MP_TAC(ISPECL (fst(chop_list 7 mlxd_bvars) @ [`m:A->bool`])
        MLXD_LOCAL_DISCRETE) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN flatm ASSUME_TAC THENL
     [MP_TAC(ISPECL (b5 @ [`p:num`; `vl:A->bool`; `m:A->bool`] @ b6)
        MLXD_RES_FLAT) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN detm ASSUME_TAC THENL
     [X_GEN_TAC `gx:A->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `a:B ring`; `pa:B->K`;
        `rhoA:(A->A)->B^2^2`; `r':(A->A)->K^2^2`; `p:num`]
       MLXD_RES_MODULE_DET) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN MATCH_MP_TAC] THEN
      MATCH_MP_TAC ML_TYPE_DECOMPOSITION_IN_GALOIS THEN
      EXISTS_TAC
       `(m:A->bool) INTER ring_carrier (ring_of_integers (qb:A ring))` THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC pk THEN MLXD_HYP_TAC THEN
      MATCH_MP_TAC tb THEN MLXD_HYP_TAC;
      MLXD_PUSH_TAC pushi
       (MP_TAC(ISPECL
         [`qb:A ring`; `p:num`; `vl:A->bool`; `m:A->bool`; dg; tg;
          `k:K ring`; rbv; `lb:C ring`; `pb:C->K`]
         (INST_TYPE [`:B->bool`,`:Z1`; `:K#K`,`:Z2`]
            FLAT_KERNEL_CONDITION_AXIOMS)) THEN
        ANTS_TAC THENL
         [MLXD_HYP_TAC; DISCH_THEN(ACCEPT_TAC o el 3 o CONJUNCTS)])
       (MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
         (b5 @ [`p:num`; `\q:num. (vl:A->bool)`; `\q:num. (m:A->bool)`;
                `k:K ring`; `a:B ring`; `kap:C->B`; `pa:B->K`;
                `rhoA:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`])
         ML_TYPE_FLAT)) THEN
        ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN(ACCEPT_TAC o SPEC `1`)])]);;

(* ------------------------------------------------------------------------- *)
(* The place p, strictly ordinary (chi a p-adic cyclotomic character with    *)
(* values in lb).                                                            *)
(* ------------------------------------------------------------------------- *)

let mlxd_dgq = parse_term
 ("!f. f IN group_carrier " ^ mlxd_sdg ^ " ==> f IN group_carrier " ^
  "(galois_group (subfield_generated (qb:A ring) {},qb) I)");;

let MLXD_PLACE_STRICT =
  let dg = parse_term mlxd_sdg and tg = parse_term mlxd_stg
  and ig = parse_term mlxd_sig in
  let rbv = `matrix_action (k:K ring) (r':(A->A)->K^2^2)` in
  let b5 = fst(chop_list 5 mlxd_bvars) in
  let hyps = map mlxd_c
   ["char0"; "acf"; "gal"; "gdef"; "tdef"; "rdef"; "prime"; "p2"; "field";
    "fin"; "chark"; "fac"; "disc"; "resa"; "noeth"; "adic"; "agree"; "rhos";
    "resb"; "kap"; "comp"; "homa"; "homb"; "homA"; "chic"; "chig"] @
   [`valuation_lies_over (qb:A ring) (vl,m) p`;
    `galois_rep_strict_ordinary_at (subfield_generated (qb:A ring) {},qb) I
       (a:B ring) (ring_kernel (a,(k:K ring)) (pa:B->K))
       (rhoA:(A->A)->B^2^2) p`] in
  let pk = ISPECL
   [`qb:A ring`; `p:num`; `vl:A->bool`; `m:A->bool`; `k:K ring`; dg; tg;
    rbv; `lb:C ring`; `pb:C->K`; ig; `chi:(A->A)->C`]
   STRICT_ORDINARY_LOCAL_CONDITION_QBAR in
  let cj = conjuncts(lhand(concl pk)) in
  let disc = el 12 cj and psiD = el 14 cj and strm = el 15 cj in
  let lv = CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
   (b5 @ [`p:num`; `\q:num. (vl:A->bool)`; `\q:num. (m:A->bool)`;
          `k:K ring`; `lb:C ring`; `chi:(A->A)->C`; `a:B ring`; `kap:C->B`;
          `pa:B->K`; `rhoA:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`])
   ML_TYPE_STRICT) in
  let chiD = el 8 (conjuncts(lhand(concl lv)))
  and chigD = el 9 (conjuncts(lhand(concl lv))) in
  let lh = ISPECL
   [`qb:A ring`; `p:num`; `vl:A->bool`; `m:A->bool`; `k:K ring`;
    `lb:C ring`; `pb:C->K`; `chi:(A->A)->C`]
   (INST_TYPE [`:(num->K)->num->K`,`:B`]
      STRICT_ORDINARY_LOCAL_HYPOTHESES_QBAR) in
  let psiE = el 11 (conjuncts(lhand(concl lh))) in
  let pushi = mlxd_push_inst (mlxd_cond mlxd_sstrict `:B->bool`)
                             (mlxd_cond mlxd_sstrict `:K#K`) in
  let vars = mlxd_bvars @
    [`chi:(A->A)->C`; `p:num`; `vl:A->bool`; `m:A->bool`] in
  let DGQ_TAC = MATCH_MP_TAC(ASSUME mlxd_dgq) THEN FIRST_ASSUM ACCEPT_TAC in
  prove
   (mlxd_stmt vars hyps (mk_conj(rand(concl pk),rand(concl pushi))),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN disc ASSUME_TAC THENL
     [MP_TAC(ISPECL (fst(chop_list 7 mlxd_bvars) @ [`m:A->bool`])
        MLXD_LOCAL_DISCRETE) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN mlxd_dgq ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_ACCEPT_TAC ML_TYPE_DECOMPOSITION_IN_GALOIS;
      ALL_TAC] THEN
    SUBGOAL_THEN chiD ASSUME_TAC THENL
     [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ASSUME(mlxd_c "chic")) THEN DGQ_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN chigD ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f:A->A`; `e:num`; `c:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME(mlxd_c "chig")) THEN
      CONJ_TAC THENL [DGQ_TAC; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN psiE ASSUME_TAC THENL
     [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `lb:C ring`; `pb:C->K`; `chi:(A->A)->C`;
        `p:num`] MLXD_RES_PSI) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN MATCH_MP_TAC] THEN DGQ_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN psiD ASSUME_TAC THENL
     [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ASSUME chiD) THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(ASSUME psiE) THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN strm ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `a:B ring`; `pa:B->K`;
        `rhoA:(A->A)->B^2^2`; `r':(A->A)->K^2^2`; `lb:C ring`; `pb:C->K`;
        `chi:(A->A)->C`; `p:num`; `vl:A->bool`; `m:A->bool`]
       MLXD_RES_STRICT) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `ODD p` ASSUME_TAC THENL
     [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `vl:A->bool`; `m:A->bool`; `p:num`]
      VALUATION_LIES_OVER_PRIME) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [th])) THEN
    MP_TAC lh THEN ANTS_TAC THENL [MLXD_HYP_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let c = CONJUNCTS th in
      ASSUME_TAC(el 1 c) THEN ASSUME_TAC(el 2 c) THEN
      X_CHOOSE_THEN `s0:A->A` STRIP_ASSUME_TAC (el 3 c)) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [profinite_group]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC pk THEN MLXD_HYP_TAC;
      MLXD_PUSH_TAC pushi
       (MP_TAC(ISPECL
         [dg; tg; `k:K ring`; rbv; `lb:C ring`; `pb:C->K`; ig;
          `chi:(A->A)->C`; `s0:A->A`]
         (INST_TYPE [`:B->bool`,`:A`; `:K#K`,`:B`]
            STRICT_ORDINARY_KERNEL_CONDITION_AXIOMS)) THEN
        ANTS_TAC THENL
         [MLXD_HYP_TAC; DISCH_THEN(ACCEPT_TAC o el 3 o CONJUNCTS)])
       (MP_TAC lv THEN
        ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN(ACCEPT_TAC o SPEC `1`)])]);;

(* ------------------------------------------------------------------------- *)
(* A ramified place w (w prime to the characteristic of k).                  *)
(* ------------------------------------------------------------------------- *)

let MLXD_PLACE_UNIP =
  let dg = parse_term mlxd_sdg and tg = parse_term mlxd_stg
  and ig = parse_term mlxd_sig in
  let rbv = `matrix_action (k:K ring) (r':(A->A)->K^2^2)` in
  let b5 = fst(chop_list 5 mlxd_bvars) in
  let hyps = map mlxd_c
   ["char0"; "acf"; "gal"; "gdef"; "tdef"; "rdef"; "field"; "fin"; "char2";
    "fac"; "disc"; "resa"; "noeth"; "adic"; "agree"; "rhos"; "resb"; "kap";
    "comp"; "homa"; "homA"; "homr"] @
   [`prime q`; `valuation_lies_over (qb:A ring) (vl,m) q`;
    `~(ring_char (k:K ring) divides q)`;
    `galois_rep_unipotent_on_inertia_at (subfield_generated (qb:A ring)
       {},qb) I (a:B ring) (rhoA:(A->A)->B^2^2) q`;
    `~galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb) I
       (general_linear_group (k:K ring)) (r':(A->A)->K^2^2) q`] in
  let pk = ISPECL
   [`qb:A ring`; `q:num`; `vl:A->bool`; `m:A->bool`; `k:K ring`; dg; tg;
    rbv; `lb:C ring`; `pb:C->K`; ig] UNIPOTENT_LOCAL_CONDITION_QBAR in
  let cj = conjuncts(lhand(concl pk)) in
  let disc = el 12 cj and chp = el 14 cj and ram = el 15 cj in
  let pushi = mlxd_push_inst (mlxd_cond mlxd_sunip `:B->bool`)
                             (mlxd_cond mlxd_sunip `:K#K`) in
  let vars = mlxd_bvars @ [`q:num`; `vl:A->bool`; `m:A->bool`] in
  prove
   (mlxd_stmt vars hyps (mk_conj(rand(concl pk),rand(concl pushi))),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN disc ASSUME_TAC THENL
     [MP_TAC(ISPECL (fst(chop_list 7 mlxd_bvars) @ [`m:A->bool`])
        MLXD_LOCAL_DISCRETE) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN chp ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `a:B ring`; `pa:B->K`;
        `rhoA:(A->A)->B^2^2`; `r':(A->A)->K^2^2`; `q:num`; `vl:A->bool`;
        `m:A->bool`] MLXD_RES_UNIPOTENT) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN ram ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `r':(A->A)->K^2^2`; `q:num`; `vl:A->bool`;
        `m:A->bool`] MLXD_RAMIFIED) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL (b5 @ [`m:A->bool`]) MLXD_LOCAL_RES) THEN
    ANTS_TAC THENL
     [MLXD_HYP_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`qb:A ring`; `q:num`; `vl:A->bool`; `m:A->bool`]
      QBAR_DECOMPOSITION_INERTIA_PROCYCLIC) THEN
    ANTS_TAC THENL
     [MLXD_HYP_TAC;
      DISCH_THEN(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
        MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o CONJUNCT1)] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC pk THEN MLXD_HYP_TAC;
      MLXD_PUSH_TAC pushi
       (MP_TAC(ISPECL
         [dg; tg; `k:K ring`; rbv; `lb:C ring`; `pb:C->K`; ig]
         (INST_TYPE [`:B->bool`,`:A`; `:K#K`,`:B`]
            UNIPOTENT_KERNEL_CONDITION_AXIOMS)) THEN
        ANTS_TAC THENL
         [MLXD_HYP_TAC; DISCH_THEN(ACCEPT_TAC o el 3 o CONJUNCTS)])
       (MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
         (b5 @ [`q:num`; `\t:num. (vl:A->bool)`; `\t:num. (m:A->bool)`;
                `k:K ring`; `a:B ring`; `kap:C->B`; `pa:B->K`;
                `rhoA:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`])
         ML_TYPE_UNIPOTENT)) THEN
        ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN(ACCEPT_TAC o SPEC `1`)])]);;

(* ------------------------------------------------------------------------- *)
(* A place v of Tp: r' unramified at v and the scalar pb ay at fz; the       *)
(* package of MLXD_LOCAL_CONST, H^0 of dimension 3, and the passage of the   *)
(* kernel condition to the pushforward.                                      *)
(* ------------------------------------------------------------------------- *)

let mlxd_kercond (ty:hol_type) = inst [ty,`:Z`] (parse_term
 ("(" ^ mlxd_sker ^ ":Z ring#(C->Z)#(Z->K)->" ^
  "((A->A)->(num->Z)->num->Z)->bool)"));;

let MLXD_PLACE_CONST =
  let dg = parse_term mlxd_sdg and tg = parse_term mlxd_stg
  and ig = parse_term mlxd_sig in
  let rbv = `matrix_action (k:K ring) (r':(A->A)->K^2^2)` in
  let b5 = fst(chop_list 5 mlxd_bvars) in
  let lc = ISPECL
   [`qb:A ring`; `vl:A->bool`; `m:A->bool`; `k:K ring`; dg; tg; rbv;
    `lb:C ring`; `pb:C->K`; ig; `sg:A->A`; `fz:A->A`; `ay:C`]
   MLXD_LOCAL_CONST in
  let cj = conjuncts(lhand(concl lc)) in
  let hyps = map mlxd_c
   ["char0"; "acf"; "gal"; "gdef"; "tdef"; "rdef"; "field"; "fin"; "char2";
    "fac"; "disc"; "resa"; "noeth"; "adic"; "agree"; "rhos"; "resb"; "kap";
    "comp"; "homb"] @
   [`prime q`; `valuation_lies_over (qb:A ring) (vl,m) q`;
    `galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb) I
       (general_linear_group (k:K ring)) (r':(A->A)->K^2^2) q`;
    el 11 cj; el 12 cj; el 13 cj; el 14 cj; el 16 cj;
    `(r':(A->A)->K^2^2) fz = ring_matrix_scalar k ((pb:C->K) ay)`] in
  let disc = el 8 cj in
  let kpushi = mlxd_push_inst (mlxd_kercond `:B->bool`)
                              (mlxd_kercond `:K#K`) in
  let vars = mlxd_bvars @
    [`q:num`; `vl:A->bool`; `m:A->bool`; `sg:A->A`; `fz:A->A`; `ay:C`] in
  prove
   (mlxd_stmt vars hyps (mk_conj(rand(concl lc),rand(concl kpushi))),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN disc ASSUME_TAC THENL
     [MP_TAC(ISPECL (fst(chop_list 7 mlxd_bvars) @ [`m:A->bool`])
        MLXD_LOCAL_DISCRETE) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(pb:C->K) ay IN ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `lb:C ring` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_unit])];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r':(A->A)->K^2^2`; `q:num`; `vl:A->bool`;
      `m:A->bool`; `fz:A->A`; `(pb:C->K) ay`] MLXD_TP_RESIDUAL) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL (b5 @ [`m:A->bool`]) MLXD_LOCAL_RES) THEN
    ANTS_TAC THENL
     [MLXD_HYP_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`qb:A ring`; `q:num`; `vl:A->bool`; `m:A->bool`]
      QBAR_DECOMPOSITION_INERTIA_PROCYCLIC) THEN
    ANTS_TAC THENL
     [MLXD_HYP_TAC;
      DISCH_THEN(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
        MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o CONJUNCT1)] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC lc THEN MLXD_HYP_TAC;
      MLXD_PUSH_TAC kpushi
       (MATCH_MP_TAC KERNEL_CONDITION_PUSHFORWARD THEN CONJ_TAC THENL
         [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
            GEN_REWRITE_RULE I [discrete_group_module]);
          MATCH_MP_TAC KERNEL_FILTER_OPEN_SUBGROUPS THEN
          FIRST_ASSUM ACCEPT_TAC])
       (MP_TAC(ISPECL
         (b5 @ [`k:K ring`; `a:B ring`; `kap:C->B`; `pa:B->K`;
                `rhoA:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`])
         ML_TYPE_KERNEL_LOCAL) THEN
        ANTS_TAC THENL
         [MLXD_HYP_TAC;
          DISCH_THEN(ACCEPT_TAC o SPECL [`m:A->bool`; `1`])])]);;

(* ========================================================================= *)
(* THE POINTS AND THE CONDITIONS. For a point gp the lift is the pushforward *)
(* PF of the lift over a/m^2 along the factor map of gp. At a place of Tp    *)
(* its value at an element whose matrix has entries in the image of kap is   *)
(* the residual matrix read in the dual numbers.                             *)
(* ========================================================================= *)

let mlxd_cs = `ring_coset (a:B ring)
   (ideal_pow a (ring_kernel (a,(k:K ring)) (pa:B->K)) (SUC 1))`;;
let mlxd_pf =
  let a1,h1,ql,rho1,rho1r = mlxd_lvl1 () in
  vsubst
   [a1,`a1:(B->bool)ring`; mlxd_g2,`g2:(B->bool)->K#K`;
    rho1,`rho1:(A->A)->(num->(B->bool))->num->(B->bool)`]
   `pushforward_lift 2 (a1:(B->bool)ring) (dual_numbers_ring (k:K ring))
      (g2:(B->bool)->K#K)
      (rho1:(A->A)->(num->(B->bool))->num->(B->bool))`;;
let mlxd_isdef (nm:string) (th:thm) =
  is_eq(concl th) && is_var(lhs(concl th)) &&
  fst(dest_var(lhs(concl th))) = nm;;
let MLXD_REV_TAC (nms:string list) =
  MAP_EVERY (fun nm -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (mlxd_isdef nm)))
            nms;;
let mlxd_point =
 [`ring_homomorphism ((a:B ring),dual_numbers_ring (k:K ring)) (gp:B->K#K)`;
  `!x. x IN ring_carrier (a:B ring) ==> FST((gp:B->K#K) x) = (pa:B->K) x`;
  `!x. x IN ring_carrier (lb:C ring)
       ==> (gp:B->K#K) ((kap:C->B) x) = ((pb:C->K) x,ring_0 (k:K ring))`];;

let MLXD_PUSH_RESTRICT = prove
 (`!n (a:A ring) (b:B ring) (f:A->B) (rho:H->(num->A)->num->A) (i:E->H).
        (\x. pushforward_lift n a b f rho (i x)) =
        pushforward_lift n a b f (\x. rho (i x))`,
  REWRITE_TAC[FUN_EQ_THM; pushforward_lift]);;

(* ------------------------------------------------------------------------- *)
(* The lift of a point at res sx, for sx with the entries of rhoA sx in the  *)
(* image of kap: the identity where r' sx is the identity matrix, the scalar *)
(* (c,0) where r' sx is the scalar c.                                        *)
(* ------------------------------------------------------------------------- *)

let MLXD_POINT_TP =
  let a1,h1,ql,rho1,rho1r = mlxd_lvl1 () in
  let b11 = fst(chop_list 11 mlxd_bvars) in
  let gq = `galois_group(subfield_generated (qb:A ring) {},qb) I` in
  let r1 = rand rho1 in
  let pfth = REWRITE_RULE[DIMINDEX_2] (ISPECL
   [`G':(A->A)group`; a1; mlxd_dn; mlxd_g2; r1]
   PUSHFORWARD_LIFT_MATRIX_ACTION) in
  let pfm = rand(concl pfth) in
  let r2 = rator(rator(rand(snd(dest_imp(snd(strip_forall pfm)))))) in
  let r2 = rand r2 in
  let mateq = mk_eq(mlxd_beta(mk_comb(r2,`(res:(A->A)->A->A) sx`)),
    `ring_matrix_map (\x. x,ring_0 (k:K ring))
       ((r':(A->A)->K^2^2) sx)`) in
  let hyps = map mlxd_c
   ["char0"; "gal"; "gdef"; "tdef"; "rdef"; "fac"; "resa"; "adic"; "agree";
    "rhos"; "kap"; "comp"; "homA"; "resin"] @ mlxd_point @
   [mk_comb(mk_comb(`(IN):(A->A)->((A->A)->bool)->bool`,`sx:A->A`),
            mk_comb(`group_carrier:(A->A)group->(A->A)->bool`,gq));
    `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> ((rhoA:(A->A)->B^2^2) sx)$i$j IN
               IMAGE (kap:C->B) (ring_carrier (lb:C ring))`] in
  let wv = `w:num->K#K` in
  let pfw = list_mk_comb(mlxd_pf,[`(res:(A->A)->A->A) sx`; wv]) in
  let car = vsubst [mlxd_dn,`dn:(K#K)ring`]
   `(w:num->K#K) IN
    group_carrier(FST(free_module (dn:(K#K)ring) {i:num | i < 2}))` in
  let smul = vsubst [mlxd_dn,`dn:(K#K)ring`]
   `SND(free_module (dn:(K#K)ring) {i:num | i < 2})
      ((c:K),ring_0 (k:K ring)) (w:num->K#K)` in
  let concl1 = mk_imp(`(r':(A->A)->K^2^2) sx = ring_matrix_1 k`,
    mk_forall(wv,mk_imp(car,mk_eq(pfw,wv))))
  and concl2 = mk_forall(`c:K`,mk_imp(
    `(c:K) IN ring_carrier k /\
     (r':(A->A)->K^2^2) sx = ring_matrix_scalar k c`,
    mk_forall(wv,mk_imp(car,mk_eq(pfw,smul))))) in
  let incl = ISPEC `k:K ring` RING_HOMOMORPHISM_DUAL_NUMBERS_INCLUSION in
  let lhs_is tm th = is_eq(concl th) && lhs(concl th) = tm in
  let PF_TAC =
    MP_TAC(SPECL [`(res:(A->A)->A->A) sx`; wv] (ASSUME pfm)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] in
  prove
   (mlxd_stmt (mlxd_bvars @ [`gp:B->K#K`; `sx:A->A`]) hyps
      (mk_conj(concl1,concl2)),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`a:B ring`; `k:K ring`; `pa:B->K`; `lb:C ring`; `pb:C->K`;
      `kap:C->B`; `gp:B->K#K`] MLXD_POINT_BASE) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL b11 ML_TYPE_FACTOR) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `1`] ML_TYPE_LEVEL) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS)] THEN
    MP_TAC(ISPECL
     [`G':(A->A)group`; `a:B ring`; a1; mlxd_cs; `rhoS:(A->A)->B^2^2`]
     GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC pfth THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN mateq ASSUME_TAC THENL
     [MP_TAC(SPEC `sx:A->A` (ASSUME(mlxd_c "rhos"))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`a:B ring`; `gp:B->K#K`; mlxd_g2; mlxd_cs;
        `(rhoA:(A->A)->B^2^2) sx`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
          EXISTS_TAC gq THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `pa:B->K`; `lb:C ring`; `pb:C->K`; `kap:C->B`;
        `gp:B->K#K`; `(rhoA:(A->A)->B^2^2) sx`] MLXD_POINT_CONST) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPEC `sx:A->A` (ASSUME(mlxd_c "agree"))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(res:(A->A)->A->A) sx IN group_carrier (G':(A->A)group)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ASSUME(mlxd_c "resin")) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC wv THEN DISCH_TAC THEN PF_TAC THEN
      MATCH_MP_TAC MLXD_MATRIX_ACTION_ID THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      BETA_TAC THEN SUBST1_TAC(ASSUME mateq) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check
        (lhs_is `(r':(A->A)->K^2^2) sx`)) THEN
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_1 incl];
      X_GEN_TAC `c:K` THEN STRIP_TAC THEN X_GEN_TAC wv THEN DISCH_TAC THEN
      PF_TAC THEN
      MP_TAC(ISPECL
       [mlxd_dn; r2; `(res:(A->A)->A->A) sx`; `((c:K),ring_0 (k:K ring))`;
        wv] MATRIX_ACTION_SCALAR) THEN
      REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [SUBST1_TAC(ASSUME mateq) THEN
        FIRST_X_ASSUM(SUBST1_TAC o check
          (lhs_is `(r':(A->A)->K^2^2) sx`)) THEN
        REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR incl];
        ASM_REWRITE_TAC[DUAL_NUMBERS_RING; IN_CROSS; RING_0];
        FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the lemmas on the family: the shared ones of            *)
(* mlxd_ctx; the places (Vx v,Mx v) at the primes of Smin; p not in Tp; the  *)
(* kind of rhoA at p; unipotent and ramified at the primes w outside Tp;     *)
(* the data at the primes of Tp (the antecedents of MLXD_LOCAL_CONST).       *)
(* ------------------------------------------------------------------------- *)

let mlxd_fam =
  let dg = parse_term mlxd_sdg and tg = parse_term mlxd_stg
  and ig = parse_term mlxd_sig in
  let lc = ISPECL
   [`qb:A ring`; `vl:A->bool`; `m:A->bool`; `k:K ring`; dg; tg;
    `matrix_action (k:K ring) (r':(A->A)->K^2^2)`; `lb:C ring`; `pb:C->K`;
    ig; `sg:A->A`; `fz:A->A`; `ay:C`] MLXD_LOCAL_CONST in
  let cj = map mlxd_at_v (conjuncts(lhand(concl lc))) in
  let q0 = "(subfield_generated (qb:A ring) {},qb)" in
  let places = `!v. v IN (Smin:num->bool)
        ==> prime v /\
            valuation_lies_over (qb:A ring)
              ((Vx:num->A->bool) v,(Mx:num->A->bool) v) v` in
  let atp = parse_term
   ("~(p divides N) /\\ galois_rep_flat_at " ^ q0 ^ " I (a:B ring) " ^
    "(ring_kernel (a,(k:K ring)) (pa:B->K)) (rhoA:(A->A)->B^2^2) p \\/ " ^
    "p divides N /\\ ~(p EXP 2 divides N) /\\ " ^
    "galois_rep_strict_ordinary_at " ^ q0 ^
    " I a (ring_kernel (a,k) pa) rhoA p") in
  let unip = parse_term
   ("!w. w IN (Smin:num->bool) /\\ ~(w = p) /\\ ~(w IN (Tp:num->bool)) " ^
    "==> ~(ring_char (k:K ring) divides w) /\\ " ^
    "galois_rep_unipotent_on_inertia_at " ^ q0 ^
    " I (a:B ring) (rhoA:(A->A)->B^2^2) w /\\ " ^
    "~galois_rep_unramified_at " ^ q0 ^
    " I (general_linear_group k) (r':(A->A)->K^2^2) w") in
  let unr = parse_term
   ("galois_rep_unramified_at " ^ q0 ^
    " I (general_linear_group (k:K ring)) (r':(A->A)->K^2^2) v") in
  let tp = mk_forall(`v:num`,mk_imp(`(v:num) IN Tp`,list_mk_conj
   [`(v:num) IN Smin`; `~(v:num = p)`; unr; el 11 cj; el 12 cj; el 13 cj;
    el 14 cj; el 16 cj;
    `(r':(A->A)->K^2^2) ((frv:num->A->A) v) =
     ring_matrix_scalar k ((pb:C->K) ((al:num->C) v))`])) in
  let ctx = map mlxd_c
   ["char0"; "acf"; "gal"; "gdef"; "tdef"; "rdef"; "prime"; "p2"; "field";
    "fin"; "chark"; "char2"; "fac"; "disc"; "resa"; "noeth"; "adic";
    "agree"; "rhos"; "detc"; "resb"; "kap"; "comp"; "homa"; "homb"; "homA";
    "homr"; "chic"; "chig"; "resin"] in
  let fam = mlxd_family `:K#K` in
  let qv = mk_var("Qv",type_of fam) in
  let vars = mlxd_bvars @
   [`chi:(A->A)->C`; `p:num`; `N:num`; `Tp:num->bool`; `Smin:num->bool`;
    `Vx:num->A->bool`; `Mx:num->A->bool`; `sgv:num->A->A`; `frv:num->A->A`;
    `al:num->C`] in
  vars,ctx @ [places; `~(p IN (Tp:num->bool))`; atp; unip; tp],
  (places,unip,tp,unr,qv,mk_eq(qv,fam));;

(* the terms of the instance of the counting theorems under the names of the *)
(* proof of the count (r', S1, chi, Tp for r, Sx, delta, Zt)                 *)

let mlxd_main_sub =
 [`r':(A->A)->K^2^2`,`r:(A->A)->K^2^2`;
  `S1:(A->bool)->bool`,`Sx:(A->bool)->bool`;
  `chi:(A->A)->C`,`delta:(A->A)->C`; `Tp:num->bool`,`Zt:num->bool`];;

(* ------------------------------------------------------------------------- *)
(* The lift of a point satisfies the conditions of the family: at p and at   *)
(* the ramified primes by the passage to the pushforward (the second halves  *)
(* of the lemmas on the places), at the primes of Tp by MLXD_POINT_TP.       *)
(* ------------------------------------------------------------------------- *)

let MLXD_FAMILY_POINTS =
  let vars,hyps,(places,unip,tp,unr,qv,qvdef) = mlxd_fam in
  let a1,h1,ql,rho1,rho1r = mlxd_lvl1 () in
  let entries =
   `!v i j. v IN (Tp:num->bool) /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> ((rhoA:(A->A)->B^2^2) ((sgv:num->A->A) v))$i$j IN
                IMAGE (kap:C->B) (ring_carrier (lb:C ring)) /\
                (rhoA ((frv:num->A->A) v))$i$j IN
                IMAGE kap (ring_carrier lb)` in
  let trip = mk_pair(mlxd_dn,mk_pair(mlxd_hd,`FST:K#K->K`)) in
  let pfr = mk_abs(`f:A->A`,mk_comb(mlxd_pf,`(res:(A->A)->A->A) f`)) in
  let goal = list_mk_forall([`v:num`; `gp:B->K#K`],mk_imp(
    mk_conj(`(v:num) IN (0 INSERT Smin) DELETE 0`,list_mk_conj mlxd_point),
    list_mk_comb(qv,[`v:num`; trip; pfr]))) in
  let pushr = ISPECL
   [`2`; a1; mlxd_dn; mlxd_g2; rho1; `res:(A->A)->A->A`]
   MLXD_PUSH_RESTRICT in
  let FIN_TAC th = ACCEPT_TAC th ORELSE (MP_TAC th THEN ASM_REWRITE_TAC[]) in
  let LEVEL_TAC th args =
    SUBST1_TAC pushr THEN
    MP_TAC(ISPECL (mlxd_bvars @ args) th) THEN
    ANTS_TAC THENL
     [MLXD_HYP_TAC; DISCH_THEN(MP_TAC o SPEC mlxd_g2 o CONJUNCT2)] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN FIN_TAC] in
  let vx = `(Vx:num->A->bool) v` and mx = `(Mx:num->A->bool) v` in
  let sv = `(sgv:num->A->A) v` and fv = `(frv:num->A->A) v` in
  let at_p tm = vsubst [`p:num`,`v:num`] tm in
  let gq = `group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
                           I)` in
  let inq x = mk_comb(mk_comb(`(IN):(A->A)->((A->A)->bool)->bool`,x),gq) in
  let ent x = mk_forall(`i:num`,mk_forall(`j:num`,mk_imp(
    `1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2`,
    vsubst [x,`sx:A->A`]
     `((rhoA:(A->A)->B^2^2) sx)$i$j IN
      IMAGE (kap:C->B) (ring_carrier (lb:C ring))`))) in
  let ENT_TAC =
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`v:num`; `i:num`; `j:num`] (ASSUME entries)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th ->
        ACCEPT_TAC(CONJUNCT1 th) ORELSE ACCEPT_TAC(CONJUNCT2 th))] in
  let TPFACTS_TAC =
    SUBGOAL_THEN (inq sv) ASSUME_TAC THENL
     [MATCH_MP_TAC ML_TYPE_INERTIA_IN_GALOIS THEN
      MAP_EVERY EXISTS_TAC
       [mk_comb(`subring_generated (qb:A ring)`,vx); mx] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (inq fv) ASSUME_TAC THENL
     [MATCH_MP_TAC ML_TYPE_DECOMPOSITION_IN_GALOIS THEN
      EXISTS_TAC (mlxd_at_v
       `(m:A->bool) INTER ring_carrier (ring_of_integers (qb:A ring))`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (ent sv) ASSUME_TAC THENL [ENT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (ent fv) ASSUME_TAC THENL [ENT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(mk_comb(`r':(A->A)->K^2^2`,sv),
                        `ring_matrix_1 (k:K ring):K^2^2`))
    ASSUME_TAC THENL
     [MP_TAC(SPECL [vx; mx; sv]
        (GEN_REWRITE_RULE I [galois_rep_unramified_at] (ASSUME unr))) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `(pb:C->K) ((al:num->C) v) IN ring_carrier k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `lb:C ring` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_unit])];
      ALL_TAC] in
  let TP_TAC =
    MP_TAC(SPEC `v:num` (ASSUME tp)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    TPFACTS_TAC THEN CONJ_TAC THENL
     [LEVEL_TAC MLXD_PLACE_CONST
        [`v:num`; vx; mx; sv; fv; `(al:num->C) v`];
      X_GEN_TAC `w:num->K#K` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL (mlxd_bvars @ [`gp:B->K#K`; sv]) MLXD_POINT_TP) THEN
        ANTS_TAC THENL
         [MLXD_HYP_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        MP_TAC(ISPECL (mlxd_bvars @ [`gp:B->K#K`; fv]) MLXD_POINT_TP) THEN
        ANTS_TAC THENL
         [MLXD_HYP_TAC;
          DISCH_THEN(MP_TAC o SPEC `(pb:C->K) ((al:num->C) v)` o
            CONJUNCT2)] THEN
        ANTS_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]] in
  prove
   (mlxd_stmt (vars @ [qv]) (hyps @ [entries; qvdef]) goal,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (mlxd_isdef "Qv")) THEN
    MLXD_REV_TAC ["res"; "top'"; "G'"] THEN
    MAP_EVERY X_GEN_TAC [`v:num`; `gp:B->K#K`] THEN
    REWRITE_TAC[IN_DELETE; IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)
      STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `v:num` (ASSUME places)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`a:B ring`; `k:K ring`; `pa:B->K`; `lb:C ring`; `pb:C->K`;
      `kap:C->B`; `gp:B->K#K`] MLXD_POINT_BASE) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; STRIP_TAC] THEN
    ASM_CASES_TAC `v:num = p` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o check
        (fun th -> concl th = `v:num = p`)) THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check
        (is_disj o concl)) THEN
      ASM_REWRITE_TAC[] THENL
       [LEVEL_TAC MLXD_PLACE_FLAT [`p:num`; at_p vx; at_p mx];
        LEVEL_TAC MLXD_PLACE_STRICT
          [`chi:(A->A)->C`; `p:num`; at_p vx; at_p mx]];
      ASM_CASES_TAC `(v:num) IN Tp` THEN ASM_REWRITE_TAC[] THENL
       [TP_TAC;
        MP_TAC(SPEC `v:num` (ASSUME unip)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        LEVEL_TAC MLXD_PLACE_UNIP [`v:num`; vx; mx]]]);;

(* ------------------------------------------------------------------------- *)
(* THE INJECTION. A point gp goes to the class of its lift PF. The class     *)
(* lies in the set of the deformations with the conditions (ML_TYPE_CLASS_   *)
(* GEN of FLT/ml_rt_type.ml: the determinant and the open kernel pass        *)
(* from a/m^2 to the pushforward, the local conditions are the hypothesis    *)
(* on the family Qv over the set U). Two points with the same class have the *)
(* same traces, hence are equal by the hypothesis on the traces of rhoA.     *)
(* ------------------------------------------------------------------------- *)

let mlxd_inj_terms () =
  let a1,h1,ql,rho1,rho1r = mlxd_lvl1 () in
  let r1 = rand rho1 in
  let pfth = REWRITE_RULE[DIMINDEX_2] (ISPECL
   [`G':(A->A)group`; a1; mlxd_dn; mlxd_g2; r1]
   PUSHFORWARD_LIFT_MATRIX_ACTION) in
  let pfm = rand(concl pfth) in
  let ma2 = rator(rator(rand(snd(dest_imp(snd(strip_forall pfm)))))) in
  let r2 = rand ma2 in
  let trip = mk_pair(mlxd_dn,mk_pair(mlxd_hd,`FST:K#K->K`)) in
  let qv = mk_var("Qv",type_of(mlxd_family `:K#K`)) in
  let pfr = mk_abs(`f:A->A`,mk_comb(mlxd_pf,`(res:(A->A)->A->A) f`)) in
  let ptL = list_mk_forall([`v:num`; `gp:B->K#K`],mk_imp(
    mk_conj(`(v:num) IN (U:num->bool)`,list_mk_conj mlxd_point),
    list_mk_comb(qv,[`v:num`; trip; pfr]))) in
  let htr = last(conjuncts(parse_term
   ("(a:B ring) = a /\\ (k:K ring) = k /\\ (lb:C ring) = lb /\\ " ^
    "(kap:C->B) = kap /\\ (rhoA:(A->A)->B^2^2) = rhoA /\\ " ^
    mlxd_htr "a" "(!y. y IN ring_carrier lb ==> g (kap y) = g' (kap y))"))) in
  let goal =
   `?f. INJ f
     {gp | gp IN EXTENSIONAL (ring_carrier (a:B ring)) /\
           ring_homomorphism(a,dual_numbers_ring (k:K ring)) gp /\
           (!x. x IN ring_carrier a ==> FST(gp x) = (pa:B->K) x) /\
           (!x. x IN ring_carrier (lb:C ring)
                ==> gp((kap:C->B) x) = ((pb:C->K) x,ring_0 k))}
     (deformations_cond (G':(A->A)group) 2 k
        (matrix_action k (r':(A->A)->K^2^2))
        (dual_numbers_ring k,(\x. pb x,ring_0 k),FST)
        (\x rho. fixed_determinant G' 2 (chi:(A->A)->C) x rho /\
                 family_condition (U:num->bool)
                   (\v. restriction_condition (res:(A->A)->A->A)
                          ((Qv:num->(K#K)ring#(C->K#K)#(K#K->K)->
                                ((A->A)->(num->K#K)->num->K#K)->bool) v))
                   x rho /\
                 kernel_condition G' 2
                   {h | h subgroup_of G' /\ open_in (top':(A->A)topology) h}
                   x rho))` in
  pfth,pfm,ma2,r2,trip,qv,ptL,htr,goal;;

let MLXD_POINT_INJ =
  let a1,h1,ql,rho1,rho1r = mlxd_lvl1 () in
  let pfth,pfm,ma2,r2,trip,qv,ptL,htr,goal = mlxd_inj_terms () in
  let b5 = fst(chop_list 5 mlxd_bvars)
  and b11 = fst(chop_list 11 mlxd_bvars) in
  let gq = `galois_group(subfield_generated (qb:A ring) {},qb) I` in
  let rbv = `matrix_action (k:K ring) (r':(A->A)->K^2^2)` in
  let j2 = `ideal_pow (a:B ring) (ring_kernel (a,(k:K ring)) (pa:B->K))
              (SUC 1)` in
  let fst2 = `FST:K#K->K` in
  let kers = `{h | h subgroup_of (G':(A->A)group) /\
                   open_in (top':(A->A)topology) h}` in
  let det = ISPECL
   (b5 @ [`p:num`; `k:K ring`; `lb:C ring`; `chi:(A->A)->C`; `a:B ring`;
          `kap:C->B`; `pa:B->K`; `rhoA:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`])
   ML_TYPE_DET in
  let chiG = el 7 (conjuncts(lhand(concl det)))
  and chigR = el 8 (conjuncts(lhand(concl det))) in
  let rl = ISPECL
   [`G':(A->A)group`; `k:K ring`; `r':(A->A)->K^2^2`; `a:B ring`;
    `pa:B->K`; j2; `rhoS:(A->A)->B^2^2`] ML_RT_REDUCTION_LIFT in
  let q1 = el 1 (conjuncts(rand(concl rl))) in
  let pbase = ISPECL
   [`a:B ring`; `k:K ring`; `pa:B->K`; `lb:C ring`; `pb:C->K`; `kap:C->B`;
    `gp:B->K#K`] MLXD_POINT_BASE in
  let pb_c = conjuncts(rand(concl pbase)) in
  let push qa qb = ISPECL
   [`G':(A->A)group`; `k:K ring`; rbv; `lb:C ring`; `pb:C->K`; a1; h1; ql;
    rho1; qa; qb] MLXD_PUSH in
  let fdty ty = inst [ty,`:Z`]
   `fixed_determinant (G':(A->A)group) 2 (chi:(A->A)->C):
    Z ring#(C->Z)#(Z->K)->((A->A)->(num->Z)->num->Z)->bool` in
  let kcty ty = inst [ty,`:Z`]
   `kernel_condition (G':(A->A)group) 2
      {h | h subgroup_of G' /\ open_in (top':(A->A)topology) h}:
    Z ring#(C->Z)#(Z->K)->((A->A)->(num->Z)->num->Z)->bool` in
  let dcl x = list_mk_comb
   (`deformation_class:(A->A)group->num->K ring->
       ((A->A)->(num->K)->num->K)->(K#K)ring->(K#K->K)->
       ((A->A)->(num->K#K)->num->K#K)->
       ((A->A)->(num->K#K)->num->K#K)->bool`,
    [`G':(A->A)group`; `2`; `k:K ring`; rbv; mlxd_dn; fst2; x]) in
  let sv = `s:A->A` in
  let rs = mk_comb(`res:(A->A)->A->A`,sv) in
  let p3 = list_mk_comb
   (`deformation_lift:(A->A)group->num->K ring->
       ((A->A)->(num->K)->num->K)->(K#K)ring->(K#K->K)->
       ((A->A)->(num->K#K)->num->K#K)->bool`,
    [`G':(A->A)group`; `2`; `k:K ring`; rbv; mlxd_dn; fst2; mlxd_pf]) in
  let p4 = list_mk_comb
   (`group_homomorphism:(A->A)group#((K#K)^2^2)group->
       ((A->A)->(K#K)^2^2)->bool`,
    [mk_pair(`G':(A->A)group`,
       mk_comb(`general_linear_group:(K#K)ring->((K#K)^2^2)group`,mlxd_dn));
     r2]) in
  let p5 = mk_forall(sv,mk_imp(`(s:A->A) IN group_carrier (G':(A->A)group)`,
    mk_eq(mk_comb(mk_comb(`ring_matrix_map:(K#K->K)->(K#K)^2^2->K^2^2`,
            fst2),mlxd_beta(mk_comb(r2,sv))),`(r':(A->A)->K^2^2) s`))) in
  let p6 = mk_eq(dcl mlxd_pf,dcl ma2) in
  let p7 = mk_forall(sv,mk_imp(
    mk_comb(mk_comb(`(IN):(A->A)->((A->A)->bool)->bool`,sv),
            mk_comb(`group_carrier:(A->A)group->(A->A)->bool`,gq)),
    mk_eq(mk_comb(mk_comb(
            `ring_matrix_trace:(K#K)ring->(K#K)^2^2->K#K`,mlxd_dn),
            mlxd_beta(mk_comb(r2,rs))),
          `(gp:B->K#K) (ring_matrix_trace (a:B ring)
                          ((rhoA:(A->A)->B^2^2) s))`))) in
  let pkgp = mk_forall(`gp:B->K#K`,mk_imp(list_mk_conj mlxd_point,
    list_mk_conj [el 0 pb_c; el 3 pb_c; p3; p4; p5; p6; p7])) in
  let has s th = can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = s)) (concl th) in
  let COMMON_TAC =
    MP_TAC(ISPECL b11 ML_TYPE_FACTOR) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
      STRIP_ASSUME_TAC(SPEC `1` (CONJUNCT2(CONJUNCT2 th)))) THEN
    MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `1`] ML_TYPE_LEVEL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let c = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 3 c]) THEN
    MP_TAC(ISPECL
     [`lb:C ring`; `k:K ring`; `pb:C->K`; `a:B ring`; `kap:C->B`;
      `pa:B->K`; `1`] ML_RT_ARTINIAN_QUOTIENT_POW) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
      ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
    MP_TAC rl THEN ANTS_TAC THENL [MLXD_HYP_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL b5 ML_TYPE_RES) THEN
    ANTS_TAC THENL
     [MLXD_HYP_TAC; DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS)] THEN
    MP_TAC det THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN(ASSUME_TAC o SPEC `1`)] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module]) THEN
    MP_TAC(ISPECL [`lb:C ring`; `k:K ring`; `pb:C->K`]
      ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM
        (CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [artinian_local_algebra]
           th))))) THEN
    MP_TAC(push (fdty `:B->bool`) (fdty `:K#K`)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC FIXED_DETERMINANT_PUSHFORWARD THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC] THEN
    MP_TAC(push (kcty `:B->bool`) (kcty `:K#K`)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC KERNEL_CONDITION_PUSHFORWARD THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC KERNEL_FILTER_OPEN_SUBGROUPS THEN
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[kernel_condition] THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[kernel_condition] THEN DISCH_TAC] in
  let MATS_TAC =
    MP_TAC(BETA_RULE(ISPECL
     [`G':(A->A)group`; a1; rand rho1; sv]
     GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC] in
  let ras = `(rhoA:(A->A)->B^2^2) s` in
  let m1s = mlxd_beta(mk_comb(rand rho1,sv)) in
  let m1a = mk_comb(mk_comb(
    `ring_matrix_map:(B->(B->bool))->B^2^2->(B->bool)^2^2`,mlxd_cs),ras) in
  let ACC2_TAC = CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC in
  let ACCN_TAC = REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC in
  let PKG_TAC =
    X_GEN_TAC `gp:B->K#K` THEN STRIP_TAC THEN
    MP_TAC pbase THEN ANTS_TAC THENL [MLXD_HYP_TAC; STRIP_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`G':(A->A)group`; a1; mlxd_dn; mlxd_g2; rand rho1]
     GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE)) THEN
    ANTS_TAC THENL [ACC2_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN p5 ASSUME_TAC THENL
     [X_GEN_TAC sv THEN DISCH_TAC THEN
      MP_TAC(ISPECL [a1; ql; fst2; mlxd_g2; m1s]
        RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [MATS_TAC; FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC(ASSUME q1) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
     [`G':(A->A)group`; `k:K ring`; `r':(A->A)->K^2^2`; mlxd_dn; fst2; r2]
     DEFORMATION_LIFT_MATRIX_ACTION)) THEN
    ANTS_TAC THENL [ACCN_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`G':(A->A)group`; `2`; `k:K ring`; rbv; a1; ql; mlxd_dn; fst2;
      mlxd_g2; rho1] DEFORMATION_LIFT_PUSHFORWARD) THEN
    ANTS_TAC THENL [ACCN_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN p6 ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`G':(A->A)group`; `2`; `k:K ring`; rbv; mlxd_dn; fst2; mlxd_pf; ma2]
       DEFORMATION_CLASS_EQ) THEN
      ANTS_TAC THENL [ACC2_TAC; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC STRICTLY_EQUIVALENT_LIFTS_AGREE THEN MP_TAC pfth THEN
      ANTS_TAC THENL [ACC2_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC sv THEN DISCH_TAC THEN
    MP_TAC(SPEC sv (ASSUME(mlxd_c "rhos"))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN (mk_comb(`ring_matrix (a:B ring):B^2^2->bool`,ras))
    ASSUME_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC gq THEN ACC2_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:B ring`; a1; mlxd_cs; ras] RING_MATRIX_MAP) THEN
    ANTS_TAC THENL [ACC2_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [a1; mlxd_dn; mlxd_g2; m1a] RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ACC2_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`a:B ring`; a1; mlxd_cs; ras] RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ACC2_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(ASSUME(el 1 pb_c)) THEN
    REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER] in
  let pr tm = vsubst [`gp':B->K#K`,`gp:B->K#K`] tm in
  let fterm = mk_abs(`gp:B->K#K`,dcl mlxd_pf) in
  let MEMBER_TAC =
    X_GEN_TAC `gp:B->K#K` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `gp:B->K#K` (ASSUME pkgp)) THEN
    ANTS_TAC THENL [ACCN_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`G':(A->A)group`; `2`; `k:K ring`; rbv; mlxd_dn; mlxd_hd; fst2;
      `chi:(A->A)->C`; `U:num->bool`; `res:(A->A)->A->A`; qv; kers; mlxd_pf]
     ML_TYPE_CLASS_GEN) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && has "fixed_determinant" th &&
        has "pushforward_lift" th)) THEN ACC2_TAC;
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN MATCH_MP_TAC(ASSUME ptL) THEN
      ACCN_TAC;
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && has "lift_kernel" th &&
        has "pushforward_lift" th)) THEN ACC2_TAC] in
  let INJ_TAC =
    MAP_EVERY X_GEN_TAC [`gp:B->K#K`; `gp':B->K#K`] THEN STRIP_TAC THEN
    MP_TAC(SPEC `gp:B->K#K` (ASSUME pkgp)) THEN
    ANTS_TAC THENL [ACCN_TAC; STRIP_TAC] THEN
    MP_TAC(SPEC `gp':B->K#K` (ASSUME pkgp)) THEN
    ANTS_TAC THENL [ACCN_TAC; STRIP_TAC] THEN
    MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
     [`G':(A->A)group`; `k:K ring`; `r':(A->A)->K^2^2`; mlxd_dn; fst2; r2;
      pr r2] DEFORMATION_CLASS_MATRIX_ACTION_TRACE)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      SUBST1_TAC(SYM(ASSUME p6)) THEN SUBST1_TAC(SYM(ASSUME(pr p6))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC] THEN
    MATCH_MP_TAC(ASSUME htr) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC sv THEN DISCH_TAC THEN
      MP_TAC(SPEC sv (ASSUME p7)) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(SPEC sv (ASSUME(pr p7))) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && has "ring_matrix_trace" th &&
        fst(dest_var(fst(dest_forall(concl th)))) = "g")) THEN
      MATCH_MP_TAC(ASSUME(mlxd_c "resin")) THEN FIRST_ASSUM ACCEPT_TAC] in
  prove
   (mlxd_stmt
     (mlxd_bvars @ [`chi:(A->A)->C`; `p:num`; `U:num->bool`; qv])
     (map mlxd_c
       ["char0"; "acf"; "gal"; "gdef"; "tdef"; "rdef"; "prime"; "fac";
        "disc"; "resa"; "noeth"; "adic"; "agree"; "rhos"; "detc"; "resb";
        "kap"; "comp"; "homa"; "homA"; "resin"] @ [chiG; chigR; ptL; htr])
     goal,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MLXD_REV_TAC ["res"; "top'"; "G'"] THEN COMMON_TAC THEN
    SUBGOAL_THEN pkgp ASSUME_TAC THENL [PKG_TAC; ALL_TAC] THEN
    EXISTS_TAC fterm THEN REWRITE_TAC[INJ; IN_ELIM_THM] THEN
    CONJ_TAC THENL [MEMBER_TAC; INJ_TAC]);;

(* ========================================================================= *)
(* THE SETTING OF THE COUNT. Small lemmas for the proof of the count: the    *)
(* primes of N p and their ideals, the primes outside the level, the         *)
(* places, the parity of the residual representation, the p-adic cyclotomic  *)
(* character with values in lb.                                              *)
(* ========================================================================= *)

let MLXD_KERNEL_P = prove
 (`!(lb:C ring) (k:K ring) (pb:C->K) p.
        ring_homomorphism (lb,k) pb /\ ring_char k = p
        ==> ring_ideal lb (ring_kernel (lb,k) pb) /\
            ring_of_num lb p IN ring_kernel (lb,k) pb`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL];
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_OF_NUM_CHAR]]);;

let mlxd_spid (v:string) =
  "ideal_generated (ring_of_integers (subfield_generated (qb:A ring) {})) " ^
  "{ring_of_num qb (" ^ v ^ ":num)}";;

let MLXD_SMIN = prove
 (parse_term
   ("!(qb:A ring) N p (Smin:num->bool) (S1:(A->bool)->bool) " ^
    "(Tp:num->bool). prime p /\\ ~(N = 0) /\\ " ^
    "Smin = {l | prime l /\\ l divides N * p} /\\ " ^
    "S1 = {" ^ mlxd_spid "l" ^ " | l | prime l /\\ l divides N * p} /\\ " ^
    "(!v. v IN Tp ==> prime v /\\ v divides N /\\ ~((v * v) divides N)) " ^
    "==> FINITE Smin /\\ p IN Smin /\\ ~(0 IN Smin) /\\ " ^
    "(!q. q IN Smin ==> prime q /\\ " ^ mlxd_spid "q" ^ " IN S1) /\\ " ^
    "(!P. P IN S1 ==> ?q. q IN Smin /\\ P = " ^ mlxd_spid "q" ^ ") /\\ " ^
    "FINITE S1 /\\ Tp SUBSET Smin /\\ FINITE Tp /\\ " ^
    "(!q. prime q /\\ ~(" ^ mlxd_spid "q" ^ " IN S1) " ^
    "==> ~(q divides N * p))"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {l:num | prime l /\ l divides N * p}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{l:num | l divides N * p}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN
      ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Tp:num->bool) SUBSET {l | prime l /\ l divides N * p}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `v:num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `v:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `v divides N` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC NUMBER_RULE;
    REWRITE_TAC[IN_ELIM_THM; PRIME_0];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{l:num | prime l /\ l divides N * p}` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN X_GEN_TAC `q:num` THEN
    STRIP_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A prime outside N and Q does not divide the level N * (the product of Q); *)
(* a prime whose ideal is outside S1 and the ideals of Q is such, and is not *)
(* p.                                                                        *)
(* ------------------------------------------------------------------------- *)

let MLXD_LEVEL_PRIME = prove
 (`!N (Q:num->bool) l.
        FINITE Q /\ (!q. q IN Q ==> prime q) /\ prime l /\
        ~(l divides N) /\ ~(l IN Q)
        ==> ~(l divides cohcarrier_tw_level N Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cohcarrier_tw_level] THEN
  MP_TAC(SPECL [`l:num`; `N * nproduct Q I`] PRIME_COPRIME_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[COPRIME_RMUL; COPRIME_NPRODUCT_EQ; I_THM] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime t` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]]);;

let MLXD_OUTSIDE = prove
 (parse_term
   ("!(qb:A ring) N p (Q:num->bool) (S1:(A->bool)->bool) l. " ^
    "prime p /\\ " ^
    "S1 = {" ^ mlxd_spid "t" ^ " | t | prime t /\\ t divides N * p} /\\ " ^
    "FINITE Q /\\ (!q. q IN Q ==> prime q) /\\ prime l /\\ " ^
    "~(" ^ mlxd_spid "l" ^ " IN S1 UNION {" ^ mlxd_spid "t" ^
    " | t IN Q}) " ^
    "==> ~(l divides cohcarrier_tw_level N Q) /\\ ~(l = p)"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLXD_LEVEL_PRIME THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[NUMBER_RULE `!l N p:num. l divides N ==> l divides N * p`];
    ASM_MESON_TAC[NUMBER_RULE `!N p:num. p divides N * p`]]);;

(* ------------------------------------------------------------------------- *)
(* The residual representation of a lift with cyclotomic determinant is odd. *)
(* ------------------------------------------------------------------------- *)

let MLXD_RES_ODD = prove
 (`!(qb:A ring) (k:K ring) (a:B ring) (pa:B->K) (rhoA:(A->A)->B^2^2)
    (r':(A->A)->K^2^2) p.
        algebraically_closed_field qb /\ ring_char qb = 0 /\ prime p /\
        residue_map (a,k) pa /\ noetherian_ring a /\
        group_homomorphism
          (galois_group(subfield_generated qb {},qb) I,
           general_linear_group a) rhoA /\
        (!f. f IN group_carrier(galois_group(subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rhoA f) = r' f) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rhoA p
        ==> galois_rep_odd (subfield_generated qb {},qb) I k r'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ML_TYPE_LOCAL) THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `k:K ring`;
    `\t:A->A. ring_matrix_map (pa:B->K) ((rhoA:(A->A)->B^2^2) t)`;
    `r':(A->A)->K^2^2`] GALOIS_REP_ODD_AGREE) THEN
  CONJ_TAC THENL [BETA_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `a:B ring`;
    `k:K ring`; `pa:B->K`; `rhoA:(A->A)->B^2^2`]
   GALOIS_REP_ODD_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `a:B ring`;
    `ring_kernel (a:B ring,k:K ring) pa`; `rhoA:(A->A)->B^2^2`; `p:num`]
   GALOIS_REP_DET_CYCLOTOMIC_IMP_ODD) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Places over all primes that are the given places at the primes of Tp.     *)
(* ------------------------------------------------------------------------- *)

let MLXD_PLACES = prove
 (`!(qb:A ring) (Tp:num->bool) (Vq:num->A->bool) (Mq:num->A->bool).
        algebraically_closed_field qb /\ ring_char qb = 0 /\
        (!v. v IN Tp ==> valuation_lies_over qb (Vq v,Mq v) v)
        ==> ?Vx Mx. (!q. prime q ==> valuation_lies_over qb (Vx q,Mx q) q) /\
                    (!v. v IN Tp ==> Vx v = Vq v /\ Mx v = Mq v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
   (GEN `q:num` (ISPECL [`qb:A ring`; `q:num`] MLXD_PLACE_EXISTS))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V0:num->A->bool`
    (X_CHOOSE_TAC `M0:num->A->bool`)) THEN
  MAP_EVERY EXISTS_TAC
   [`\v:num. if v IN Tp then (Vq:num->A->bool) v else V0 v`;
    `\v:num. if v IN Tp then (Mq:num->A->bool) v else M0 v`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(q:num) IN Tp` THEN ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The p-adic cyclotomic character chi with values in lb (LADIC_CYCLOTOMIC_  *)
(* CHARACTER_COMPLETE_RING of FLT/ml_frame_resdata.ml at the ideal ker       *)
(* pb): it lifts the determinant of the residual representation on G'.       *)
(* ------------------------------------------------------------------------- *)

let MLXD_CHI =
  let b5 = fst(chop_list 5 mlxd_bvars) in
  let det = ISPECL
   (b5 @ [`p:num`; `k:K ring`; `lb:C ring`; `chi:(A->A)->C`; `a:B ring`;
          `kap:C->B`; `pa:B->K`; `rhoA:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`])
   ML_TYPE_DET in
  let chiG = el 7 (conjuncts(lhand(concl det)))
  and chigR = el 8 (conjuncts(lhand(concl det))) in
  let el26 =
   `!gx. gx IN group_carrier (G':(A->A)group)
         ==> module_det (k:K ring) (free_module k {i:num | i < 2})
               (matrix_action k (r':(A->A)->K^2^2) gx) =
             (pb:C->K) ((chi:(A->A)->C) gx)` in
  let inv = `!f. (chi:(A->A)->C) ((res:(A->A)->A->A) f) = chi f` in
  let surj =
   `!gx. gx IN group_carrier (G':(A->A)group)
         ==> ?f. f IN group_carrier
                      (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
                 gx = (res:(A->A)->A->A) f` in
  let hyps = map mlxd_c
   ["char0"; "acf"; "gal"; "gdef"; "tdef"; "rdef"; "prime"; "field"; "chark";
    "fac"; "homa"; "homb"; "homA"; "agree"; "detc"] @
   [parse_term (mlxd_spid "p" ^ " IN (Sp:(A->bool)->bool)");
    `adically_complete (lb:C ring) (ring_kernel (lb,(k:K ring)) (pb:C->K))`] in
  let goal = mk_exists(`chi:(A->A)->C`,list_mk_conj
   [mlxd_c "chic"; mlxd_c "chig"; chiG; chigR; el26; mlxd_c "resin"]) in
  let vars =
   [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
    `top':(A->A)topology`; `res:(A->A)->A->A`; `k:K ring`;
    `r':(A->A)->K^2^2`; `a:B ring`; `pa:B->K`; `rhoA:(A->A)->B^2^2`;
    `lb:C ring`; `pb:C->K`; `p:num`] in
  let has s th = can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = s)) (concl th) in
  let fv = `f:A->A` and gv = `gx:A->A` in
  let SURJ_TAC =
    X_GEN_TAC gv THEN DISCH_TAC THEN MP_TAC(SPEC gv (ASSUME surj)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN fv
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBST1_TAC(SPEC fv (ASSUME inv)) in
  prove
   (mlxd_stmt vars hyps goal,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`lb:C ring`; `k:K ring`; `pb:C->K`; `p:num`]
      MLXD_KERNEL_P) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `Sp:(A->bool)->bool`; `p:num`; `lb:C ring`;
      `ring_kernel ((lb:C ring),(k:K ring)) (pb:C->K)`]
     LADIC_CYCLOTOMIC_CHARACTER_COMPLETE_RING) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `chi:(A->A)->C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `chi:(A->A)->C` THEN
    SUBGOAL_THEN inv ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o check (mlxd_isdef "res")) THEN BETA_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL b5 ML_TYPE_RES) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN (mlxd_c "resin") ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN surj ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && has "IMAGE" th)) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [SURJ_TAC THEN MATCH_MP_TAC(ASSUME(mlxd_c "chic")) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [fv; `e:num`; `c:num`] THEN STRIP_TAC THEN
      SUBST1_TAC(SPEC fv (ASSUME inv)) THEN
      MATCH_MP_TAC(ASSUME(mlxd_c "chig")) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SURJ_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `r':(A->A)->K^2^2`; `res:(A->A)->A->A`]
        MLXD_RES_ETA) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o C AP_THM fv)] THEN
      BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `a:B ring`; `pa:B->K`;
        `rhoA:(A->A)->B^2^2`; `r':(A->A)->K^2^2`; `p:num`]
       MLXD_RES_MODULE_DET) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN(MP_TAC o SPEC fv)] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `lb:C ring`; `pb:C->K`; `chi:(A->A)->C`;
        `p:num`] MLXD_RES_PSI) THEN
      ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The residual representation is a discrete module of G' (GALOIS_REP_       *)
(* UNRAMIFIED_OUTSIDE_DISCRETE_MATRIX_ACTION of FLT/ml_frame_                *)
(* resdata.ml in the setting of the type bridge).                            *)
(* ------------------------------------------------------------------------- *)

let MLXD_DISC = prove
 (mlxd_stmt
   [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
    `top':(A->A)topology`; `res:(A->A)->A->A`; `k:K ring`;
    `r':(A->A)->K^2^2`]
   (map mlxd_c ["char0"; "gal"; "gdef"; "tdef"; "rdef"; "fac"] @
    [`residual_galois_rep (subfield_generated (qb:A ring) {},qb) I
        (k:K ring) (r':(A->A)->K^2^2)`])
   (mlxd_c "disc"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `k:K ring`; `r':(A->A)->K^2^2`]
   GALOIS_REP_UNRAMIFIED_OUTSIDE_DISCRETE_MATRIX_ACTION)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `t:A->A` THEN CONV_TAC SYM_CONV THEN
    MP_TAC(SPEC `t:A->A` (ASSUME(mlxd_c "fac"))) THEN
    FIRST_ASSUM(SUBST1_TAC o check (mlxd_isdef "res")) THEN BETA_TAC THEN
    DISCH_THEN ACCEPT_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two facts on the primes of N p other than p; the scalar of the Frobenius  *)
(* at a prime of Tp lifts to a unit of lb.                                   *)
(* ------------------------------------------------------------------------- *)

let MLXD_SMIN_DIV = prove
 (`!N p w. prime p /\ prime w /\ w divides N * p /\ ~(w = p)
           ==> w divides N /\ ~(p divides w)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`w:num`; `N:num`; `p:num`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
    MP_TAC(SPECL [`p:num`; `w:num`] DIVIDES_PRIME_PRIME) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let MLXD_TP_SCALAR = prove
 (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (r':(A->A)->K^2^2)
    (lb:C ring) (pb:C->K) v vl m (fz:A->A).
        field k /\ residue_map (lb,k) pb /\
        group_homomorphism
          (galois_group(subfield_generated qb {},qb) I,
           general_linear_group k) r' /\
        (!gx. gx IN group_carrier
                      (galois_group(subfield_generated qb {},qb) I)
              ==> r' gx = rb gx) /\
        valuation_lies_over qb (vl,m) v /\
        is_frobenius_at (subfield_generated qb {},qb) I (vl,m) v fz /\
        (!(v0:A->bool) (m0:A->bool) (f:A->A).
           valuation_lies_over qb (v0,m0) v /\
           is_frobenius_at (subfield_generated qb {},qb) I (v0,m0) v f
           ==> ?c. c IN ring_carrier k /\ rb f = ring_matrix_scalar k c)
        ==> ?y. ring_unit lb y /\ r' fz = ring_matrix_scalar k (pb y)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vl:A->bool`; `m:A->bool`; `fz:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(fz:A->A) IN group_carrier
      (galois_group(subfield_generated (qb:A ring) {},qb) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ML_TYPE_DECOMPOSITION_IN_GALOIS THEN
    EXISTS_TAC `m:A->bool` THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r':(A->A)->K^2^2) fz = ring_matrix_scalar k c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `lb:C ring`; `pb:C->K`; `c:K`]
    MLXD_SCALAR_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(r':(A->A)->K^2^2) fz`)) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* TERMS AND TESTS FOR THE PROOF OF THE COUNT: a clause of a statement as a  *)
(* term (the text needs the types of the variables of the frame), a theorem  *)
(* that holds a constant, an equation with a named variable as right side.   *)
(* ========================================================================= *)

let mlxd_ptms (s:string) = snd(chop_list 11 (conjuncts(parse_term
 ("(qb:A ring) = qb /\\ (a:B ring) = a /\\ (k:K ring) = k /\\ " ^
  "(lb:C ring) = lb /\\ (kap:C->B) = kap /\\ (pa:B->K) = pa /\\ " ^
  "(pb:C->K) = pb /\\ (rhoA:(A->A)->B^2^2) = rhoA /\\ " ^
  "(rb:(A->A)->K^2^2) = rb /\\ (Tp:num->bool) = Tp /\\ " ^
  "(Q:num->bool) = Q /\\ " ^ s))));;
let mlxd_ptm (s:string) = hd(mlxd_ptms s);;
let mlxd_has (s:string) (th:thm) =
  can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl th);;
let mlxd_isrev (nm:string) (th:thm) =
  is_eq(concl th) && is_var(rhs(concl th)) &&
  fst(dest_var(rhs(concl th))) = nm;;


the_interface := ml_q_psiselmer_saved_interface;;
type_invention_error := ml_q_psiselmer_saved_tie;;
