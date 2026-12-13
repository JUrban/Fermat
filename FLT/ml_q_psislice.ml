(* ========================================================================= *)
(* Modularity lifting, the primes q = 1 mod p: THE TAME DATA AT THE PRIMES   *)
(* OF Tp AND THE SLICE MAP INTO THE TRACE ALGEBRA OF THE psi-QUOTIENT.       *)
(*                                                                           *)
(*   ML_IAX_TAME          for every prime v of Tp (primes other than p): a   *)
(*                        place (Vq v,Mq v) of qb over v, an element sgv v   *)
(*                        of its inertia group that generates it modulo      *)
(*                        p-th powers, and a Frobenius element frv v, which  *)
(*                        with the inertia group generates a dense subgroup  *)
(*                        of the decomposition group                         *)
(*   MLXC_SLICE_ABSTRACT  the slice map over a complete local Noetherian     *)
(*                        ring a: a lift rhoA of rb to a with cyclotomic     *)
(*                        determinant and the quadratic relation of the      *)
(*                        psi-quotient at the inertia groups of Tp gives a   *)
(*                        homomorphism kap from the ring of slices over Tp   *)
(*                        to a whose image holds the entries of rhoA at      *)
(*                        sgv v, frv v                                       *)
(*   MLXC_SLICE_COND      the same for the trace algebra inside the Hecke    *)
(*                        ring TP of the psi-quotient: ML_IAX_SLICE of       *)
(*                        FLT/ml_q_psislice_top.ml from two facts on TP      *)
(*                        (its constants are a ring homomorphism; the        *)
(*                        diamonds at Tp are the scalars psi)                *)
(*                                                                           *)
(* PART 1 is general: density of Frobenius and inertia in a group with a     *)
(* tame local structure (1.1); powers of matrices of size                    *)
(* 2 congruent to 1, the quadratic relation (m - x)(m - y) = 0 and its       *)
(* trace, powers of a matrix with the characteristic polynomial              *)
(* (X - 1)(X - xi), twists (1.2); rings: p-th roots of unity in              *)
(* characteristic p, residue maps, square roots by Hensel (1.3); the         *)
(* exponent of an automorphism on the roots of unity and a character of      *)
(* the units modulo n composed with it (1.4); the tame relation              *)
(* r(f) r(t) r(f)^-1 = r(t)^q under a representation that is residually      *)
(* trivial on inertia (1.5); the determinant at a Frobenius element (1.6);   *)
(* the exponent of an inertia element (1.7); number theory of the product    *)
(* of a set of primes and of the pair of diamonds at a prime v = 1 mod p     *)
(* (1.8 to 1.10). PART 2 is ML_IAX_TAME. PART 3 is the slice map over a      *)
(* complete local ring. PART 4 is its instance at the trace algebra.         *)
(*                                                                           *)
(* How the slice map is found (Part 3). Let n be the product of Tp and       *)
(* chi = psi o (exponent on the n-th roots of unity), a character of the     *)
(* Galois group with values in the p-th roots of unity of r; xv v is chi at  *)
(* sgv v, and it is not 1 because the inertia group at v maps onto the       *)
(* units modulo v (3.6). The twist rho2 = h(chi^((p+1)/2)) rhoA is a         *)
(* representation with the same reduction rb (3.2). At an inertia element    *)
(* its matrix is 1 modulo the maximal ideal, with trace 1 + h(chi) and       *)
(* determinant h(chi) (quadratic relation and determinant 1), so its p-th    *)
(* power is 1 (3.3); at frv v its matrix is a scalar h(alv) modulo the       *)
(* maximal ideal with determinant h(alv^2), alv a square root of chi(frv v)  *)
(* v in r (3.4); the two commute by the tame relation, since v = 1 mod p     *)
(* (3.5). These are the hypotheses of the universal property of the ring of  *)
(* slices (SCALAR_SLICES_UNIVERSAL of FLT/slicedomain.ml), which gives       *)
(* kap; the slices ring is complete local with residue field k because kap   *)
(* maps it to a local ring (3.7). Part 4: in TP the two scalars of the       *)
(* quadratic relation are the diamonds at the pair of classes of 1.10,       *)
(* which are psi(u)^((p-1)/2) and psi(u)^((p+1)/2).                          *)
(*                                                                           *)
(* NEEDS: FLT/iaavoid.ml (ia2_ca_hyp, ia_tw_theta, the ring of slices        *)
(* and its universal property, the Hecke rings of the Taylor-Wiles levels,   *)
(* the representations of FLT/galrep.ml); FLT/tamepowers.ml                  *)
(* (QBAR_INERTIA_TAME_GENERATOR_POW_SUBRING,                                 *)
(* QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ_SUBRING); FLT/dsgalimage.ml            *)
(* (QBAR_VALUATION_LIES_OVER_FROBENIUS_EXISTS); FLT/ml_aut_defs.ml           *)
(* (ml_non_eisenstein, in the setting of ML_IAX_SLICE). The numeral          *)
(* priorities are pinned before every needs line after the first, in the     *)
(* order under which a load of that file alone reads the files that it       *)
(* adds here (real, num, int from the top before FLT/tamepowers.ml           *)
(* and FLT/ml_aut_defs.ml; num, real, int before                             *)
(* FLT/dsgalimage.ml; complex last), and for the text of this file           *)
(* (num, real, int); the interface of the caller is put back at the end.     *)
(* ========================================================================= *)

let ml_q_psislice_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/iaavoid.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/tamepowers.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/dsgalimage.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_defs.ml";;
needs "FLT/qbarunram_reps.ml";;
type_invention_error := true;;

let ml_q_psislice_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Tools of this file: a test on the constants of an assumption.             *)
(* ------------------------------------------------------------------------- *)

let mlxc_has (c:string) (th:thm) =
  can (find_term (fun t -> is_const t && fst(dest_const t) = c)) (concl th);;

(* RING_TAC after dropping the equations among the assumptions that do not   *)
(* satisfy keep (equations of other rings or of other types make RING_RULE   *)
(* fail).                                                                    *)

let MLXC_RING_KEEP_TAC (keep:term->bool) =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && not(keep(concl th))))) THEN
  RING_TAC;;

(* The instance at the terms tms of the assumption labelled lab, of the form *)
(* !x. P x ==> Q x: P is proved from the assumptions by tac and Q is handed  *)
(* to ttac. (An instance of an assumption that is put in front of the goal   *)
(* and then rewritten with the assumptions is rewritten to T by the          *)
(* assumption itself.)                                                       *)

let MLXC_INST_GEN_THEN (tac:tactic) (lab:string) (tms:term list)
                       (ttac:thm_tactic) : tactic =
  fun (asl,w) ->
    let ith = SPECL tms (assoc lab asl) in
    let ath = TAC_PROOF((asl,lhand(concl ith)),tac) in
    ttac (MP ith ath) (asl,w);;

let MLXC_INST_THEN = MLXC_INST_GEN_THEN (ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The textual macros of the statements: the texts of the terms of the       *)
(* setting and of the hypotheses on the Hecke ring of the psi-quotient,      *)
(* written once and used in the statements below; the prefix mlxcr_ marks    *)
(* the macros of the setting of a Taylor-Wiles level.                        *)
(* ------------------------------------------------------------------------- *)

let mlxcr_x = "((int^2^2->R)#((num+int->num)->R)->bool)";;
let mlxcr_e = "(" ^ mlxcr_x ^ "->" ^ mlxcr_x ^ ")";;
let mlxcr_q0 = "(subfield_generated (qb:A ring) {},qb)";;
let mlxcr_gq = "(galois_group (subfield_generated (qb:A ring) {},qb) I)";;
let mlxcr_lv = "(cohcarrier_tw_level N Q)";;
let mlxcr_un = "(group_carrier(unit_group(integer_mod_ring " ^ mlxcr_lv ^
               ")))";;
let mlxcr_tp gn = if gn then "(Tp:num->bool)" else "{}";;
let mlxcr_vq gn = if gn then "(Tp UNION Q)" else "Q";;
let mlxcr_hq gn = "(cohcarrier_tw_units p " ^ mlxcr_lv ^ " " ^ mlxcr_vq gn ^
                  ")";;
let mlxcr_th = "(ia_tw_theta (thetabar:num+int->K) Q (al:num->K))";;
let mlxcr_ml gn = "(cohcarrier_tw_ml (r:R ring) p N " ^ mlxcr_tp gn ^
  " Q sp (k:K ring) (alg:R->K) " ^ mlxcr_th ^ ")";;
let mlxcr_tt gn = "(cohcarrier_tw_hecke_ring (r:R ring) p N " ^ mlxcr_tp gn ^
  " Q sp (k:K ring) (alg:R->K) " ^ mlxcr_th ^ ")";;
let mlxcr_fr = "(cohcarrier_ml_at_frac (r:R ring) " ^ mlxcr_lv ^
               " sp (k:K ring) (alg:R->K) " ^ mlxcr_th ^ ")";;
let mlxcr_hop gn t =
  "(RESTRICTION (group_carrier(FST " ^ mlxcr_ml gn ^ ")) (SND " ^
  mlxcr_ml gn ^ " (" ^ mlxcr_fr ^ " (poly_var r (" ^ t ^ ")))))";;
let mlxcr_m3 x y z =
  "(ring_mul (integer_mod_ring " ^ mlxcr_lv ^ ") (ring_mul (integer_mod_ring "
  ^ mlxcr_lv ^ ") (" ^ x ^ ") (" ^ y ^ ")) (" ^ z ^ "))";;
let mlxcr_m2 x y =
  "(ring_mul (integer_mod_ring " ^ mlxcr_lv ^ ") (" ^ x ^ ") (" ^ y ^ "))";;
let mlxcr_cl u = "(&" ^ u ^ " rem &" ^ mlxcr_lv ^ ")";;
let mlxcr_setting gn =
  "prime p /\\ ~(p = 2) /\\ field (k:K ring) /\\ FINITE(ring_carrier k) /\\ " ^
  "ring_char k = p /\\ ring_homomorphism ((r:R ring),k) (alg:R->K) /\\ " ^
  "IMAGE alg (ring_carrier r) = ring_carrier k /\\ " ^
  "ia2_ca_hyp r /\\ DVR r /\\ ring_char r = 0 /\\ " ^
  "~ring_unit r (ring_of_num r p) /\\ " ^
  "(!t. (thetabar:num+int->K) t IN ring_carrier k) /\\ " ^
  "(!d. thetabar (INR d) = ring_1 k) /\\ " ^
  "qbar_setting (qb:A ring) /\\ FINITE (Sg:(A->bool)->bool) /\\ " ^
  "FINITE (sp:num->bool) /\\ " ^
  "residual_galois_rep " ^ mlxcr_q0 ^ " I k (rb:(A->A)->K^2^2) /\\ " ^
  "galois_rep_absolutely_irreducible " ^ mlxcr_q0 ^ " I k rb /\\ " ^
  "(!s. s IN group_carrier " ^ mlxcr_gq ^ " " ^
  "==> ?x y. x IN ring_carrier k /\\ y IN ring_carrier k /\\ " ^
  "ring_matrix_trace k (rb s) = ring_add k x y /\\ " ^
  "ring_matrix_det k (rb s) = ring_mul k x y) /\\ " ^
  "(!u. u subgroup_of " ^ mlxcr_gq ^ " /\\ " ^
  "{left_coset " ^ mlxcr_gq ^ " s u | s | s IN group_carrier " ^ mlxcr_gq ^
  "} HAS_SIZE 2 " ^
  "==> absolutely_irreducible_group_module k (subgroup_generated " ^
  mlxcr_gq ^ " u) (free_module k {i | i < dimindex(:2)}) " ^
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
let mlxcr_binders gn =
  "(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N " ^
  (if gn then "(Tp:num->bool) " else "") ^
  "(Q:num->bool) (sp:num->bool) (k:K ring) (alg:R->K) " ^
  "(thetabar:num+int->K) n (al:num->K)";;
let mlxcr_inertia_core qs =
  "q IN " ^ qs ^ " /\\ valuation_lies_over qb (v,m) q /\\ " ^
  "sg IN group_carrier(inertia_group " ^ mlxcr_q0 ^
  " I (subring_generated qb v) m) /\\ " ^
  "(u == 1) (mod (" ^ mlxcr_lv ^ " DIV q)) /\\ " ^
  "(!z. z IN ring_carrier qb /\\ ring_pow qb z q = ring_1 qb " ^
  "==> sg z = ring_pow qb z u)";;
let mlxcr_inertia_side gn qs =
  mlxcr_inertia_core qs ^ " /\\ d IN " ^ mlxcr_un ^ " /\\ " ^
  mlxcr_m3 "d" "d" (mlxcr_cl "u") ^ " IN " ^ mlxcr_hq gn;;
let mlxcr_minus rg m s =
  "(ring_matrix_add " ^ rg ^ " (" ^ m ^ ") (ring_matrix_scalar " ^ rg ^
  " (ring_neg " ^ rg ^ " " ^ s ^ ")))";;
let mlxcr_zero rg = "ring_matrix_scalar " ^ rg ^ " (ring_0 " ^ rg ^ ")";;
let mlxcr_rel1 gn rg w rho =
  "(!q v m sg u d. " ^ mlxcr_inertia_side gn (mlxcr_vq gn) ^
  " ==> ring_matrix_mul " ^ rg ^ " " ^
  mlxcr_minus rg (rho ^ " sg") (w (mlxcr_hop gn "INR d")) ^ " " ^
  mlxcr_minus rg (rho ^ " sg")
    (w (mlxcr_hop gn ("INR " ^ mlxcr_m2 "d" (mlxcr_cl "u")))) ^
  " = " ^ mlxcr_zero rg ^ ")";;
let mlxcr_unip gn rg rho =
  "(!q. prime q /\\ q divides N /\\ ~(q EXP 2 divides N) /\\ ~(q = p)" ^
  (if gn then " /\\ ~(q IN Tp)" else "") ^
  " ==> galois_rep_unipotent_on_inertia_at " ^ mlxcr_q0 ^ " I " ^ rg ^ " " ^
  rho ^ " q)";;
let mlxcr_allgens = "cohcarrier_gens " ^ mlxcr_lv ^ " sp";;
let mlxcr_unram rg rho = "(!l. prime l /\\ ~(l divides " ^ mlxcr_lv ^
  ") /\\ ~(l = p) ==> galois_rep_unramified_at " ^ mlxcr_q0 ^
  " I (general_linear_group " ^ rg ^ ") " ^ rho ^ " l)";;

let mlxc_q0 = mlxcr_q0 and mlxc_gq = mlxcr_gq and mlxc_lv = mlxcr_lv;;
let mlxc_a3 =
  "(!v. v IN Tp ==> (v == 1) (mod p) /\\ galois_rep_unramified_at " ^
  mlxc_q0 ^ " I (general_linear_group k) rb v /\\ " ^
  "(!(vq:A->bool) (m:A->bool) (f:A->A). valuation_lies_over qb (vq,m) v /\\ " ^
  "is_frobenius_at " ^ mlxc_q0 ^ " I (vq,m) v f " ^
  "==> ?c. c IN ring_carrier k /\\ rb f = ring_matrix_scalar k c)) /\\ " ^
  "(!w. prime w /\\ w divides N /\\ ~(w = p) /\\ ~(w IN Tp) " ^
  "==> ~(w EXP 2 divides N) /\\ ~galois_rep_unramified_at " ^ mlxc_q0 ^
  " I (general_linear_group k) rb w)";;
let mlxc_xq = "(" ^ mlxcr_x ^ "->bool)";;
let mlxc_eq = "(" ^ mlxc_xq ^ "->" ^ mlxc_xq ^ ")";;
let mlxc_dt = "(cohcarrier_tw_diamonds_at " ^ mlxc_lv ^ " Tp)";;
let mlxc_mp = "(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q sp " ^
  "(k:K ring) (alg:R->K) " ^ mlxcr_th ^ " " ^ mlxc_dt ^ " (psi:int->R))";;
let mlxc_tp = "(cohcarrier_tw_char_hecke_ring (r:R ring) p N Tp Q sp " ^
  "(k:K ring) (alg:R->K) " ^ mlxcr_th ^ " " ^ mlxc_dt ^ " (psi:int->R))";;
let mlxc_aq = "(cohcarrier_ml_at_ring (r:R ring) " ^ mlxc_lv ^
  " sp (k:K ring) (alg:R->K) " ^ mlxcr_th ^ ")";;
let mlxc_pop pp = "(RESTRICTION (group_carrier(FST " ^ mlxc_mp ^ ")) (SND " ^
  mlxc_mp ^ " (" ^ pp ^ ")))";;
let mlxc_hopp pp = "(RESTRICTION (group_carrier(FST " ^ mlxcr_ml true ^
  ")) (SND " ^ mlxcr_ml true ^ " (" ^ pp ^ ")))";;
let mlxc_pho t = mlxc_pop (mlxcr_fr ^ " (poly_var r (" ^ t ^ "))");;
let mlxc_pco c = mlxc_pop (mlxcr_fr ^ " (poly_const r (" ^ c ^ "))");;
let mlxc_npt = "&(nproduct Tp I)";;
let mlxc_psiconds =
  "(!d. (psi:int->R) d IN ring_carrier r) /\\ " ^
  "(!d d'. (d == d') (mod " ^ mlxc_npt ^ ") ==> psi d = psi d') /\\ " ^
  "(!d d'. coprime(d," ^ mlxc_npt ^ ") /\\ coprime(d'," ^ mlxc_npt ^ ") " ^
  "==> psi (d * d') = ring_mul r (psi d) (psi d')) /\\ " ^
  "psi (&1) = ring_1 r /\\ " ^
  "(!d. coprime(d," ^ mlxc_npt ^ ") ==> ring_pow r (psi d) p = ring_1 r)";;
let mlxc_psint =
  "(!v. v IN Tp ==> ?d. coprime(d," ^ mlxc_npt ^ ") /\\ " ^
  "(d == &1) (mod &(nproduct Tp I DIV v)) /\\ ~((psi:int->R) d = ring_1 r))";;
let mlxc_pp_hyps =
  "residue_map (" ^ mlxc_tp ^ ",k) (pP:" ^ mlxc_eq ^ "->K) /\\ " ^
  "(!c. c IN ring_carrier r ==> pP " ^ mlxc_pco "c" ^ " = alg c) /\\ " ^
  "(!t. t IN " ^ mlxcr_allgens ^ " ==> pP " ^ mlxc_pho "t" ^ " = " ^
  mlxcr_th ^ " t) /\\ " ^
  "adically_complete " ^ mlxc_tp ^ " (ring_kernel (" ^ mlxc_tp ^ ",k) pP)";;
let mlxc_pr_hyps =
  "ring_homomorphism (" ^ mlxcr_tt true ^ "," ^ mlxc_tp ^ ") (pr:" ^
  mlxcr_e ^ "->" ^ mlxc_eq ^ ") /\\ " ^
  "(!P. P IN ring_carrier " ^ mlxc_aq ^ " ==> pr " ^ mlxc_hopp "P" ^ " = " ^
  mlxc_pop "P" ^ ")";;
let mlxc_iv = "(group_carrier(inertia_group " ^ mlxc_q0 ^
  " I (subring_generated qb ((Vq:num->A->bool) v)) ((Mq:num->A->bool) v)))";;
let mlxc_dv = "(decomposition_group " ^ mlxc_q0 ^
  " I ((Mq:num->A->bool) v INTER ring_carrier(ring_of_integers qb)))";;
let mlxc_tame =
  "(!v. v IN Tp ==> valuation_lies_over qb ((Vq:num->A->bool) v,Mq v) v /\\ " ^
  "(sgv:num->A->A) v IN " ^ mlxc_iv ^ " /\\ " ^
  "is_frobenius_at " ^ mlxc_q0 ^ " I (Vq v,Mq v) v ((frv:num->A->A) v) /\\ " ^
  "(!t. t IN " ^ mlxc_iv ^ " ==> ?(j:num) x w. x IN " ^ mlxc_iv ^
  " /\\ w IN " ^
  mlxc_iv ^ " /\\ t = group_mul " ^ mlxc_gq ^ " (group_mul " ^ mlxc_gq ^
  " (group_pow " ^ mlxc_gq ^ " (sgv v) j) (group_pow " ^ mlxc_gq ^
  " x p)) (group_pow " ^ mlxc_gq ^ " w p)) /\\ " ^
  "group_carrier " ^ mlxc_dv ^ " SUBSET " ^
  "(subtopology (krull_topology " ^ mlxc_q0 ^ " I) (group_carrier " ^ mlxc_dv ^
  ")) closure_of group_carrier(subgroup_generated " ^ mlxc_dv ^
  " (frv v INSERT " ^ mlxc_iv ^ ")))";;
let mlxc_acts s m w = "(!z. z IN ring_carrier qb /\\ ring_pow qb z (" ^ m ^
  ") = ring_1 qb ==> " ^ s ^ " z = ring_pow qb z " ^ w ^ ")";;
let mlxc_tbinders = "(Vq:num->A->bool) (Mq:num->A->bool) (sgv:num->A->A) " ^
  "(frv:num->A->A)";;
let mlxc_s0 = "{(v:num,i:num) | v,i | v IN (Tp:num->bool) /\\ i IN 1..6}";;
let mlxc_xvc = "(!v. v IN Tp ==> (xv:num->R) v IN ring_carrier r /\\ " ^
  "~(xv v = ring_1 r) /\\ ring_pow r (xv v) p = ring_1 r)";;
let mlxc_ar =
  "(subring_generated " ^ mlxc_tp ^ " (Asb:" ^ mlxc_eq ^ "->bool))";;
let mlxc_ker rg pm = "(ring_kernel (" ^ rg ^ ",k) " ^ pm ^ ")";;
let mlxc_wpr (s:string) = "(pr " ^ s ^ ")";;
let mlxc_rep_clauses rg pm =
  "galois_rep_adic " ^ mlxc_q0 ^ " I " ^ rg ^ " " ^ mlxc_ker rg pm ^
  " rhoA /\\ (!s. s IN group_carrier " ^ mlxc_gq ^
  " ==> ring_matrix_map " ^ pm ^ " (rhoA s) = rb s) /\\ " ^
  mlxcr_unram rg "rhoA" ^ " /\\ " ^
  "galois_rep_det_cyclotomic " ^ mlxc_q0 ^ " I " ^ rg ^ " " ^
  mlxc_ker rg pm ^ " rhoA p /\\ " ^ mlxcr_unip true rg "rhoA";;
let mlxc_as_hyps =
  "(Asb:" ^ mlxc_eq ^ "->bool) subring_of " ^ mlxc_tp ^ " /\\ " ^
  "(!c. c IN ring_carrier r ==> " ^ mlxc_pco "c" ^ " IN Asb) /\\ " ^
  "noetherian_ring " ^ mlxc_ar ^ " /\\ residue_map (" ^ mlxc_ar ^
  ",k) pP /\\ adically_complete " ^ mlxc_ar ^ " " ^ mlxc_ker mlxc_ar "pP";;
let mlxc_asb = "(Asb:" ^ mlxc_eq ^ "->bool) (rhoA:(A->A)->" ^ mlxc_eq ^
  "^2^2)";;
let mlxc_disc rg m = "(ring_sub " ^ rg ^ " (ring_pow " ^ rg ^
  " (ring_matrix_trace " ^ rg ^ " (" ^ m ^ ")) 2) (ring_mul " ^ rg ^
  " (ring_of_num " ^ rg ^ " 4) (ring_matrix_det " ^ rg ^ " (" ^ m ^ "))))";;
let mlxc_entries f lbs = "(!v i j. v IN Tp /\\ 1 <= i /\\ i <= 2 /\\ 1 <= j " ^
  "/\\ j <= 2 ==> (rhoA ((sgv:num->A->A) v))$i$j IN IMAGE " ^ f ^
  " (ring_carrier " ^ lbs ^ ") /\\ (rhoA ((frv:num->A->A) v))$i$j IN IMAGE " ^
  f ^ " (ring_carrier " ^ lbs ^ "))";;
let mlxc_c0 = "(((num#num->num)->R)->bool)";;

(* The texts of the slices ring over Tp without free variables, of its       *)
(* constants and of its discriminants (scalar_slices_ring at the set of      *)
(* variables S0 = Tp x {1..6}; the classes of the constant series and of     *)
(* the series 4 (X4 X4 + X5 X6) at v); the quadratic relation of a matrix    *)
(* of size 2 and two scalars in the four entries (the right side of          *)
(* MLXC_MAT2_QUADRATIC_ENTRIES below), and its discriminant in the entries.  *)

let mlxc_bloc = "(scalar_slices_ring (r:R ring) " ^ mlxc_s0 ^
  " Tp (xv:num->R) (\\v i. v,i))";;
let mlxc_jrel = "(ideal_generated (powser_ring (r:R ring) " ^ mlxc_s0 ^
  ") (UNIONS {slice_relations r ((xv:num->R) a) (\\i. a,i) | a IN Tp}))";;
let mlxc_qco t = "(ring_coset (powser_ring (r:R ring) " ^ mlxc_s0 ^ ") " ^
  mlxc_jrel ^ " (" ^ t ^ "))";;
let mlxc_iot c = mlxc_qco ("poly_const r (" ^ c ^ ")");;
let mlxc_dcf v = mlxc_qco
 ("poly_mul r (poly_const r (ring_of_num r 4)) (poly_add r (poly_mul r " ^
  "(poly_var r (" ^ v ^ ",4)) (poly_var r (" ^ v ^ ",4))) (poly_mul r " ^
  "(poly_var r (" ^ v ^ ",5)) (poly_var r (" ^ v ^ ",6))))");;
let mlxc_quad rg m x y =
  let en i j = "((" ^ m ^ ")$" ^ i ^ "$" ^ j ^ ")" in
  let sub u w = "(ring_sub " ^ rg ^ " " ^ u ^ " " ^ w ^ ")" in
  let mul u w = "(ring_mul " ^ rg ^ " " ^ u ^ " " ^ w ^ ")" in
  let add u w = "(ring_add " ^ rg ^ " " ^ u ^ " " ^ w ^ ")" in
  let zr = " = ring_0 " ^ rg in
  "(" ^ add (mul (sub (en "1" "1") x) (sub (en "1" "1") y))
            (mul (en "1" "2") (en "2" "1")) ^ zr ^ " /\\ " ^
  add (mul (sub (en "1" "1") x) (en "1" "2"))
      (mul (en "1" "2") (sub (en "2" "2") y)) ^ zr ^ " /\\ " ^
  add (mul (en "2" "1") (sub (en "1" "1") y))
      (mul (sub (en "2" "2") x) (en "2" "1")) ^ zr ^ " /\\ " ^
  add (mul (en "2" "1") (en "1" "2"))
      (mul (sub (en "2" "2") x) (sub (en "2" "2") y)) ^ zr ^ ")";;
let mlxc_disc2 rg m =
  let en i j = "((" ^ m ^ ")$" ^ i ^ "$" ^ j ^ ")" in
  "(ring_sub " ^ rg ^ " (ring_pow " ^ rg ^ " (ring_add " ^ rg ^ " " ^
  en "1" "1" ^ " " ^ en "2" "2" ^ ") 2) (ring_mul " ^ rg ^ " (ring_of_num " ^
  rg ^ " 4) (ring_sub " ^ rg ^ " (ring_mul " ^ rg ^ " " ^ en "1" "1" ^ " " ^
  en "2" "2" ^ ") (ring_mul " ^ rg ^ " " ^ en "1" "2" ^ " " ^ en "2" "1" ^
  "))))";;
let mlxc_a3a =
  "(!v. v IN Tp ==> (v == 1) (mod p) /\\ galois_rep_unramified_at " ^
  mlxc_q0 ^ " I (general_linear_group k) rb v /\\ " ^
  "(!(vq:A->bool) (m:A->bool) (f:A->A). valuation_lies_over qb (vq,m) v /\\ " ^
  "is_frobenius_at " ^ mlxc_q0 ^ " I (vq,m) v f " ^
  "==> ?c. c IN ring_carrier k /\\ rb f = ring_matrix_scalar k c))";;
let mlxc_pv ma mb av =
  let ker = " IN ring_kernel ((a:E ring),(k:K ring)) (pP:E->K) /\\ " in
  let hav = "((h:R->E) " ^ av ^ ")" in
  "(xv:num->R) v IN ring_carrier r /\\ ring_unit r " ^ av ^ " /\\ " ^
  "ring_matrix a " ^ ma ^ " /\\ ring_matrix a " ^ mb ^ " /\\ " ^
  "ring_sub a (" ^ ma ^ "$1$1) (ring_1 a)" ^ ker ^
  ma ^ "$1$2" ^ ker ^ ma ^ "$2$1" ^ ker ^
  "ring_sub a (" ^ ma ^ "$2$2) (ring_1 a)" ^ ker ^
  "ring_sub a (" ^ mb ^ "$1$1) " ^ hav ^ ker ^
  mb ^ "$1$2" ^ ker ^ mb ^ "$2$1" ^ ker ^
  "ring_sub a (" ^ mb ^ "$2$2) " ^ hav ^ ker ^
  "ring_add a (" ^ ma ^ "$1$1) (" ^ ma ^ "$2$2) = " ^
  "ring_add a (ring_1 a) ((h:R->E) (xv v)) /\\ " ^
  "ring_sub a (ring_mul a (" ^ ma ^ "$1$1) (" ^ ma ^ "$2$2)) " ^
  "(ring_mul a (" ^ ma ^ "$1$2) (" ^ ma ^ "$2$1)) = h (xv v) /\\ " ^
  "ring_sub a (ring_mul a (" ^ mb ^ "$1$1) (" ^ mb ^ "$2$2)) " ^
  "(ring_mul a (" ^ mb ^ "$1$2) (" ^ mb ^ "$2$1)) = " ^
  "(h:R->E) (ring_pow r " ^ av ^ " 2) /\\ " ^
  "ring_matrix_mul a " ^ ma ^ " " ^ mb ^ " = ring_matrix_mul a " ^ mb ^
  " " ^ ma;;
(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 1.1 Frobenius and inertia generate the decomposition group topologically. *)
(* In a profinite group with tame_local_structure (tamecohomology.ml), the   *)
(* subgroup generated by frob and Iq is dense: for an open normal subgroup   *)
(* U with U x inside a given neighbourhood of x, the first clause of the     *)
(* structure writes x = frob^n w with w in <Iq u U>, inside U <frob,Iq>.     *)
(* ------------------------------------------------------------------------- *)

let MLXC_TAME_LOCAL_STRUCTURE_DENSE = prove
 (`!(G:E group) top (Iq:E->bool) frob q.
        profinite_group G top /\ tame_local_structure (G,top) Iq frob q
        ==> group_carrier G SUBSET
            top closure_of
            group_carrier(subgroup_generated G (frob INSERT Iq))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier(G:E group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[profinite_group; topological_group]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [tame_local_structure]) THEN
  REWRITE_TAC[SUBSET; IN_CLOSURE_OF] THEN X_GEN_TAC `x:E` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:E->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:E group`; `top:E topology`; `w:E->bool`; `x:E`]
    PROFINITE_GROUP_COSET_NEIGHBOURHOOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:E->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `U:E->bool` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:E` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  ABBREV_TAC
   `H = group_carrier(subgroup_generated G ((frob:E) INSERT Iq))` THEN
  SUBGOAL_THEN `(H:E->bool) subgroup_of G /\ (U:E->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    ASM_MESON_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_setmul G (U:E->bool) H subgroup_of G` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL_NORMAL_SUBGROUP_LEFT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(frob:E) IN H /\ (!i. i IN Iq ==> i IN H)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN CONJ_TAC THENL
     [ALL_TAC; X_GEN_TAC `i:E` THEN DISCH_TAC] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:E. y IN H ==> y IN group_carrier G) /\
    (!y:E. y IN U ==> y IN group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:E. y IN H ==> y IN group_setmul G U H) /\
    (!y:E. y IN U ==> y IN group_setmul G U H)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hin") (LABEL_TAC "uin")) THENL
   [REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN CONJ_TAC THEN
    X_GEN_TAC `y:E` THEN DISCH_TAC THENL
     [MAP_EVERY EXISTS_TAC [`group_id G:E`; `y:E`];
      MAP_EVERY EXISTS_TAC [`y:E`; `group_id G:E`]] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G (Iq UNION U)) SUBSET
    group_setmul G (U:E->bool) H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:E` THEN DISCH_TAC THEN USE_THEN "hin" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      USE_THEN "uin" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:E) IN group_setmul G (U:E->bool) H` MP_TAC THENL
   [SUBGOAL_THEN
     `x:E = group_mul G (group_pow G frob n)
              (group_mul G (group_inv G (group_pow G frob n)) x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "hin" MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
        check (mlxc_has "UNION")) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:E` (X_CHOOSE_THEN `z:E` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(y:E) IN group_carrier G /\ (z:E) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `z:E` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
    check (mlxc_has "right_coset")) THEN
  REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
  EXISTS_TAC `group_inv G y:E` THEN ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

(* At a place (v,m) over p of a field k of characteristic 0 that is Galois   *)
(* over its prime field (an algebraic closure of Q in the applications): a   *)
(* Frobenius element f and the inertia group generate a dense subgroup of    *)
(* the decomposition group, in its Krull subtopology. From                   *)
(* QBAR_TAME_LOCAL_STRUCTURE (tame_local_structure_qbar.ml), which holds for *)
(* every Frobenius element.                                                  *)

let MLXC_QBAR_FROBENIUS_INERTIA_DENSE = prove
 (`!(k:A ring) p v m f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p f
        ==> group_carrier
             (decomposition_group (subfield_generated k {},k) I
                (m INTER ring_carrier(ring_of_integers k))) SUBSET
            (subtopology (krull_topology (subfield_generated k {},k) I)
               (group_carrier
                 (decomposition_group (subfield_generated k {},k) I
                    (m INTER ring_carrier(ring_of_integers k)))))
            closure_of
            group_carrier
             (subgroup_generated
               (decomposition_group (subfield_generated k {},k) I
                  (m INTER ring_carrier(ring_of_integers k)))
               (f INSERT
                group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k v) m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    QBAR_TAME_LOCAL_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN STRIP_TAC THEN
  MATCH_MP_TAC MLXC_TAME_LOCAL_STRUCTURE_DENSE THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 1.2 Matrices of size 2 congruent to 1: powers. If the products of two     *)
(* elements of an ideal J1 and the n-fold multiples of its elements lie in   *)
(* an ideal Kd, the n-th power of a matrix that is 1 modulo J1 is 1 modulo   *)
(* Kd; so the p^N-th power of a matrix that is 1 modulo J is 1 modulo        *)
(* J^(N+1) when p lies in J. These are the statements and the proofs of two  *)
(* local lemmas of FLT/galrepinertia.ml (inside the proof of                 *)
(* GALOIS_REP_ADIC_WILD_INERTIA_TRIVIAL_OF_RESIDUAL_UNIPOTENT), which cannot *)
(* be cited from there.                                                      *)
(* ------------------------------------------------------------------------- *)

let rec MLXC_IDEAL_TAC g =
  FIRST [ASM_SIMP_TAC[] THEN NO_TAC;
         MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
         REPEAT CONJ_TAC THEN MLXC_IDEAL_TAC;
         MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
         ASM_SIMP_TAC[RING_OF_NUM; RING_SUB; RING_ADD; RING_MUL; RING_1] THEN
         MLXC_IDEAL_TAC] g;;

let MLXC_DECOMP_TAC y cs =
  MATCH_MP_TAC(SET_RULE `!Kd x:A. (?y. x = y /\ y IN Kd) ==> x IN Kd`) THEN
  EXISTS_TAC y THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC cs THEN CONV_TAC RING_RULE; MLXC_IDEAL_TAC];;

let MLXC_MAT2_POW_CONGRUENT_1_SQUARE = prove
 (`!r J1 Kd (a:A) b c d n.
        ring_ideal r J1 /\ ring_ideal r Kd /\
        (!y z. y IN J1 /\ z IN J1 ==> ring_mul r y z IN Kd) /\
        (!y. y IN J1 ==> ring_mul r (ring_of_num r n) y IN Kd) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_sub r a (ring_1 r) IN J1 /\ b IN J1 /\ c IN J1 /\
        ring_sub r d (ring_1 r) IN J1
        ==> ?a' b' c' d'.
              a' IN ring_carrier r /\ b' IN ring_carrier r /\
              c' IN ring_carrier r /\ d' IN ring_carrier r /\
              group_pow (general_linear_group r) (ring_mat2 a b c d) n =
              ring_mat2 a' b' c' d' /\
              ring_sub r a' (ring_1 r) IN Kd /\ b' IN Kd /\ c' IN Kd /\
              ring_sub r d' (ring_1 r) IN Kd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ?a' b' c' d'.
      a' IN ring_carrier r /\ b' IN ring_carrier r /\
      c' IN ring_carrier r /\ d' IN ring_carrier r /\
      group_pow (general_linear_group r) (ring_mat2 a b c d) m =
      ring_mat2 a' b' c' d' /\
      ring_sub r a' (ring_add r (ring_1 r)
        (ring_mul r (ring_of_num r m) (ring_sub r a (ring_1 r)))) IN Kd /\
      ring_sub r b' (ring_mul r (ring_of_num r m) b) IN Kd /\
      ring_sub r c' (ring_mul r (ring_of_num r m) c) IN Kd /\
      ring_sub r d' (ring_add r (ring_1 r)
        (ring_mul r (ring_of_num r m) (ring_sub r d (ring_1 r)))) IN
            (Kd:A->bool)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_1 r:A`; `ring_0 r:A`; `ring_0 r:A`; `ring_1 r:A`] THEN
      REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                  RING_1; RING_0; RING_OF_NUM_0] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_SUB_REFL; RING_1;
                   RING_0; RING_SUB; IN_RING_IDEAL_0];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A`
      (X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `d1:A` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `ring_of_num r m IN ring_carrier (r:A ring)` ASSUME_TAC
    THENL [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add r (ring_mul r a a1) (ring_mul r b c1):A`;
      `ring_add r (ring_mul r a b1) (ring_mul r b d1):A`;
      `ring_add r (ring_mul r c a1) (ring_mul r d c1):A`;
      `ring_add r (ring_mul r c b1) (ring_mul r d d1):A`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    REWRITE_TAC[ADD1; RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
    REPEAT CONJ_TAC THENL
     [MLXC_DECOMP_TAC
        `ring_add r (ring_add r (ring_mul r (a) (ring_sub r (a1) (ring_add r
            (ring_1 r) (ring_mul r (ring_of_num r m) (ring_sub r a (ring_1
                r)))))) (ring_mul r (b) (ring_sub r (c1) (ring_mul r
                    (ring_of_num r m) (c))))) (ring_mul r (ring_of_num r m)
                        (ring_add r (ring_mul r (ring_sub r a (ring_1 r))
                            (ring_sub r a (ring_1 r))) (ring_mul r (b)
                                (c)))):A`
       [`(a:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
       `(c:A) IN ring_carrier r`; `(d:A) IN ring_carrier r`;
       `(a1:A) IN ring_carrier r`; `(b1:A) IN ring_carrier r`;
       `(c1:A) IN ring_carrier r`; `(d1:A) IN ring_carrier r`;
       `ring_of_num r m IN ring_carrier (r:A ring)`];
      MLXC_DECOMP_TAC
        `ring_add r (ring_add r (ring_mul r (a) (ring_sub r (b1) (ring_mul r
            (ring_of_num r m) (b)))) (ring_mul r (b) (ring_sub r (d1)
                (ring_add r (ring_1 r) (ring_mul r (ring_of_num r m)
                    (ring_sub r d (ring_1 r))))))) (ring_mul r (ring_of_num
                        r m) (ring_add r (ring_mul r (b) (ring_sub r a
                            (ring_1 r))) (ring_mul r (b) (ring_sub r d
                                (ring_1 r))))):A`
       [`(a:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
       `(c:A) IN ring_carrier r`; `(d:A) IN ring_carrier r`;
       `(a1:A) IN ring_carrier r`; `(b1:A) IN ring_carrier r`;
       `(c1:A) IN ring_carrier r`; `(d1:A) IN ring_carrier r`;
       `ring_of_num r m IN ring_carrier (r:A ring)`];
      MLXC_DECOMP_TAC
        `ring_add r (ring_add r (ring_mul r (c) (ring_sub r (a1) (ring_add r
            (ring_1 r) (ring_mul r (ring_of_num r m) (ring_sub r a (ring_1
                r)))))) (ring_mul r (d) (ring_sub r (c1) (ring_mul r
                    (ring_of_num r m) (c))))) (ring_mul r (ring_of_num r m)
                        (ring_add r (ring_mul r (c) (ring_sub r a (ring_1
                            r))) (ring_mul r (c) (ring_sub r d (ring_1
                                r))))):A`
       [`(a:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
       `(c:A) IN ring_carrier r`; `(d:A) IN ring_carrier r`;
       `(a1:A) IN ring_carrier r`; `(b1:A) IN ring_carrier r`;
       `(c1:A) IN ring_carrier r`; `(d1:A) IN ring_carrier r`;
       `ring_of_num r m IN ring_carrier (r:A ring)`];
      MLXC_DECOMP_TAC
        `ring_add r (ring_add r (ring_mul r (c) (ring_sub r (b1) (ring_mul r
            (ring_of_num r m) (b)))) (ring_mul r (d) (ring_sub r (d1)
                (ring_add r (ring_1 r) (ring_mul r (ring_of_num r m)
                    (ring_sub r d (ring_1 r))))))) (ring_mul r (ring_of_num
                        r m) (ring_add r (ring_mul r (b) (c)) (ring_mul r
                            (ring_sub r d (ring_1 r)) (ring_sub r d (ring_1
                                r))))):A`
       [`(a:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
       `(c:A) IN ring_carrier r`; `(d:A) IN ring_carrier r`;
       `(a1:A) IN ring_carrier r`; `(b1:A) IN ring_carrier r`;
       `(c1:A) IN ring_carrier r`; `(d1:A) IN ring_carrier r`;
       `ring_of_num r m IN ring_carrier (r:A ring)`]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `b1:A`; `c1:A`; `d1:A`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a1:A`; `b1:A`; `c1:A`; `d1:A`] THEN
  SUBGOAL_THEN `ring_of_num r n IN ring_carrier (r:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MLXC_DECOMP_TAC
      `ring_add r (ring_sub r (a1) (ring_add r (ring_1 r) (ring_mul r
          (ring_of_num r n) (ring_sub r a (ring_1 r))))) (ring_mul r
              (ring_of_num r n) (ring_sub r a (ring_1 r))):A`
     [`(a:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
       `(c:A) IN ring_carrier r`; `(d:A) IN ring_carrier r`;
       `(a1:A) IN ring_carrier r`; `(b1:A) IN ring_carrier r`;
       `(c1:A) IN ring_carrier r`; `(d1:A) IN ring_carrier r`;
       `ring_of_num r n IN ring_carrier (r:A ring)`];
    MLXC_DECOMP_TAC
      `ring_add r (ring_sub r (b1) (ring_mul r (ring_of_num r n) (b)))
          (ring_mul r (ring_of_num r n) (b)):A`
     [`(a:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
       `(c:A) IN ring_carrier r`; `(d:A) IN ring_carrier r`;
       `(a1:A) IN ring_carrier r`; `(b1:A) IN ring_carrier r`;
       `(c1:A) IN ring_carrier r`; `(d1:A) IN ring_carrier r`;
       `ring_of_num r n IN ring_carrier (r:A ring)`];
    MLXC_DECOMP_TAC
      `ring_add r (ring_sub r (c1) (ring_mul r (ring_of_num r n) (c)))
          (ring_mul r (ring_of_num r n) (c)):A`
     [`(a:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
       `(c:A) IN ring_carrier r`; `(d:A) IN ring_carrier r`;
       `(a1:A) IN ring_carrier r`; `(b1:A) IN ring_carrier r`;
       `(c1:A) IN ring_carrier r`; `(d1:A) IN ring_carrier r`;
       `ring_of_num r n IN ring_carrier (r:A ring)`];
    MLXC_DECOMP_TAC
      `ring_add r (ring_sub r (d1) (ring_add r (ring_1 r) (ring_mul r
          (ring_of_num r n) (ring_sub r d (ring_1 r))))) (ring_mul r
              (ring_of_num r n) (ring_sub r d (ring_1 r))):A`
     [`(a:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
       `(c:A) IN ring_carrier r`; `(d:A) IN ring_carrier r`;
       `(a1:A) IN ring_carrier r`; `(b1:A) IN ring_carrier r`;
       `(c1:A) IN ring_carrier r`; `(d1:A) IN ring_carrier r`;
       `ring_of_num r n IN ring_carrier (r:A ring)`]]);;

let MLXC_MAT2_POW_PRIME_POW_CONGRUENT_1 = prove
 (`!r J (a:A) b c d p N.
        ring_ideal r J /\ ring_of_num r p IN J /\
        ring_mat2 a b c d IN group_carrier(general_linear_group r) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_sub r a (ring_1 r) IN J /\ b IN J /\ c IN J /\
        ring_sub r d (ring_1 r) IN J
        ==> ?a' b' c' d'.
              a' IN ring_carrier r /\ b' IN ring_carrier r /\
              c' IN ring_carrier r /\ d' IN ring_carrier r /\
              group_pow (general_linear_group r) (ring_mat2 a b c d)
                        (p EXP N) =
              ring_mat2 a' b' c' d' /\
              ring_sub r a' (ring_1 r) IN ideal_pow r J (N + 1) /\
              b' IN ideal_pow r J (N + 1) /\
              c' IN ideal_pow r J (N + 1) /\
              ring_sub r d' (ring_1 r) IN ideal_pow r J (N + 1)`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(J:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[EXP; ADD_CLAUSES] THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
    MATCH_MP_TAC MLXC_MAT2_POW_CONGRUENT_1_SQUARE THEN
    EXISTS_TAC `J:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_OF_NUM_1] THEN
    ASM_SMT_TAC[IN_RING_IDEAL_LMUL; SUBSET; RING_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A`
   (X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `d1:A` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `p EXP SUC N = p EXP N * p` SUBST1_TAC THENL
   [REWRITE_TAC[EXP; MULT_AC]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN
  MATCH_MP_TAC MLXC_MAT2_POW_CONGRUENT_1_SQUARE THEN
  EXISTS_TAC `ideal_pow r (J:A->bool) (N + 1)` THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `J:A->bool`; `y:A`; `z:A`; `N + 1`; `N + 1`]
      RING_MUL_IN_IDEAL_POW) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:A) IN s ==> x IN t`) THEN
    MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MP_TAC(ISPECL [`r:A ring`; `J:A->bool`; `ring_of_num r p:A`; `y:A`;
                   `1`; `N + 1`] RING_MUL_IN_IDEAL_POW) THEN
    ASM_SIMP_TAC[IDEAL_POW_1] THEN
    REWRITE_TAC[ARITH_RULE `1 + N + 1 = SUC N + 1`]]);;

(* A matrix m of size 2 and two scalars x, y: the equation                   *)
(* (m - x)(m - y) = 0 in the four entries (MLXC_MAT2_QUADRATIC_ENTRIES), and *)
(* its consequence with Cayley-Hamilton: if moreover det m = x y is a unit,  *)
(* then tr m = x + y (MLXC_MAT2_QUADRATIC_TRACE: (tr m - x - y) m = 0).      *)

let MLXC_MAT2_QUADRATIC_ENTRIES = prove
 (`!(r:A ring) (m:A^2^2) x y.
        ring_matrix r m /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> (ring_matrix_mul r
               (ring_matrix_add r m (ring_matrix_scalar r (ring_neg r x)))
               (ring_matrix_add r m (ring_matrix_scalar r (ring_neg r y))) =
             ring_matrix_scalar r (ring_0 r) <=>
             ring_add r (ring_mul r (ring_sub r (m$1$1) x)
                                    (ring_sub r (m$1$1) y))
                        (ring_mul r (m$1$2) (m$2$1)) = ring_0 r /\
             ring_add r (ring_mul r (ring_sub r (m$1$1) x) (m$1$2))
                        (ring_mul r (m$1$2) (ring_sub r (m$2$2) y)) =
             ring_0 r /\
             ring_add r (ring_mul r (m$2$1) (ring_sub r (m$1$1) y))
                        (ring_mul r (ring_sub r (m$2$2) x) (m$2$1)) =
             ring_0 r /\
             ring_add r (ring_mul r (m$2$1) (m$1$2))
                        (ring_mul r (ring_sub r (m$2$2) x)
                                    (ring_sub r (m$2$2) y)) = ring_0 r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier r
          ==> ring_matrix_add r (m:A^2^2)
                (ring_matrix_scalar r (ring_neg r z)) =
              ring_mat2 (ring_sub r (m$1$1) z) (m$1$2) (m$2$1)
                        (ring_sub r (m$2$2) z)`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_SCALAR_COMPONENT;
             DIMINDEX_2; ARITH; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[ring_sub; RING_ADD_RZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_SUB] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MAT2_EQ]);;

let MLXC_MAT2_QUADRATIC_TRACE = prove
 (`!(r:A ring) a b c d x y.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_unit r (ring_sub r (ring_mul r a d) (ring_mul r b c)) /\
        ring_sub r (ring_mul r a d) (ring_mul r b c) = ring_mul r x y /\
        ring_add r (ring_mul r (ring_sub r a x) (ring_sub r a y))
                   (ring_mul r b c) = ring_0 r /\
        ring_add r (ring_mul r (ring_sub r a x) b)
                   (ring_mul r b (ring_sub r d y)) = ring_0 r /\
        ring_add r (ring_mul r c (ring_sub r a y))
                   (ring_mul r (ring_sub r d x) c) = ring_0 r /\
        ring_add r (ring_mul r c b)
                   (ring_mul r (ring_sub r d x) (ring_sub r d y)) = ring_0 r
        ==> ring_add r a d = ring_add r x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_mul r (ring_sub r (ring_add r a d) (ring_add r x y))
               (ring_sub r (ring_mul r a d) (ring_mul r b c)) = ring_0 r:A`
  MP_TAC THENL [RING_TAC; ALL_TAC] THEN
  RING_TAC);;

(* Powers of a matrix of size 2 with trace 1 + xz and determinant xz (the    *)
(* characteristic polynomial (X - 1)(X - xz)): m^n = 1 + s (m - 1) with s    *)
(* the sum of the xz^i, i < n (MLXC_MAT2_PSI_POW; the proof of               *)
(* SLICE_SIGMA_POW of FLT/scalarslice.ml for any such matrix). So            *)
(* m^n = 1 when that sum is 0 (MLXC_MAT2_PSI_POW_EQ_1), as for a root of     *)
(* unity xz <> 1 of order dividing n in an integral domain                   *)
(* (MLXC_GEOM_SUM_ROOT_OF_UNITY), also after a ring homomorphism             *)
(* (MLXC_GEOM_SUM_HOMOMORPHISM).                                             *)

let MLXC_MAT2_PSI_POW = prove
 (`!(r:A ring) a b c d (xz:A) n.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        xz IN ring_carrier r /\
        ring_add r a d = ring_add r (ring_1 r) xz /\
        ring_sub r (ring_mul r a d) (ring_mul r b c) = xz
        ==> group_pow (general_linear_group r) (ring_mat2 a b c d) n =
            ring_mat2
             (ring_add r (ring_1 r)
               (ring_mul r (ring_sum r {i | i < n} (\i. ring_pow r xz i))
                           (ring_sub r a (ring_1 r))))
             (ring_mul r (ring_sum r {i | i < n} (\i. ring_pow r xz i)) b)
             (ring_mul r (ring_sum r {i | i < n} (\i. ring_pow r xz i)) c)
             (ring_add r (ring_1 r)
               (ring_mul r (ring_sum r {i | i < n} (\i. ring_pow r xz i))
                           (ring_sub r d (ring_1 r))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2; LT;
                EMPTY_GSPEC; RING_SUM_CLAUSES; RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_SUM_GEOM_LT_SUC] THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < n}`; `\i. ring_pow r (xz:A) i`]
    RING_SUM) THEN
  SPEC_TAC(`ring_sum r {i | i < n} (\i. ring_pow r (xz:A) i)`,`s:A`) THEN
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2 o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SMT_TAC[RING_ADD; RING_SUB; RING_MUL; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let MLXC_MAT2_PSI_POW_EQ_1 = prove
 (`!(r:A ring) a b c d (xz:A) n.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        xz IN ring_carrier r /\
        ring_add r a d = ring_add r (ring_1 r) xz /\
        ring_sub r (ring_mul r a d) (ring_mul r b c) = xz /\
        ring_sum r {i | i < n} (\i. ring_pow r xz i) = ring_0 r
        ==> group_pow (general_linear_group r) (ring_mat2 a b c d) n =
            ring_matrix_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`; `c:A`; `d:A`; `xz:A`; `n:num`]
    MLXC_MAT2_PSI_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_SUB; RING_1]);;

let MLXC_GEOM_SUM_MUL = prove
 (`!(r:A ring) x m.
        x IN ring_carrier r
        ==> ring_mul r (ring_sub r x (ring_1 r))
                       (ring_sum r {i | i < m} (\i. ring_pow r x i)) =
            ring_sub r (ring_pow r x m) (ring_1 r)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB; RING_1; RING_SUB_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_SUM_GEOM_LT_SUC; ring_pow] THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < m}`; `\i. ring_pow r (x:A) i`]
    RING_SUM) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `m:num`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_sum r {i | i < m} (\i. ring_pow r (x:A) i)`,`s:A`) THEN
  SPEC_TAC(`ring_pow r (x:A) m`,`y:A`) THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let MLXC_GEOM_SUM_ROOT_OF_UNITY = prove
 (`!(r:A ring) x n.
        integral_domain r /\ x IN ring_carrier r /\ ~(x = ring_1 r) /\
        ring_pow r x n = ring_1 r
        ==> ring_sum r {i | i < n} (\i. ring_pow r x i) = ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `n:num`] MLXC_GEOM_SUM_MUL) THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_1; INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUM;
               RING_SUB; RING_SUB_EQ_0]);;

let MLXC_GEOM_SUM_HOMOMORPHISM = prove
 (`!(r:A ring) (r':B ring) (f:A->B) x n.
        ring_homomorphism (r,r') f /\ x IN ring_carrier r
        ==> ring_sum r' {i | i < n} (\i. ring_pow r' (f x) i) =
            f (ring_sum r {i | i < n} (\i. ring_pow r x i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\i. ring_pow r (x:A) i`; `{i:num | i < n}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
     (ASSUME `ring_homomorphism (r,r') (f:A->B)`))) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
   (ASSUME `ring_homomorphism (r,r') (f:A->B)`)) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; o_THM]));;

(* The twist of a representation of degree 2 by a character with values in   *)
(* the units of the ring is a representation.                                *)

let MLXC_TWIST_HOMOMORPHISM = prove
 (`!(G:C group) (r:A ring) (rho:C->A^2^2) (c:C->A).
        group_homomorphism (G,general_linear_group r) rho /\
        (!s. s IN group_carrier G ==> ring_unit r (c s)) /\
        (!s t. s IN group_carrier G /\ t IN group_carrier G
               ==> c (group_mul G s t) = ring_mul r (c s) (c t))
        ==> group_homomorphism (G,general_linear_group r)
             (\s. ring_matrix_mul r (ring_matrix_scalar r (c s)) (rho s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  SUBGOAL_THEN
   `!s:C. s IN group_carrier G
          ==> ring_matrix r ((rho:C->A^2^2) s) /\
              ring_unit r (ring_matrix_det r (rho s)) /\
              (c s:A) IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(rho:C->A^2^2) s` o
      GEN_REWRITE_RULE I [SUBSET] o check (mlxc_has "IMAGE")) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:C` THEN DISCH_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_SCALAR;
                 RING_MATRIX_DET_SCALAR; RING_UNIT_MUL; RING_UNIT_POW];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:C`; `t:C`] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  FIRST_ASSUM(MP_TAC o SPEC `t:C`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `s:C`) THEN
  ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t RING_MAT2_EXPAND))
   [`(rho:C->A^2^2) s`; `(rho:C->A^2^2) t`] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_MUL; RING_0] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* 1.3 Rings. In an integral domain of prime characteristic p the only p-th  *)
(* root of unity is 1 (MLXC_CHAR_POW_EQ_1).                                  *)
(* An epimorphism of a local ring onto a field is a residue map              *)
(* (MLXC_RESIDUE_MAP_LOCAL).                                                 *)
(* In a complete local ring in which 2 is a unit, an element whose residue   *)
(* is the square of c <> 0 has a square root with residue c                  *)
(* (MLXC_SQRT_RESIDUE, from RING_QUADRATIC_HENSEL).                          *)
(* ------------------------------------------------------------------------- *)

let MLXC_CHAR_POW_EQ_1 = prove
 (`!(k:A ring) p x.
        integral_domain k /\ ring_char k = p /\ prime p /\
        x IN ring_carrier k /\ ring_pow k x p = ring_1 k
        ==> x = ring_1 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `ring_1 k:A`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_1; RING_POW_ONE]);;

let MLXC_RESIDUE_MAP_LOCAL = prove
 (`!(r:A ring) (k:K ring) f.
        local_ring r /\ field k /\ ring_epimorphism (r,k) f
        ==> residue_map (r,k) f`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[residue_map] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_kernel (r:A ring,k:K ring) f`]
    LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHISM_KERNEL THEN ASM_REWRITE_TAC[]);;

let MLXC_NEG_NE_SELF = prove
 (`!(k:K ring) c.
        ring_unit k (ring_of_num k 2) /\ c IN ring_carrier k /\
        ~(c = ring_0 k)
        ==> ~(c = ring_neg k c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:K` STRIP_ASSUME_TAC o CONJUNCT2) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `c:K = ring_mul k w (ring_add k c c)` (LABEL_TAC "hcw") THENL
   [RING_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hcn") THEN
  SUBGOAL_THEN `ring_add k c c:K = ring_0 k` ASSUME_TAC THENL
   [REMOVE_THEN "hcw" (K ALL_TAC) THEN REMOVE_THEN "hcn" MP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `~(c:K = ring_0 k)` THEN REWRITE_TAC[] THEN
  REMOVE_THEN "hcw" SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]);;

let MLXC_SQRT_RESIDUE = prove
 (`!(r:A ring) (k:K ring) (alg:A->K) d c.
        residue_map (r,k) alg /\
        adically_complete r (ring_kernel (r,k) alg) /\
        ring_unit r (ring_of_num r 2) /\
        d IN ring_carrier r /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        ring_mul k c c = alg d
        ==> ?al. al IN ring_carrier r /\ ring_unit r al /\
                 ring_mul r al al = d /\ alg al = c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_unit k (ring_of_num k 2:K)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun hom -> REWRITE_TAC
     [GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM hom)]) THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?c0:A. c0 IN ring_carrier r /\ alg c0 = (c:K)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `c:K` o GEN_REWRITE_RULE I [EXTENSION] o
      CONJUNCT2 o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `m = ring_kernel (r:A ring,k:K ring) alg` THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier r /\ y IN ring_carrier r
            ==> (ring_sub r x y IN m <=> (alg:A->K) x = alg y)`
  (LABEL_TAC "ker") THENL
   [EXPAND_TAC "m" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IN_RING_KERNEL_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_0 r:A`; `ring_neg r d:A`;
                 `c0:A`; `ring_neg r c0:A`] RING_QUADRATIC_HENSEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
    FIRST_ASSUM(fun hom -> ASM_SIMP_TAC
     [MATCH_MP RING_HOMOMORPHISM_0 hom; MATCH_MP RING_HOMOMORPHISM_ADD hom;
      MATCH_MP RING_HOMOMORPHISM_NEG hom; MATCH_MP RING_HOMOMORPHISM_MUL hom;
      RING_NEG]) THEN
    ASM_SIMP_TAC[RING_ADD_RNEG; RING_MUL_RNEG] THEN
    MATCH_MP_TAC MLXC_NEG_NE_SELF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` (X_CHOOSE_THEN `be:A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `al:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(alg:A->K) al = c` ASSUME_TAC THENL
   [MLXC_INST_THEN "ker" [`al:A`; `c0:A`] MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `alg:A->K`; `al:A`]
      RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[];
    MLXC_RING_KEEP_TAC (fun t -> type_of(lhs t) = `:A`)]);;

(* ------------------------------------------------------------------------- *)
(* 1.4 The exponent of an automorphism on the n-th roots of unity of an      *)
(* algebraic closure of Q (the library's cyclotomic_character): it is a unit *)
(* modulo n, the automorphism raises the n-th roots of unity to that power,  *)
(* it is multiplicative, and any w with s z = z^w on the n-th roots of unity *)
(* is congruent to it modulo n (MLXC_CYCLO_EXPONENT).                        *)
(* ------------------------------------------------------------------------- *)

let MLXC_CYCLO_EXPONENT = prove
 (`!(qb:A ring) n.
        qbar_setting qb /\ ~(n = 0)
        ==> (!s. s IN group_carrier
                       (galois_group (subfield_generated qb {},qb) I)
                 ==> cyclotomic_character qb n s IN
                     group_carrier(unit_group(integer_mod_ring n)) /\
                     (!z. z IN ring_carrier qb /\
                          ring_pow qb z n = ring_1 qb
                          ==> s z = ring_pow qb z
                                (num_of_int(cyclotomic_character qb n s)))) /\
            (!s t. s IN group_carrier
                         (galois_group (subfield_generated qb {},qb) I) /\
                   t IN group_carrier
                         (galois_group (subfield_generated qb {},qb) I)
                   ==> cyclotomic_character qb n (s o t) =
                       (cyclotomic_character qb n s *
                        cyclotomic_character qb n t) rem &n) /\
            (!s w. s IN group_carrier
                         (galois_group (subfield_generated qb {},qb) I) /\
                   (!z. z IN ring_carrier qb /\ ring_pow qb z n = ring_1 qb
                        ==> s z = ring_pow qb z w)
                   ==> (&w == cyclotomic_character qb n s) (mod &n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `integral_domain (qb:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow qb (z0:A) n = ring_1 qb` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A->A. s IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_automorphism qb s`
  ASSUME_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER THEN EXISTS_TAC `z0:A` THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`s:A->A`; `t:A->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `n:num`; `z0:A`]
      CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:A->A`; `t:A->A`] o
      MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GALOIS_GROUP; UNIT_GROUP; INTEGER_MOD_RING];
    MAP_EVERY X_GEN_TAC [`s:A->A`; `w:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_automorphism qb (s:A->A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `n:num`; `z0:A`; `s:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC `z0:A`)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z0:A` o check (fun th ->
      is_forall(concl th) && free_in `w:num` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_EQ_GEN; UNIT_GROUP_INTEGER_MOD_RING; IN_IMAGE;
                 IN_ELIM_THM] THEN
    DISCH_TAC THEN DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (mlxc_has "num_of_int")) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; num_congruent]]);;

(* A function psi on the integers that is periodic modulo n, multiplicative  *)
(* on the integers prime to n, with psi 1 = 1 and psi d ^ p = 1: composed    *)
(* with the exponent on the n-th roots of unity it is a character of the     *)
(* Galois group with values in the p-th roots of unity, and its value at s   *)
(* is psi w for every w with s z = z^w on the n-th roots of unity.           *)

let MLXC_PSI_CYCLO = prove
 (`!(qb:A ring) (r:R ring) (psi:int->R) p n.
        qbar_setting qb /\ ~(n = 0) /\
        (!d. psi d IN ring_carrier r) /\
        (!d d'. (d == d') (mod &n) ==> psi d = psi d') /\
        (!d d'. coprime(d,&n) /\ coprime(d',&n)
                ==> psi (d * d') = ring_mul r (psi d) (psi d')) /\
        psi (&1) = ring_1 r /\
        (!d. coprime(d,&n) ==> ring_pow r (psi d) p = ring_1 r)
        ==> (!s. s IN group_carrier
                       (galois_group (subfield_generated qb {},qb) I)
                 ==> ring_pow r (psi (cyclotomic_character qb n s)) p =
                     ring_1 r) /\
            (!s t. s IN group_carrier
                         (galois_group (subfield_generated qb {},qb) I) /\
                   t IN group_carrier
                         (galois_group (subfield_generated qb {},qb) I)
                   ==> psi (cyclotomic_character qb n (s o t)) =
                       ring_mul r (psi (cyclotomic_character qb n s))
                                  (psi (cyclotomic_character qb n t))) /\
            (!s w. s IN group_carrier
                         (galois_group (subfield_generated qb {},qb) I) /\
                   (!z. z IN ring_carrier qb /\ ring_pow qb z n = ring_1 qb
                        ==> s z = ring_pow qb z w)
                   ==> psi (&w) = psi (cyclotomic_character qb n s)) /\
            psi (cyclotomic_character qb n I) = ring_1 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pcar") (CONJUNCTS_THEN2 (LABEL_TAC "pper")
     (CONJUNCTS_THEN2 (LABEL_TAC "pmul")
       (CONJUNCTS_THEN2 (LABEL_TAC "pone") (LABEL_TAC "ppow"))))))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `n:num`] MLXC_CYCLO_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ce1")
   (CONJUNCTS_THEN2 (LABEL_TAC "ce3") (LABEL_TAC "ce2"))) THEN
  SUBGOAL_THEN
   `!s:A->A. s IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> coprime(cyclotomic_character qb n s,&n:int)`
  (LABEL_TAC "cop") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    USE_THEN "ce1" (MP_TAC o CONJUNCT1 o C MP (ASSUME
     `(s:A->A) IN group_carrier
        (galois_group (subfield_generated qb {},qb) I)`) o SPEC `s:A->A`) THEN
    SIMP_TAC[ASSUME `~(n = 0)`; UNIT_GROUP_INTEGER_MOD_RING; IN_IMAGE;
             IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[GSYM num_coprime];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s w. s IN group_carrier
                (galois_group (subfield_generated qb {},qb) I) /\
          (!z. z IN ring_carrier qb /\ ring_pow qb z n = ring_1 qb
               ==> (s:A->A) z = ring_pow qb z w)
          ==> (psi:int->R) (&w) = psi (cyclotomic_character qb n s)`
  (LABEL_TAC "act") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "pper" MATCH_MP_TAC THEN
    USE_THEN "ce2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN USE_THEN "ppow" MATCH_MP_TAC THEN
    USE_THEN "cop" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:A->A`; `t:A->A`] THEN STRIP_TAC THEN
    MLXC_INST_THEN "ce3" [`s:A->A`; `t:A->A`] SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `(psi:int->R) (cyclotomic_character (qb:A ring) n s *
                    cyclotomic_character qb n t)` THEN
    CONJ_TAC THENL
     [USE_THEN "pper" MATCH_MP_TAC THEN REWRITE_TAC[INT_REM_MOD_SELF];
      USE_THEN "pmul" MATCH_MP_TAC THEN CONJ_TAC THEN
      USE_THEN "cop" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "act" ACCEPT_TAC;
    USE_THEN "pone" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "act" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `galois_group (subfield_generated (qb:A ring) {},qb) I`
        GROUP_ID) THEN
      REWRITE_TAC[GALOIS_GROUP];
      REWRITE_TAC[I_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_POW_1]]]);;

(* ------------------------------------------------------------------------- *)
(* 1.5 The tame relation under a representation that is residually trivial   *)
(* on inertia. A matrix whose reduction is 1 is 1 modulo the kernel          *)
(* (MLXC_MAT2_RESIDUE_1); an element that lies in every power j^(i+1) of an  *)
(* ideal for which the ring is complete is 0 (MLXC_ADIC_SEPARATED).          *)
(* MLXC_TAME_RELATION: r a representation of degree 2 of the Galois group of *)
(* k over a complete local ring a whose residue characteristic p differs     *)
(* from q, trivial modulo the maximal ideal on the inertia group at a place  *)
(* (v,m) over q; then r(f) r(t) r(f)^-1 = r(t)^q for a Frobenius element f   *)
(* and t in the inertia group. (For every i                                  *)
(* QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ_SUBRING writes f t f^-1 t^-q as a      *)
(* p^i-th power of an inertia element; its image is 1 modulo the (i+1)-st    *)
(* power of the maximal ideal.)                                              *)
(* ------------------------------------------------------------------------- *)

let MLXC_MAT2_RESIDUE_1 = prove
 (`!(a:R ring) (kf:K ring) h (x:R^2^2).
        ring_homomorphism (a,kf) h /\ ring_matrix a x /\
        ring_matrix_map h x = ring_matrix_1 kf
        ==> ring_sub a (x$1$1) (ring_1 a) IN ring_kernel (a,kf) h /\
            x$1$2 IN ring_kernel (a,kf) h /\
            x$2$1 IN ring_kernel (a,kf) h /\
            ring_sub a (x$2$2) (ring_1 a) IN ring_kernel (a,kf) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2_EXPAND; RING_MATRIX_1_MAT2; RING_MAT2_EQ;
              ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[IN_RING_KERNEL_SUB; RING_1] THEN
  FIRST_ASSUM(fun hom -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 hom]) THEN
  ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM]);;

let MLXC_ADIC_SEPARATED = prove
 (`!(a:R ring) j x.
        ring_ideal a j /\ adically_complete a j /\ x IN ring_carrier a /\
        (!i. x IN ideal_pow a j (i + 1))
        ==> x = ring_0 a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[IDEAL_POW_0; ADD1]);;

let MLXC_TAME_RELATION = prove
 (`!(k:A ring) (a:R ring) (kf:K ring) (h:R->K) (r:(A->A)->R^2^2)
    p q v m f t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        residue_map (a,kf) h /\
        adically_complete a (ring_kernel (a,kf) h) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r /\
        prime p /\ ring_of_num a p IN ring_kernel (a,kf) h /\
        prime q /\ ~(p = q) /\ valuation_lies_over k (v,m) q /\
        (!gi. gi IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> ring_matrix_map h (r gi) = ring_matrix_1 kf) /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f /\
        t IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> group_mul (general_linear_group a)
              (group_mul (general_linear_group a) (r f) (r t))
              (group_inv (general_linear_group a) (r f)) =
            group_pow (general_linear_group a) (r t) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `q:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (a:R ring,kf:K ring) h /\
    ring_ideal a (ring_kernel (a,kf) h)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    REWRITE_TAC[RING_IDEAL_RING_KERNEL] THEN
    ASM_SMT_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (mlxc_has "decomposition_group")) THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `G = galois_group (subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC
   `IV = group_carrier(inertia_group (subfield_generated k {},k) (I:A->A)
                         (subring_generated k v) m)` THEN
  ABBREV_TAC `GLa = general_linear_group (a:R ring):(R^2^2)group` THEN
  ABBREV_TAC `j = ring_kernel (a:R ring,kf:K ring) h` THEN
  SUBGOAL_THEN `!gi:A->A. gi IN IV ==> gi IN group_carrier G` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["IV"; "G"] THEN REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gi:A->A. gi IN group_carrier G ==> (r gi:R^2^2) IN group_carrier GLa`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (mlxc_has "group_homomorphism")) THEN
    REWRITE_TAC[group_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `mf = (r:(A->A)->R^2^2) f` THEN
  ABBREV_TAC `mt = (r:(A->A)->R^2^2) t` THEN
  SUBGOAL_THEN
   `(mf:R^2^2) IN group_carrier GLa /\ (mt:R^2^2) IN group_carrier GLa`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["mf"; "mt"] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ms:R^2^2 =
    group_mul GLa (group_mul GLa (group_mul GLa mf mt) (group_inv GLa mf))
                 (group_inv GLa (group_pow GLa mt q))` THEN
  SUBGOAL_THEN `(ms:R^2^2) IN group_carrier GLa` ASSUME_TAC THENL
   [EXPAND_TAC "ms" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_sub a ((ms:R^2^2)$1$1) (ring_1 a) IN ideal_pow a j (i + 1) /\
        ms$1$2 IN ideal_pow a j (i + 1) /\
        ms$2$1 IN ideal_pow a j (i + 1) /\
        ring_sub a (ms$2$2) (ring_1 a) IN ideal_pow a j (i + 1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                   `p:num`] QBAR_INERTIA_POW_EQ_FROBENIUS_CONJ_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `t:A->A`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o AP_TERM `r:(A->A)->R^2^2`))) THEN
    FIRST_ASSUM(fun hom -> ASM_SIMP_TAC
     [MATCH_MP GROUP_HOMOMORPHISM_POW hom; MATCH_MP GROUP_HOMOMORPHISM_MUL hom;
      MATCH_MP GROUP_HOMOMORPHISM_INV hom; GROUP_MUL; GROUP_INV;
      GROUP_POW]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `((r:(A->A)->R^2^2) w) IN group_carrier GLa` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix a ((r:(A->A)->R^2^2) w)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `((r:(A->A)->R^2^2) w) IN group_carrier GLa`)) THEN
      EXPAND_TAC "GLa" THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`a:R ring`; `j:R->bool`; `((r:(A->A)->R^2^2) w)$1$1`;
      `((r:(A->A)->R^2^2) w)$1$2`; `((r:(A->A)->R^2^2) w)$2$1`;
      `((r:(A->A)->R^2^2) w)$2$2`; `p:num`; `i:num`]
     MLXC_MAT2_POW_PRIME_POW_CONGRUENT_1) THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `kf:K ring`; `h:R->K`;
                     `(r:(A->A)->R^2^2) w`] MLXC_MAT2_RESIDUE_1) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_matrix] o
        check (mlxc_has "ring_matrix")) THEN
      REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ms:R^2^2)$1$1 IN ring_carrier a /\ ms$1$2 IN ring_carrier a /\
    ms$2$1 IN ring_carrier a /\ ms$2$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `(ms:R^2^2) IN group_carrier GLa`)) THEN
    EXPAND_TAC "GLa" THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2;
                FORALL_1_2_2] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ms:R^2^2 = group_id GLa` MP_TAC THENL
   [EXPAND_TAC "GLa" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
    SUBGOAL_THEN
     `ring_sub a ((ms:R^2^2)$1$1) (ring_1 a) = ring_0 a /\
      ms$1$2 = ring_0 a /\ ms$2$1 = ring_0 a /\
      ring_sub a (ms$2$2) (ring_1 a) = ring_0 a`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC MLXC_ADIC_SEPARATED THEN
      EXISTS_TAC `j:R->bool` THEN ASM_SIMP_TAC[RING_SUB; RING_1];
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1]];
    ALL_TAC] THEN
  EXPAND_TAC "ms" THEN REWRITE_TAC[GSYM group_div] THEN
  ASM_SIMP_TAC[GROUP_DIV_EQ_ID; GROUP_DIV; GROUP_MUL; GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* 1.6 The determinant at a Frobenius element of a representation with       *)
(* cyclotomic determinant: det rT(f) = q at a Frobenius element f at a prime *)
(* q other than lam. This is the statement and the proof of                  *)
(* GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS of FLT/datumfrob.ml (a file           *)
(* whose closure has more files than this file needs); to be replaced by a   *)
(* citation when the two files are loaded together.                          *)
(* ------------------------------------------------------------------------- *)

let MLXC_DET_CYCLOTOMIC_FROBENIUS = prove
 (`!(k:Q ring) (Tr:E ring) mT (rT:(Q->Q)->E^N^N) lam q v m f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = lam EXP n) /\
        local_ring Tr /\ noetherian_ring Tr /\ proper_ideal Tr mT /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          Tr mT rT lam /\
        prime lam /\ prime q /\ ~(q = lam) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_det Tr (rT f) = ring_of_num Tr q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:Q ring`; `q:num`; `v:Q->bool`; `m:Q->bool`; `q:num`;
                 `f:Q->Q`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:Q->Q) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:Q->Q) IN group_carrier
        (decomposition_group(subfield_generated (k:Q ring) {},k) I
          (m INTER ring_carrier(ring_of_integers k)))` THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:Q ring`; `v:Q->bool`; `m:Q->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det Tr ((rT:(Q->Q)->E^N^N) f) IN ring_carrier Tr`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [galois_rep_det_cyclotomic]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`Tr:E ring`; `mT:E->bool`] KRULL_INTERSECTION_RING_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `ring_sub Tr (ring_matrix_det Tr ((rT:(Q->Q)->E^N^N) f))
       (ring_of_num Tr q)` o
    MATCH_MP (SET_RULE
      `INTERS s = {a:E} ==> !x. x IN INTERS s ==> x = a`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `z:Q` STRIP_ASSUME_TAC o SPEC `n:num` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_order:(Q)ring->Q->num`)) (concl th))) THEN
    MP_TAC(ISPECL [`k:Q ring`; `v:Q->bool`; `m:Q->bool`; `q:num`;
                   `lam EXP n`; `z:Q`; `f:Q->Q`]
      QBAR_CYCLOTOMIC_FROBENIUS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(q:num) divides lam` MP_TAC THENL
       [MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `n:num` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `f:Q->Q`; `q:num`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [galois_rep_det_cyclotomic]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:E) IN s ==> x IN t`) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW; SING_SUBSET; EMPTY_SUBSET;
                RING_OF_NUM_EXP] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[proper_ideal];
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* 1.7 The exponent of an inertia element at a place over v on the n-th      *)
(* roots of unity, v || n: it is prime to n and is 1 modulo n DIV v (the     *)
(* roots of unity of order prime to v are fixed:                             *)
(* QBAR_CYCLOTOMIC_INERTIA of FLT/cyclochar.ml).                             *)
(* ------------------------------------------------------------------------- *)

let MLXC_INERTIA_EXPONENT = prove
 (`!(qb:A ring) v Vl Ml n s w.
        qbar_setting qb /\ prime v /\ valuation_lies_over qb (Vl,Ml) v /\
        ~(n = 0) /\ v divides n /\ ~(v divides (n DIV v)) /\
        s IN group_carrier
              (inertia_group (subfield_generated qb {},qb) I
                 (subring_generated qb Vl) Ml) /\
        (!z. z IN ring_carrier qb /\ ring_pow qb z n = ring_1 qb
             ==> s z = ring_pow qb z w)
        ==> coprime(w,n) /\ (w == 1) (mod (n DIV v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `(s:A->A) IN group_carrier(galois_group (subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (mlxc_has "inertia_group")) THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `n:num`] MLXC_CYCLO_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `s:A->A`)
   (MP_TAC o SPECL [`s:A->A`; `w:num`] o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(w == a) (mod n)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      not(is_eq(concl th)) && mlxc_has "cyclotomic_character" th)) THEN
    ASM_REWRITE_TAC[num_congruent];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `coprime(a:num,n)` THEN UNDISCH_TAC `(w == a) (mod n)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ABBREV_TAC `n1 = n DIV v` THEN
  SUBGOAL_THEN `n1 * v = n:num` ASSUME_TAC THENL
   [EXPAND_TAC "n1" THEN REWRITE_TAC[GSYM DIVIDES_DIV_MULT] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n1 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `0 * v = n:num`)) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `n1:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow qb (z1:A) n1 = ring_1 qb` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow qb (z1:A) n = ring_1 qb` ASSUME_TAC THENL
   [UNDISCH_THEN `n1 * v = n:num` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z1:A` o check (fun th ->
    is_forall(concl th) && free_in `w:num` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s:A->A) z1 = z1` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `Vl:A->bool`; `Ml:A->bool`; `v:num`;
                   `n1:num`; `s:A->A`] QBAR_CYCLOTOMIC_INERTIA) THEN
    MP_TAC(ISPECL [`qb:A ring`; `Vl:A->bool`; `Ml:A->bool`; `v:num`]
      VALUATION_LIES_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `Vl:A->bool`; `Ml:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  SUBGOAL_THEN `(z1:A) = ring_pow qb z1 1`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
  THENL [ASM_SIMP_TAC[RING_POW_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_EQ_GEN]);;

(* ------------------------------------------------------------------------- *)
(* 1.8 Elementary number theory. The product of a finite set of primes: it   *)
(* divides every common multiple (MLXC_NPRODUCT_PRIMES_DIVIDES), it is not 0 *)
(* and each of its primes divides it exactly once (MLXC_NPRODUCT_PRIMES).    *)
(* ------------------------------------------------------------------------- *)

let MLXC_NPRODUCT_PRIMES_DIVIDES = prove
 (`!s. FINITE s
       ==> (!v. v IN s ==> prime v)
           ==> !N. (!v. v IN s ==> v divides N) ==> nproduct s I divides N`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; DIVIDES_1] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `t:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  X_GEN_TAC `N:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; I_THM] THEN
  MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC COPRIME_NPRODUCT THEN ASM_REWRITE_TAC[I_THM] THEN
    X_GEN_TAC `y:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[]]);;

let MLXC_NPRODUCT_PRIMES = prove
 (`!Tp. FINITE Tp /\ (!v. v IN Tp ==> prime v)
        ==> ~(nproduct Tp I = 0) /\
            (!v. v IN Tp
                 ==> v divides nproduct Tp I /\
                     ~(v divides (nproduct Tp I DIV v))) /\
            (!N. (!v. v IN Tp ==> v divides N) ==> nproduct Tp I divides N)`,
  GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0; I_THM] THEN ASM_MESON_TAC[PRIME_0];
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:num->num`; `Tp:num->bool`; `v:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `prime v /\ ~(v = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT] THEN CONJ_TAC THENL
     [REWRITE_TAC[divides] THEN MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM PRIME_COPRIME_EQ] THEN
    MATCH_MP_TAC COPRIME_NPRODUCT THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; I_THM] THEN
    X_GEN_TAC `y:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_MESON_TAC[];
    MP_TAC(SPEC `Tp:num->bool` MLXC_NPRODUCT_PRIMES_DIVIDES) THEN
    ASM_REWRITE_TAC[]]);;

(* The exponents of the diamond pair at a prime v = 1 mod p of n, n | L,     *)
(* v || L: for u prime to n with u = 1 mod n DIV v there are u1 = u mod n,   *)
(* u1 = 1 mod L DIV v, prime to L, and t = (p - 1) DIV 2 mod p such that     *)
(* u1^(2t+1) has order prime to p modulo v (2t+1 = the p-part of v - 1).     *)

let MLXC_DIAMOND_EXPONENT = prove
 (`!p v L n u.
        prime p /\ ~(p = 2) /\ prime v /\ (v == 1) (mod p) /\ ~(L = 0) /\
        v divides n /\ n divides L /\ coprime(v,L DIV v) /\
        coprime(u,n) /\ (u == 1) (mod (n DIV v))
        ==> ?u1 t c m.
              (u1 == 1) (mod (L DIV v)) /\ (u1 == u) (mod n) /\
              coprime(u1,L) /\ t = (p - 1) DIV 2 + p * c /\ coprime(m,p) /\
              (u1 EXP ((2 * t + 1) * m) == 1) (mod v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(v = 0) /\ 2 <= v /\ ODD p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; PRIME_GE_2] THEN ASM_MESON_TAC[PRIME_ODD];
    ALL_TAC] THEN
  ABBREV_TAC `l1 = L DIV v` THEN ABBREV_TAC `n1 = n DIV v` THEN
  SUBGOAL_THEN `n1 * v = n /\ l1 * v = L:num` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["n1"; "l1"] THEN
    REWRITE_TAC[GSYM DIVIDES_DIV_MULT] THEN ASM_MESON_TAC[DIVIDES_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `n1 divides l1` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_CMUL2 THEN EXISTS_TAC `v:num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`v:num`; `l1:num`; `u:num`; `1`] CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(v - 1 = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= v` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`v - 1`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = index p (v - 1)` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[INDEX_EQ_0] THEN
    ASM_SIMP_TAC[CONG_1_DIVIDES] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t c. p EXP e = 2 * t + 1 /\ t = (p - 1) DIV 2 + p * c`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `e:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e':num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `ODD(p EXP e')` MP_TAC THENL
     [ASM_REWRITE_TAC[ODD_EXP]; ALL_TAC] THEN
    UNDISCH_TAC `ODD p` THEN REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN
    DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
    MAP_EVERY EXISTS_TAC [`s + p * c`; `c:num`] THEN
    REWRITE_TAC[EXP] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `p EXP e'`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `p:num`)) THEN
    REWRITE_TAC[ARITH_RULE `(SUC(2 * s) - 1) DIV 2 = s`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u1:num`; `t:num`; `c:num`; `m:num`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `n1 * v = n:num`)) THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!u1 u v n1 l1.
        (u1 == u) (mod v) /\ (u1 == 1) (mod l1) /\ (u == 1) (mod n1) /\
        n1 divides l1 /\ coprime(v,l1)
        ==> (u1 == u) (mod (n1 * v))`) THEN
    EXISTS_TAC `l1:num` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `l1 * v = L:num`)) THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!u1 u v n l1.
        (u1 == u) (mod v) /\ (u1 == 1) (mod l1) /\ coprime(u,n) /\
        v divides n
        ==> coprime(u1,l1 * v)`) THEN
    MAP_EVERY EXISTS_TAC [`u:num`; `n:num`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `p EXP e = 2 * t + 1`)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FERMAT_LITTLE_PRIME THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!u1 u v n. (u1 == u) (mod v) /\ coprime(u,n) /\ v divides n
                 ==> coprime(u1,v)`) THEN
    MAP_EVERY EXISTS_TAC [`u:num`; `n:num`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 1.9 A character psi of the units modulo n, written on the integers        *)
(* (periodic modulo n, multiplicative on the integers prime to n, psi 1 = 1, *)
(* psi d ^ p = 1): its values at powers (MLXC_PSI_POW), a root of unity of   *)
(* order dividing p raised to e + p c (MLXC_ROOT_POW_REDUCE), and the value  *)
(* at the class modulo a multiple L of n of a power x^k of an integer x      *)
(* prime to L, x = y mod n, k = e mod p (MLXC_PSI_REM_POW).                  *)
(* ------------------------------------------------------------------------- *)

let MLXC_PSI_POW = prove
 (`!(r:R ring) (psi:int->R) n x t.
        (!d. psi d IN ring_carrier r) /\
        (!d d'. coprime(d,&n) /\ coprime(d',&n)
                ==> psi (d * d') = ring_mul r (psi d) (psi d')) /\
        psi (&1) = ring_1 r /\ coprime(x,n)
        ==> psi (&(x EXP t)) = ring_pow r (psi (&x)) t`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[EXP; ring_pow] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (mlxc_has "ring_pow")) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM num_coprime; COPRIME_LEXP]);;

let MLXC_ROOT_POW_REDUCE = prove
 (`!(r:R ring) x p e c.
        x IN ring_carrier r /\ ring_pow r x p = ring_1 r
        ==> ring_pow r x (e + p * c) = ring_pow r x e`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_ONE; RING_MUL_RID;
               RING_POW]);;

let MLXC_PSI_REM_POW = prove
 (`!(r:R ring) (psi:int->R) p n L x y k e c.
        (!d. psi d IN ring_carrier r) /\
        (!d d'. (d == d') (mod &n) ==> psi d = psi d') /\
        (!d d'. coprime(d,&n) /\ coprime(d',&n)
                ==> psi (d * d') = ring_mul r (psi d) (psi d')) /\
        psi (&1) = ring_1 r /\
        (!d. coprime(d,&n) ==> ring_pow r (psi d) p = ring_1 r) /\
        n divides L /\ coprime(x,L) /\ (x == y) (mod n) /\ k = e + p * c
        ==> psi (&(x EXP k) rem &L) = ring_pow r (psi (&y)) e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pcar")
   (CONJUNCTS_THEN2 (LABEL_TAC "pper") (CONJUNCTS_THEN2 (LABEL_TAC "pmul")
     (CONJUNCTS_THEN2 (LABEL_TAC "pone") (CONJUNCTS_THEN2 (LABEL_TAC "ppow")
       STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `coprime(x:num,n) /\ coprime(y:num,n)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x == y) (mod n)`; `coprime(x:num,L)`; `(n:num) divides L`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(psi:int->R) (&(x EXP k))` THEN CONJ_TAC THENL
   [USE_THEN "pper" MATCH_MP_TAC THEN
    MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN
    EXISTS_TAC `&L:int` THEN
    ASM_REWRITE_TAC[INT_REM_MOD_SELF; GSYM num_divides];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `psi:int->R`; `n:num`; `x:num`; `k:num`]
    MLXC_PSI_POW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(psi:int->R) (&x) = psi (&y)` SUBST1_TAC THENL
   [USE_THEN "pper" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM num_congruent];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `k:num`)) THEN
  MATCH_MP_TAC MLXC_ROOT_POW_REDUCE THEN
  REMOVE_THEN "pcar" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ppow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM num_coprime]);;

(* Classes modulo L of natural numbers: units, and congruences of their      *)
(* powers modulo a divisor of L.                                             *)

let MLXC_REM_UNIT = prove
 (`!L x. coprime(x,L)
         ==> &x rem &L IN group_carrier(unit_group(integer_mod_ring L))`,
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
              INTEGER_MOD_RING_CARRIER_REM; INT_COPRIME_LREM;
              GSYM num_coprime]);;

let MLXC_REM_CONG = prove
 (`!L x w c. w divides L /\ (x EXP c == 1) (mod w)
             ==> ((&x rem &L) pow c == &1) (mod &w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_TRANS THEN
  EXISTS_TAC `(&x:int) pow c` THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_CONG_POW THEN
    MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN
    EXISTS_TAC `&L:int` THEN
    ASM_REWRITE_TAC[INT_REM_MOD_SELF; GSYM num_divides];
    ASM_REWRITE_TAC[INT_OF_NUM_POW; GSYM num_congruent]]);;

(* ------------------------------------------------------------------------- *)
(* 1.10 The diamonds (FLT/cohlevel.ml): classes of natural numbers in        *)
(* the group H = cohcarrier_tw_units and in the diamonds at Tp; and the      *)
(* PAIR OF CLASSES at a prime v of Tp for an exponent u (prime to the        *)
(* product n of Tp, 1 modulo n DIV v): u1 = u modulo n and 1 modulo          *)
(* L DIV v, and d = u1^t with d d u1 in H, d and d u1 diamonds at Tp, and    *)
(* psi d = psi(u)^((p-1)/2), psi (d u1) = psi(u)^((p+1)/2): the two scalars  *)
(* of the relation of the twisted representation at an inertia element.      *)
(* ------------------------------------------------------------------------- *)

let MLXC_TW_UNITS_MEMBER = prove
 (`!p L (W:num->bool) v x m.
        coprime(x,L) /\ v divides L /\ coprime(m,p) /\
        (x EXP m == 1) (mod v) /\ (x == 1) (mod (L DIV v)) /\
        (!w. w IN W ==> w = v \/ w divides (L DIV v))
        ==> &x rem &L IN cohcarrier_tw_units p L W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[MLXC_REM_UNIT] THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLXC_REM_CONG THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `1` THEN CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    MATCH_MP_TAC MLXC_REM_CONG THEN REWRITE_TAC[EXP_1] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_DIV_SELF];
      MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `L DIV v` THEN
      ASM_REWRITE_TAC[]]]);;

let MLXC_TW_DIAMONDS_MEMBER = prove
 (`!L (Tp:num->bool) x.
        coprime(x,L) /\ (L DIV nproduct Tp I) divides L /\
        (x == 1) (mod (L DIV nproduct Tp I))
        ==> &x rem &L IN cohcarrier_tw_diamonds_at L Tp`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[MLXC_REM_UNIT] THEN
  MP_TAC(SPECL [`L:num`; `x:num`; `L DIV nproduct (Tp:num->bool) I`; `1`]
    MLXC_REM_CONG) THEN
  ASM_REWRITE_TAC[EXP_1; INT_POW_1]);;

let MLXC_DIAMOND_PAIR = prove
 (`!(r:R ring) (psi:int->R) p v L (Tp:num->bool) (W:num->bool) u.
        (!d. psi d IN ring_carrier r) /\
        (!d d'. (d == d') (mod &(nproduct Tp I)) ==> psi d = psi d') /\
        (!d d'. coprime(d,&(nproduct Tp I)) /\ coprime(d',&(nproduct Tp I))
                ==> psi (d * d') = ring_mul r (psi d) (psi d')) /\
        psi (&1) = ring_1 r /\
        (!d. coprime(d,&(nproduct Tp I))
             ==> ring_pow r (psi d) p = ring_1 r) /\
        prime p /\ ~(p = 2) /\ prime v /\ (v == 1) (mod p) /\ ~(L = 0) /\
        v divides nproduct Tp I /\ nproduct Tp I divides L /\
        coprime(v,L DIV v) /\ coprime(u,nproduct Tp I) /\
        (u == 1) (mod (nproduct Tp I DIV v)) /\
        (!w. w IN W ==> w = v \/ w divides (L DIV v))
        ==> ?u1 d.
              (u1 == 1) (mod (L DIV v)) /\ (u1 == u) (mod v) /\
              d IN group_carrier(unit_group(integer_mod_ring L)) /\
              ring_mul (integer_mod_ring L)
                (ring_mul (integer_mod_ring L) d d) (&u1 rem &L) IN
              cohcarrier_tw_units p L W /\
              d IN cohcarrier_tw_diamonds_at L Tp /\
              ring_mul (integer_mod_ring L) d (&u1 rem &L) IN
              cohcarrier_tw_diamonds_at L Tp /\
              psi d = ring_pow r (psi (&u)) ((p - 1) DIV 2) /\
              psi (ring_mul (integer_mod_ring L) d (&u1 rem &L)) =
              ring_pow r (psi (&u)) ((p + 1) DIV 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pcar")
   (CONJUNCTS_THEN2 (LABEL_TAC "pper") (CONJUNCTS_THEN2 (LABEL_TAC "pmul")
     (CONJUNCTS_THEN2 (LABEL_TAC "pone") (CONJUNCTS_THEN2 (LABEL_TAC "ppow")
       STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`p:num`; `v:num`; `L:num`; `nproduct (Tp:num->bool) I`;
                `u:num`] MLXC_DIAMOND_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:num` (X_CHOOSE_THEN `t:num`
   (X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `m:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "teq" o SYM)
           (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))))) THEN
  MAP_EVERY EXISTS_TAC [`u1:num`; `&(u1 EXP t) rem &L:int`] THEN
  REWRITE_TAC[INTEGER_MOD_RING; INT_MUL_REM; INT_OF_NUM_MUL] THEN
  SUBGOAL_THEN
   `u1 EXP t * u1 = u1 EXP (t + 1) /\
    (u1 EXP t * u1 EXP t) * u1 = u1 EXP (2 * t + 1)`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [REWRITE_TAC[EXP_ADD; EXP_1; MULT_2]; ALL_TAC] THEN
  ABBREV_TAC `n = nproduct (Tp:num->bool) I` THEN
  SUBGOAL_THEN
   `(v:num) divides L /\ (L DIV n) divides L /\ (L DIV n) divides (L DIV v)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[DIVIDES_TRANS];
      ASM_SIMP_TAC[DIVIDES_DIV_SELF];
      DISCH_TAC THEN ASM_SIMP_TAC[DIVIDES_DIVIDES_DIV] THEN
      UNDISCH_TAC `(n:num) divides L` THEN
      GEN_REWRITE_TAC LAND_CONV [DIVIDES_DIV_MULT] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      UNDISCH_TAC `(v:num) divides n` THEN
      SPEC_TAC(`L DIV n`,`k:num`) THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. coprime(u1 EXP k,L) /\ (u1 EXP k == 1) (mod (L DIV v)) /\
        (u1 EXP k == 1) (mod (L DIV n))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[COPRIME_LEXP] THEN CONJ_TAC THEN
    MATCH_MP_TAC CONG_EXP_1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `L DIV v` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLXC_REM_UNIT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLXC_TW_UNITS_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`v:num`; `m:num`] THEN
    ASM_REWRITE_TAC[EXP_EXP];
    MATCH_MP_TAC MLXC_TW_DIAMONDS_MEMBER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLXC_TW_DIAMONDS_MEMBER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLXC_PSI_REM_POW THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `n:num`; `c:num`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "teq" (ACCEPT_TAC o SYM);
    MATCH_MP_TAC MLXC_PSI_REM_POW THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `n:num`; `c:num`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "teq" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `~(p = 0)` MP_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ]; ARITH_TAC]]);;
(* ========================================================================= *)
(* PART 2. THE TAME DATA AT THE PRIMES OF Tp.                                *)
(* For every prime v of a set Tp of primes other than p: a place (Vq v,Mq v) *)
(* of qb over v, an element sgv v of its inertia group that generates it     *)
(* modulo p-th powers (QBAR_INERTIA_TAME_GENERATOR_POW_SUBRING at the        *)
(* exponent 1), and a Frobenius element frv v, which with the inertia group  *)
(* generates a dense subgroup of the decomposition group.                    *)
(* ========================================================================= *)

let ML_IAX_TAME = prove
 (parse_term
   ("!(qb:A ring) p (Tp:num->bool). qbar_setting qb /\\ prime p /\\ " ^
    "(!v. v IN Tp ==> prime v /\\ ~(v = p)) " ^
    "==> ?" ^ mlxc_tbinders ^ ". " ^ mlxc_tame),
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  W(fun (asl,w) ->
     let evs,allb = strip_exists w in
     let v,imp = dest_forall allb in
     let news = [`Vl:A->bool`; `Ml:A->bool`; `sl:A->A`; `fl:A->A`] in
     let imp' = subst (map2 (fun n e -> (n,mk_comb(e,v))) news evs) imp in
     SUBGOAL_THEN (mk_forall(v,list_mk_exists(news,imp'))) MP_TAC) THENL
   [ALL_TAC; REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN ACCEPT_TAC] THEN
  X_GEN_TAC `v:num` THEN
  ASM_CASES_TAC `(v:num) IN Tp` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p:num = v)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:num`]
    QBAR_VALUATION_LIES_OVER_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Vl:A->bool`; `Ml:A->bool`; `fl:A->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `Vl:A->bool`; `Ml:A->bool`; `v:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:num`; `Vl:A->bool`; `Ml:A->bool`; `p:num`]
    QBAR_INERTIA_TAME_GENERATOR_POW_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `1`) THEN REWRITE_TAC[EXP_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `sl:A->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Vl:A->bool`; `Ml:A->bool`; `sl:A->A`; `fl:A->A`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MLXC_QBAR_FROBENIUS_INERTIA_DENSE THEN
  EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 3. THE SLICE MAP OVER A COMPLETE LOCAL RING.                         *)
(* A representation rhoA of the Galois group of qb over a complete local     *)
(* Noetherian ring a with residue field k, lifting rb, with cyclotomic       *)
(* determinant, that satisfies at the inertia groups of the primes v of Tp   *)
(* the quadratic relation of the psi-quotient: its twist rho2 by the square  *)
(* root of the character psi o (exponent on the roots of unity of order the  *)
(* product of Tp) has at the tame generator sgv v the characteristic         *)
(* polynomial (X - 1)(X - xv v), xv v = psi at sgv v, and commutes there     *)
(* with its value at the Frobenius element frv v. So the universal property  *)
(* of the ring of slices (SCALAR_SLICES_UNIVERSAL) gives the map kap from    *)
(* the slices ring to a, whose image holds the entries of rhoA at sgv v and  *)
(* frv v.                                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 3.1 Algebra of matrices of size 2: an odd prime p and its two halves; a   *)
(* p-th root of unity x: x^((p+1)/2) is a square root of x with inverse      *)
(* x^((p-1)/2); the entries, the trace, the determinant and the discriminant *)
(* of a scalar multiple; the discriminant of a matrix (t + f1, f2, f3,       *)
(* t - f1).                                                                  *)
(* ------------------------------------------------------------------------- *)

let MLXC_ODD_PRIME_HALVES = prove
 (`!p. prime p /\ ~(p = 2)
       ==> ?hf. p = 2 * hf + 1 /\ (p - 1) DIV 2 = hf /\
                (p + 1) DIV 2 = hf + 1`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD p` MP_TAC THENL [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  REWRITE_TAC[ODD_EXISTS] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `hf:num` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE
   `SUC(2 * hf) = 2 * hf + 1 /\ (2 * hf + 1) - 1 = 2 * hf /\
    (2 * hf + 1) + 1 = 2 * (hf + 1)`] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ]);;

let MLXC_ROOT_HALF_POWERS = prove
 (`!(r:R ring) x p.
        prime p /\ ~(p = 2) /\ x IN ring_carrier r /\
        ring_pow r x p = ring_1 r
        ==> ring_mul r (ring_pow r x ((p + 1) DIV 2))
                       (ring_pow r x ((p + 1) DIV 2)) = x /\
            ring_mul r (ring_pow r x ((p - 1) DIV 2))
                       (ring_pow r x ((p + 1) DIV 2)) = ring_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` MLXC_ODD_PRIME_HALVES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `hf:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `p:num`)) THEN
  ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
  REWRITE_TAC[ARITH_RULE
   `(hf + 1) + (hf + 1) = SUC(2 * hf + 1) /\ hf + (hf + 1) = 2 * hf + 1`] THEN
  ASM_SIMP_TAC[ring_pow; RING_MUL_RID]);;

let MLXC_MAT2_SCALAR_MUL = prove
 (`!(r:A ring) c (m:A^2^2).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_scalar r c) m =
            ring_mat2 (ring_mul r c (m$1$1)) (ring_mul r c (m$1$2))
                      (ring_mul r c (m$2$1)) (ring_mul r c (m$2$2))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MAT2_COMPONENT]);;

let MLXC_MAT2_SCALED = prove
 (`!(r:A ring) z a b c d.
        z IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_add r (ring_mul r z a) (ring_mul r z d) =
            ring_mul r z (ring_add r a d) /\
            ring_sub r (ring_mul r (ring_mul r z a) (ring_mul r z d))
                       (ring_mul r (ring_mul r z b) (ring_mul r z c)) =
            ring_mul r (ring_mul r z z)
                       (ring_sub r (ring_mul r a d) (ring_mul r b c)) /\
            ring_sub r
             (ring_pow r (ring_add r (ring_mul r z a) (ring_mul r z d)) 2)
             (ring_mul r (ring_of_num r 4)
               (ring_sub r (ring_mul r (ring_mul r z a) (ring_mul r z d))
                           (ring_mul r (ring_mul r z b) (ring_mul r z c)))) =
            ring_mul r (ring_mul r z z)
             (ring_sub r (ring_pow r (ring_add r a d) 2)
               (ring_mul r (ring_of_num r 4)
                 (ring_sub r (ring_mul r a d) (ring_mul r b c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN RING_TAC);;

let MLXC_MAT2_PHI_DISC = prove
 (`!(r:A ring) t f1 f2 f3.
        t IN ring_carrier r /\ f1 IN ring_carrier r /\
        f2 IN ring_carrier r /\ f3 IN ring_carrier r
        ==> ring_sub r
             (ring_pow r (ring_add r (ring_add r t f1) (ring_sub r t f1)) 2)
             (ring_mul r (ring_of_num r 4)
               (ring_sub r (ring_mul r (ring_add r t f1) (ring_sub r t f1))
                           (ring_mul r f2 f3))) =
            ring_mul r (ring_of_num r 4)
             (ring_add r (ring_mul r f1 f1) (ring_mul r f2 f3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_TAC);;

(* A matrix whose reduction is the scalar matrix of the residue of z is z    *)
(* modulo the kernel.                                                        *)

let MLXC_MAT2_RESIDUE_SCALAR = prove
 (`!(a:R ring) (kf:K ring) h (x:R^2^2) z.
        ring_homomorphism (a,kf) h /\ ring_matrix a x /\
        z IN ring_carrier a /\
        ring_matrix_map h x = ring_matrix_scalar kf (h z)
        ==> ring_sub a (x$1$1) z IN ring_kernel (a,kf) h /\
            x$1$2 IN ring_kernel (a,kf) h /\
            x$2$1 IN ring_kernel (a,kf) h /\
            ring_sub a (x$2$2) z IN ring_kernel (a,kf) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2_EXPAND; RING_MATRIX_SCALAR_EQ_MAT2;
              RING_MAT2_EQ; ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[IN_RING_KERNEL_SUB] THEN
  ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM]);;

(* A multiplicative function from a group to a ring commutes with powers.    *)

let MLXC_CHARACTER_POW = prove
 (`!(G:C group) (r:R ring) (c:C->R).
        (!s. s IN group_carrier G ==> c s IN ring_carrier r) /\
        c (group_id G) = ring_1 r /\
        (!s t. s IN group_carrier G /\ t IN group_carrier G
               ==> c (group_mul G s t) = ring_mul r (c s) (c t))
        ==> !s. s IN group_carrier G
                ==> !m. c (group_pow G s m) = ring_pow r (c s) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:C` THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[group_pow; ring_pow; GROUP_POW]);;

(* The twist m2 of a matrix m by the square root h(c^((p+1)/2)) of h(c), c a *)
(* p-th root of unity: m is recovered with the inverse square root, and the  *)
(* trace, the determinant and the discriminant of m2 are those of m times    *)
(* the square root, h(c) and h(c).                                           *)

let MLXC_TWIST_BACK = prove
 (`!(r:R ring) (a:E ring) (h:R->E) p c (m:E^2^2) (m2:E^2^2).
        prime p /\ ~(p = 2) /\ ring_homomorphism (r,a) h /\
        c IN ring_carrier r /\ ring_pow r c p = ring_1 r /\
        ring_matrix a m /\
        m2 = ring_matrix_mul a
               (ring_matrix_scalar a (h (ring_pow r c ((p + 1) DIV 2)))) m
        ==> ring_matrix a m2 /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> m$i$j =
                       ring_mul a (h (ring_pow r c ((p - 1) DIV 2)))
                                  (m2$i$j)) /\
            ring_add a (m2$1$1) (m2$2$2) =
            ring_mul a (h (ring_pow r c ((p + 1) DIV 2)))
                       (ring_add a (m$1$1) (m$2$2)) /\
            ring_sub a (ring_mul a (m2$1$1) (m2$2$2))
                       (ring_mul a (m2$1$2) (m2$2$1)) =
            ring_mul a (h c)
                       (ring_sub a (ring_mul a (m$1$1) (m$2$2))
                                   (ring_mul a (m$1$2) (m$2$1))) /\
            ring_sub a
             (ring_pow a (ring_add a (m2$1$1) (m2$2$2)) 2)
             (ring_mul a (ring_of_num a 4)
               (ring_sub a (ring_mul a (m2$1$1) (m2$2$2))
                           (ring_mul a (m2$1$2) (m2$2$1)))) =
            ring_mul a (h c)
             (ring_sub a
               (ring_pow a (ring_add a (m$1$1) (m$2$2)) 2)
               (ring_mul a (ring_of_num a 4)
                 (ring_sub a (ring_mul a (m$1$1) (m$2$2))
                             (ring_mul a (m$1$2) (m$2$1)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:R->E) (ring_pow r c ((p + 1) DIV 2)) IN ring_carrier a /\
    h (ring_pow r c ((p - 1) DIV 2)) IN ring_carrier a /\
    h c IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  MP_TAC(ISPECL [`r:R ring`; `c:R`; `p:num`] MLXC_ROOT_HALF_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o AP_TERM `h:R->E`)) THEN
  FIRST_ASSUM(fun hom -> ASM_SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_MUL hom; MATCH_MP RING_HOMOMORPHISM_1 hom;
    RING_POW]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `m2:E^2^2`)) THEN
  ABBREV_TAC `z = (h:R->E) (ring_pow r c ((p + 1) DIV 2))` THEN
  ABBREV_TAC `w = (h:R->E) (ring_pow r c ((p - 1) DIV 2))` THEN
  ABBREV_TAC `hc = (h:R->E) c` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MLXC_MAT2_SCALAR_MUL] THEN
  REWRITE_TAC[RING_MATRIX_MAT2; FORALL_1_2_2; RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN
   `!x:E. x IN ring_carrier a ==> ring_mul a w (ring_mul a z x) = x`
  (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:E ring`; `z:E`; `(m:E^2^2)$1$1`; `(m:E^2^2)$1$2`;
                 `(m:E^2^2)$2$1`; `(m:E^2^2)$2$2`] MLXC_MAT2_SCALED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* 3.2 The twist of a representation rhoA over a ring a by the square root   *)
(* of a character cht with values in the p-th roots of unity of r (through   *)
(* h : r -> a): it is a representation, and it has the same reduction rb     *)
(* modulo a residue map pP to a domain k of characteristic p, since the      *)
(* only p-th root of unity of k is 1.                                        *)
(* ------------------------------------------------------------------------- *)

let MLXC_TWIST_REP =
  let apow = MATCH_MP RING_HOMOMORPHISM_POW
   (ASSUME `ring_homomorphism (r:R ring,k:K ring) (alg:R->K)`) in
  prove
 (`!(G:C group) (r:R ring) (k:K ring) (alg:R->K) (a:E ring) (h:R->E)
    (pP:E->K) (rb:C->K^2^2) (rhoA:C->E^2^2) (rho2:C->E^2^2) p (cht:C->R).
        prime p /\ ~(p = 2) /\ integral_domain k /\ ring_char k = p /\
        ring_homomorphism (r,a) h /\ ring_homomorphism (a,k) pP /\
        ring_homomorphism (r,k) alg /\
        (!c. c IN ring_carrier r ==> pP (h c) = alg c) /\
        group_homomorphism (G,general_linear_group a) rhoA /\
        (!s. s IN group_carrier G ==> ring_matrix_map pP (rhoA s) = rb s) /\
        (!s. s IN group_carrier G
             ==> cht s IN ring_carrier r /\
                 ring_pow r (cht s) p = ring_1 r) /\
        (!s t. s IN group_carrier G /\ t IN group_carrier G
               ==> cht (group_mul G s t) = ring_mul r (cht s) (cht t)) /\
        (!s. rho2 s =
             ring_matrix_mul a
              (ring_matrix_scalar a (h (ring_pow r (cht s) ((p + 1) DIV 2))))
              (rhoA s))
        ==> group_homomorphism (G,general_linear_group a) rho2 /\
            (!s. s IN group_carrier G
                 ==> ring_matrix_map pP (rho2 s) = rb s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `eh = (p + 1) DIV 2` THEN
  SUBGOAL_THEN
   `!s:C. s IN group_carrier G
          ==> ring_unit a ((h:R->E) (ring_pow r (cht s) eh))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_POW THEN
    MP_TAC(ISPECL [`r:R ring`; `(cht:C->R) s`; `p:num`] RING_UNIT_POW_EQ) THEN
    ASM_SIMP_TAC[RING_UNIT_1] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:C. s IN group_carrier G
          ==> (pP:E->K) ((h:R->E) (ring_pow r (cht s) eh)) = ring_1 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(alg:R->K) (cht (s:C)) = ring_1 k` ASSUME_TAC THENL
     [MATCH_MP_TAC MLXC_CHAR_POW_EQ_1 THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM apow] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_ONE; apow];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:C group`; `a:E ring`; `rhoA:C->E^2^2`;
                   `\s:C. (h:R->E) (ring_pow r (cht s) eh)`]
      MLXC_TWIST_HOMOMORPHISM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`s:C`; `t:C`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_POW] THEN
      MP_TAC(ISPECL [`r:R ring`; `a:E ring`; `h:R->E`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_POW];
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      ASM_REWRITE_TAC[FUN_EQ_THM]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `s:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((rhoA:C->E^2^2) s)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
    UNDISCH_TAC
     `group_homomorphism (G,general_linear_group a) (rhoA:C->E^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix k ((rb:C->K^2^2) s)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(rb:C->K^2^2) s = ring_matrix_map (pP:E->K) (rhoA s)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `a:E ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`a:E ring`; `k:K ring`; `pP:E->K`;
    `ring_matrix_scalar a ((h:R->E) (ring_pow r (cht (s:C)) eh)):E^2^2`;
    `(rhoA:C->E^2^2) s`] RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_SCALAR THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR
   (ASSUME `ring_homomorphism (a:E ring,k:K ring) pP`)] THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* 3.3 The twisted matrix at an inertia element. m a matrix of size 2 over a *)
(* with determinant 1 that satisfies the quadratic relation with the two     *)
(* scalars h(c^((p-1)/2)), h(c^((p+1)/2)), c a p-th root of unity of the     *)
(* domain r other than 1; m2 its twist by h(c^((p+1)/2)), with reduction 1   *)
(* under pP. Then m2 is 1 modulo the kernel of pP, has the trace 1 + h(c)    *)
(* and the determinant h(c), and its p-th power is 1.                        *)
(* ------------------------------------------------------------------------- *)

let MLXC_SIGMA_ALGEBRA = prove
 (parse_term
   ("!(r:R ring) (k:K ring) (a:E ring) (h:R->E) (pP:E->K) p c " ^
    "(m:E^2^2) (m2:E^2^2). " ^
    "prime p /\\ ~(p = 2) /\\ integral_domain r /\\ " ^
    "ring_homomorphism (r,a) h /\\ ring_homomorphism (a,k) pP /\\ " ^
    "c IN ring_carrier r /\\ ring_pow r c p = ring_1 r /\\ " ^
    "~(c = ring_1 r) /\\ " ^
    "ring_matrix a m /\\ ring_matrix_det a m = ring_1 a /\\ " ^
    "m2 = ring_matrix_mul a (ring_matrix_scalar a " ^
    "(h (ring_pow r c ((p + 1) DIV 2)))) m /\\ " ^
    "ring_matrix_map pP m2 = ring_matrix_1 k /\\ " ^
    mlxc_quad "a" "m:E^2^2" "((h:R->E) (ring_pow r c ((p - 1) DIV 2)))"
              "((h:R->E) (ring_pow r c ((p + 1) DIV 2)))" ^
    " ==> ring_matrix a m2 /\\ " ^
    "ring_sub a (m2$1$1) (ring_1 a) IN ring_kernel (a,k) pP /\\ " ^
    "m2$1$2 IN ring_kernel (a,k) pP /\\ " ^
    "m2$2$1 IN ring_kernel (a,k) pP /\\ " ^
    "ring_sub a (m2$2$2) (ring_1 a) IN ring_kernel (a,k) pP /\\ " ^
    "ring_add a (m2$1$1) (m2$2$2) = ring_add a (ring_1 a) (h c) /\\ " ^
    "ring_sub a (ring_mul a (m2$1$1) (m2$2$2)) " ^
    "(ring_mul a (m2$1$2) (m2$2$1)) = h c /\\ " ^
    "group_pow (general_linear_group a) m2 p = ring_matrix_1 a"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `a:E ring`; `h:R->E`; `p:num`; `c:R`;
                 `m:E^2^2`; `m2:E^2^2`] MLXC_TWIST_BACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `m2:E^2^2`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "tr" o SYM)
     (CONJUNCTS_THEN2 (LABEL_TAC "dt" o SYM) (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `(m:E^2^2)$1$1 IN ring_carrier a /\ m$1$2 IN ring_carrier a /\
    m$2$1 IN ring_carrier a /\ m$2$2 IN ring_carrier a /\
    (m2:E^2^2)$1$1 IN ring_carrier a /\ m2$1$2 IN ring_carrier a /\
    m2$2$1 IN ring_carrier a /\ m2$2$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_matrix a (m2:E^2^2)`; `ring_matrix a (m:E^2^2)`] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:R->E) (ring_pow r c ((p + 1) DIV 2)) IN ring_carrier a /\
    h (ring_pow r c ((p - 1) DIV 2)) IN ring_carrier a /\
    h c IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul a ((h:R->E) (ring_pow r c ((p - 1) DIV 2)))
               (h (ring_pow r c ((p + 1) DIV 2))) = ring_1 a /\
    ring_mul a (h (ring_pow r c ((p + 1) DIV 2)))
               (h (ring_pow r c ((p + 1) DIV 2))) = h c`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `c:R`; `p:num`] MLXC_ROOT_HALF_POWERS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o AP_TERM `h:R->E`)) THEN
    MP_TAC(ISPECL [`r:R ring`; `a:E ring`; `h:R->E`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`r:R ring`; `a:E ring`; `h:R->E`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_POW]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `z = (h:R->E) (ring_pow r c ((p + 1) DIV 2))` THEN
  ABBREV_TAC `w = (h:R->E) (ring_pow r c ((p - 1) DIV 2))` THEN
  ABBREV_TAC `hc = (h:R->E) c` THEN
  SUBGOAL_THEN `ring_mul a (z:E) w = ring_1 a` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:E ring`; `m:E^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`a:E ring`; `(m:E^2^2)$1$1`; `(m:E^2^2)$1$2`;
                 `(m:E^2^2)$2$1`; `(m:E^2^2)$2$2`; `w:E`; `z:E`]
    MLXC_MAT2_QUADRATIC_TRACE) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_add a ((m2:E^2^2)$1$1) (m2$2$2) = ring_add a (ring_1 a) hc /\
    ring_sub a (ring_mul a (m2$1$1) (m2$2$2))
               (ring_mul a (m2$1$2) (m2$2$1)) = hc`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "tr" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "dt" (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_MUL_RID];
    ALL_TAC] THEN
  REMOVE_THEN "tr" (K ALL_TAC) THEN REMOVE_THEN "dt" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`a:E ring`; `(m2:E^2^2)$1$1`; `(m2:E^2^2)$1$2`;
                 `(m2:E^2^2)$2$1`; `(m2:E^2^2)$2$2`; `hc:E`; `p:num`]
    MLXC_MAT2_PSI_POW_EQ_1) THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:R ring`; `a:E ring`; `h:R->E`; `c:R`; `p:num`]
      MLXC_GEOM_SUM_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `c:R`; `p:num`]
      MLXC_GEOM_SUM_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`a:E ring`; `k:K ring`; `pP:E->K`; `m2:E^2^2`]
    MLXC_MAT2_RESIDUE_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* 3.4 The twisted matrix at a Frobenius element at v = 1 mod p. m a matrix  *)
(* of size 2 over a with determinant v, m2 its twist by h(c^((p+1)/2)), c a  *)
(* p-th root of unity of r, with a scalar reduction c0 under pP. Then        *)
(* det m2 = h(c v), the residue of c v is 1 = c0^2, and c v has a square     *)
(* root alv in r with residue c0 (r complete, 2 a unit): m2 is the scalar    *)
(* h(alv) modulo the kernel of pP and det m2 = h(alv^2).                     *)
(* ------------------------------------------------------------------------- *)

let MLXC_PHI_ALGEBRA =
  let ahom = ASSUME `ring_homomorphism (r:R ring,k:K ring) (alg:R->K)` in
  let apow = MATCH_MP RING_HOMOMORPHISM_POW ahom
  and anum = MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM ahom
  and amul = MATCH_MP RING_HOMOMORPHISM_MUL ahom in
  prove
 (`!(r:R ring) (k:K ring) (alg:R->K) (a:E ring) (h:R->E) (pP:E->K) p c v c0
    (m:E^2^2) (m2:E^2^2).
        prime p /\ ~(p = 2) /\ field k /\ ring_char k = p /\
        (v == 1) (mod p) /\
        residue_map (r,k) alg /\
        adically_complete r (ring_kernel (r,k) alg) /\
        ring_unit r (ring_of_num r 2) /\
        ring_homomorphism (r,a) h /\ ring_homomorphism (a,k) pP /\
        (!x. x IN ring_carrier r ==> pP (h x) = alg x) /\
        c IN ring_carrier r /\ ring_pow r c p = ring_1 r /\
        ring_matrix a m /\ ring_matrix_det a m = ring_of_num a v /\
        m2 = ring_matrix_mul a
               (ring_matrix_scalar a (h (ring_pow r c ((p + 1) DIV 2)))) m /\
        c0 IN ring_carrier k /\
        ring_matrix_map pP m2 = ring_matrix_scalar k c0
        ==> ?alv. ring_unit r alv /\ ring_matrix a m2 /\
                  ring_sub a (m2$1$1) (h alv) IN ring_kernel (a,k) pP /\
                  m2$1$2 IN ring_kernel (a,k) pP /\
                  m2$2$1 IN ring_kernel (a,k) pP /\
                  ring_sub a (m2$2$2) (h alv) IN ring_kernel (a,k) pP /\
                  ring_sub a (ring_mul a (m2$1$1) (m2$2$2))
                             (ring_mul a (m2$1$2) (m2$2$1)) =
                  h (ring_pow r alv 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `a:E ring`; `h:R->E`; `p:num`; `c:R`;
                 `m:E^2^2`; `m2:E^2^2`] MLXC_TWIST_BACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `m2:E^2^2`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "dt" o SYM)
     (K ALL_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  SUBGOAL_THEN
   `(m:E^2^2)$1$1 IN ring_carrier a /\ m$1$2 IN ring_carrier a /\
    m$2$1 IN ring_carrier a /\ m$2$2 IN ring_carrier a /\
    (m2:E^2^2)$1$1 IN ring_carrier a /\ m2$1$2 IN ring_carrier a /\
    m2$2$1 IN ring_carrier a /\ m2$2$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_matrix a (m2:E^2^2)`; `ring_matrix a (m:E^2^2)`] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:E ring`; `m:E^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_sub a (ring_mul a ((m2:E^2^2)$1$1) (m2$2$2))
               (ring_mul a (m2$1$2) (m2$2$1)) =
    (h:R->E) (ring_mul r c (ring_of_num r v))`
  (LABEL_TAC "d2") THENL
   [REMOVE_THEN "dt" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:R ring`; `a:E ring`; `h:R->E`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_OF_NUM]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  REMOVE_THEN "dt" (K ALL_TAC) THEN
  FIRST_ASSUM(MP_TAC o check (mlxc_has "ring_matrix_map")) THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2_EXPAND; RING_MATRIX_SCALAR_EQ_MAT2;
              RING_MAT2_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (c0:K) c0 = (alg:R->K) (ring_mul r c (ring_of_num r v))`
  ASSUME_TAC THENL
   [REMOVE_THEN "d2" (MP_TAC o AP_TERM `pP:E->K`) THEN
    MP_TAC(ISPECL [`a:E ring`; `k:K ring`; `pP:E->K`]
      RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`a:E ring`; `k:K ring`; `pP:E->K`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun mth -> DISCH_THEN(fun sth -> ASM_SIMP_TAC
     [mth; sth; RING_MUL; RING_OF_NUM; RING_MUL_LZERO; RING_0;
      RING_SUB_RZERO])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(alg:R->K) (ring_mul r c (ring_of_num r v)) = ring_1 k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(alg:R->K) c = ring_1 k` ASSUME_TAC THENL
     [MATCH_MP_TAC MLXC_CHAR_POW_EQ_1 THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      ASM_SIMP_TAC[GSYM apow] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[amul; anum; RING_OF_NUM; RING_MUL_LID] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c0:K = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPEC `k:K ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_mul k (c0:K) c0`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?al:R. al IN ring_carrier r /\ ring_unit r al /\
           ring_mul r al al = ring_mul r c (ring_of_num r v) /\
           (alg:R->K) al = c0`
  (X_CHOOSE_THEN `alv:R` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`r:R ring`; `k:K ring`; `alg:R->K`;
                   `ring_mul r (c:R) (ring_of_num r v)`; `c0:K`]
      MLXC_SQRT_RESIDUE) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:E ring`; `k:K ring`; `pP:E->K`; `m2:E^2^2`;
                 `(h:R->E) alv`] MLXC_MAT2_RESIDUE_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    STRIP_TAC] THEN
  EXISTS_TAC `alv:R` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* 3.5 Inertia elements and Frobenius elements lie in the Galois group. The  *)
(* tame relation when q = 1 mod p and the image of the inertia element t has *)
(* p-th power 1: r(t)^q = r(t), so r(t) and r(f) commute.                    *)
(* ------------------------------------------------------------------------- *)

let MLXC_INERTIA_IN_GALOIS = prove
 (`!(k:A ring) v m t.
        t IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> t IN group_carrier(galois_group(subfield_generated k {},k) I)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[inertia_group] THEN
  MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let MLXC_FROBENIUS_IN_GALOIS = prove
 (`!(k:A ring) v m q f.
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> f IN group_carrier(galois_group(subfield_generated k {},k) I)`,
  REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let MLXC_TAME_COMMUTE = prove
 (`!(k:A ring) (a:R ring) (kf:K ring) (h:R->K) (r:(A->A)->R^2^2)
    p q v m f t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        residue_map (a,kf) h /\
        adically_complete a (ring_kernel (a,kf) h) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r /\
        prime p /\ ring_of_num a p IN ring_kernel (a,kf) h /\
        prime q /\ ~(p = q) /\ (q == 1) (mod p) /\
        valuation_lies_over k (v,m) q /\
        (!gi. gi IN group_carrier
                    (inertia_group(subfield_generated k {},k) I
                       (subring_generated k v) m)
              ==> ring_matrix_map h (r gi) = ring_matrix_1 kf) /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f /\
        t IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m) /\
        group_pow (general_linear_group a) (r t) p = ring_matrix_1 a
        ==> ring_matrix_mul a (r t) (r f) = ring_matrix_mul a (r f) (r t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:R ring`; `kf:K ring`; `h:R->K`;
                 `r:(A->A)->R^2^2`; `p:num`; `q:num`; `v:A->bool`;
                 `m:A->bool`; `f:A->A`; `t:A->A`] MLXC_TAME_RELATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `GLa = general_linear_group (a:R ring):(R^2^2)group` THEN
  SUBGOAL_THEN `ring_matrix_1 a:R^2^2 = group_id GLa` SUBST_ALL_TAC THENL
   [EXPAND_TAC "GLa" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:(A->A)->R^2^2) f IN group_carrier GLa /\ r t IN group_carrier GLa`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (mlxc_has "group_homomorphism")) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC(CONJUNCT1 th)) THENL
     [MATCH_MP_TAC MLXC_FROBENIUS_IN_GALOIS THEN ASM_MESON_TAC[];
      MATCH_MP_TAC MLXC_INERTIA_IN_GALOIS THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow GLa ((r:(A->A)->R^2^2) t) q = r t` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `p:num`] CONG_TO_1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cq:num` SUBST1_TAC) THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_MUL; GROUP_POW_1; GROUP_POW_ID;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul GLa ((r:(A->A)->R^2^2) t) (r f) = group_mul GLa (r f) (r t)`
  MP_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID;
                 GROUP_MUL; GROUP_INV];
    EXPAND_TAC "GLa" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* 3.6 The character psi o (exponent on the n-th roots of unity), n the      *)
(* product of Tp, is not 1 at a tame generator sg of the inertia group at a  *)
(* place over v in Tp, when psi d <> 1 for some d = 1 mod n DIV v: the       *)
(* inertia group holds an element with exponent d on the v-th roots of unity *)
(* (QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER), whose exponent on the n-th     *)
(* roots of unity is d modulo n (MLXC_INERTIA_EXPONENT); it is a power of sg *)
(* times p-th powers, and the character has order p.                         *)
(* ------------------------------------------------------------------------- *)

let MLXC_GALOIS_GROUP_OPS = prove
 (`(!(h:A->B) k l. group_id(galois_group(k,l) h) = I) /\
   (!(h:A->B) k l. group_mul(galois_group(k,l) h) = (o))`,
  REWRITE_TAC[GALOIS_GROUP]);;

let MLXC_TAME_CHARACTER_NONTRIVIAL = prove
 (`!(qb:A ring) (r:R ring) (psi:int->R) p (Tp:num->bool) v Vl Ml sg.
        qbar_setting qb /\ FINITE Tp /\ (!w. w IN Tp ==> prime w) /\
        v IN Tp /\
        (!d. psi d IN ring_carrier r) /\
        (!d d'. (d == d') (mod &(nproduct Tp I)) ==> psi d = psi d') /\
        (!d d'. coprime(d,&(nproduct Tp I)) /\ coprime(d',&(nproduct Tp I))
                ==> psi (d * d') = ring_mul r (psi d) (psi d')) /\
        psi (&1) = ring_1 r /\
        (!d. coprime(d,&(nproduct Tp I))
             ==> ring_pow r (psi d) p = ring_1 r) /\
        (?d. coprime(d,&(nproduct Tp I)) /\
             (d == &1) (mod &(nproduct Tp I DIV v)) /\
             ~(psi d = ring_1 r)) /\
        valuation_lies_over qb (Vl,Ml) v /\
        sg IN group_carrier
               (inertia_group (subfield_generated qb {},qb) I
                  (subring_generated qb Vl) Ml) /\
        (!t. t IN group_carrier
                   (inertia_group (subfield_generated qb {},qb) I
                      (subring_generated qb Vl) Ml)
             ==> ?(j:num) x w.
                   x IN group_carrier
                         (inertia_group (subfield_generated qb {},qb) I
                            (subring_generated qb Vl) Ml) /\
                   w IN group_carrier
                         (inertia_group (subfield_generated qb {},qb) I
                            (subring_generated qb Vl) Ml) /\
                   t = group_mul (galois_group (subfield_generated qb {},qb) I)
                        (group_mul
                          (galois_group (subfield_generated qb {},qb) I)
                          (group_pow
                            (galois_group (subfield_generated qb {},qb) I)
                            sg j)
                          (group_pow
                            (galois_group (subfield_generated qb {},qb) I)
                            x p))
                        (group_pow
                          (galois_group (subfield_generated qb {},qb) I) w p))
        ==> ~(psi (cyclotomic_character qb (nproduct Tp I) sg) = ring_1 r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pcar") (CONJUNCTS_THEN2 (LABEL_TAC "pper")
       (CONJUNCTS_THEN2 (LABEL_TAC "pmul") (CONJUNCTS_THEN2 (LABEL_TAC "pone")
         (CONJUNCTS_THEN2 (LABEL_TAC "ppow") (CONJUNCTS_THEN2
           (X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC)
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
             (LABEL_TAC "tame"))))))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  ABBREV_TAC `n = nproduct (Tp:num->bool) I` THEN
  MP_TAC(SPEC `Tp:num->bool` MLXC_NPRODUCT_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `v:num` o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime v /\ ~(v = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:A->A. t IN group_carrier
                   (inertia_group (subfield_generated qb {},qb) I
                      (subring_generated qb Vl) Ml)
             ==> t IN group_carrier
                       (galois_group (subfield_generated qb {},qb) I)`
  (LABEL_TAC "ig") THENL [MESON_TAC[MLXC_INERTIA_IN_GALOIS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `r:R ring`; `psi:int->R`; `p:num`; `n:num`]
    MLXC_PSI_CYCLO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
   (LABEL_TAC "c2") (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4")))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `n:num`] MLXC_CYCLO_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ce" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`qb:A ring`; `Vl:A->bool`; `Ml:A->bool`; `v:num`; `1`;
                 `d rem &v`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; EXP_1] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                INTEGER_MOD_RING_CARRIER_REM; INT_COPRIME_LREM] THEN
    UNDISCH_TAC `coprime(d:int,&n)` THEN UNDISCH_TAC `(v:num) divides n` THEN
    REWRITE_TAC[num_divides] THEN
    SPEC_TAC(`&n:int`,`nn:int`) THEN SPEC_TAC(`&v:int`,`vn:int`) THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(X_CHOOSE_THEN `gi:A->A` STRIP_ASSUME_TAC)] THEN
  MLXC_INST_THEN "ig" [`gi:A->A`] ASSUME_TAC THEN
  ABBREV_TAC `w = num_of_int (cyclotomic_character (qb:A ring) n gi)` THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier qb /\ ring_pow qb z n = ring_1 qb
          ==> gi z = ring_pow qb z w`
  (LABEL_TAC "gw") THENL
   [MLXC_INST_THEN "ce" [`gi:A->A`] (MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:num`; `Vl:A->bool`; `Ml:A->bool`; `n:num`;
                 `gi:A->A`; `w:num`] MLXC_INERTIA_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow qb (z1:A) v = ring_1 qb` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow qb (z1:A) n = ring_1 qb` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:num) divides n` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:num` SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(num_of_int (d rem &v) == w) (mod v)` ASSUME_TAC THENL
   [MLXC_INST_THEN "gw" [`z1:A`] MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z1:A` o check (fun th ->
      is_forall(concl th) && mlxc_has "rem" th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_EQ_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&w:int == d) (mod &v)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `d rem &v` THEN
    REWRITE_TAC[INT_REM_MOD_SELF] THEN
    SUBGOAL_THEN `d rem &v = &(num_of_int (d rem &v))` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM num_congruent] THEN
    ONCE_REWRITE_TAC[CONG_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&w:int == d) (mod &n)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&n:int = &v * &(n DIV v)` SUBST1_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN CONV_TAC SYM_CONV THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT];
      ALL_TAC] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!x y a b:int. coprime(a,b) /\ (x == y) (mod a) /\ (x == y) (mod b)
                    ==> (x == y) (mod (a * b))`) THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      MATCH_MP_TAC(INTEGER_RULE
       `!x y m:int. (x == &1) (mod m) /\ (y == &1) (mod m)
                    ==> (x == y) (mod m)`) THEN
      ASM_REWRITE_TAC[GSYM num_congruent]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:int->R) (cyclotomic_character (qb:A ring) n gi) = psi d`
  ASSUME_TAC THENL
   [MLXC_INST_THEN "c3" [`gi:A->A`; `w:num`] (SUBST1_TAC o SYM) THEN
    USE_THEN "pper" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t:A->A.
        s IN group_carrier (galois_group (subfield_generated qb {},qb) I) /\
        t IN group_carrier (galois_group (subfield_generated qb {},qb) I)
        ==> (psi:int->R)
             (cyclotomic_character qb n
               (group_mul (galois_group (subfield_generated qb {},qb) I)
                          s t)) =
            ring_mul r (psi (cyclotomic_character qb n s))
                       (psi (cyclotomic_character qb n t))`
  (LABEL_TAC "cm") THENL
   [REWRITE_TAC[MLXC_GALOIS_GROUP_OPS] THEN USE_THEN "c2" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (subfield_generated (qb:A ring) {},qb) I`; `r:R ring`;
    `\s:A->A. (psi:int->R) (cyclotomic_character (qb:A ring) n s)`]
   MLXC_CHARACTER_POW) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[MLXC_GALOIS_GROUP_OPS] THEN USE_THEN "c4" ACCEPT_TAC;
      USE_THEN "cm" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "cp")] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(sg:A->A) IN
    group_carrier (galois_group (subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MLXC_INST_THEN "tame" [`gi:A->A`] MP_TAC THEN
  REWRITE_TAC[NOT_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `x:A->A`; `y:A->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o AP_TERM
     `\s:A->A. (psi:int->R) (cyclotomic_character (qb:A ring) n s)`))) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(x:A->A) IN
    group_carrier (galois_group (subfield_generated qb {},qb) I) /\
    (y:A->A) IN
    group_carrier (galois_group (subfield_generated qb {},qb) I)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_MUL; RING_POW_ONE; RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* 3.7 The slices map. For every v of Tp two commuting matrices ma v, mb v   *)
(* of size 2 over the complete local ring a: ma v is 1 modulo the kernel of  *)
(* pP with trace 1 + h(xv v) and determinant h(xv v), mb v is the scalar     *)
(* h(alv v) modulo the kernel with determinant h(alv v ^ 2). The universal   *)
(* property of the ring of slices over Tp without free variables             *)
(* (SCALAR_SLICES_UNIVERSAL) gives kap with the slice matrices going to      *)
(* ma v, mb v. So the entries of ma v, mb v lie in the image of kap; kap of  *)
(* the discriminant 4 (f1^2 + f2 f3) at v is the discriminant of mb v; the   *)
(* slices ring is not trivial (kap is a homomorphism to a local ring), hence *)
(* complete local (POWSER_QUOTIENT_COMPLETE_LOCAL) with the residue map pP o *)
(* kap.                                                                      *)
(* ------------------------------------------------------------------------- *)

let MLXC_SLICES_MAP = prove
 (parse_term
   ("!(r:R ring) (k:K ring) (alg:R->K) (a:E ring) (h:R->E) (pP:E->K) " ^
    "(Tp:num->bool) (xv:num->R) (alv:num->R) (ma:num->E^2^2) " ^
    "(mb:num->E^2^2). " ^
    "field k /\\ ring_homomorphism (r,k) alg /\\ " ^
    "IMAGE alg (ring_carrier r) = ring_carrier k /\\ ia2_ca_hyp r /\\ " ^
    "FINITE Tp /\\ ring_homomorphism (r,a) h /\\ residue_map (a,k) pP /\\ " ^
    "adically_complete a (ring_kernel (a,k) pP) /\\ " ^
    "(!c. c IN ring_carrier r ==> pP (h c) = alg c) /\\ " ^
    "(!v. v IN Tp ==> " ^
    mlxc_pv "((ma:num->E^2^2) v)" "((mb:num->E^2^2) v)"
            "((alv:num->R) v)" ^ ") " ^
    "==> ?(kap:" ^ mlxc_c0 ^ "->E) pb. " ^
    "residue_map (" ^ mlxc_bloc ^ ",k) pb /\\ " ^
    "adically_complete " ^ mlxc_bloc ^ " (ring_kernel (" ^ mlxc_bloc ^
    ",k) pb) /\\ ring_homomorphism (" ^ mlxc_bloc ^ ",a) kap /\\ " ^
    "(!c. c IN ring_carrier r ==> kap " ^ mlxc_iot "c" ^ " = h c) /\\ " ^
    "(!c x. c IN ring_carrier r /\\ x IN IMAGE kap (ring_carrier " ^
    mlxc_bloc ^ ") ==> ring_mul a (h c) x IN IMAGE kap (ring_carrier " ^
    mlxc_bloc ^ ")) /\\ " ^
    "(!y. y IN ring_carrier " ^ mlxc_bloc ^ " ==> pP (kap y) = pb y) /\\ " ^
    "(!v i j. v IN Tp /\\ 1 <= i /\\ i <= 2 /\\ 1 <= j /\\ j <= 2 " ^
    "==> ma v$i$j IN IMAGE kap (ring_carrier " ^ mlxc_bloc ^ ") /\\ " ^
    "mb v$i$j IN IMAGE kap (ring_carrier " ^ mlxc_bloc ^ ")) /\\ " ^
    "(!v. v IN Tp ==> kap " ^ mlxc_dcf "v" ^ " = " ^
    mlxc_disc2 "a" "(mb:num->E^2^2) v" ^ ")"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ia2_ca_hyp]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_ideal a (ring_kernel (a:E ring,k:K ring) pP)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC (parse_term ("s0 = " ^ mlxc_s0)) THEN
  ABBREV_TAC
   `jr = ideal_generated (powser_ring (r:R ring) (s0:num#num->bool))
         (UNIONS {slice_relations r ((xv:num->R) a) (\i. a,i) | a IN Tp})` THEN
  ABBREV_TAC
   `bl = scalar_slices_ring (r:R ring) (s0:num#num->bool) Tp
           (xv:num->R) (\v i. v,i)` THEN
  ABBREV_TAC
   `qc = ring_coset (powser_ring (r:R ring) (s0:num#num->bool)) jr` THEN
  SUBGOAL_THEN
   `quotient_ring (powser_ring (r:R ring) (s0:num#num->bool)) jr = bl`
  (LABEL_TAC "bq") THENL
   [MAP_EVERY EXPAND_TAC ["bl"; "jr"] THEN REWRITE_TAC[scalar_slices_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (r:R ring) (s0:num#num->bool)) jr`
  ASSUME_TAC THENL
   [EXPAND_TAC "jr" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (r:R ring) (s0:num#num->bool)`;
                 `jr:((num#num->num)->R)->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (powser_ring (r:R ring) (s0:num#num->bool))
        ==> (qc:((num#num->num)->R)->((num#num->num)->R)->bool) x IN
            ring_carrier bl`
  (LABEL_TAC "qin") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (r:R ring) (s0:num#num->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (s0:num#num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(Tp:num->bool) CROSS (1..6)` THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN EXPAND_TAC "s0" THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ; IN_CROSS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v i. v IN Tp /\ i IN 1..6 ==> (v:num,i:num) IN s0`
  (LABEL_TAC "smem") THENL
   [EXPAND_TAC "s0" THEN REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r
         ==> (qc:((num#num->num)->R)->((num#num->num)->R)->bool)
               (poly_const r c) IN ring_carrier bl) /\
    (!v i. v IN Tp /\ i IN 1..6
           ==> qc (poly_var r (v:num,i:num)) IN ring_carrier bl)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN USE_THEN "qin" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `a:E ring`; `ring_kernel (a:E ring,k:K ring) pP`; `h:R->E`;
    `s0:num#num->bool`; `Tp:num->bool`; `xv:num->R`;
    `\v:num. ring_pow r ((alv:num->R) v) 2`; `alv:num->R`;
    `\(v:num) (i:num). v,i`;
    `\v:num. ((ma:num->E^2^2) v)$1$1`; `\v:num. ((ma:num->E^2^2) v)$1$2`;
    `\v:num. ((ma:num->E^2^2) v)$2$1`; `\v:num. ((ma:num->E^2^2) v)$2$2`;
    `\v:num. ((mb:num->E^2^2) v)$1$1`; `\v:num. ((mb:num->E^2^2) v)$1$2`;
    `\v:num. ((mb:num->E^2^2) v)$2$1`; `\v:num. ((mb:num->E^2^2) v)$2$2`;
    `bl:(((num#num->num)->R)->bool)ring`;
    `qc:((num#num->num)->R)->((num#num->num)->R)->bool`]
   SCALAR_SLICES_UNIVERSAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      EXPAND_TAC "s0" THEN
      REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
      MESON_TAC[];
      REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (fun th ->
        is_forall(concl th) && mlxc_has "ring_matrix_mul" th)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `((ma:num->E^2^2) v)$1$1 IN ring_carrier a /\
        (ma v)$1$2 IN ring_carrier a /\ (ma v)$2$1 IN ring_carrier a /\
        (ma v)$2$2 IN ring_carrier a /\
        ((mb:num->E^2^2) v)$1$1 IN ring_carrier a /\
        (mb v)$1$2 IN ring_carrier a /\ (mb v)$2$1 IN ring_carrier a /\
        (mb v)$2$2 IN ring_carrier a`
      STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`ring_matrix a ((mb:num->E^2^2) v)`;
          `ring_matrix a ((ma:num->E^2^2) v)`] THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2] THEN
      REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:(((num#num->num)->R)->bool)->E`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kc")
     (CONJUNCTS_THEN2 (LABEL_TAC "km") (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier bl
        ==> (kap:(((num#num->num)->R)->bool)->E) x IN ring_carrier a`
  (LABEL_TAC "kin") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `bl:(((num#num->num)->R)->bool)ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN Tp
        ==> (qc:((num#num->num)->R)->((num#num->num)->R)->bool)
             (slice_trace r (ring_pow r ((alv:num->R) v) 2) (alv v)
                          (\i. v,i)) IN ring_carrier bl /\
            ring_matrix bl
             (slice_sigma bl (qc (poly_const r ((xv:num->R) v)))
                (qc (poly_var r (v,1))) (qc (poly_var r (v,2)))
                (qc (poly_var r (v,3)))) /\
            ring_matrix bl
             (slice_phi bl
                (qc (slice_trace r (ring_pow r (alv v) 2) (alv v) (\i. v,i)))
                (qc (poly_var r (v,4))) (qc (poly_var r (v,5)))
                (qc (poly_var r (v,6)))) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> ((ma:num->E^2^2) v)$i$j =
                       (kap:(((num#num->num)->R)->bool)->E)
                        ((slice_sigma bl (qc (poly_const r (xv v)))
                            (qc (poly_var r (v,1))) (qc (poly_var r (v,2)))
                            (qc (poly_var r (v,3))))$i$j) /\
                       ((mb:num->E^2^2) v)$i$j =
                       kap
                        ((slice_phi bl
                            (qc (slice_trace r (ring_pow r (alv v) 2) (alv v)
                                             (\i. v,i)))
                            (qc (poly_var r (v,4))) (qc (poly_var r (v,5)))
                            (qc (poly_var r (v,6))))$i$j))`
  (LABEL_TAC "ent") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (fun th ->
      is_forall(concl th) && mlxc_has "ring_matrix_mul" th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                         ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    SUBGOAL_THEN
     `(qc:((num#num->num)->R)->((num#num->num)->R)->bool)
       (slice_trace r (ring_pow r ((alv:num->R) v) 2) (alv v) (\i. v,i)) IN
      ring_carrier bl`
    ASSUME_TAC THENL
     [USE_THEN "qin" MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `s0:num#num->bool`;
                     `ring_pow r ((alv:num->R) v) 2`; `(alv:num->R) v`;
                     `\i:num. (v:num),i`] SLICE_TRACE) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[IN_NUMSEG; ARITH]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(qc:((num#num->num)->R)->((num#num->num)->R)->bool)
       (poly_const r ((xv:num->R) v)) IN ring_carrier bl /\
      qc (poly_var r (v:num,1)) IN ring_carrier bl /\
      qc (poly_var r (v,2)) IN ring_carrier bl /\
      qc (poly_var r (v,3)) IN ring_carrier bl /\
      qc (poly_var r (v,4)) IN ring_carrier bl /\
      qc (poly_var r (v,5)) IN ring_carrier bl /\
      qc (poly_var r (v,6)) IN ring_carrier bl`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_NUMSEG; ARITH]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[slice_sigma; slice_phi; RING_MATRIX_MAT2] THEN
      ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_DIV; RING_1; RING_OF_NUM];
      ALL_TAC] THEN
    STRIP_TAC THEN
    MLXC_INST_THEN "km" [`v:num`] (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_ring bl /\
    adically_complete bl
     {x | x IN ring_carrier bl /\
          ~ring_unit (bl:(((num#num->num)->R)->bool)ring) x}`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `s0:num#num->bool`;
                   `jr:((num#num->num)->R)->bool`]
      POWSER_QUOTIENT_COMPLETE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`powser_ring (r:R ring) (s0:num#num->bool)`;
                   `jr:((num#num->num)->R)->bool`] TRIVIAL_QUOTIENT_RING) THEN
    ASM_REWRITE_TAC[PROPER_IDEAL; TRIVIAL_RING_10] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:K ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`bl:(((num#num->num)->R)->bool)ring`; `a:E ring`;
                   `kap:(((num#num->num)->R)->bool)->E`]
      RING_HOMOMORPHISM_1) THEN
    MP_TAC(ISPECL [`bl:(((num#num->num)->R)->bool)ring`; `a:E ring`;
                   `kap:(((num#num->num)->R)->bool)->E`]
      RING_HOMOMORPHISM_0) THEN
    MP_TAC(ISPECL [`a:E ring`; `k:K ring`; `pP:E->K`]
      RING_HOMOMORPHISM_1) THEN
    MP_TAC(ISPECL [`a:E ring`; `k:K ring`; `pP:E->K`]
      RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_epimorphism (bl,k)
     ((pP:E->K) o (kap:(((num#num->num)->R)->bool)->E))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_epimorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `a:E ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `a:E ring` THEN ASM_SIMP_TAC[];
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o check
       (fun th -> is_eq(concl th) && mlxc_has "IMAGE" th)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `c:R` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE; o_THM] THEN
      EXISTS_TAC
       `(qc:((num#num->num)->R)->((num#num->num)->R)->bool)
         (poly_const r c)` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `residue_map (bl,k) ((pP:E->K) o (kap:(((num#num->num)->R)->bool)->E))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLXC_RESIDUE_MAP_LOCAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adically_complete bl
     (ring_kernel (bl,k)
       ((pP:E->K) o (kap:(((num#num->num)->R)->bool)->E)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `residue_map (bl,k)
       ((pP:E->K) o (kap:(((num#num->num)->R)->bool)->E))` THEN
    REWRITE_TAC[residue_map] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v i j. v IN Tp /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> ((ma:num->E^2^2) v)$i$j IN
                IMAGE (kap:(((num#num->num)->R)->bool)->E)
                      (ring_carrier bl) /\
                ((mb:num->E^2^2) v)$i$j IN IMAGE kap (ring_carrier bl)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MLXC_INST_THEN "ent" [`v:num`]
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`i:num`; `j:num`])))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    CONJ_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (parse_term
     ("!v. v IN Tp ==> (kap:" ^ mlxc_c0 ^ "->E) " ^
      "((qc:((num#num->num)->R)->((num#num->num)->R)->bool) " ^
      "(poly_mul r (poly_const r (ring_of_num r 4)) (poly_add r " ^
      "(poly_mul r (poly_var r (v,4)) (poly_var r (v,4))) " ^
      "(poly_mul r (poly_var r (v,5)) (poly_var r (v,6)))))) = " ^
      mlxc_disc2 "a" "(mb:num->E^2^2) v"))
  ASSUME_TAC THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_forall(concl th) && mlxc_has "ring_matrix_mul" th)) THEN
    MLXC_INST_THEN "ent" [`v:num`] MP_TAC THEN
    REWRITE_TAC[FORALL_1_2_2] THEN
    REWRITE_TAC[slice_phi; RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_const r (ring_of_num r 4) IN
      ring_carrier (powser_ring (r:R ring) (s0:num#num->bool)) /\
      poly_var r (v:num,4) IN ring_carrier (powser_ring r s0) /\
      poly_var r (v,5) IN ring_carrier (powser_ring r s0) /\
      poly_var r (v,6) IN ring_carrier (powser_ring r s0) /\
      (qc:((num#num->num)->R)->((num#num->num)->R)->bool)
       (poly_const r (ring_of_num r 4)) IN ring_carrier bl /\
      qc (poly_var r (v,4)) IN ring_carrier bl /\
      qc (poly_var r (v,5)) IN ring_carrier bl /\
      qc (poly_var r (v,6)) IN ring_carrier bl`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR; RING_OF_NUM; IN_NUMSEG; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x y. x IN ring_carrier (powser_ring (r:R ring) (s0:num#num->bool)) /\
             y IN ring_carrier (powser_ring r s0)
             ==> (qc:((num#num->num)->R)->((num#num->num)->R)->bool)
                  (ring_mul (powser_ring r s0) x y) =
                 ring_mul bl (qc x) (qc y)) /\
      (!x y. x IN ring_carrier (powser_ring r s0) /\
             y IN ring_carrier (powser_ring r s0)
             ==> qc (ring_add (powser_ring r s0) x y) =
                 ring_add bl (qc x) (qc y)) /\
      (!x y. x IN ring_carrier bl /\ y IN ring_carrier bl
             ==> (kap:(((num#num->num)->R)->bool)->E) (ring_mul bl x y) =
                 ring_mul a (kap x) (kap y)) /\
      (!x y. x IN ring_carrier bl /\ y IN ring_carrier bl
             ==> kap (ring_add bl x y) = ring_add a (kap x) (kap y)) /\
      (!x y. x IN ring_carrier bl /\ y IN ring_carrier bl
             ==> kap (ring_sub bl x y) = ring_sub a (kap x) (kap y))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_MUL;
        MATCH_MP_TAC RING_HOMOMORPHISM_ADD;
        MATCH_MP_TAC RING_HOMOMORPHISM_MUL;
        MATCH_MP_TAC RING_HOMOMORPHISM_ADD;
        MATCH_MP_TAC RING_HOMOMORPHISM_SUB] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC(map (GSYM o ISPECL [`r:R ring`; `s0:num#num->bool`])
                    (tl(CONJUNCTS POWSER_RING))) THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_DIV; RING_OF_NUM] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism (r:R ring,a:E ring) h`)] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLXC_MAT2_PHI_DISC THEN
    REPEAT CONJ_TAC THEN USE_THEN "kin" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_DIV; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier r /\
          x IN IMAGE (kap:(((num#num->num)->R)->bool)->E) (ring_carrier bl)
          ==> ring_mul a ((h:R->E) c) x IN IMAGE kap (ring_carrier bl)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
     `y:((num#num->num)->R)->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    EXISTS_TAC
     `ring_mul bl
       ((qc:((num#num->num)->R)->((num#num->num)->R)->bool)
        (poly_const r c)) y` THEN
    MP_TAC(ISPECL [`bl:(((num#num->num)->R)->bool)ring`; `a:E ring`;
                   `kap:(((num#num->num)->R)->bool)->E`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_MUL]);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`kap:(((num#num->num)->R)->bool)->E`;
    `(pP:E->K) o (kap:(((num#num->num)->R)->bool)->E)`] THEN
  ASM_REWRITE_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* 3.8 The slice map over a complete local Noetherian ring a with residue    *)
(* field k (MLXC_SLICE_ABSTRACT). The hypotheses: the tame data of Part 2,   *)
(* a character psi of the units modulo the product n of Tp of order p, not   *)
(* trivial at any prime of Tp; rb unramified with scalar Frobenius at the    *)
(* primes of Tp, all 1 modulo p; rhoA a lift of rb to a with cyclotomic      *)
(* determinant that satisfies, at every s of the inertia group at v with     *)
(* exponent u on the n-th roots of unity, the quadratic relation with the    *)
(* scalars h(psi(u)^((p-1)/2)), h(psi(u)^((p+1)/2)) in the four entries; and *)
(* xv v = psi at the exponent of sgv v. Then xv v is a p-th root of unity    *)
(* other than 1, and the slices ring over Tp maps to a by kap as in 3.7,     *)
(* with the entries of rhoA at sgv v, frv v in its image and the             *)
(* discriminant of the slice at v going to psi(w) disc(rhoA(frv v)), w the   *)
(* exponent of frv v.                                                        *)
(* ------------------------------------------------------------------------- *)

let MLXC_CONG_1_NE = prove
 (`!p v. prime p /\ (v == 1) (mod p) ==> ~(v = p)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CONG_1_DIVIDES) THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC);;

let MLXC_SLICE_ABSTRACT = prove
 (parse_term
   ("!(qb:A ring) (r:R ring) (k:K ring) (alg:R->K) (a:E ring) (h:R->E) " ^
    "(pP:E->K) (rb:(A->A)->K^2^2) (rhoA:(A->A)->E^2^2) p (Tp:num->bool) " ^
    "(psi:int->R) " ^ mlxc_tbinders ^ " (xv:num->R). " ^
    "prime p /\\ ~(p = 2) /\\ field k /\\ ring_char k = p /\\ " ^
    "ring_homomorphism (r,k) alg /\\ " ^
    "IMAGE alg (ring_carrier r) = ring_carrier k /\\ ia2_ca_hyp r /\\ " ^
    "qbar_setting qb /\\ FINITE Tp /\\ (!v. v IN Tp ==> prime v) /\\ " ^
    mlxc_psiconds ^ " /\\ " ^ mlxc_psint ^ " /\\ " ^ mlxc_a3a ^ " /\\ " ^
    mlxc_tame ^ " /\\ " ^
    "ring_homomorphism (r,a) h /\\ residue_map (a,k) pP /\\ " ^
    "noetherian_ring a /\\ adically_complete a (ring_kernel (a,k) pP) /\\ " ^
    "(!c. c IN ring_carrier r ==> pP (h c) = alg c) /\\ " ^
    "galois_rep_adic " ^ mlxc_q0 ^ " I a (ring_kernel (a,k) pP) rhoA /\\ " ^
    "(!s. s IN group_carrier " ^ mlxc_gq ^
    " ==> ring_matrix_map pP (rhoA s) = rb s) /\\ " ^
    "galois_rep_det_cyclotomic " ^ mlxc_q0 ^
    " I a (ring_kernel (a,k) pP) rhoA p /\\ " ^
    "(!v s u. v IN Tp /\\ s IN " ^ mlxc_iv ^ " /\\ " ^
    mlxc_acts "s" "nproduct Tp I" "u" ^ " ==> " ^
    mlxc_quad "a" "(rhoA:(A->A)->E^2^2) s"
     "((h:R->E) (ring_pow r (psi (&u)) ((p - 1) DIV 2)))"
     "((h:R->E) (ring_pow r (psi (&u)) ((p + 1) DIV 2)))" ^ ") /\\ " ^
    "(!v u. v IN Tp /\\ " ^ mlxc_acts "sgv v" "nproduct Tp I" "u" ^
    " ==> (xv:num->R) v = psi (&u)) " ^
    "==> " ^ mlxc_xvc ^ " /\\ " ^
    "?(kap:" ^ mlxc_c0 ^ "->E) pb. " ^
    "residue_map (" ^ mlxc_bloc ^ ",k) pb /\\ " ^
    "adically_complete " ^ mlxc_bloc ^ " (ring_kernel (" ^ mlxc_bloc ^
    ",k) pb) /\\ ring_homomorphism (" ^ mlxc_bloc ^ ",a) kap /\\ " ^
    "(!c. c IN ring_carrier r ==> kap " ^ mlxc_iot "c" ^ " = h c) /\\ " ^
    "(!y. y IN ring_carrier " ^ mlxc_bloc ^ " ==> pP (kap y) = pb y) /\\ " ^
    mlxc_entries "kap" mlxc_bloc ^ " /\\ " ^
    "(!v w. v IN Tp /\\ " ^ mlxc_acts "frv v" "nproduct Tp I" "w" ^
    " ==> kap " ^ mlxc_dcf "v" ^ " = ring_mul a (h (psi (&w))) " ^
    mlxc_disc2 "a" "(rhoA:(A->A)->E^2^2) ((frv:num->A->A) v)" ^ ")"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "tame" o check (mlxc_has "closure_of")) THEN
  FIRST_X_ASSUM(LABEL_TAC "a3a" o check
   (mlxc_has "galois_rep_unramified_at")) THEN
  FIRST_X_ASSUM(LABEL_TAC "rel" o check (fun th ->
    mlxc_has "inertia_group" th && mlxc_has "ring_sub" th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "xh" o check (fun th ->
    is_forall(concl th) && free_in `xv:num->R` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "pint" o check (fun th ->
    mlxc_has "int_coprime" th && mlxc_has "DIV" th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ia2_ca_hyp]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [galois_rep_adic]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [galois_rep_det_cyclotomic]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `proper_ideal a (ring_kernel (a:E ring,k:K ring) pP)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_PROPER_IDEAL THEN
    MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `residue_map (r:R ring,k:K ring) alg` ASSUME_TAC THENL
   [MATCH_MP_TAC MLXC_RESIDUE_MAP_LOCAL THEN
    ASM_REWRITE_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `adically_complete r (ring_kernel (r:R ring,k:K ring) alg)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (r:R ring,k:K ring) alg` THEN
    REWRITE_TAC[residue_map] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ?z:A. z IN ring_carrier qb /\ ring_order qb z = p EXP m`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP m`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  ABBREV_TAC `n = nproduct (Tp:num->bool) I` THEN
  MP_TAC(SPEC `Tp:num->bool` MLXC_NPRODUCT_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`qb:A ring`; `r:R ring`; `psi:int->R`; `p:num`; `n:num`]
    MLXC_PSI_CYCLO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
   (LABEL_TAC "c2") (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4")))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `n:num`] MLXC_CYCLO_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ce" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!v. v IN Tp
        ==> (sgv:num->A->A) v IN
            group_carrier (galois_group (subfield_generated qb {},qb) I) /\
            (frv:num->A->A) v IN
            group_carrier (galois_group (subfield_generated qb {},qb) I) /\
            (xv:num->R) v =
            psi (cyclotomic_character qb n ((sgv:num->A->A) v))`
  (LABEL_TAC "td") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    MLXC_INST_THEN "tame" [`v:num`] STRIP_ASSUME_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`qb:A ring`; `(Vq:num->A->bool) v`;
                     `(Mq:num->A->bool) v`; `(sgv:num->A->A) v`]
        MLXC_INERTIA_IN_GALOIS) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`qb:A ring`; `(Vq:num->A->bool) v`;
                     `(Mq:num->A->bool) v`; `v:num`; `(frv:num->A->A) v`]
        MLXC_FROBENIUS_IN_GALOIS) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MLXC_INST_THEN "ce" [`(sgv:num->A->A) v`]
       (ASSUME_TAC o CONJUNCT2) THEN
      TRANS_TAC EQ_TRANS
       `(psi:int->R)
         (&(num_of_int
             (cyclotomic_character (qb:A ring) n ((sgv:num->A->A) v))))` THEN
      CONJ_TAC THENL
       [USE_THEN "xh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN (parse_term mlxc_xvc) (LABEL_TAC "xvc") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    MLXC_INST_THEN "td" [`v:num`] (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MLXC_INST_THEN "tame" [`v:num`] STRIP_ASSUME_TAC THEN
    MLXC_INST_THEN "pint" [`v:num`] ASSUME_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`qb:A ring`; `r:R ring`; `psi:int->R`; `p:num`;
                     `Tp:num->bool`; `v:num`; `(Vq:num->A->bool) v`;
                     `(Mq:num->A->bool) v`; `(sgv:num->A->A) v`]
        MLXC_TAME_CHARACTER_NONTRIVIAL) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rho2:(A->A)->E^2^2.
        !s. rho2 s =
            ring_matrix_mul a
             (ring_matrix_scalar a
               ((h:R->E)
                (ring_pow r
                  ((psi:int->R) (cyclotomic_character (qb:A ring) n s))
                  ((p + 1) DIV 2))))
             ((rhoA:(A->A)->E^2^2) s)`
  (X_CHOOSE_THEN `rho2:(A->A)->E^2^2` (LABEL_TAC "r2" o GSYM)) THENL
   [EXISTS_TAC
     `\s:A->A.
        ring_matrix_mul a
         (ring_matrix_scalar a
           ((h:R->E)
            (ring_pow r
              ((psi:int->R) (cyclotomic_character (qb:A ring) n s))
              ((p + 1) DIV 2))))
         ((rhoA:(A->A)->E^2^2) s)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (subfield_generated (qb:A ring) {},qb) I`; `r:R ring`;
    `k:K ring`; `alg:R->K`; `a:E ring`; `h:R->E`; `pP:E->K`;
    `rb:(A->A)->K^2^2`; `rhoA:(A->A)->E^2^2`; `rho2:(A->A)->E^2^2`; `p:num`;
    `\s:A->A. (psi:int->R) (cyclotomic_character (qb:A ring) n s)`]
   MLXC_TWIST_REP) THEN
  REWRITE_TAC[MLXC_GALOIS_GROUP_OPS] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "l2"))] THEN
  SUBGOAL_THEN
   (parse_term
     ("!s. s IN group_carrier " ^ mlxc_gq ^ " ==> " ^
      "ring_matrix a ((rhoA:(A->A)->E^2^2) s) /\\ " ^
      "ring_matrix a ((rho2:(A->A)->E^2^2) s) /\\ " ^
      "(!i j. 1 <= i /\\ i <= 2 /\\ 1 <= j /\\ j <= 2 ==> (rhoA s)$i$j = " ^
      "ring_mul a ((h:R->E) (ring_pow r ((psi:int->R) " ^
      "(cyclotomic_character qb n s)) ((p - 1) DIV 2))) ((rho2 s)$i$j)) " ^
      "/\\ " ^ mlxc_disc2 "a" "(rho2:(A->A)->E^2^2) s" ^
      " = ring_mul a (h (psi (cyclotomic_character qb n s))) " ^
      mlxc_disc2 "a" "(rhoA:(A->A)->E^2^2) s"))
  (LABEL_TAC "tb") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix a ((rhoA:(A->A)->E^2^2) s)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
      UNDISCH_TAC
       `group_homomorphism
         (galois_group (subfield_generated (qb:A ring) {},qb) I,
          general_linear_group a) (rhoA:(A->A)->E^2^2)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:R ring`; `a:E ring`; `h:R->E`; `p:num`;
      `(psi:int->R) (cyclotomic_character (qb:A ring) n s)`;
      `(rhoA:(A->A)->E^2^2) s`; `(rho2:(A->A)->E^2^2) s`]
     MLXC_TWIST_BACK) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (parse_term
     ("!v s. v IN Tp /\\ s IN " ^ mlxc_iv ^ " ==> " ^
      mlxc_quad "a" "(rhoA:(A->A)->E^2^2) s"
       ("((h:R->E) (ring_pow r ((psi:int->R) " ^
        "(cyclotomic_character qb n s)) ((p - 1) DIV 2)))")
       ("((h:R->E) (ring_pow r ((psi:int->R) " ^
        "(cyclotomic_character qb n s)) ((p + 1) DIV 2)))")))
  (LABEL_TAC "rl") THENL
   [MAP_EVERY X_GEN_TAC [`v:num`; `s:A->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `(Vq:num->A->bool) v`;
                   `(Mq:num->A->bool) v`; `s:A->A`]
      MLXC_INERTIA_IN_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MLXC_INST_THEN "ce" [`s:A->A`] (ASSUME_TAC o CONJUNCT2) THEN
    MLXC_INST_THEN "c3"
     [`s:A->A`; `num_of_int (cyclotomic_character (qb:A ring) n s)`]
     (SUBST1_TAC o SYM) THEN
    USE_THEN "rel" MATCH_MP_TAC THEN EXISTS_TAC `v:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (parse_term
     ("!v. ?al. v IN Tp ==> " ^
      mlxc_pv "((rho2:(A->A)->E^2^2) ((sgv:num->A->A) v))"
              "((rho2:(A->A)->E^2^2) ((frv:num->A->A) v))" "(al:R)"))
  MP_TAC THENL
   [X_GEN_TAC `v:num` THEN ASM_CASES_TAC `(v:num) IN Tp` THEN
    ASM_REWRITE_TAC[] THEN
    MLXC_INST_THEN "tame" [`v:num`]
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
    MLXC_INST_THEN "td" [`v:num`] STRIP_ASSUME_TAC THEN
    MLXC_INST_THEN "xvc" [`v:num`] MP_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MLXC_INST_THEN "a3a" [`v:num`]
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (LABEL_TAC "unr" o GEN_REWRITE_RULE I [galois_rep_unramified_at])
       (MP_TAC o SPECL [`(Vq:num->A->bool) v`; `(Mq:num->A->bool) v`;
                        `(frv:num->A->A) v`]))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `prime v` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `v:num`] MLXC_CONG_1_NE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN ASSUME_TAC(GSYM th)) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `a:E ring`; `ring_kernel (a:E ring,k:K ring) pP`;
      `rhoA:(A->A)->E^2^2`; `p:num`; `v:num`; `(Vq:num->A->bool) v`;
      `(Mq:num->A->bool) v`; `(sgv:num->A->A) v`]
     GALOIS_REP_DET_CYCLOTOMIC_INERTIA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `a:E ring`; `ring_kernel (a:E ring,k:K ring) pP`;
      `rhoA:(A->A)->E^2^2`; `p:num`; `v:num`; `(Vq:num->A->bool) v`;
      `(Mq:num->A->bool) v`; `(frv:num->A->A) v`]
     MLXC_DET_CYCLOTOMIC_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!gi. gi IN group_carrier
                  (inertia_group (subfield_generated qb {},qb) I
                     (subring_generated qb ((Vq:num->A->bool) v))
                     ((Mq:num->A->bool) v))
           ==> ring_matrix_map (pP:E->K) ((rho2:(A->A)->E^2^2) gi) =
               ring_matrix_1 k`
    (LABEL_TAC "u2") THENL
     [X_GEN_TAC `gi:A->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`qb:A ring`; `(Vq:num->A->bool) v`;
                     `(Mq:num->A->bool) v`; `gi:A->A`]
        MLXC_INERTIA_IN_GALOIS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MLXC_INST_THEN "unr"
       [`(Vq:num->A->bool) v`; `(Mq:num->A->bool) v`; `gi:A->A`] MP_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    MLXC_INST_THEN "unr"
     [`(Vq:num->A->bool) v`; `(Mq:num->A->bool) v`; `(sgv:num->A->A) v`]
     (ASSUME_TAC o REWRITE_RULE[GENERAL_LINEAR_GROUP]) THEN
    MLXC_INST_THEN "rl" [`v:num`; `(sgv:num->A->A) v`] STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `k:K ring`; `a:E ring`; `h:R->E`; `pP:E->K`; `p:num`;
      `(psi:int->R)
        (cyclotomic_character (qb:A ring) n ((sgv:num->A->A) v))`;
      `(rhoA:(A->A)->E^2^2) ((sgv:num->A->A) v)`;
      `(rho2:(A->A)->E^2^2) ((sgv:num->A->A) v)`] MLXC_SIGMA_ALGEBRA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`r:R ring`; `k:K ring`; `alg:R->K`; `a:E ring`; `h:R->E`; `pP:E->K`;
      `p:num`;
      `(psi:int->R)
        (cyclotomic_character (qb:A ring) n ((frv:num->A->A) v))`;
      `v:num`; `c0:K`;
      `(rhoA:(A->A)->E^2^2) ((frv:num->A->A) v)`;
      `(rho2:(A->A)->E^2^2) ((frv:num->A->A) v)`] MLXC_PHI_ALGEBRA) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `al:R` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `a:E ring`; `k:K ring`; `pP:E->K`;
      `rho2:(A->A)->E^2^2`; `p:num`; `v:num`; `(Vq:num->A->bool) v`;
      `(Mq:num->A->bool) v`; `(frv:num->A->A) v`; `(sgv:num->A->A) v`]
     MLXC_TAME_COMMUTE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    EXISTS_TAC `al:R` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `alv:num->R` (LABEL_TAC "pv"))] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `k:K ring`; `alg:R->K`; `a:E ring`; `h:R->E`; `pP:E->K`;
    `Tp:num->bool`; `xv:num->R`; `alv:num->R`;
    `\v:num. (rho2:(A->A)->E^2^2) ((sgv:num->A->A) v)`;
    `\v:num. (rho2:(A->A)->E^2^2) ((frv:num->A->A) v)`]
   MLXC_SLICES_MAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN (parse_term ("kap:" ^ mlxc_c0 ^ "->E"))
   (X_CHOOSE_THEN (parse_term ("pb:" ^ mlxc_c0 ^ "->K"))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kc")
         (CONJUNCTS_THEN2 (LABEL_TAC "kcl") (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 (LABEL_TAC "ke") (LABEL_TAC "kd")))))))))) THEN
  CONJ_TAC THENL [USE_THEN "xvc" ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [parse_term ("kap:" ^ mlxc_c0 ^ "->E");
    parse_term ("pb:" ^ mlxc_c0 ^ "->K")] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MLXC_INST_THEN "td" [`v:num`] (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    CONJ_TAC THENL
     [MLXC_INST_THEN "tb" [`(sgv:num->A->A) v`]
       (MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT1 o CONJUNCT2 o
        CONJUNCT2);
      MLXC_INST_THEN "tb" [`(frv:num->A->A) v`]
       (MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT1 o CONJUNCT2 o
        CONJUNCT2)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "kcl" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW];
    MAP_EVERY X_GEN_TAC [`v:num`; `w:num`] THEN STRIP_TAC THEN
    MLXC_INST_THEN "td" [`v:num`] (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    MLXC_INST_THEN "kd" [`v:num`] SUBST1_TAC THEN
    MLXC_INST_THEN "tb" [`(frv:num->A->A) v`]
     (SUBST1_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "c3" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART 4. THE SLICE MAP INTO THE TRACE ALGEBRA.                             *)
(* The instance of Part 3 at the subring of the Hecke ring TP of the         *)
(* psi-quotient generated by the trace algebra, with h the constants of TP.  *)
(* The quadratic relation in the entries comes from the relation of the      *)
(* twisted representation at an inertia element (through the restriction pr  *)
(* of the Hecke ring), at the pair of diamonds of 1.10, which are the        *)
(* scalars psi in TP.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 4.1 Lemmas: the class of a diamond variable in the localized polynomial   *)
(* ring; powers of a root of unity at congruent exponents; the primes of a   *)
(* Taylor-Wiles set do not divide N; arithmetic of the level N prod(Q) at a  *)
(* prime v of Tp; a matrix over a subring is a matrix over the ring.         *)
(* ------------------------------------------------------------------------- *)

let MLXC_FRAC_VAR_IN_RING = prove
 (`!(r:R ring) L (sp:num->bool) (k:K ring) (alg:R->K) (th:num+int->K) d.
        field k /\ ring_homomorphism (r,k) alg /\
        (!t. t IN cohcarrier_gens L sp ==> th t IN ring_carrier k) /\
        d IN group_carrier(unit_group(integer_mod_ring L))
        ==> cohcarrier_ml_at_frac r L sp k alg th (poly_var r (INR d)) IN
            ring_carrier(cohcarrier_ml_at_ring r L sp k alg th)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_ml_at_ring; cohcarrier_ml_at_frac] THEN
  MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[POLY_VAR; cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]]);;

let MLXC_ROOT_POW_CONG = prove
 (`!(k:A ring) z v u u1.
        z IN ring_carrier k /\ ring_pow k z v = ring_1 k /\
        (u1 == u) (mod v)
        ==> ring_pow k z u1 = ring_pow k z u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[CONG_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `q:num` SUBST1_TAC)) THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_ONE; RING_MUL_LID;
               RING_POW]);;

let MLXC_TW_SET_PRIMES = prove
 (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) p n
    (Q:num->bool) N.
        tw_set qb k rb Sg p n Q /\
        (!l. prime l /\ l divides N * p
             ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                   {ring_of_num qb l} IN Sg)
        ==> FINITE Q /\ (!q. q IN Q ==> prime q /\ ~(q divides N))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tw_set] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check
   (mlxc_has "galois_rep_unramified_at")) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_SIMP_TAC[DIVIDES_RMUL]);;

let MLXC_RING_MATRIX_SUBRING = prove
 (`!(r:A ring) h (m:A^N^M).
        ring_matrix (subring_generated r h) m ==> ring_matrix r m`,
  REWRITE_TAC[ring_matrix] THEN
  MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET]);;

let MLXC_LEVEL_ARITH = prove
 (`!N (Tp:num->bool) (Q:num->bool) v.
        ~(N = 0) /\
        (!w. w IN Tp ==> prime w /\ w divides N /\ ~((w * w) divides N)) /\
        FINITE Q /\ (!q. q IN Q ==> prime q /\ ~(q divides N)) /\ v IN Tp
        ==> ~(cohcarrier_tw_level N Q = 0) /\
            (!w. w IN Tp ==> w divides cohcarrier_tw_level N Q) /\
            coprime(v,cohcarrier_tw_level N Q DIV v) /\
            (!w. w IN Tp UNION Q
                 ==> w = v \/ w divides (cohcarrier_tw_level N Q DIV v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_tw_level] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Q:num->bool` MLXC_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m = nproduct (Q:num->bool) I` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `prime v /\ v divides N /\ ~((v * v) divides N)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n1:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides] o check (fun th ->
      concl th = `(v:num) divides N`)) THEN
  SUBGOAL_THEN `~(n1 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(v * 0 = 0)` THEN
    REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v divides n1)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((v * v) divides (v * n1))` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(v:num,m)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MATCH_MP_TAC COPRIME_NPRODUCT THEN
    ASM_REWRITE_TAC[I_THM] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (fun th ->
      is_forall(concl th) && free_in `Q:num->bool` (concl th) &&
      mlxc_has "prime" th)) THEN
    ASM_REWRITE_TAC[NUMBER_RULE `(v:num) divides v * n1`];
    ALL_TAC] THEN
  SUBGOAL_THEN `((v * n1) * m) DIV v = n1 * m` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM MULT_ASSOC] THEN ASM_SIMP_TAC[DIV_MULT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DIVIDES_RMUL THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[COPRIME_RMUL; PRIME_COPRIME_EQ];
    X_GEN_TAC `w:num` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
    ASM_CASES_TAC `w:num = v` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `v:num` THEN
    (CONJ_TAC THENL
      [ALL_TAC; MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SIMP_TAC[]])
    THENL
     [REWRITE_TAC[MULT_ASSOC] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC(NUMBER_RULE
       `!w v n1 m:num. w divides m ==> w divides v * (n1 * m)`) THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* 4.2 The texts of the statement ML_IAX_SLICE of FLT/                       *)
(* ml_q_psislice_top.ml (binders, antecedent, conclusion: the OCaml strings  *)
(* mlxc_slice_binders, mlxc_slice_ant, mlxc_slice_concl, which that file     *)
(* uses for its statement), and MLXC_SLICE_COND: its conclusion from its     *)
(* antecedent and two facts on the Hecke ring TP of the psi-quotient: the    *)
(* constants c |-> pco c are a ring homomorphism r -> TP, and the diamonds   *)
(* at Tp are the scalars psi.                                                *)
(* ------------------------------------------------------------------------- *)

let mlxc_slice_binders =
  mlxcr_binders true ^ " (psi:int->R) (pP:" ^ mlxc_eq ^ "->K) (pr:" ^
  mlxcr_e ^ "->" ^ mlxc_eq ^ ") " ^ mlxc_asb ^ " " ^ mlxc_tbinders ^
  " (xv:num->R)";;

let mlxc_slice_ant =
  mlxcr_setting true ^ " /\\ " ^ mlxc_psiconds ^ " /\\ " ^ mlxc_psint ^
  " /\\ " ^ mlxc_a3 ^ " /\\ " ^ mlxc_tame ^ " /\\ " ^ mlxc_pp_hyps ^
  " /\\ " ^ mlxc_pr_hyps ^ " /\\ " ^ mlxc_as_hyps ^ " /\\ " ^
  mlxc_rep_clauses mlxc_ar "pP" ^ " /\\ " ^
  mlxcr_rel1 true mlxc_tp mlxc_wpr "rhoA" ^ " /\\ " ^
  "(!v u. v IN Tp /\\ " ^ mlxc_acts "sgv v" "nproduct Tp I" "u" ^
  " ==> (xv:num->R) v = psi (&u))";;

let mlxc_slice_concl =
  mlxc_xvc ^ " /\\ " ^
  "?(kap:" ^ mlxc_c0 ^ "->" ^ mlxc_eq ^ ") pb. " ^
  "residue_map (" ^ mlxc_bloc ^ ",k) pb /\\ " ^
  "adically_complete " ^ mlxc_bloc ^ " (ring_kernel (" ^ mlxc_bloc ^
  ",k) pb) /\\ " ^
  "ring_homomorphism (" ^ mlxc_bloc ^ "," ^ mlxc_ar ^ ") kap /\\ " ^
  "(!c. c IN ring_carrier r ==> kap " ^ mlxc_iot "c" ^ " = " ^
  mlxc_pco "c" ^ ") /\\ " ^
  "(!y. y IN ring_carrier " ^ mlxc_bloc ^ " ==> pP (kap y) = pb y) /\\ " ^
  mlxc_entries "kap" mlxc_bloc ^ " /\\ " ^
  "(!v w. v IN Tp /\\ " ^ mlxc_acts "frv v" "nproduct Tp I" "w" ^
  " ==> kap " ^ mlxc_dcf "v" ^ " = ring_mul " ^ mlxc_tp ^ " " ^
  mlxc_pco "psi (&w)" ^ " " ^ mlxc_disc mlxc_tp "rhoA (frv v)" ^ ")";;

let MLXC_SLICE_COND = prove
 (parse_term
   ("!" ^ mlxc_slice_binders ^ ". " ^
    "ring_homomorphism (r," ^ mlxc_tp ^ ") (\\c. " ^ mlxc_pco "c" ^
    ") /\\ " ^
    "(!d. d IN " ^ mlxc_dt ^ " ==> " ^ mlxc_pho "INR d" ^ " = " ^
    mlxc_pco "psi d" ^ ") /\\ " ^
    mlxc_slice_ant ^ " ==> " ^ mlxc_slice_concl),
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "homc")
   (CONJUNCTS_THEN2 (LABEL_TAC "t5") STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(LABEL_TAC "tame" o check (mlxc_has "closure_of")) THEN
  FIRST_X_ASSUM(LABEL_TAC "a3a" o check (fun th ->
    mlxc_has "galois_rep_unramified_at" th &&
    mlxc_has "is_frobenius_at" th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "rel1c" o check (fun th ->
    mlxc_has "inertia_group" th && mlxc_has "ring_matrix_scalar" th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "prh" o check
   (mlxc_has "cohcarrier_ml_at_ring")) THEN
  SUBGOAL_THEN `FINITE (Tp:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d divides N}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v. v IN Tp ==> prime v` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`;
                 `Sg:(A->bool)->bool`; `p:num`; `n:num`; `Q:num->bool`;
                 `N:num`] MLXC_TW_SET_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Tp:num->bool` MLXC_NPRODUCT_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "npv") (LABEL_TAC "npd"))) THEN
  SUBGOAL_THEN
   (parse_term ("!t. t IN " ^ mlxcr_allgens ^ " ==> " ^ mlxcr_th ^
                " t IN ring_carrier k"))
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ia_tw_theta] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[OUTL] THEN
    UNDISCH_TAC `ia_tw_alpha (k:K ring) thetabar Q al` THEN
    REWRITE_TAC[ia_tw_alpha] THEN DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (parse_term ("!c. c IN ring_carrier r ==> " ^ mlxc_pco "c" ^
                " IN ring_carrier " ^ mlxc_tp))
  (LABEL_TAC "pcin") THENL
   [X_GEN_TAC `c:R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; parse_term mlxc_tp;
      parse_term ("\\c:R. " ^ mlxc_pco "c"); `c:R`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (parse_term ("ring_homomorphism (r," ^ mlxc_ar ^ ") (\\c. " ^
                mlxc_pco "c" ^ ")"))
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [galois_rep_adic]) THEN
  SUBGOAL_THEN
   (parse_term ("!s. s IN group_carrier " ^ mlxc_gq ^ " ==> ring_matrix " ^
                mlxc_tp ^ " ((rhoA:(A->A)->" ^ mlxc_eq ^ "^2^2) s)"))
  (LABEL_TAC "rm") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLXC_RING_MATRIX_SUBRING THEN
    EXISTS_TAC (parse_term ("Asb:" ^ mlxc_eq ^ "->bool")) THEN
    MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
    FIRST_X_ASSUM(MP_TAC o check (mlxc_has "group_homomorphism")) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (parse_term
     ("!v s u. v IN Tp /\\ s IN " ^ mlxc_iv ^ " /\\ " ^
      mlxc_acts "s" "nproduct Tp I" "u" ^ " ==> " ^
      mlxc_quad mlxc_ar ("(rhoA:(A->A)->" ^ mlxc_eq ^ "^2^2) s")
       (mlxc_pco "ring_pow r (psi (&u)) ((p - 1) DIV 2)")
       (mlxc_pco "ring_pow r (psi (&u)) ((p + 1) DIV 2)")))
  (LABEL_TAC "rel") THENL
   [MAP_EVERY X_GEN_TAC [`v:num`; `s:A->A`; `u:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
    MLXC_INST_THEN "tame" [`v:num`] (ASSUME_TAC o CONJUNCT1) THEN
    MLXC_INST_THEN "a3a" [`v:num`] (ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `prime v /\ v divides N` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MLXC_INST_THEN "npv" [`v:num`] STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `(Vq:num->A->bool) v`;
                   `(Mq:num->A->bool) v`; `s:A->A`]
      MLXC_INERTIA_IN_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `v:num`; `(Vq:num->A->bool) v`;
                   `(Mq:num->A->bool) v`; `nproduct (Tp:num->bool) I`;
                   `s:A->A`; `u:num`] MLXC_INERTIA_EXPONENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `Tp:num->bool`; `Q:num->bool`; `v:num`]
      MLXC_LEVEL_ARITH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `nproduct (Tp:num->bool) I divides cohcarrier_tw_level N Q`
    ASSUME_TAC THENL
     [USE_THEN "npd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:R ring`; `psi:int->R`; `p:num`; `v:num`; `cohcarrier_tw_level N Q`;
      `Tp:num->bool`; `(Tp:num->bool) UNION Q`; `u:num`]
     MLXC_DIAMOND_PAIR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:num` (X_CHOOSE_THEN `dq:int`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!z:A. z IN ring_carrier qb /\ ring_pow qb z v = ring_1 qb
            ==> (s:A->A) z = ring_pow qb z u1`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `ring_pow qb (z:A) u` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && free_in `u:num` (concl th) &&
          free_in `s:A->A` (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(v:num) divides nproduct Tp I` THEN
        REWRITE_TAC[divides] THEN
        DISCH_THEN(X_CHOOSE_THEN `n1:num` SUBST1_TAC) THEN
        ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLXC_ROOT_POW_CONG THEN
        EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring (cohcarrier_tw_level N Q)) dq
               (&u1 rem &(cohcarrier_tw_level N Q)) IN
      group_carrier(unit_group(integer_mod_ring (cohcarrier_tw_level N Q)))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        not(is_forall(concl th)) && not(is_eq(concl th)) &&
        mlxc_has "cohcarrier_tw_diamonds_at" th && mlxc_has "rem" th)) THEN
      REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (parse_term
       (mlxcr_fr ^ " (poly_var r (INR (dq:int))) IN ring_carrier " ^
        mlxc_aq ^ " /\\ " ^ mlxcr_fr ^ " (poly_var r (INR " ^
        mlxcr_m2 "dq" (mlxcr_cl "u1") ^ ")) IN ring_carrier " ^ mlxc_aq))
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MLXC_FRAC_VAR_IN_RING THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MLXC_INST_GEN_THEN (ASM_REWRITE_TAC[IN_UNION]) "rel1c"
     [`v:num`; `(Vq:num->A->bool) v`; `(Mq:num->A->bool) v`; `s:A->A`;
      `u1:num`; `dq:int`] MP_TAC THEN
    SUBGOAL_THEN
     (parse_term
       ("(pr:" ^ mlxcr_e ^ "->" ^ mlxc_eq ^ ") " ^
        mlxcr_hop true "INR (dq:int)" ^ " = " ^
        mlxc_pco "ring_pow r (psi (&u)) ((p - 1) DIV 2)" ^ " /\\ pr " ^
        mlxcr_hop true ("INR " ^ mlxcr_m2 "dq" (mlxcr_cl "u1")) ^ " = " ^
        mlxc_pco "ring_pow r (psi (&u)) ((p + 1) DIV 2)"))
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [parse_term mlxc_tp;
      parse_term ("(rhoA:(A->A)->" ^ mlxc_eq ^ "^2^2) s");
      parse_term (mlxc_pco "ring_pow r (psi (&u)) ((p - 1) DIV 2)");
      parse_term (mlxc_pco "ring_pow r (psi (&u)) ((p + 1) DIV 2)")]
     MLXC_MAT2_QUADRATIC_ENTRIES) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW];
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `r:R ring`; `k:K ring`; `alg:R->K`; parse_term mlxc_ar;
    parse_term ("\\c:R. " ^ mlxc_pco "c");
    parse_term ("pP:" ^ mlxc_eq ^ "->K"); `rb:(A->A)->K^2^2`;
    parse_term ("rhoA:(A->A)->" ^ mlxc_eq ^ "^2^2"); `p:num`;
    `Tp:num->bool`; `psi:int->R`; `Vq:num->A->bool`; `Mq:num->A->bool`;
    `sgv:num->A->A`; `frv:num->A->A`; `xv:num->R`]
   MLXC_SLICE_ABSTRACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`v:num`; `w:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:num`; `w:num`] o check (fun th ->
    is_forall(concl th) && mlxc_has "poly_mul" th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
              RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [parse_term mlxc_tp;
    parse_term ("(rhoA:(A->A)->" ^ mlxc_eq ^ "^2^2) ((frv:num->A->A) v)")]
   RING_MATRIX_TRACE_DET_2) THEN
  ANTS_TAC THENL
   [USE_THEN "rm" MATCH_MP_TAC THEN
    MLXC_INST_THEN "tame" [`v:num`]
     (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[MLXC_FROBENIUS_IN_GALOIS];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag of the caller are put back.                    *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_q_psislice_saved_interface;;
type_invention_error := ml_q_psislice_saved_tie;;
